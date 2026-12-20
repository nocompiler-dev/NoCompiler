// A minimal Verilator testbench for the verified memory-disambiguation experiment
// (docs/typed/mem-disambig.md): CVA6 (profile_perf64_axi) on a behavioral AXI memory.
//
//   +mem=FILE        64-bit words, hex, from MEM_BASE (tools/elf2hex.py)
//   +vmd_table=FILE  the region table (tools/vmd_table.py); absent: unmodified behavior
//   +lat=N           cycles before the first beat of a read or the B response (default 20)
//
// A store of v to TOHOST ends the run with exit code v >> 1; a store to RESULT prints it.
`include "axi_types.svh"
`include "rvfi_types.svh"

module vmd_tb #(
    parameter config_pkg::cva6_cfg_t CVA6Cfg = build_config_pkg::build_config(cva6_config_pkg::cva6_cfg),
    parameter logic [63:0] MEM_BASE = 64'h8000_0000,
    parameter int unsigned MEM_WORDS = 1 << 19,  // 4 MiB
    // outside the cached region (0x8000_0000 + 1 GiB): the stores reach the bus
    parameter logic [63:0] TOHOST = 64'hC000_0000,
    parameter logic [63:0] RESULT = 64'hC000_0008
) (
    input  logic        clk_i,
    input  logic        rst_ni,
    output logic        done_o,
    output logic [31:0] exit_o
);
  localparam type axi_ar_chan_t = `AXI_AR_CHAN_T(CVA6Cfg);
  localparam type axi_aw_chan_t = `AXI_AW_CHAN_T(CVA6Cfg);
  localparam type axi_w_chan_t = `AXI_W_CHAN_T(CVA6Cfg);
  localparam type axi_b_chan_t = `AXI_B_CHAN_T(CVA6Cfg);
  localparam type axi_r_chan_t = `AXI_R_CHAN_T(CVA6Cfg);
  localparam type noc_req_t = `AXI_REQ_T(CVA6Cfg);
  localparam type noc_resp_t = `AXI_RSP_T(CVA6Cfg);
  localparam type rvfi_probes_instr_t = `RVFI_PROBES_INSTR_T(CVA6Cfg);
  localparam type rvfi_probes_csr_t = `RVFI_PROBES_CSR_T(CVA6Cfg);
  localparam type rvfi_probes_t = struct packed {
    rvfi_probes_csr_t csr;
    rvfi_probes_instr_t instr;
  };

  noc_req_t req;
  noc_resp_t rsp;
  rvfi_probes_t rvfi_probes;

  cva6_top #(
      .CVA6Cfg      (CVA6Cfg),
      .rvfi_probes_t(rvfi_probes_t),
      .noc_req_t    (noc_req_t),
      .noc_resp_t   (noc_resp_t)
  ) i_cva6 (
      .clk_i,
      .rst_ni,
      .boot_addr_i  (CVA6Cfg.VLEN'(MEM_BASE)),
      .hart_id_i    ('0),
      .irq_i        ('0),
      .ipi_i        (1'b0),
      .time_irq_i   (1'b0),
      .debug_req_i  (1'b0),
      .rvfi_probes_o(rvfi_probes),
      .cvxif_req_o  (),
      .cvxif_resp_i ('0),
      .noc_req_o    (req),
      .noc_resp_i   (rsp),
      .dcls_alarm_o ()
  );

  // ------------------------------------------------------------------ memory
  logic [63:0] mem[MEM_WORDS];
  int unsigned lat = 20;
  int unsigned debug = 0;
  initial begin
    string file;
    void'($value$plusargs("lat=%d", lat));
    void'($value$plusargs("debug=%d", debug));
    if ($value$plusargs("mem=%s", file)) $readmemh(file, mem);
    else $fatal(1, "no +mem=FILE");
  end

  function automatic int unsigned widx(input logic [63:0] a);
    return int'(((a - MEM_BASE) >> 3) % 64'(MEM_WORDS));
  endfunction

  // read channel: one burst at a time
  typedef enum logic [1:0] {R_IDLE, R_WAIT, R_SEND} rstate_t;
  rstate_t rs;
  axi_ar_chan_t ar;
  int unsigned rwait, rbeat;

  // write channel: one burst at a time
  typedef enum logic [1:0] {W_IDLE, W_DATA, W_WAIT, W_RESP} wstate_t;
  wstate_t ws;
  axi_aw_chan_t aw;
  int unsigned wwait, wbeat;

  always_comb begin
    rsp = '0;
    rsp.ar_ready = (rs == R_IDLE);
    rsp.r_valid = (rs == R_SEND);
    rsp.r.id = ar.id;
    rsp.r.data = mem[widx(ar.addr + (64'(rbeat) << ar.size))];
    rsp.r.resp = axi_pkg::RESP_OKAY;
    rsp.r.last = (rbeat == 32'(ar.len));
    rsp.aw_ready = (ws == W_IDLE);
    rsp.w_ready = (ws == W_DATA);
    rsp.b_valid = (ws == W_RESP);
    rsp.b.id = aw.id;
    rsp.b.resp = axi_pkg::RESP_OKAY;
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rs <= R_IDLE;
      ws <= W_IDLE;
      done_o <= 1'b0;
      exit_o <= '0;
      rbeat <= 0;
      wbeat <= 0;
      rwait <= 0;
      wwait <= 0;
    end else begin
      // reads
      case (rs)
        R_IDLE:
        if (req.ar_valid) begin
          if (debug != 0) $display("AR %h len %0d size %0d", req.ar.addr, req.ar.len, req.ar.size);
          ar <= req.ar;
          rbeat <= 0;
          rwait <= lat;
          rs <= R_WAIT;
        end
        R_WAIT: if (rwait <= 1) rs <= R_SEND; else rwait <= rwait - 1;
        R_SEND:
        if (req.r_ready) begin
          if (rbeat == 32'(ar.len)) rs <= R_IDLE;
          else rbeat <= rbeat + 1;
        end
        default: rs <= R_IDLE;
      endcase
      // writes
      case (ws)
        W_IDLE:
        if (req.aw_valid) begin
          if (debug != 0) $display("AW %h len %0d size %0d", req.aw.addr, req.aw.len, req.aw.size);
          aw <= req.aw;
          wbeat <= 0;
          ws <= W_DATA;
        end
        W_DATA:
        if (req.w_valid) begin
          automatic logic [63:0] a = aw.addr + (64'(wbeat) << aw.size);
          automatic int unsigned i = widx(a);
          automatic logic [63:0] w = mem[i];
          for (int b = 0; b < 8; b++) if (req.w.strb[b]) w[8*b+:8] = req.w.data[8*b+:8];
          mem[i] <= w;
          if ((a & ~64'h7) == TOHOST && req.w.strb[0]) begin
            done_o <= 1'b1;
            exit_o <= 32'(req.w.data >> 1);
          end
          if ((a & ~64'h7) == RESULT) $display("RESULT %0d", req.w.data);
          if (req.w.last) begin
            wwait <= lat;
            ws <= W_WAIT;
          end else wbeat <= wbeat + 1;
        end
        W_WAIT: if (wwait <= 1) ws <= W_RESP; else wwait <= wwait - 1;
        W_RESP: if (req.b_ready) ws <= W_IDLE;
        default: ws <= W_IDLE;
      endcase
    end
  end
endmodule
