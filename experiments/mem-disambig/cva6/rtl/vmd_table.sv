// Verified memory disambiguation (NoCompiler docs/typed/mem-disambig.md): the region table.
//
// For each issued instruction, from its PC: the verified function it lies in (0 = none),
// whether it is that function's entry, and the region tag of its load or store (0 = no
// region). The table is what `nocompiler safe check --mem-regions` exports, converted by
// experiments/mem-disambig/tools/vmd_table.py:
//
//   word 0                 the code window's base address (tags are per halfword from it)
//   words 1 .. 3*NFN       per function: [lo, hi) and entry (all zero: unused)
//   words 3*NFN+1 ..       one tag per halfword of the window
//
// Without +vmd_table=FILE every tag is 0 and no function is known: the core behaves as the
// unmodified CVA6.
module vmd_table #(
    parameter int unsigned VLEN  = 64,
    parameter int unsigned NPORT = 1,
    parameter int unsigned NFN   = 8,
    parameter int unsigned SLOTS = 8192,
    parameter int unsigned TAG_W = 4
) (
    input  logic [NPORT-1:0][VLEN-1:0] pc_i,
    output logic [NPORT-1:0][3:0]      fn_o,     // 1 + index of the function, 0 = none
    output logic [NPORT-1:0]           entry_o,  // the PC is that function's entry
    output logic [NPORT-1:0][TAG_W-1:0] tag_o
);
  localparam int unsigned WORDS = 1 + 3 * NFN + SLOTS;
  logic [63:0] mem[WORDS];

  initial begin
    string file;
    for (int unsigned i = 0; i < WORDS; i++) mem[i] = '0;
    if ($value$plusargs("vmd_table=%s", file)) begin
      $readmemh(file, mem);
      $display("[vmd] region table %s: window %h", file, mem[0]);
    end
  end

  for (genvar p = 0; p < NPORT; p++) begin : gen_port
    always_comb begin
      logic [63:0] pc, off;
      pc = 64'(pc_i[p]);
      fn_o[p] = '0;
      entry_o[p] = 1'b0;
      tag_o[p] = '0;
      for (int unsigned f = 0; f < NFN; f++) begin
        if (mem[1+3*f+1] != 0 && pc >= mem[1+3*f] && pc < mem[1+3*f+1]) begin
          fn_o[p] = 4'(f + 1);
          entry_o[p] = (pc == mem[1+3*f+2]);
        end
      end
      off = (pc - mem[0]) >> 1;
      if (fn_o[p] != 0 && pc >= mem[0] && off < 64'(SLOTS)) tag_o[p] = TAG_W'(mem[1+3*NFN+off]);
    end
  end
endmodule
