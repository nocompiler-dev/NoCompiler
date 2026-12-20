// Drives vmd_tb: reset, then clock until the program writes TOHOST or the cycle limit.
#include "Vvmd_tb.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>

int main(int argc, char **argv) {
  Verilated::commandArgs(argc, argv);
  auto *top = new Vvmd_tb;
  unsigned long limit = 50000000;
  if (const char *s = Verilated::commandArgsPlusMatch("cycles=")) {
    if (*s) limit = strtoul(s + 8, nullptr, 10);
  }
  top->rst_ni = 0;
  top->clk_i = 0;
  unsigned long cycle = 0;
  for (; cycle < limit && !top->done_o; cycle++) {
    if (cycle == 10) top->rst_ni = 1;
    top->clk_i = 1;
    top->eval();
    top->clk_i = 0;
    top->eval();
  }
  int code = top->done_o ? (int)top->exit_o : 255;
  printf("[vmd] %s after %lu cycles, exit %d\n", top->done_o ? "done" : "TIMEOUT", cycle, code);
  top->final();
  delete top;
  return code;
}
