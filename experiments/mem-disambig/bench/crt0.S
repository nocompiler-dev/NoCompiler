# Bare-metal start for the CVA6 testbench (cva6/tb/vmd_tb.sv): a stack, main, then the
# exit code to tohost (the testbench stops on that store).
  .section .text.init, "ax"
  .globl _start
_start:
  la    sp, __stack_top
  call  main
  slli  a0, a0, 1
  ori   a0, a0, 1
  li    t0, 0xC0000000      # tohost (uncached; cva6/tb/vmd_tb.sv)
  sd    a0, 0(t0)
1:
  j     1b
