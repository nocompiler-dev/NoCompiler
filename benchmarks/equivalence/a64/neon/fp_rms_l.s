# CMSIS-DSP's arm_rms_f32 (clang -O2): the square root of the mean of the squares, inlined
# (`fcmp s1, #0.0; b.lt` skips it for a negative mean, the output then 0; `fcmp s0, s0; b.vs`
# calls sqrtf for a NaN root)
	.text
	.globl rmsf
	.p2align 2
	.type rmsf,@function
rmsf:
    sub   sp, sp, #32
    movi  d0, #0000000000000000
    movi  d1, #0000000000000000
    stp   x29, x30, [sp, #16]
    add   x29, sp, #16
    cbz   w1, 3f
    movi  d1, #0000000000000000
    mov   w8, w1
2:  ldr   s2, [x0], #4
    subs  w8, w8, #1
    fmul  s2, s2, s2
    fadd  s1, s1, s2
    b.ne  2b
3:  ucvtf s2, w1
    fdiv  s1, s1, s2
    fcmp  s1, #0.0
    b.lt  5f
    fsqrt s0, s1
    fcmp  s0, s0
    b.vs  6f
5:  ldp   x29, x30, [sp, #16]
    str   s0, [x2]
    add   sp, sp, #32
    ret
6:  fmov  s0, s1
    str   x2, [sp, #8]
    bl    sqrtf
    ldr   x2, [sp, #8]
    b     5b
	.size rmsf, .-rmsf
