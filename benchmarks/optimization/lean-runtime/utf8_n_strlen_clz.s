// lean_utf8_n_strlen(const char *str, size_t n): the number of UTF-8 characters in the first n
// bytes, stepping by each lead byte's length as the runtime does. The length is computed
// branch-free: k = the leading one bits of the byte; length k for 2 <= k <= 6, else 1 (ASCII,
// continuation bytes, 0xfe, 0xff), the same as the original's compare chain.
    .text
    .globl lean_utf8_n_strlen
    .type lean_utf8_n_strlen, %function
lean_utf8_n_strlen:
    cbz     x1, 3f
    mov     x8, x0
    mov     x0, xzr
    mov     x9, xzr
1:  ldrb    w11, [x8, x9]
    tbz     w11, #7, 4f
    mvn     w12, w11
    lsl     w12, w12, #24
    clz     w12, w12
    sub     w13, w12, #2
    cmp     w13, #4
    csinc   x11, x12, xzr, ls
2:  add     x9, x11, x9
    add     x0, x0, #1
    cmp     x9, x1
    b.lo    1b
    ret
3:  mov     x0, xzr
    ret
4:  mov     w11, #1
    b       2b
    .size lean_utf8_n_strlen, .-lean_utf8_n_strlen
