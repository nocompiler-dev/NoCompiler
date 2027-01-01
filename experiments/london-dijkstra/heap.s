.text
// Entry at 0x2258a8. x12=2*j, x11=j, x21=size after pop.
.Lloop:
    add x10, x22, x12, lsl #3
    ldp x14, x13, [x10]
    add x10, x12, #1
    cmp x13, x14
    csel x10, x10, x12, lo
    csel x13, x13, x14, lo
    cmp x9, x13
    b.ls .Lstop
    str x13, [x22, x11, lsl #3]
    mov x11, x10
    lsl x12, x10, #1
    cmp x12, x21
    b.ls .Lloop
    b .Lexit
.Lstop:
    mov x10, x11
    b .Lexit
    .org 88
.Lexit:
