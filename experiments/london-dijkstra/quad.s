.text
.Lpop:
.org 0x22588c-0x225870
    sub x21,x10,#1
    mov x10,#1
.Ltest:
    lsl x12,x10,#2
    sub x11,x12,#2
    cmp x11,x21
    b.hi .Ldone
    add x0,x22,x11,lsl #3
    ldp x1,x2,[x0]
    cmp x12,x21
    b.hi .Lshort
    ldp x3,x4,[x0,#16]
    cmp x2,x1
    csinc x11,x11,x11,hs
    csel x1,x2,x1,lo
    cmp x4,x3
    csinc x12,x12,x12,hs
    csel x3,x4,x3,lo
    cmp x3,x1
    csel x11,x12,x11,lo
    csel x1,x3,x1,lo
.Lmove:
    cmp x9,x1
    b.ls .Ldone
    str x1,[x22,x10,lsl #3]
    mov x10,x11
    b .Ltest
.org 0x225900-0x225870
.Ldone:

.org 0x2259ac-0x225870
    add x8,x19,#4
    cmp x8,x25
    b.hi .Lbad1
    add x9,x19,#5
    cmp x9,x25
    b.hi .Lbad2
    add x10,x20,x8,lsl #3
    ldp x8,x9,[x10]
    ldur x13,[x29,#-96]
    add x0,x27,#5
    cmp x8,x9
    b.hs .Lpop
.Lnext:
    add x10,x8,x0
    cmp x10,x25
    b.hi .Lbadedge
    ldr x10,[x20,x10,lsl #3]
    add x8,x8,#1
    mov w11,w10
    cmp x11,x27
    b.hs .Lbadnode
    ldr x12,[x13,x11,lsl #3]
    add x10,x28,x10,lsr #32
    cmp x10,w12,uxtw
    b.hs .Lcontinue
    orr x12,x10,x19,lsl #32
    add x21,x21,#1
    str x12,[x13,x11,lsl #3]
    orr x10,x11,x10,lsl #32
    mov x11,x21
    cmp x11,x26
    b.hs .Lbadheap
    cmp x11,#1
    b.ls .Linsert
.Lup:
    add x12,x11,#2
    lsr x12,x12,#2
    ldr x14,[x22,x12,lsl #3]
    cmp x14,x10
    b.ls .Linsert
    str x14,[x22,x11,lsl #3]
    mov x11,x12
    cmp x11,#1
    b.hi .Lup
.Linsert:
    str x10,[x22,x11,lsl #3]
.Lcontinue:
    cmp x8,x9
    b.lo .Lnext
    b .Lpop
.Lshort:
    cmp x2,x1
    csinc x11,x11,x11,hs
    csel x1,x2,x1,lo
    b .Lmove
.org 0x225a84-0x225870
.org 0x225ec0-0x225870
.Lbadnode:
.org 0x225ed4-0x225870
.Lbadedge:
.org 0x225ef0-0x225870
.Lbadheap:
.org 0x225fc8-0x225870
.Lbad2:
.org 0x225fd8-0x225870
.Lbad1:
