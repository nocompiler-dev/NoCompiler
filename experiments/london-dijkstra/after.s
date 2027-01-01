.text
.globl choose
choose:
    add x10, x12, #1
    cmp x13, x14
    csel x10, x10, x12, lo
    csel x13, x13, x14, lo
    ret
