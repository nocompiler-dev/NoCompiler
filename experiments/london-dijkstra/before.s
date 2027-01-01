.text
.globl choose
choose:
    // x12 = left index, x13 = right key, x14 = left key.
    // x12 is even in the loop, so +1 implements the original OR 1.
    add x10, x12, #1
    cmp x13, x14
    b.lo .Ldone
    mov x10, x12
    mov x13, x14
.Ldone:
    ret
