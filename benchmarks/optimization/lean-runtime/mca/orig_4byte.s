# original, one iteration on a 4-byte lead
ldrsb w11, [x8, x9]
and w11, w11, #0xff
and w12, w11, #0xe0
cmp w12, #192
and w12, w11, #0xf0
cmp w12, #224
and w12, w11, #0xf8
cmp w12, #240
mov w11, #4
add x9, x11, x9
add x0, x0, #1
cmp x9, x1
