# original lean_utf8_n_strlen, one iteration on a 2-byte lead (branches as straight line)
ldrsb w11, [x8, x9]
and w11, w11, #0xff
and w12, w11, #0xe0
cmp w12, #192
mov w11, #2
add x9, x11, x9
add x0, x0, #1
cmp x9, x1
