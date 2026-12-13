    .text
    .globl orig_utf8_n_strlen
orig_utf8_n_strlen:
La0550b0: cbz x1, La05514c
La0550b4: mov x8, x0
La0550b8: mov x0, xzr
La0550bc: mov x9, xzr
La0550c0: mov w10, #6
La0550c4: b La0550dc
La0550c8: mov w11, #1
La0550cc: add x9, x11, x9
La0550d0: add x0, x0, #1
La0550d4: cmp x9, x1
La0550d8: b.hs La055148
La0550dc: ldrsb w11, [x8, x9]
La0550e0: tbz w11, #31, La0550c8
La0550e4: and w11, w11, #0xff
La0550e8: and w12, w11, #0xe0
La0550ec: cmp w12, #192
La0550f0: b.ne La0550fc
La0550f4: mov w11, #2
La0550f8: b La0550cc
La0550fc: and w12, w11, #0xf0
La055100: cmp w12, #224
La055104: b.ne La055110
La055108: mov w11, #3
La05510c: b La0550cc
La055110: and w12, w11, #0xf8
La055114: cmp w12, #240
La055118: b.ne La055124
La05511c: mov w11, #4
La055120: b La0550cc
La055124: and w12, w11, #0xfc
La055128: cmp w12, #248
La05512c: b.ne La055138
La055130: mov w11, #5
La055134: b La0550cc
La055138: and w11, w11, #0xfe
La05513c: cmp w11, #252
La055140: csinc x11, x10, xzr, eq
La055144: b La0550cc
La055148: ret
La05514c: mov x0, xzr
La055150: ret
