.text
.globl window
window:
.Lwindow:
ldr q18, [x30, x8]
ldr q19, [x7, x8]
ldr q20, [x3, x8]
uqsub v20.16b, v7.16b, v20.16b
uqsub v19.16b, v19.16b, v7.16b
uqsub v21.16b, v18.16b, v17.16b
uqsub v18.16b, v16.16b, v18.16b
umax v19.16b, v20.16b, v19.16b
umax v18.16b, v21.16b, v18.16b
umin v18.16b, v19.16b, v18.16b
ushll v19.8h, v18.8b, #0
ushll2 v18.8h, v18.16b, #0
ushl v19.8h, v19.8h, v5.8h
ushl v18.8h, v18.8h, v5.8h
ldp q20, q21, [x9, #-16]
add x8, x8, #16
sqadd v19.8h, v20.8h, v19.8h
sqadd v18.8h, v21.8h, v18.8h
stp q19, q18, [x9, #-16]
add x12, x14, x8
add x9, x9, #32
cmp x12, x15
b.le .Lwindow
