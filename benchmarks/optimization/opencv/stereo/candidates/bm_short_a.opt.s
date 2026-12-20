.text
.globl window
window:
.Lwindow:
ldr q16, [x0, x11]
uabd v16.16b, v7.16b, v16.16b
ldr q17, [x10, x11]
str q16, [x12, x11]
ldp q18, q19, [x1, #-16]
usubl v20.8h, v16.8b, v17.8b
usubl2 v16.8h, v16.16b, v17.16b
add v18.8h, v18.8h, v20.8h
add v16.8h, v19.8h, v16.8h
stp q18, q16, [x1, #-16]
add x11, x11, #16
add x1, x1, #32
cmp x11, x6
b.le .Lwindow
nop
nop
nop
nop
