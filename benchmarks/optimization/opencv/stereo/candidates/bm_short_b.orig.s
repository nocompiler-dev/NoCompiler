.text
.globl window
window:
.Lwindow:
ldr q16, [x28, x15]
uabd v16.16b, v7.16b, v16.16b
ldr q17, [x8, x15]
str q16, [x3, x15]
ldp q18, q19, [x5, #-16]
ushll v20.8h, v16.8b, #0
uqadd v18.8h, v18.8h, v20.8h
ushll2 v16.8h, v16.16b, #0
uqadd v16.8h, v19.8h, v16.8h
sshll v19.8h, v17.8b, #0
sshll2 v17.8h, v17.16b, #0
sqsub v18.8h, v18.8h, v19.8h
sqsub v16.8h, v16.8h, v17.8h
stp q18, q16, [x5, #-16]
add x15, x15, #16
add x5, x5, #32
cmp x15, x7
b.le .Lwindow
