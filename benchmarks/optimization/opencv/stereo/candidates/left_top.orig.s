.text
.globl window
window:
.Lwindow:
mov v16.16b, v4.16b
ldr q4, [x18, x16]
ext v7.16b, v18.16b, v16.16b, #14
ext v18.16b, v16.16b, v4.16b, #2
ldr q19, [x17]
smin v7.8h, v7.8h, v18.8h
sqadd v7.8h, v7.8h, v0.8h
smin v18.8h, v16.8h, v3.8h
smin v7.8h, v7.8h, v18.8h
sqsub v7.8h, v7.8h, v3.8h
sqadd v18.8h, v19.8h, v7.8h
str q18, [x18], #16
mov v7.16b, v2.16b
smin v6.8h, v6.8h, v18.8h
ldr q2, [x0]
ext v17.16b, v17.16b, v7.16b, #14
ldr q18, [x17], #16
ext v19.16b, v7.16b, v2.16b, #2
smin v17.8h, v17.8h, v19.8h
sqadd v17.8h, v17.8h, v0.8h
smin v19.8h, v7.8h, v1.8h
smin v17.8h, v17.8h, v19.8h
sqsub v17.8h, v17.8h, v1.8h
sqadd v17.8h, v18.8h, v17.8h
stur q17, [x0, #-16]
add x15, x15, #8
ldrsw x14, [x19, #60]
sub x1, x14, #8
add x0, x0, #16
cmp x15, x1
smin v5.8h, v5.8h, v17.8h
mov v18.16b, v16.16b
mov v17.16b, v7.16b
b.lt .Lwindow
