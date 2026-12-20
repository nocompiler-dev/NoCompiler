.text
.globl window
window:
.Lwindow:
mov v6.16b, v4.16b
ldr q4, [x15]
ext v7.16b, v7.16b, v6.16b, #14
ldr q16, [x16], #16
ext v17.16b, v6.16b, v4.16b, #2
smin v7.8h, v7.8h, v17.8h
sqadd v7.8h, v7.8h, v1.8h
smin v17.8h, v6.8h, v3.8h
smin v7.8h, v7.8h, v17.8h
sqsub v7.8h, v7.8h, v3.8h
sqadd v7.8h, v16.8h, v7.8h
stur q7, [x15, #-16]
ldr q16, [x17]
ldr q17, [x18], #16
sqadd v16.8h, v7.8h, v16.8h
sqadd v16.8h, v16.8h, v17.8h
str q16, [x17], #16
smin v0.8h, v0.8h, v7.8h
smin v5.8h, v5.8h, v16.8h
cmeq v7.8h, v5.8h, v16.8h
dup v16.8h, w14
sqsub v16.8h, v16.8h, v2.8h
and v7.16b, v7.16b, v16.16b
sqadd v2.8h, v2.8h, v7.8h
add x14, x14, #8
ldrsw x0, [x19, #60]
sub x0, x0, #8
add x15, x15, #16
cmp x14, x0
mov v7.16b, v6.16b
b.lt .Lwindow
