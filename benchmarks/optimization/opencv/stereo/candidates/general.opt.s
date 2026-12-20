.text
.globl window
window:
.Lwindow:
sqadd v16.8h, v16.8h, v23.8h
smin v16.8h, v17.8h, v16.8h
sqadd v18.8h, v18.8h, v23.8h
ldr q17, [x20, x9]
