.text
.globl window
window:
.Lwindow:
cmp w13, w8
csel w9, w13, w8, lo
cmp w9, w23
csel w2, w9, w23, lo
cmp w8, w13
csel w8, w8, w13, hi
cmp w8, w23
csel w25, w8, w23, hi
