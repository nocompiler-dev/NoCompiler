# candidate, one iteration on any non-ASCII lead
ldrb w11, [x8, x9]
mvn w12, w11
lsl w12, w12, #24
clz w12, w12
sub w13, w12, #2
cmp w13, #4
csinc x11, x12, xzr, ls
add x9, x11, x9
add x0, x0, #1
cmp x9, x1
