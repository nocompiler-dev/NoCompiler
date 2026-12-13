	.text
	.file	"fp_o3.c"
	.globl	dot3
	.p2align	2
	.type	dot3,@function
dot3:
	cmp	x3, #1
	b.lt	.LBB0_3
	cmp	x3, #4
	b.hs	.LBB0_4
	movi	d0, #0000000000000000
	mov	x8, xzr
	b	.LBB0_7
.LBB0_3:
	movi	d0, #0000000000000000
	str	d0, [x0]
	ret
.LBB0_4:
	and	x8, x3, #0xfffffffffffffffc
	movi	d0, #0000000000000000
	add	x9, x1, #16
	add	x10, x2, #16
	mov	x11, x8
.LBB0_5:
	ldur	q1, [x9, #-16]
	subs	x11, x11, #4
	ldur	q2, [x10, #-16]
	fmul	v1.2d, v1.2d, v2.2d
	ldr	q2, [x9], #32
	mov	d3, v1.d[1]
	fadd	d0, d0, d1
	ldr	q1, [x10], #32
	fmul	v1.2d, v2.2d, v1.2d
	fadd	d0, d0, d3
	mov	d2, v1.d[1]
	fadd	d0, d0, d1
	fadd	d0, d0, d2
	b.ne	.LBB0_5
	cmp	x8, x3
	b.eq	.LBB0_9
.LBB0_7:
	lsl	x10, x8, #3
	sub	x9, x3, x8
	add	x8, x2, x10
	add	x10, x1, x10
.LBB0_8:
	ldr	d1, [x10], #8
	ldr	d2, [x8], #8
	subs	x9, x9, #1
	fmul	d1, d1, d2
	fadd	d0, d0, d1
	b.ne	.LBB0_8
.LBB0_9:
	str	d0, [x0]
	ret
.Lfunc_end0:
	.size	dot3, .Lfunc_end0-dot3

	.globl	sum3
	.p2align	2
	.type	sum3,@function
sum3:
	cmp	x2, #1
	b.lt	.LBB1_3
	cmp	x2, #1
	b.ne	.LBB1_4
	movi	d0, #0000000000000000
	mov	x8, xzr
	b	.LBB1_7
.LBB1_3:
	movi	d0, #0000000000000000
	str	d0, [x0]
	ret
.LBB1_4:
	and	x8, x2, #0xfffffffffffffffe
	movi	d0, #0000000000000000
	add	x9, x1, #8
	mov	x10, x8
.LBB1_5:
	ldur	d1, [x9, #-8]
	subs	x10, x10, #2
	fadd	d0, d0, d1
	ldr	d1, [x9], #16
	fadd	d0, d0, d1
	b.ne	.LBB1_5
	cmp	x8, x2
	b.eq	.LBB1_9
.LBB1_7:
	sub	x9, x2, x8
	add	x8, x1, x8, lsl #3
.LBB1_8:
	ldr	d1, [x8], #8
	subs	x9, x9, #1
	fadd	d0, d0, d1
	b.ne	.LBB1_8
.LBB1_9:
	str	d0, [x0]
	ret
.Lfunc_end1:
	.size	sum3, .Lfunc_end1-sum3

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
