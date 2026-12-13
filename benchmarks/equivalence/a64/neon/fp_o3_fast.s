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
	add	x9, x1, #16
	movi	v0.2d, #0000000000000000
	add	x10, x2, #16
	movi	v1.2d, #0000000000000000
	mov	x11, x8
.LBB0_5:
	ldp	q2, q3, [x9, #-16]
	add	x9, x9, #32
	subs	x11, x11, #4
	ldp	q4, q5, [x10, #-16]
	add	x10, x10, #32
	fmla	v0.2d, v4.2d, v2.2d
	fmla	v1.2d, v5.2d, v3.2d
	b.ne	.LBB0_5
	fadd	v0.2d, v1.2d, v0.2d
	cmp	x8, x3
	faddp	d0, v0.2d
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
	fmadd	d0, d2, d1, d0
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
	cmp	x2, #4
	b.hs	.LBB1_4
	movi	d0, #0000000000000000
	mov	x8, xzr
	b	.LBB1_7
.LBB1_3:
	movi	d0, #0000000000000000
	str	d0, [x0]
	ret
.LBB1_4:
	and	x8, x2, #0xfffffffffffffffc
	add	x9, x1, #16
	movi	v0.2d, #0000000000000000
	mov	x10, x8
	movi	v1.2d, #0000000000000000
.LBB1_5:
	ldp	q2, q3, [x9, #-16]
	add	x9, x9, #32
	subs	x10, x10, #4
	fadd	v0.2d, v2.2d, v0.2d
	fadd	v1.2d, v3.2d, v1.2d
	b.ne	.LBB1_5
	fadd	v0.2d, v1.2d, v0.2d
	cmp	x8, x2
	faddp	d0, v0.2d
	b.eq	.LBB1_9
.LBB1_7:
	sub	x9, x2, x8
	add	x8, x1, x8, lsl #3
.LBB1_8:
	ldr	d1, [x8], #8
	subs	x9, x9, #1
	fadd	d0, d1, d0
	b.ne	.LBB1_8
.LBB1_9:
	str	d0, [x0]
	ret
.Lfunc_end1:
	.size	sum3, .Lfunc_end1-sum3

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
