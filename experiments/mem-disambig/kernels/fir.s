#: fn fir [p0, p1, p2, x3, x4] in a0: int(p0), a1: int(p1), a2: int(p2), a3: u64(x3), a4: u64(x4) borrow p0 |-> bytes[4*x3] rw, p1 |-> bytes[4*x3 + 4*x4] ro, p2 |-> bytes[4*x4] ro where 4 | p0, p0 + (4*x3) < 2^64, 4 | p1, p1 + (4*x3 + 4*x4) < 2^64, 4 | p2, p2 + (4*x4) < 2^64 stack 0
	.attribute	4, 16
	.attribute	5, "rv64i2p1"
	.file	"kernels.c"
	.file	1 "/home/ec2-user/Dev/NoCompiler" "experiments/mem-disambig/kernels/kernels.c"
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.text
	.globl	copy_words
	.p2align	2
	.cfi_endproc

	.option	pop
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.globl	fir
	.p2align	2
	.type	fir,@function
fir:
.Lfunc_begin1:
	.cfi_startproc
	.loc	1 18 3 prologue_end
	beqz	a3, .LBB1_6
.Ltmp7:
	.loc	1 0 3 is_stmt 0
	li	a5, 0
	j	.LBB1_3
.Ltmp8:
.LBB1_2:
	.loc	1 23 5 is_stmt 1
	#: join [r] a1: int(p1 + 4*x3 - 4*r), a5: int(x3 - r) where 1 <= r <= x3, r <= remaining
	slli	a7, a5, 2
.Ltmp9:
	.loc	1 18 27
	addi	a5, a5, 1
.Ltmp10:
	.loc	1 23 5
	add	a7, a0, a7
	.loc	1 23 10 is_stmt 0
	sw	a6, 0(a7)
.Ltmp11:
	.loc	1 18 3 is_stmt 1
	addi	a1, a1, 4
.Ltmp12:
	beq	a5, a3, .LBB1_6
.Ltmp13:
.LBB1_3:
	.loc	1 0 3 is_stmt 0
	#: inv [remaining] a1: int(p1 + 4*x3 - 4*remaining), a5: int(x3 - remaining) where 1 <= remaining <= x3 decreases remaining
	li	a6, 0
.Ltmp14:
	.loc	1 21 5 is_stmt 1
	beqz	a4, .LBB1_2
.Ltmp15:
	.loc	1 0 5 is_stmt 0
	mv	a7, a2
	mv	t0, a1
	mv	t1, a4
.Ltmp16:
.LBB1_5:
	.loc	1 22 14 is_stmt 1
	#: inv [k] t0: int(p1 + 4*x3 - 4*remaining + 4*k), a7: int(p2 + 4*k), t1: int(x4 - k) where 1 <= remaining <= x3, 0 <= k, k + 1 <= x4 decreases x4 - k
	lw	t2, 0(a7)
	.loc	1 22 21 is_stmt 0
	lw	t3, 0(t0)
	.loc	1 22 19
	mul	t2, t3, t2
	.loc	1 21 23 is_stmt 1
	addi	t1, t1, -1
.Ltmp17:
	.loc	1 22 11
	add	a6, t2, a6
.Ltmp18:
	.loc	1 21 23
	addi	t0, t0, 4
	addi	a7, a7, 4
.Ltmp19:
	.loc	1 21 5 is_stmt 0
	bnez	t1, .LBB1_5
	j	.LBB1_2
.Ltmp20:
.LBB1_6:
	.loc	1 25 1 is_stmt 1
	ret
.Ltmp21:
.Lfunc_end1:
	.size	fir, .Lfunc_end1-fir
	.cfi_endproc

	.option	pop
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.globl	matmul
	.p2align	2
	.cfi_endproc

	.option	pop
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.globl	blur3
	.p2align	2
	.cfi_endproc

	.option	pop
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.globl	prefix
	.p2align	2
	.cfi_endproc

	.option	pop
	.section	".note.GNU-stack","",@progbits
