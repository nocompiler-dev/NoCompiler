#: fn matmul [p0, p1, p2] in a0: int(p0), a1: int(p1), a2: int(p2) borrow p0 |-> bytes[1024] rw, p1 |-> bytes[1024] ro, p2 |-> bytes[1024] ro where 4 | p0, p0 + (1024) < 2^64, 4 | p1, p1 + (1024) < 2^64, 4 | p2, p2 + (1024) < 2^64 frame 128 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120 stack 128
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
	.cfi_endproc

	.option	pop
	.option	push
	.option	arch, +a, +m, +zaamo, +zalrsc, +zmmul
	.globl	matmul
	.p2align	2
	.type	matmul,@function
matmul:
.Lfunc_begin2:
	.loc	1 31 0
	.cfi_startproc
	addi	sp, sp, -128
	.cfi_def_cfa_offset 128
	sd	ra, 120(sp)
	sd	s0, 112(sp)
	sd	s1, 104(sp)
	sd	s2, 96(sp)
	sd	s3, 88(sp)
	sd	s4, 80(sp)
	sd	s5, 72(sp)
	sd	s6, 64(sp)
	sd	s7, 56(sp)
	sd	s8, 48(sp)
	sd	s9, 40(sp)
	sd	s10, 32(sp)
	sd	s11, 24(sp)
	.cfi_offset ra, -8
	.cfi_offset s0, -16
	.cfi_offset s1, -24
	.cfi_offset s2, -32
	.cfi_offset s3, -40
	.cfi_offset s4, -48
	.cfi_offset s5, -56
	.cfi_offset s6, -64
	.cfi_offset s7, -72
	.cfi_offset s8, -80
	.cfi_offset s9, -88
	.cfi_offset s10, -96
	.cfi_offset s11, -104
	sd	a1, 0(sp)
.Ltmp22:
	li	a1, 0
	li	a4, 256
.Ltmp23:
.LBB2_1:
	#: inv [i] a1: int(i), a0: int(p0 + 64*i), a4: int(256), a2: int(p2), [sp + 0]: int(p1) where 0 <= i <= 15 decreases 16 - i
	li	a6, 0
	sd	a1, 8(sp)
.Ltmp24:
	.loc	1 36 16 prologue_end
	slli	a7, a1, 6
	ld	a1, 0(sp)
	add	a7, a1, a7
	mv	t0, a2
	sd	a0, 16(sp)
.Ltmp25:
	.loc	1 0 16 is_stmt 0
	mv	t1, a0
.Ltmp26:
.LBB2_2:
	.loc	1 36 40 is_stmt 1
	#: inv [j] a7: int(p1 + 64*i), t0: int(p2 + 64*j), a6: int(16*j), t1: int(p0 + 64*i + 4*j), a4: int(256), a2: int(p2), [sp + 8]: int(i), [sp + 16]: int(p0 + 64*i) where 0 <= i <= 15, 0 <= j <= 15 decreases 16 - j
	slli	t2, a6, 2
	.loc	1 36 31 is_stmt 0
	lw	t3, 0(t0)
	ori	t4, t2, 4
	ori	t5, t2, 8
	add	t4, a2, t4
	add	t5, a2, t5
	.loc	1 36 16
	lw	t6, 0(a7)
	lw	s0, 4(a7)
	lw	s1, 8(a7)
	lw	s2, 12(a7)
	.loc	1 36 31
	ori	s3, t2, 12
	add	s3, a2, s3
	lw	t4, 0(t4)
	lw	t5, 0(t5)
	lw	s3, 0(s3)
	ori	s4, t2, 16
	.loc	1 36 29
	mul	t3, t3, t6
.Ltmp27:
	.loc	1 36 31
	add	s4, a2, s4
	lw	t6, 0(s4)
	.loc	1 36 29
	mul	t4, t4, s0
	mul	t5, t5, s1
.Ltmp28:
	mul	s0, s3, s2
	.loc	1 36 31
	ori	s1, t2, 20
	ori	s2, t2, 24
	add	s1, a2, s1
	add	s2, a2, s2
	.loc	1 36 13
	add	t3, t4, t3
.Ltmp29:
	add	t4, s0, t5
	.loc	1 36 31
	ori	t5, t2, 28
	.loc	1 36 16
	lw	s0, 16(a7)
	lw	s3, 20(a7)
	lw	s4, 24(a7)
	lw	s5, 28(a7)
	.loc	1 36 31
	add	t5, a2, t5
	lw	s1, 0(s1)
	lw	s2, 0(s2)
	lw	s6, 0(t5)
	ori	s7, t2, 32
	.loc	1 36 29
	mul	t5, t6, s0
.Ltmp30:
	.loc	1 36 31
	add	s7, a2, s7
	.loc	1 36 16
	lw	s8, 32(a7)
	.loc	1 36 31
	lw	s7, 0(s7)
	.loc	1 36 29
	mul	s1, s1, s3
	mul	s0, s2, s4
	mul	t6, s6, s5
.Ltmp31:
	.loc	1 36 16
	lw	s2, 36(a7)
	lw	s3, 40(a7)
	lw	s4, 44(a7)
	.loc	1 36 29
	mul	s5, s7, s8
	.loc	1 36 31
	ori	s6, t2, 36
	add	s6, a2, s6
	ori	s7, t2, 40
	add	s7, a2, s7
	ori	s8, t2, 44
	add	s8, a2, s8
	ori	s9, t2, 48
	add	s9, a2, s9
	lw	s6, 0(s6)
	lw	s7, 0(s7)
	lw	s8, 0(s8)
	lw	s9, 0(s9)
	.loc	1 36 16
	lw	s10, 48(a7)
	lw	s11, 52(a7)
	.loc	1 36 31
	ori	ra, t2, 52
	add	ra, a2, ra
	ori	a5, t2, 56
	add	a5, a2, a5
	lw	ra, 0(ra)
	lw	a5, 0(a5)
	ori	t2, t2, 60
	add	t2, a2, t2
	.loc	1 36 16
	lw	a3, 56(a7)
	lw	a1, 60(a7)
	.loc	1 36 31
	lw	t2, 0(t2)
	.loc	1 36 29
	mul	s4, s8, s4
.Ltmp32:
	mul	s8, s9, s10
	mul	s2, s6, s2
	mul	s6, ra, s11
	mul	s3, s7, s3
	mul	a3, a5, a3
	.loc	1 36 13
	add	t5, s1, t5
.Ltmp33:
	.loc	1 36 29
	mul	a1, t2, a1
	.loc	1 36 13
	add	t3, t4, t3
.Ltmp34:
	add	t5, s0, t5
	add	t3, t5, t3
.Ltmp35:
	add	t6, s5, t6
.Ltmp36:
	add	s4, s8, s4
.Ltmp37:
	add	t6, s2, t6
.Ltmp38:
	add	s4, s6, s4
.Ltmp39:
	add	t6, s3, t6
	add	a3, a3, s4
.Ltmp40:
	add	t3, t6, t3
.Ltmp41:
	add	a1, a1, a3
	add	a1, a1, t3
.Ltmp42:
	.loc	1 37 20 is_stmt 1
	sw	a1, 0(t1)
.Ltmp43:
	.loc	1 33 23
	addi	a6, a6, 16
.Ltmp44:
	addi	t1, t1, 4
	addi	t0, t0, 64
.Ltmp45:
	.loc	1 33 5 is_stmt 0
	bne	a6, a4, .LBB2_2
.Ltmp46:
	.loc	1 0 5
	ld	a1, 8(sp)
	.loc	1 32 27 is_stmt 1
	addi	a1, a1, 1
.Ltmp47:
	.loc	1 0 27 is_stmt 0
	ld	a0, 16(sp)
.Ltmp48:
	.loc	1 32 3
	addi	a0, a0, 64
	li	a3, 16
	bne	a1, a3, .LBB2_1
.Ltmp49:
	.loc	1 39 1 epilogue_begin is_stmt 1
	ld	ra, 120(sp)
	ld	s0, 112(sp)
	ld	s1, 104(sp)
	ld	s2, 96(sp)
	ld	s3, 88(sp)
	ld	s4, 80(sp)
	ld	s5, 72(sp)
	ld	s6, 64(sp)
	ld	s7, 56(sp)
	ld	s8, 48(sp)
	ld	s9, 40(sp)
	ld	s10, 32(sp)
	ld	s11, 24(sp)
	.cfi_restore ra
	.cfi_restore s0
	.cfi_restore s1
	.cfi_restore s2
	.cfi_restore s3
	.cfi_restore s4
	.cfi_restore s5
	.cfi_restore s6
	.cfi_restore s7
	.cfi_restore s8
	.cfi_restore s9
	.cfi_restore s10
	.cfi_restore s11
	addi	sp, sp, 128
	.cfi_def_cfa_offset 0
	ret
.Ltmp50:
.Lfunc_end2:
	.size	matmul, .Lfunc_end2-matmul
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
