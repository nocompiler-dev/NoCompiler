// video_scale_h_ntap_u8 (libgstvideo 0xc9724, 924 bytes): the 3-byte gather loop copies a pixel with one
// halfword and one byte (2 loads + 2 stores instead of 3 + 3); everything else as compiled.
    .text
    .globl video_scale_h_ntap_u8
    .p2align 2
    .type video_scale_h_ntap_u8,%function
video_scale_h_ntap_u8:
.Lvideo_scale_h_ntap_u8_0:
    sub sp, sp, #128
    stp x29, x30, [sp, #32]
    stp x28, x27, [sp, #48]
    stp x26, x25, [sp, #64]
    stp x24, x23, [sp, #80]
    stp x22, x21, [sp, #96]
    stp x20, x19, [sp, #112]
    add x29, sp, #32
    ldr x8, [x0, #104]
    mov w21, w5
    mov w23, w4
    mov w24, w3
    mov x22, x0
    mov x20, x2
    mov x25, x1
    cbnz x8, .Lvideo_scale_h_ntap_u8_50
    mov x0, x22
    mov w1, w21
    mov w2, #6
    bl .Lvideo_scale_h_ntap_u8_0 + 0xbbc  // make_s16_taps
.Lvideo_scale_h_ntap_u8_50:
    ldr w26, [x22, #16]
    ldr x9, [x22, #120]
    cmp w21, #2
    ldr x19, [x22, #136]
    mul w8, w26, w23
    b.gt .Lvideo_scale_h_ntap_u8_a0
    cmp w21, #1
    b.eq .Lvideo_scale_h_ntap_u8_dc
    cmp w21, #2
    b.ne .Lvideo_scale_h_ntap_u8_d8
    cmp w8, #1
    b.lt .Lvideo_scale_h_ntap_u8_98
    mov x10, x19
.Lvideo_scale_h_ntap_u8_84:
    ldr w11, [x9], #4
    subs x8, x8, #1
    ldrh w11, [x25, x11, lsl #1]
    strh w11, [x10], #2
    b.ne .Lvideo_scale_h_ntap_u8_84
.Lvideo_scale_h_ntap_u8_98:
    add x25, x20, w24, uxtw #1
    b .Lvideo_scale_h_ntap_u8_144
.Lvideo_scale_h_ntap_u8_a0:
    cmp w21, #3
    b.eq .Lvideo_scale_h_ntap_u8_104
    cmp w21, #4
    b.ne .Lvideo_scale_h_ntap_u8_d8
    cmp w8, #1
    b.lt .Lvideo_scale_h_ntap_u8_d0
    mov x10, x19
.Lvideo_scale_h_ntap_u8_bc:
    ldr w11, [x9], #4
    subs x8, x8, #1
    ldr w11, [x25, x11, lsl #2]
    str w11, [x10], #4
    b.ne .Lvideo_scale_h_ntap_u8_bc
.Lvideo_scale_h_ntap_u8_d0:
    add x25, x20, w24, uxtw #2
    b .Lvideo_scale_h_ntap_u8_144
.Lvideo_scale_h_ntap_u8_d8:
    b .Lvideo_scale_h_ntap_u8_37c
.Lvideo_scale_h_ntap_u8_dc:
    cmp w8, #1
    b.lt .Lvideo_scale_h_ntap_u8_fc
    mov x10, x19
.Lvideo_scale_h_ntap_u8_e8:
    ldr w11, [x9], #4
    subs x8, x8, #1
    ldrb w11, [x25, x11]
    strb w11, [x10], #1
    b.ne .Lvideo_scale_h_ntap_u8_e8
.Lvideo_scale_h_ntap_u8_fc:
    add x25, x20, w24, uxtw
    b .Lvideo_scale_h_ntap_u8_144
.Lvideo_scale_h_ntap_u8_104:
    cmp w8, #1
    b.lt .Lvideo_scale_h_ntap_u8_13c
    add x10, x19, #2
.Lvideo_scale_h_ntap_u8_110:
    ldr w11, [x9], #4
    subs x8, x8, #1
    add w11, w11, w11, lsl #1
    add x11, x25, w11, sxtw
    ldrh w12, [x11]
    ldrb w11, [x11, #2]
    sturh w12, [x10, #-2]
    strb w11, [x10], #3
    b.ne .Lvideo_scale_h_ntap_u8_110
.Lvideo_scale_h_ntap_u8_13c:
    add w8, w24, w24, lsl #1
    add x25, x20, x8
.Lvideo_scale_h_ntap_u8_144:
    mul w21, w21, w23
    ldr x23, [x22, #112]
    cmp w26, #2
    b.ne .Lvideo_scale_h_ntap_u8_18c
    add x2, x19, w21, sxtw
    add x4, x23, w21, sxtw #1
    mov x0, x25
    mov x1, x19
    mov x3, x23
    mov w5, w21
    ldp x20, x19, [sp, #112]
    ldp x22, x21, [sp, #96]
    ldp x24, x23, [sp, #80]
    ldp x26, x25, [sp, #64]
    ldp x28, x27, [sp, #48]
    ldp x29, x30, [sp, #32]
    add sp, sp, #128
    b .Lvideo_scale_h_ntap_u8_0 + 0x19d10  // video_orc_resample_h_2tap_u8_lq
.Lvideo_scale_h_ntap_u8_18c:
    ldr x22, [x22, #144]
    b.le .Lvideo_scale_h_ntap_u8_254
    sxtw x27, w21
    sbfiz x8, x21, #1, #32
    add x6, x23, w21, sxtw #2
    mov x0, x22
    mov x1, x19
    mov x4, x23
    add x2, x19, x27
    add x3, x19, x8
    add x5, x23, x8
    mov w7, w21
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1bee0  // video_orc_resample_h_multaps3_u8_lq
    add w8, w21, w21, lsl #1
    sub w24, w26, #3
    cmp w24, #4
    add x23, x23, w8, sxtw #1
    add x19, x19, w8, sxtw
    b.lo .Lvideo_scale_h_ntap_u8_2b8
    lsl w8, w21, #1
    sub w24, w26, #6
    stur x22, [x29, #-8]
    mul w26, w21, w24
    lsl x22, x27, #1
    sxtw x10, w8
    add w9, w8, w21
    sxtw x28, w9
    sbfiz x20, x9, #1, #32
    stp x25, x10, [sp, #8]
    mov x25, x27
    sbfiz x27, x8, #1, #32
.Lvideo_scale_h_ntap_u8_208:
    add w8, w24, #3
    cmp w8, #5
    b.ls .Lvideo_scale_h_ntap_u8_320
    ldr x8, [sp, #16]
    ldur x0, [x29, #-8]
    add x2, x19, x25
    add x5, x23, x22
    add x6, x23, x27
    mov x1, x19
    add x3, x19, x8
    mov x4, x23
    mov w7, w21
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1c22c  // video_orc_resample_h_muladdtaps3_u8_lq
    subs w24, w24, #3
    add x19, x19, x28
    add x23, x23, x20
    sub w26, w26, w28
    b.hi .Lvideo_scale_h_ntap_u8_208
    b .Lvideo_scale_h_ntap_u8_34c
.Lvideo_scale_h_ntap_u8_254:
    mov w8, #21846
    mov x0, x22
    mov x1, x19
    movk w8, #21845, lsl #16
    mov x2, x23
    mov w3, w21
    smull x8, w26, w8
    lsr x9, x8, #63
    lsr x8, x8, #32
    add w8, w8, w9
    add w24, w8, w8, lsl #1
    sub w20, w26, w24
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1b9c0  // video_orc_resample_h_multaps_u8_lq
    add x2, x19, w21, sxtw
    add x4, x23, w21, sxtw #1
    lsl w5, w21, #1
    sub w7, w20, #1
    mov x0, x22
    mov w1, wzr
    mov w3, w21
    mov w6, w21
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1bbf0  // video_orc_resample_h_muladdtaps_u8_lq
    smull x8, w20, w21
    smaddl x19, w20, w21, x19
    add x23, x23, x8, lsl #1
.Lvideo_scale_h_ntap_u8_2b8:
    cbz w24, .Lvideo_scale_h_ntap_u8_2f4
    cmp w24, #3
    b.ne .Lvideo_scale_h_ntap_u8_2d0
    stur x22, [x29, #-8]
    str x25, [sp, #8]
    b .Lvideo_scale_h_ntap_u8_34c
.Lvideo_scale_h_ntap_u8_2d0:
    lsl w5, w21, #1
    mov x0, x22
    mov w1, wzr
    mov x2, x19
    mov w3, w21
    mov x4, x23
    mov w6, w21
    mov w7, w24
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1bbf0  // video_orc_resample_h_muladdtaps_u8_lq
.Lvideo_scale_h_ntap_u8_2f4:
    mov x0, x25
    mov x1, x22
    mov w2, w21
    ldp x20, x19, [sp, #112]
    ldp x22, x21, [sp, #96]
    ldp x24, x23, [sp, #80]
    ldp x26, x25, [sp, #64]
    ldp x28, x27, [sp, #48]
    ldp x29, x30, [sp, #32]
    add sp, sp, #128
    b .Lvideo_scale_h_ntap_u8_0 + 0x1c98c  // video_orc_resample_scaletaps_u8_lq
.Lvideo_scale_h_ntap_u8_320:
    ldur x0, [x29, #-8]
    mov w1, wzr
    mov x2, x19
    mov w3, w21
    mov x4, x23
    ldr x5, [sp, #16]
    mov w6, w21
    mov w7, w24
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1bbf0  // video_orc_resample_h_muladdtaps_u8_lq
    add x23, x23, w26, sxtw #1
    add x19, x19, w26, sxtw
.Lvideo_scale_h_ntap_u8_34c:
    sxtw x8, w21
    sbfiz x9, x21, #1, #32
    add x6, x23, w21, sxtw #2
    ldr x0, [sp, #8]
    ldur x7, [x29, #-8]
    mov x1, x19
    add x2, x19, x8
    add x3, x19, x9
    add x5, x23, x9
    mov x4, x23
    str w21, [sp]
    bl .Lvideo_scale_h_ntap_u8_0 + 0x1c594  // video_orc_resample_h_muladdscaletaps3_u8_lq
.Lvideo_scale_h_ntap_u8_37c:
    ldp x20, x19, [sp, #112]
    ldp x22, x21, [sp, #96]
    ldp x24, x23, [sp, #80]
    ldp x26, x25, [sp, #64]
    ldp x28, x27, [sp, #48]
    ldp x29, x30, [sp, #32]
    add sp, sp, #128
    ret 
    .size video_scale_h_ntap_u8, .-video_scale_h_ntap_u8
