/* W6-S1 Shrunk Pinned-Twiddle Self-Overlay Loader — Core 1 */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    j       _overlay_loader
    .org    0x0EB8
    .globl _overlay_loader
_overlay_loader:
    .option rvc
    c.mv    x11, x17
    c.mv    x18, x11
    c.li    x10, 0
    c.beqz  x11, .Lldr_halt
.Lldr_loop:
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 0(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 4(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 8(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 12(x10)
    .option norvc
    addi    x10, x10, 16
    bne     x10, x11, .Lldr_loop
    jalr    zero, zero, 0
.Lldr_halt:
    .word   0x00000000
    .org    0x0EF8
.Lpinned_twiddles:
    .word   0x000064f7, 0xffd83102, 0xfff42118, 0xfffa84ad, 0xfff79d90, 0xffeeeaa0
    .word   0xffe0147f, 0x0027f968, 0xffdfd37b, 0xffc51585, 0x003410f2, 0x00053919
    .word   0x0004610c, 0xfff0fe85, 0xffdacd41, 0x003eb01b, 0xffd18e7c, 0x0020c638
    .word   0x003472e7, 0xffcd003b, 0x00296e9f, 0x001a7cc7, 0x00031924, 0x00368a96
    .word   0xffd2b7a3, 0x002b5ee5, 0x00291199, 0xffc7a44b, 0xffd87a3a, 0x00134d71
    .word   0xffd43e41, 0xfff9ba6d, 0x003de11c, 0x00130984, 0xffda3409, 0x0025f051
    .word   0x00185a46, 0x00360400, 0xfff5c282, 0xffc68518, 0x001314be, 0xffed4113
    .word   0x00283891, 0xffc9db90, 0xfffb6a4d, 0xffffa63b, 0xffd25089, 0x001c853f
    .word   0xffec09f7, 0x001d0b4b, 0xffeff6a6, 0x0023d69c, 0xfffa2bdd, 0xffeba8be
    .word   0x0012e11b, 0x001495d4, 0xffcd5e3e, 0xffea2d2f, 0xfff7c55d, 0x001c4563
    .word   0xfff91de4, 0x001406c7, 0xffea2c62, 0x00327283, 0xffe20d6e, 0xffc355df
