/* W6-S1 Shrunk Pinned-Twiddle Self-Overlay Loader — Core 0 */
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
    c.mv    x11, x16
    c.mv    x8, x31
    c.mv    x17, x11
    c.li    x10, 0
    .option norvc
    beqz    x11, .Lldr_halt
.Lldr_loop:
    .option rvc
    c.mv    x12, x16
    c.mv    x17, x12
    c.sw    x12, 0(x10)
    c.mv    x12, x16
    c.mv    x17, x12
    c.sw    x12, 4(x10)
    c.mv    x12, x16
    c.mv    x17, x12
    c.sw    x12, 8(x10)
    c.mv    x12, x16
    c.mv    x17, x12
    c.sw    x12, 12(x10)
    .option norvc
    addi    x10, x10, 16
    bne     x10, x11, .Lldr_loop
    .option rvc
    c.mv    x10, x31
    c.sub   x10, x8
    .option norvc
    jalr    zero, zero, 0
.Lldr_halt:
    .word   0x00000000
    .org    0x0EF8
.Lpinned_twiddles:
    .word   0x000064f7, 0xffd83102, 0x00039e44, 0x001bde2b, 0x00299658, 0x000fa070
    .word   0x0023e92b, 0xffef85a4, 0x0036b788, 0x00294a67, 0xffc406e5, 0x001fea93
    .word   0x0033ff5a, 0xffe8ac81, 0x002358d4, 0x003a41f8, 0x00017620, 0xffc7e1cf
    .word   0xffccff72, 0x00223dfb, 0xffd19819, 0xffdaab9f, 0xffc9a422, 0x002ef4cd
    .word   0xffe9d65d, 0x000412f5, 0x00252587, 0x003509ee, 0xffed24f0, 0x00359b5d
    .word   0x0035dec5, 0x002135c7, 0xffca48a0, 0xffc6a2fc, 0xffe7cfbb, 0xffedbb56
    .word   0xffcf45de, 0xffe6a503, 0xffeccf75, 0x000dbe5e, 0x001c5e1a, 0x001d9772
    .word   0x000de0e6, 0x000c7f5a, 0xffc9302c, 0xffc1b072, 0x00078f83, 0xffe7628a
    .word   0xfff0bcf6, 0xffff5704, 0xfff806fc, 0xffd947d4, 0xffcf5280, 0xfff60021
    .word   0xffd05af6, 0xffcfd2ae, 0x001f0084, 0x0030ef86, 0x003bbeaf, 0xffc890e0
    .word   0xffc9b97d, 0xfff7fcd6, 0x0001efca, 0xfff44592, 0xffc921c2, 0xffc355df
