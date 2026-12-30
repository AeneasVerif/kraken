/* W6-S1 Shrunk Pinned-Twiddle Self-Overlay Loader — Core 3 */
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
    c.mv    x11, x19
    c.li    x10, 0
    .option norvc
    beqz    x11, .Lldr_halt
.Lldr_loop:
    .option rvc
    c.mv    x12, x19
    c.sw    x12, 0(x10)
    c.mv    x12, x19
    c.sw    x12, 4(x10)
    c.mv    x12, x19
    c.sw    x12, 8(x10)
    c.mv    x12, x19
    c.sw    x12, 12(x10)
    .option norvc
    addi    x10, x10, 16
    bne     x10, x11, .Lldr_loop
    jalr    zero, zero, 0
.Lldr_halt:
    .word   0x00000000
    .org    0x0EF8
.Lpinned_twiddles:
    .word   0x000064f7, 0xfff81503, 0x00071e24, 0x002f7a49, 0x001ad035, 0xffffb422
    .word   0x0028e527, 0x003d3201, 0x000445c5, 0x000c63a8, 0x0002e46c, 0xffd1a13c
    .word   0x0035c539, 0xffc9c808, 0x003b0115, 0x00041dc0, 0x00081b9a, 0x003036c2
    .word   0x0021c4f7, 0xfff11bf4, 0xffe3bff6, 0x001a35e7, 0x0007340e, 0x000e8f76
    .word   0xffdb3c93, 0xfff97d45, 0x001a4cd0, 0xfffd4ae0, 0xffe47cae, 0x001d2668
    .word   0x003b3853, 0x00141305, 0xffe68e98, 0xffef2633, 0x00147792, 0xfffc05da
    .word   0xffc57fdb, 0x003b8534, 0x00139e25, 0xffd32764, 0xffdde1af, 0xffe7d0e0
    .word   0xfff993dd, 0xffdd1d09, 0xffd8fc30, 0xfff39944, 0x0002cc93, 0xfff11805
    .word   0xffea0802, 0x00189c2a, 0xffc9e5a9, 0x001f9d54, 0xffd1eea2, 0xfff78a50
    .word   0x003bcf2c, 0xffc4c79c, 0xffff434e, 0xffeb36df, 0xffd54f2d, 0xffc8a057
    .word   0x003c15ca, 0x00155e68, 0x003a97d9, 0xfff316b6, 0x001e29ce, 0x0000a3fa
