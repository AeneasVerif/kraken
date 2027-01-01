/* W6-S1 Shrunk Pinned-Twiddle Self-Overlay Loader — Core 2 */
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
    c.mv    x11, x18
    c.mv    x19, x11
    c.li    x10, 0
    c.beqz  x11, .Lldr_halt
.Lldr_loop:
    c.mv    x12, x18
    c.mv    x19, x12
    c.sw    x12, 0(x10)
    c.mv    x12, x18
    c.mv    x19, x12
    c.sw    x12, 4(x10)
    c.mv    x12, x18
    c.mv    x19, x12
    c.sw    x12, 8(x10)
    c.mv    x12, x18
    c.mv    x19, x12
    c.sw    x12, 12(x10)
    .option norvc
    addi    x10, x10, 16
    bne     x10, x11, .Lldr_loop
    jalr    zero, zero, 0
.Lldr_halt:
    .word   0x00000000
    .org    0x0EF8
.Lpinned_twiddles:
    .word   0x000064f7, 0xfff81503, 0xfff2a128, 0x002f9a75, 0xffdfadd6, 0xffc51ae7
    .word   0xffd3fb09, 0xffeaa4f7, 0xffcdfc98, 0xffe6123d, 0xffccfbe9, 0xffec7953
    .word   0x001d4099, 0x00040af0, 0xffd92578, 0xffeb05ad, 0xffe6ead6, 0x0007c417
    .word   0x0016e405, 0x000bdbe7, 0x002f4588, 0x00221de8, 0x0033f8cf, 0x00357e1e
    .word   0x0000ad00, 0xfff7b934, 0xffd4ca0c, 0xffef36be, 0xffe67ff8, 0xffe3d157
    .word   0xffc5af59, 0x000dcd44, 0xffd8911b, 0xffc72c12, 0x003c675a, 0x000910d8
    .word   0xffc65e1f, 0x0035843f, 0xffc72bca, 0xffe14658, 0x00251d8b, 0xffffde7e
    .word   0x002573b7, 0xfffd7c8f, 0xffdf5617, 0x00193948, 0x001ddd98, 0x00336898
    .word   0xffce69c0, 0x0002d4bb, 0xffed93a7, 0xffe7945c, 0x0024756c, 0xffcf6cbe
    .word   0x00027c1c, 0xfffcc7df, 0x0018aa08, 0x002dfd71, 0x0038738c, 0x000b98a1
    .word   0x000c5ca5, 0x0019379a, 0xffebe808, 0xffc7a167, 0xffe48c3d, 0x0000a3fa
