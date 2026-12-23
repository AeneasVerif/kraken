        .data
buf:    .fill 64, 1, 0x5c
        .text
        .globl _start
_start: movabsq $0x0000000100100000, %r13   # r13d = buf; bit 32 set
        addr32 vpaddd (%r13d), %zmm2, %zmm1     # 67 62 d1 6d 48 fe 4d 00
        movl    $60, %eax
        xorl    %edi, %edi
        syscall
