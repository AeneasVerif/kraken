        .data
buf:    .fill 64, 1, 0x5c
        .text
        .globl _start
_start: movabsq $0x0000000100100000, %r13   # r13d = buf; bit 32 set
        addr32 lzcnt (%r13d), %ebx          # 67 f3 41 0f bd 5d 00
        movl    $60, %eax
        xorl    %edi, %edi
        syscall
