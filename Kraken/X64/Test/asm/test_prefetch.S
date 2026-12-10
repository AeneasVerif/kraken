std
vmovups -16(%rsp), %xmm0
movabsq $0x8000000000000000, %rax
xorq %rcx, %rcx
movq $1, %rbx
subq $2, %rbx

prefetcht0 -16(%rsp)
prefetcht1 (%rcx)
prefetcht2 64(%rbx, %rcx, 4)
prefetchnta (%rax)
prefetcht0 (%eax)
prefetcht1 16(, %rcx, 8)
prefetchnta 0
