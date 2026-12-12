# Test: vbroadcastsd broadcasts an m64 (unaligned) or xmm[63:0] across all 4 lanes of ymm

subq $0x80, %rsp
movq $0x400921fb54442d18, %rax  # pi
movq %rax, 1(%rsp)
movq $0xdeadbeefcafebabe, %rax  # upper 64 bits of xmm0 (must be ignored)
movq %rax, 9(%rsp)
movq $0x8000000000000000, %rax  # -0.0
movq %rax, 17(%rsp)

vmovupd 1(%rsp), %xmm0
vbroadcastsd %xmm0, %ymm1
vbroadcastsd 1(%rsp), %ymm2
vbroadcastsd 17(%rsp), %ymm3

addq $0x80, %rsp
