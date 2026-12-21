# Test: vmovupd unaligned 128-bit and 256-bit loads, stores, and reg-reg moves with upper zeroing

subq $0x100, %rsp
movq $0x3ff0000000000000, %rax
movq %rax, 1(%rsp)
movq $0x4000000000000000, %rax
movq %rax, 9(%rsp)
movq $0x4008000000000000, %rax
movq %rax, 17(%rsp)
movq $0x4010000000000000, %rax
movq %rax, 25(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 128(%rsp)
movq %rax, 136(%rsp)
movq %rax, 144(%rsp)
movq %rax, 152(%rsp)

# Unaligned 256-bit load & store
vmovupd 1(%rsp), %ymm0
vmovupd %ymm0, 33(%rsp)
vmovupd 33(%rsp), %ymm1

# 128-bit load & reg-reg move clear bits [255:128]
vmovupd 128(%rsp), %ymm2
vmovupd 1(%rsp), %xmm2
vmovupd 128(%rsp), %ymm3
vmovupd %xmm0, %xmm3
vmovupd %xmm2, 97(%rsp)
vmovupd 97(%rsp), %xmm4

addq $0x100, %rsp
