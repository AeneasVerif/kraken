# Test: vpermd permutes 32-bit lanes across 256-bit ymm (index masked mod 8)

subq $0x70, %rsp
movl $0x00000010, 3(%rsp)
movl $0x00000021, 7(%rsp)
movl $0x00000032, 11(%rsp)
movl $0x00000043, 15(%rsp)
movl $0x00000054, 19(%rsp)
movl $0x00000065, 23(%rsp)
movl $0x00000076, 27(%rsp)
movl $0x00000087, 31(%rsp)

movl $7, 36(%rsp)
movl $0, 40(%rsp)
movl $10, 44(%rsp)     # 10 mod 8 = 2
movl $5, 48(%rsp)
movl $255, 52(%rsp)    # 255 mod 8 = 7
movl $3, 56(%rsp)
movl $1, 60(%rsp)
movl $4, 64(%rsp)

vmovdqu 3(%rsp), %ymm0
vmovdqu 36(%rsp), %ymm1
vpermd %ymm0, %ymm1, %ymm2
vpermd 3(%rsp), %ymm1, %ymm3

addq $0x70, %rsp
