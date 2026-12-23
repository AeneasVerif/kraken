# Test: vpermw permutes 16-bit lanes across xmm, ymm, and zmm (index masked by lane count)
# Requires: avx512f, avx512bw

subq $0x90, %rsp
movq $0x0003000200010000, %rcx
movq %rcx, 3(%rsp)
movq $0x0007000600050004, %rcx
movq %rcx, 11(%rsp)
movq $0x000b000a00090008, %rcx
movq %rcx, 19(%rsp)
movq $0x000f000e000d000c, %rcx
movq %rcx, 27(%rsp)
movq $0x0013001200110010, %rcx
movq %rcx, 35(%rsp)
movq $0x0017001600150014, %rcx
movq %rcx, 43(%rsp)
movq $0x001b001a00190018, %rcx
movq %rcx, 51(%rsp)
movq $0x001f001e001d001c, %rcx
movq %rcx, 59(%rsp)

movq $0x0025001f00080000, %rcx
movq %rcx, 68(%rsp)
movq $0xffe5000c00200010, %rcx
movq %rcx, 76(%rsp)
movq $0x0000001680017fff, %rcx
movq %rcx, 84(%rsp)
movq $0x001e000f00110007, %rcx
movq %rcx, 92(%rsp)
movq $0x0000000700280027, %rcx
movq %rcx, 100(%rsp)
movq $0x00310030002f0001, %rcx
movq %rcx, 108(%rsp)
movq $0xff0000ff00190009, %rcx
movq %rcx, 116(%rsp)
movq $0x003e001d00020021, %rcx
movq %rcx, 124(%rsp)

vmovdqu32 3(%rsp), %zmm0
vmovdqu32 68(%rsp), %zmm1
vmovdqu32 3(%rsp), %zmm4
vmovdqu32 3(%rsp), %zmm5
vpermw %zmm0, %zmm1, %zmm2
vpermw 3(%rsp), %zmm1, %zmm3
vpermw %ymm0, %ymm1, %ymm4
vpermw %xmm0, %xmm1, %xmm5

addq $0x90, %rsp
