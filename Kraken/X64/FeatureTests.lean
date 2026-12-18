module

/-
  The extensions each instruction needs.
  Every row but those with no encoding assembles with `as -march=generic64` plus exactly its
  extensions, and fails without any one of them.
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken (Labels)

/-! Baseline x86-64 needs nothing. -/

#guard Instr.features ⸨instr| movq %rax, %rbx ⸩ == []
#guard Instr.features ⸨instr| cmovzq %rax, %rbx ⸩ == []
#guard Instr.features ⸨instr| rep movsb ⸩ == []
#guard Instr.features ⸨instr| stosq ⸩ == []
#guard Instr.features ⸨instr| cld ⸩ == []
#guard Instr.features ⸨instr| std ⸩ == []
#guard Instr.features ⸨instr| divq %rbx ⸩ == []
#guard Instr.features ⸨instr| bswapq %rax ⸩ == []
#guard Instr.features ⸨instr| shldq $4, %rax, %rbx ⸩ == []
#guard Instr.features ⸨instr| bsfq %rax, %rbx ⸩ == []
#guard Instr.features ⸨instr| bsrl (%rsp), %ecx ⸩ == []
#guard Instr.features ⸨instr| btcq %rax, %rbx ⸩ == []
#guard Instr.features ⸨instr| xchgq %rax, (%rsp) ⸩ == []
#guard Instr.features ⸨instr| prefetcht0 (%rax) ⸩ == []
#guard Instr.features ⸨instr| prefetchnta 64(%rsp) ⸩ == []

/-! ADX, BMI1, BMI2, LZCNT and POPCNT. -/

#guard Instr.features ⸨instr| adcx %rax, %rbx ⸩ == [.adx]
#guard Instr.features ⸨instr| adox (%rsp), %ecx ⸩ == [.adx]
#guard Instr.features ⸨instr| mulx %rax, %rbx, %rcx ⸩ == [.bmi2]
#guard Instr.features ⸨instr| rorxq $7, %rax, %rbx ⸩ == [.bmi2]
#guard Instr.features ⸨instr| shlxq %rcx, %rax, %rbx ⸩ == [.bmi2]
#guard Instr.features ⸨instr| shrxl %ecx, (%rsp), %ebx ⸩ == [.bmi2]
#guard Instr.features ⸨instr| sarxq %rcx, %rax, %rbx ⸩ == [.bmi2]
#guard Instr.features ⸨instr| tzcntq %rax, %rbx ⸩ == [.bmi1]
#guard Instr.features ⸨instr| lzcntl (%rsp), %ecx ⸩ == [.lzcnt]
#guard Instr.features ⸨instr| popcntq %rax, %rbx ⸩ == [.popcnt]

/-! SSE and SSE2 are baseline; `pshufb` and `palignr` need SSSE3, `pblendw` SSE4.1, `sha256*` SHA. -/

#guard Instr.features ⸨instr| movups %xmm0, %xmm1 ⸩ == []
#guard Instr.features ⸨instr| movaps %xmm3, %xmm4 ⸩ == []
#guard Instr.features ⸨instr| addps (%rax), %xmm5 ⸩ == []
#guard Instr.features ⸨instr| subps %xmm6, %xmm7 ⸩ == []
#guard Instr.features ⸨instr| movdqu (%rsp), %xmm0 ⸩ == []
#guard Instr.features ⸨instr| movdqa %xmm1, 16(%rsp) ⸩ == []
#guard Instr.features ⸨instr| paddb %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| paddq %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| pand %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| pandn %xmm15, %xmm14 ⸩ == []
#guard Instr.features ⸨instr| por %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| pxor %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| psrlw $7, %xmm4 ⸩ == []
#guard Instr.features ⸨instr| pslld %xmm1, %xmm15 ⸩ == []
#guard Instr.features ⸨instr| punpcklbw %xmm1, %xmm2 ⸩ == []
#guard Instr.features ⸨instr| punpckhqdq (%rax), %xmm3 ⸩ == []
#guard Instr.features ⸨instr| pshufd $0x1b, %xmm5, %xmm6 ⸩ == []
#guard Instr.features ⸨instr| pshufb %xmm3, %xmm4 ⸩ == [.ssse3]
#guard Instr.features ⸨instr| palignr $8, (%rsp), %xmm7 ⸩ == [.ssse3]
#guard Instr.features ⸨instr| pblendw $0xf0, %xmm8, %xmm9 ⸩ == [.sse4_1]
#guard Instr.features ⸨instr| sha256rnds2 %xmm0, %xmm2, %xmm1 ⸩ == [.sha]
#guard Instr.features ⸨instr| sha256msg1 %xmm4, %xmm5 ⸩ == [.sha]
#guard Instr.features ⸨instr| sha256msg2 16(%rsp), %xmm6 ⸩ == [.sha]

/-! VEX moves and floating point need AVX at 128 and 256 bits. -/

#guard Instr.features ⸨instr| vzeroupper ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovups %xmm1, %xmm2 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovups (%rsp), %ymm15 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovaps %ymm1, %ymm2 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovdqu %ymm1, 32(%rsp) ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovdqa (%rsp), %xmm15 ⸩ == [.avx]
#guard Instr.features ⸨instr| vshufps $0x44, %ymm5, %ymm6, %ymm7 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovd %eax, %xmm15 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovd %xmm7, (%rsp) ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovq %rax, %xmm8 ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovq %xmm10, %rbx ⸩ == [.avx]
#guard Instr.features ⸨instr| vmovq %xmm12, %xmm13 ⸩ == [.avx]

/-! The same moves are EVEX with a register 16 to 31 or at 512 bits. -/

#guard Instr.features ⸨instr| vmovups %xmm16, %xmm2 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vmovups %ymm1, %ymm31 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vmovups %zmm1, 64(%rsp) ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovaps %zmm1, %zmm2 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vshufps $0xdd, 64(%rsp), %xmm8, %xmm19 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vshufps $0x44, %zmm5, %zmm6, %zmm7 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovd %eax, %xmm16 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovd %xmm17, %r9d ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovq 8(%rsp), %xmm31 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovq %xmm12, %xmm16 ⸩ == [.avx512f]

/-! VEX integer operations need AVX at 128 bits and AVX2 at 256. -/

#guard Instr.features ⸨instr| vpaddd %xmm1, %xmm2, %xmm3 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpaddb (%rax), %ymm5, %ymm6 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpaddq %ymm1, %ymm2, %ymm3 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpsrld $3, %xmm9, %xmm10 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpsrlw $3, %ymm9, %ymm10 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpsllq %xmm1, %xmm2, %xmm3 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpslld (%rax), %ymm1, %ymm3 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpand %xmm0, %xmm1, %xmm2 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpand %ymm0, %ymm1, %ymm2 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpandn (%rax), %ymm3, %ymm4 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpor %ymm5, %ymm6, %ymm7 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpxor 32(%rsp), %xmm8, %xmm15 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpunpcklbw %xmm0, %xmm1, %xmm2 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpunpckhdq (%rax), %ymm3, %ymm4 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpunpcklqdq %ymm5, %ymm6, %ymm7 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vpunpckhwd %xmm8, %xmm9, %xmm15 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpshufb %xmm1, %xmm2, %xmm3 ⸩ == [.avx]
#guard Instr.features ⸨instr| vpshufb (%rax), %ymm3, %ymm15 ⸩ == [.avx, .avx2]
#guard Instr.features ⸨instr| vperm2i128 $0x31, 32(%rsp), %ymm12, %ymm13 ⸩ == [.avx, .avx2]

/-! The same operations as EVEX: byte and word lanes also need AVX-512BW. -/

#guard Instr.features ⸨instr| vpaddd %xmm16, %xmm2, %xmm3 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpaddq (%rax), %ymm5, %ymm16 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpaddd %zmm2, %zmm3, %zmm4 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpaddb %zmm2, %zmm3, %zmm4 ⸩ == [.avx512f, .avx512bw]
#guard Instr.features ⸨instr| vpaddw %ymm2, %ymm3, %ymm20 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpsrld $3, %ymm29, %ymm10 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpsrlq $3, %zmm9, %zmm10 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpsllw $1, %zmm4, %zmm5 ⸩ == [.avx512f, .avx512bw]
#guard Instr.features ⸨instr| vpsllw %xmm17, %xmm4, %xmm5 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpslld (%rax), %zmm4, %zmm5 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpunpckldq %xmm0, %xmm17, %xmm2 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpunpcklqdq %zmm5, %zmm6, %zmm7 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpunpckhbw 64(%rsp), %zmm8, %zmm25 ⸩ == [.avx512f, .avx512bw]
#guard Instr.features ⸨instr| vpunpcklwd %ymm1, %ymm2, %ymm30 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpshufb %xmm16, %xmm2, %xmm3 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpshufb %ymm1, %ymm2, %ymm30 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpshufb %zmm0, %zmm1, %zmm2 ⸩ == [.avx512f, .avx512bw]

/-! The VEX shifts by an immediate have no memory source. -/

#guard Instr.features ⸨instr| vpslld $10, (%rsp), %ymm3 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpsrld $1, (%rsp), %xmm3 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpsrlq $1, 64(%rsp), %zmm3 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpsrlw $1, (%rsp), %xmm3 ⸩ == [.avx512f, .avx512vl, .avx512bw]

/-! EVEX-only instructions need AVX-512F, and AVX-512VL below 512 bits. -/

#guard Instr.features ⸨instr| vmovdqu32 (%rsp), %zmm0 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovdqu32 %xmm1, %xmm2 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vmovdqa32 %zmm1, 64(%rsp) ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vmovdqa32 %ymm1, %ymm2 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vprord $7, %zmm7, %zmm8 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vprorq $7, %xmm7, %xmm8 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpternlogd $0xca, %zmm11, %zmm12, %zmm13 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpternlogd $0x96, %ymm1, %ymm2, %ymm3 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vinserti64x4 $1, %ymm14, %zmm15, %zmm16 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18 ⸩ == [.avx512f]

/-! `vpermi2` needs AVX-512BW on words and AVX512_VBMI on bytes. -/

#guard Instr.features ⸨instr| vpermi2q %zmm10, %zmm11, %zmm12 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpermi2q %ymm10, %ymm11, %ymm12 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpermi2d (%rsp), %zmm13, %zmm24 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpermi2d %xmm1, %xmm2, %xmm3 ⸩ == [.avx512f, .avx512vl]
#guard Instr.features ⸨instr| vpermi2w %zmm1, %zmm2, %zmm3 ⸩ == [.avx512f, .avx512bw]
#guard Instr.features ⸨instr| vpermi2w %xmm1, %xmm2, %xmm3 ⸩ == [.avx512f, .avx512vl, .avx512bw]
#guard Instr.features ⸨instr| vpermi2b %zmm1, %zmm2, %zmm3 ⸩ == [.avx512f, .avx512vbmi]
#guard Instr.features ⸨instr| vpermi2b %ymm1, %ymm2, %ymm3 ⸩ == [.avx512f, .avx512vl, .avx512vbmi]

/-! A form with no encoding gets the extensions of its nearest one, here `vpandd` and `vpxord`. -/

#guard Instr.features ⸨instr| vpand %zmm0, %zmm1, %zmm2 ⸩ == [.avx512f]
#guard Instr.features ⸨instr| vpxor %xmm0, %xmm1, %xmm18 ⸩ == [.avx512f, .avx512vl]

/-! `Effects.run` raises #UD on a missing extension, and grants every one by default. -/

private def runWith (hasFeature : Feature → Bool) (i : Instr) : Except String MachineState :=
  letI : Labels := ⟨fun _ => none⟩
  (i.interp {} ⟨0, 4⟩ (fun s => .done ⟨s, 4⟩) (fun _ _ => .unimplemented "jmp")).run 0 hasFeature

#guard runWith (fun _ => true) ⸨instr| mulx %rax, %rbx, %rcx ⸩ matches .ok _
#guard runWith (· != .bmi2) ⸨instr| mulx %rax, %rbx, %rcx ⸩ matches .error "#UD: missing Feature.bmi2"
#guard runWith (· != .bmi2) ⸨instr| addq %rax, %rax ⸩ matches .ok _
#guard runWith (· != .avx512vl) ⸨instr| vpaddd %zmm2, %zmm3, %zmm4 ⸩ matches .ok _
#guard runWith (· != .avx512vl) ⸨instr| vpaddd %ymm2, %ymm3, %ymm16 ⸩ matches
  .error "#UD: missing Feature.avx512vl"
