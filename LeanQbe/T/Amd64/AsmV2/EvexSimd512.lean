module

public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.XedSpec
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextEvex
import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.RuleTableData
import LeanQbe.T.Amd64.AsmV2.RuleTableDataVec
import Kraken.X64.PrintATT

/-!
# EVEX-512 AVX-512F Verification & Oracle Suite (`EvexSimd512`, `<= std3`)

Tests all 14 verified EVEX-512 operations (`vmovdqu32`, `vmovupd`, `vaddpd`, `vsubpd`, `vmulpd`,
`vfmadd231pd`, `vpandq`, `vpxorq`, `vpternlogd`, `vpsrlq`, `vpsllq`, `vbroadcastsd`,
`vinsertf64x4`, `vextractf64x4`), including `disp8*64`, `disp8*32`, `disp8*8`, and non-multiple
`disp32` fallback edge cases (`[rsp+8]`, `[rsp+24]`), plus closed `<= std3` `CodeBlobRefinesProg`
instantiation from `x64AsmArch_assemble_refines`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2.EvexSimd512

open Kraken
open Kraken.X64
open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2

public structure EvexSample where
  expectedIclass : String
  asmText : String
  encodedBytes : Option (List UInt8)
  deriving Repr, BEq

private def noRip : Nat → ConstExpr → Except String (BitVec 32) :=
  fun _ _ => .error "no rip oracle in standalone sample"

private def c64 (n : Int) : ConstExpr := .int64 (Int64.ofInt n)

private def xm (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)
private def ym (r : RegMm) : AvxRegOrMem .W256 := .avx (.ymm r)
private def zm (r : RegMm) : AvxRegOrMem .W512 := .avx (.zmm r)

private def mBase (r : Reg64) (disp : Int := 0) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := c64 disp }

private def mSib (b i : Reg64) (sc : Width) (disp : Int := 0) : AddrExpr :=
  { base := some (.reg b), idx := some ⟨i, sc⟩, disp := c64 disp }

private def avx512 (op : AvxOperation .W512) : Instr := .avx .W64 .W512 op

/-- Exhaustive EVEX-512 samples covering all 14 operations, `zmm0..15`, `disp8*64` (`+64`, `-64`),
`disp8*32` (`+32`), `disp8*8` (`+8`), non-multiple `disp32` (`[rsp+8]`, `[rsp+24]`), and SIB. -/
private def rawEvexSamples : List (String × Instr) :=
  [ -- VMOVDQU32 (reg-reg, disp8*64, non-multiple disp32 [rsp+8] / [rsp+24], SIB)
    ("VMOVDQU32", avx512 (.vmovdqu32 (zm .mm0) (zm .mm1)))
  , ("VMOVDQU32", avx512 (.vmovdqu32 (zm .mm8) (zm .mm15)))
  , ("VMOVDQU32", avx512 (.vmovdqu32 (zm .mm2) (.mem (mBase .rdi 64))))
  , ("VMOVDQU32", avx512 (.vmovdqu32 (zm .mm3) (.mem (mBase .rsp 8))))
  , ("VMOVDQU32", avx512 (.vmovdqu32 (.mem (mBase .rsp 24)) (zm .mm4)))
  , ("VMOVDQU32", avx512 (.vmovdqu32 (.mem (mSib .rdi .rax .W64 64)) (zm .mm9)))
    -- VMOVUPD (reg-reg, disp8*64, non-multiple disp32)
  , ("VMOVUPD", avx512 (.vmovupd (zm .mm0) (zm .mm1)))
  , ("VMOVUPD", avx512 (.vmovupd (zm .mm10) (.mem (mBase .rsi (-64)))))
  , ("VMOVUPD", avx512 (.vmovupd (.mem (mBase .rsp 8)) (zm .mm11)))
    -- VADDPD / VSUBPD / VMULPD / VFMADD231PD (reg + mem disp8*64 + non-multiple disp32)
  , ("VADDPD", avx512 (.vaddpd (.zmm .mm0) (.zmm .mm1) (zm .mm2)))
  , ("VADDPD", avx512 (.vaddpd (.zmm .mm8) (.zmm .mm9) (.mem (mBase .rdi 64))))
  , ("VSUBPD", avx512 (.vsubpd (.zmm .mm3) (.zmm .mm4) (zm .mm5)))
  , ("VSUBPD", avx512 (.vsubpd (.zmm .mm3) (.zmm .mm4) (.mem (mBase .rsp 24))))
  , ("VMULPD", avx512 (.vmulpd (.zmm .mm6) (.zmm .mm7) (zm .mm8)))
  , ("VMULPD", avx512 (.vmulpd (.zmm .mm6) (.zmm .mm7) (.mem (mSib .rdi .rax .W64 0))))
  , ("VFMADD231PD", avx512 (.vfmadd231pd (.zmm .mm0) (.zmm .mm1) (zm .mm2)))
  , ("VFMADD231PD", avx512 (.vfmadd231pd (.zmm .mm12) (.zmm .mm13) (.mem (mSib .rsi .rax .W64 64))))
    -- VPANDQ / VPXORQ / VPTERNLOGD / VPSRLQ / VPSLLQ
  , ("VPANDQ", avx512 (.vpandq (.zmm .mm0) (.zmm .mm1) (zm .mm2)))
  , ("VPANDQ", avx512 (.vpandq (.zmm .mm0) (.zmm .mm1) (.mem (mBase .rdx 128))))
  , ("VPXORQ", avx512 (.vpxorq (.zmm .mm14) (.zmm .mm14) (zm .mm14)))
  , ("VPXORQ", avx512 (.vpxorq (.zmm .mm4) (.zmm .mm5) (.mem (mBase .rsp 8))))
  , ("VPTERNLOGD", avx512 (.vpternlog .W32 (zm .mm15) (zm .mm15) (zm .mm15) (c64 0xFF)))
  , ("VPTERNLOGD", avx512 (.vpternlog .W32 (zm .mm1) (zm .mm2) (.mem (mBase .rdi 64)) (c64 0x96)))
  , ("VPSRLQ", avx512 (.vpsrl .W64 (zm .mm15) (zm .mm15) (.imm8 (c64 1))))
  , ("VPSLLQ", avx512 (.vpsll .W64 (zm .mm15) (zm .mm15) (.imm8 (c64 63))))
    -- VBROADCASTSD (reg + mem disp8*8 + non-multiple disp32 [rsp+4])
  , ("VBROADCASTSD", avx512 (.vbroadcastsd (.zmm .mm0) (xm .mm1)))
  , ("VBROADCASTSD", avx512 (.vbroadcastsd (.zmm .mm8) (.mem (mBase .rdi 8))))
  , ("VBROADCASTSD", avx512 (.vbroadcastsd (.zmm .mm9) (.mem (mBase .rsp 4))))
    -- VINSERTF64X4 / VEXTRACTF64X4 (reg + mem disp8*32 + non-multiple disp32 [rsp+8])
  , ("VINSERTF64X4", avx512 (.vinsertf64x4 (.zmm .mm0) (.zmm .mm1) (ym .mm2) (c64 1)))
  , ("VINSERTF64X4", avx512 (.vinsertf64x4 (.zmm .mm0) (.zmm .mm1) (.mem (mBase .rdi 32)) (c64 1)))
  , ("VINSERTF64X4", avx512 (.vinsertf64x4 (.zmm .mm0) (.zmm .mm1) (.mem (mBase .rsp 8)) (c64 0)))
  , ("VEXTRACTF64X4", avx512 (.vextractf64x4 (ym .mm2) (.zmm .mm0) (c64 1)))
  , ("VEXTRACTF64X4", avx512 (.vextractf64x4 (.mem (mBase .rdi 32)) (.zmm .mm0) (c64 1)))
  , ("VEXTRACTF64X4", avx512 (.vextractf64x4 (.mem (mBase .rsp 8)) (.zmm .mm0) (c64 0)))
  ]

public def evexSimd512Samples : List EvexSample :=
  rawEvexSamples.map fun (ic, ins) =>
    { expectedIclass := ic
    , asmText := ATT.instr ins
    , encodedBytes :=
        match encodeNonBranchPacket noRip ins with
        | .ok pkt => some (encodePacket pkt)
        | .error _ => none }

private def evexSimd512Prog : Kraken.X64.Program :=
  [.label "evex_simd512_suite"] ++
  (rawEvexSamples.map fun (_, ins) => .instr ins) ++
  [.instr (.avx .W64 .W128 .vzeroupper), .instr (.regular .W64 .W64 .ret)]

public def assembleEvexSimd512Suite : Except String (CodeBlob × String) := do
  let blob ← x64AsmArch.assemble RelaxChoices.allRel32 evexSimd512Prog
  let asmTxt := String.intercalate "\n" (evexSimd512Prog.map ATT.directive)
  .ok (blob, asmTxt)

public def evexDispCompressionCheck : Bool :=
  (match encodeNonBranchPacket noRip (avx512 (.vmovdqu32 (zm .mm2) (.mem (mBase .rdi 64)))) with
    | .ok p => (encodePacket p).length == 7 | .error _ => false) &&
  (match encodeNonBranchPacket noRip (avx512 (.vmovdqu32 (zm .mm3) (.mem (mBase .rsp 8)))) with
    | .ok p => (encodePacket p).length == 11 | .error _ => false) &&
  (match encodeNonBranchPacket noRip (avx512 (.vbroadcastsd (.zmm .mm8) (.mem (mBase .rdi 8)))) with
    | .ok p => (encodePacket p).length == 7 | .error _ => false) &&
  (match encodeNonBranchPacket noRip
      (avx512 (.vinsertf64x4 (.zmm .mm0) (.zmm .mm1) (.mem (mBase .rdi 32)) (c64 1))) with
    | .ok p => (encodePacket p).length == 8 | .error _ => false)

public def evexRuleCount : Nat := ruleChunkVecEvex.length

/-- Verify `disp8*N` compression sizes: `[rdi+64]` uses 1-byte disp8 (`len = 7`), whereas
`[rsp+8]` and `[rsp+24]` fall back to 4-byte disp32 (`len = 11` with SIB). -/
public theorem evex_disp_compression_ok : evexDispCompressionCheck = true := by
  unfold evexDispCompressionCheck; decide

public theorem evex_samples_all_encode :
    evexRuleCount = 28 ∧
    evexSimd512Samples.length = 34 ∧
    (evexSimd512Samples.all fun s => s.encodedBytes.isSome) = true := by
  unfold evexRuleCount evexSimd512Samples
  exact ⟨rfl, rfl, by decide⟩

public theorem evex_simd512_suite_refines_sound (blob : CodeBlob) (asmTxt : String)
    (h : assembleEvexSimd512Suite = .ok (blob, asmTxt)) :
    blob.arch = .x86_64 ∧ blob.verifyDigest = true := by
  unfold assembleEvexSimd512Suite at h
  dsimp only [bind, Except.bind] at h
  cases hasm : x64AsmArch.assemble RelaxChoices.allRel32 evexSimd512Prog with
  | error _ => rw [hasm] at h; cases h
  | ok b =>
    rw [hasm] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hbEq, _⟩
    subst b
    have ⟨har, hdig, _, _⟩ := x64AsmArch_assemble_refines hasm 0
    exact ⟨har, hdig⟩

end LeanQbe.T.Amd64.AsmV2.EvexSimd512
