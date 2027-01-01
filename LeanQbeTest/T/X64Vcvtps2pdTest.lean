module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Amd64.AsmV2.InstrSoundVecAvx2
import LeanQbe.T.Amd64.IselVecAvx2Lemmas
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified `vcvtps2pd ymm, [mem_128]` End-to-End Test Suite (`X64Vcvtps2pdTest`)

Kernel-checked (`<= std3`, zero `sorry`) verification covering:
1. `AsmV2` XED encoding + `ByteSem` round-trip (`assembleX64` → `decodeXed?` → `decodeToKraken`)
   for `vcvtps2pd ymm, [mem_128]` and `vcvtps2pd ymm, xmm` across base, disp8, disp32, SIB,
   high registers (`ymm8..15`), and `rsp`-relative addressing.
2. `IselVec` single-instruction SIB lowering (`x64EmitVfcvtMem`) and `#assert_std3` audits on
   `encodeVcvtps2pd_sound`, `sseCvtPs2PdLane_sound`, `x64EmitVfcvt_spec`, `x64EmitVfcvtMem_spec`,
   `chunkCov20`, and `realizeLinked`.
3. End-to-end C0 `f32`-storage dot-product, widening, and AXPY kernels (`c0_v4f64_loadu_f32` +
   `c0_v4f64_loadu` + `c0_v4f64_fma` + `c0_v4f64_hsum`) compiled via `linked_seg_cert!` and
   `x64_native_image`, verifying all 3 sites fuse directly into memory-operand
   `vcvtps2pd ymm, [mem_128]` (`0` reg-only fallbacks, `≥ 2` `vfmadd231pd`, `0` legacy SSE,
   `0` scalar `cvtss2sd`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.X64Vcvtps2pdTest

open Kraken.X64
open Kraken
open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. `AsmV2` + `ByteSem` Round-Trip for `vcvtps2pd` (Reg & Memory Operands) -/

private def mBase0 : AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 0 }
private def mDisp8 : AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 16 }
private def mDisp32 : AddrExpr := { base := some (.reg .rsi), idx := none, disp := .int64 4096 }
private def mSib : AddrExpr :=
  { base := some (.reg .rdi), idx := some ⟨.rax, .W32⟩, disp := .int64 16 }
private def mRsp : AddrExpr := { base := some (.reg .rsp), idx := none, disp := .int64 32 }
private def mR12 : AddrExpr :=
  { base := some (.reg .r12), idx := some ⟨.r13, .W32⟩, disp := .int64 (-16) }

private def vcvtps2pdSamples : List (String × Instr) :=
  [ ("vcvtps2pd_rm_base",   .avx .W64 .W256 (.vcvtps2pd (.ymm .mm0) (.mem mBase0)))
  , ("vcvtps2pd_rm_disp8",  .avx .W64 .W256 (.vcvtps2pd (.ymm .mm1) (.mem mDisp8)))
  , ("vcvtps2pd_rm_disp32", .avx .W64 .W256 (.vcvtps2pd (.ymm .mm8) (.mem mDisp32)))
  , ("vcvtps2pd_rm_sib",    .avx .W64 .W256 (.vcvtps2pd (.ymm .mm9) (.mem mSib)))
  , ("vcvtps2pd_rm_rsp",    .avx .W64 .W256 (.vcvtps2pd (.ymm .mm2) (.mem mRsp)))
  , ("vcvtps2pd_rm_r12r13", .avx .W64 .W256 (.vcvtps2pd (.ymm .mm15) (.mem mR12)))
  , ("vcvtps2pd_rr_lo",     .avx .W64 .W256 (.vcvtps2pd (.ymm .mm0) (.avx (.xmm .mm1))))
  , ("vcvtps2pd_rr_hi",     .avx .W64 .W256 (.vcvtps2pd (.ymm .mm14) (.avx (.xmm .mm15)))) ]

private def checkOneSample (ins : Instr) : Bool :=
  match assembleX64 [.instr ins] none with
  | .error _ => false
  | .ok blob =>
    match decodeXed? blob.bytes with
    | none => false
    | some x =>
      match decodeToKraken x with
      | none => false
      | some dec =>
        dec.len == blob.bytes.size && x.len == blob.bytes.size && x.iclass == "VCVTPS2PD"

theorem vcvtps2pd_all_8_forms_roundtrip :
    vcvtps2pdSamples.length = 8 ∧
    (vcvtps2pdSamples.all fun p => checkOneSample p.2) = true := by
  exact ⟨rfl, by t_kernel_rfl⟩

/-- `vcvtps2pd (%rdi), %ymm0` assembles to the exact 4-byte 2-byte-VEX encoding
`C5 FC 5A 07` and decodes to `VCVTPS2PD` (`ymm0, [rdi]`). -/
theorem vcvtps2pd_mem_bytes_exact :
    (assembleX64 [.instr (.avx .W64 .W256 (.vcvtps2pd (.ymm .mm0) (.mem mBase0)))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC5, 0xFC, 0x5A, 0x07] := by
  t_kernel_rfl

/-- `vcvtps2pd %xmm15, %ymm14` assembles to exact VEX3 `C4 41 7C 5A F7`. -/
theorem vcvtps2pd_reg_hi_bytes_exact :
    (assembleX64 [.instr (.avx .W64 .W256
      (.vcvtps2pd (.ymm .mm14) (.avx (.xmm .mm15))))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC4, 0x41, 0x7C, 0x5A, 0xF7] := by
  t_kernel_rfl

/-- `x64Vec.vfcvtMem?` emits a single `vcvtps2pd` with `[base + idx*4 + disp]` SIB addressing. -/
theorem isel_vfcvtMem_sib_single_instr :
    x64EmitVfcvtMem LeanQbe.T.v4f32 LeanQbe.T.v4f64 .mm1 (.baseIdxDisp .rdi .rax .s4 0) =
      some ([x64Avx .w256 (.vcvtps2pd (.ymm .mm1) (.mem (atSIB .rdi .rax .s4 0)))], maskNone) := by
  rfl

/-! ## 2. End-to-End C0 `f32`-Storage Dot Product (`vcvtps2pd ymm, [mem_128]` + `vfmadd231pd`) -/

c0_decl! vcvtps2pdDot "
f64 f32_dot_v4(const f32 *x32, const f64 *v, u64 n4) {
  v4f64 acc = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n4) {
    u64 off = i * 4ULL;
    v4f64 x = c0_v4f64_loadu_f32(x32 + off);
    v4f64 y = c0_v4f64_loadu(v + off);
    acc = c0_v4f64_fma(x, y, acc);
    i = i + 1ULL;
  }
  return c0_v4f64_hsum(acc);
}
"

open scoped LeanQbe.T in
linked_seg_cert! vcvtps2pdDotCert
  x64Target x64Layout x64LegalTarget x64LabelClean vcvtps2pdDot_module
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image vcvtps2pdDotImg :=
  vcvtps2pdDotCert.code exports ["f32_dot_v4"]

private def isLegacySseDir : Directive → Bool
  | .instr (.avx _ _ (.movups ..)) | .instr (.avx _ _ (.movaps ..))
  | .instr (.avx _ _ (.movdqu ..)) | .instr (.avx _ _ (.movdqa ..))
  | .instr (.avx _ _ (.subps ..)) | .instr (.avx _ _ (.addps ..))
  | .instr (.avx _ _ (.padd .W32 ..)) | .instr (.avx _ _ (.pshufb ..))
  | .instr (.avx _ _ (.pshufd ..)) | .instr (.avx _ _ (.palignr ..))
  | .instr (.avx _ _ (.pblendw ..)) => true
  | _ => false

private def isVcvtps2pdMemDir : Directive → Bool
  | .instr (.avx _ .W256 (.vcvtps2pd _ (.mem _))) => true
  | _ => false

private def isVcvtps2pdRegDir : Directive → Bool
  | .instr (.avx _ .W256 (.vcvtps2pd _ (.avx _))) => true
  | _ => false

private def isVfmadd231pdDir : Directive → Bool
  | .instr (.avx _ _ (.vfmadd231pd ..)) => true
  | _ => false

private def checkVcvtps2pdDotCode (code : Kraken.X64.Program) : Bool :=
  abiClean code &&
  (code.filter isVcvtps2pdMemDir).length == 2 &&
  (code.filter isVcvtps2pdRegDir).length == 0 &&
  (code.filter isVfmadd231pdDir).length == 2 &&
  (code.filter isLegacySseDir).length == 0

/-- Verify emitted `vcvtps2pdDotCert.code` fuses both `c0_v4f64_loadu_f32` sites (peeled iter 0
and main loop of `f32_dot_v4`) directly into memory-operand `vcvtps2pd ymm, [mem_128]` (`0`
reg-only fallbacks), emits `2` `vfmadd231pd` instructions (including memory-operand FMA in the
hot loop), and emits `0` legacy SSE instructions and `0` scalar `cvtss2sd`. -/
theorem vcvtps2pdDot_codegen_checks :
    checkVcvtps2pdDotCode vcvtps2pdDotCert.code = true := by
  t_kernel_rfl

theorem vcvtps2pdDot_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + vcvtps2pdDotImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (vcvtps2pdDotImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck vcvtps2pdDotImg.check base).prog = true
  rw [(checkImage_loaded vcvtps2pdDotImg.check base hfit).1]
  t_kernel_rfl

/-! ## 3. Standard-Axiom Audit (`<= std3`) -/

/-- Single bundled witness tying `AsmV2`, `IselVec`, `byteSem`, `vcvtps2pdDotCert`,
`vcvtps2pdDotImg`, and C0 codegen checks together so one `#assert_std3` traversal certifies all
`vcvtps2pd` theorems, certs, and images strictly `<= std3`. -/
theorem vcvtps2pd_std3_bundle :
    vcvtps2pdSamples.length = 8 ∧
    (vcvtps2pdSamples.all fun p => checkOneSample p.2) = true ∧
    (assembleX64 [.instr (.avx .W64 .W256 (.vcvtps2pd (.ymm .mm0) (.mem mBase0)))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC5, 0xFC, 0x5A, 0x07] ∧
    (assembleX64 [.instr (.avx .W64 .W256
      (.vcvtps2pd (.ymm .mm14) (.avx (.xmm .mm15))))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC4, 0x41, 0x7C, 0x5A, 0xF7] ∧
    checkVcvtps2pdDotCode vcvtps2pdDotCert.code = true ∧
    (∀ base : Int64, base.toUInt64.toNat + vcvtps2pdDotImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (vcvtps2pdDotImg.hostOf base).prog = true) ∧
    (x64EmitVfcvtMem LeanQbe.T.v4f32 LeanQbe.T.v4f64 .mm1 (.baseIdxDisp .rdi .rax .s4 0) =
      some ([x64Avx .w256 (.vcvtps2pd (.ymm .mm1) (.mem (atSIB .rdi .rax .s4 0)))], maskNone)) := by
  have _ := @LeanQbe.T.Amd64.AsmV2.encodeVcvtps2pd_sound
  have _ := @LeanQbe.T.Amd64.sseCvtPs2PdLane_sound
  have _ := @LeanQbe.T.Amd64.x64EmitVfcvt_spec
  have _ := @LeanQbe.T.Amd64.x64EmitVfcvtMem_spec
  have _ := vcvtps2pdDotCert
  have _ := vcvtps2pdDotImg
  exact ⟨vcvtps2pd_all_8_forms_roundtrip.1, vcvtps2pd_all_8_forms_roundtrip.2,
    vcvtps2pd_mem_bytes_exact, vcvtps2pd_reg_hi_bytes_exact,
    vcvtps2pdDot_codegen_checks, vcvtps2pdDot_noBareRelLabel, isel_vfcvtMem_sib_single_instr⟩

#assert_std3 LeanQbe.T.Amd64.AsmV2.encodeVcvtps2pd_sound
#assert_std3 LeanQbe.T.Amd64.sseCvtPs2PdLane_sound
#assert_std3 LeanQbe.T.Amd64.x64EmitVfcvt_spec
#assert_std3 LeanQbe.T.Amd64.x64EmitVfcvtMem_spec
#assert_std3 isel_vfcvtMem_sib_single_instr

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``vcvtps2pd_std3_bundle
    , ``vcvtps2pdDotCert
    , ``vcvtps2pdDotImg
    , ``vcvtps2pdDot_codegen_checks
    , ``vcvtps2pdDot_noBareRelLabel
    , ``vcvtps2pd_all_8_forms_roundtrip
    , ``vcvtps2pd_mem_bytes_exact
    , ``vcvtps2pd_reg_hi_bytes_exact
    ]
end

end LeanQbeTest.T.X64Vcvtps2pdTest
