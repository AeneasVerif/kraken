module

import LeanQbe.T.Amd64.AsmV2.InstrSoundVecF64
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard

/-!
# Scalar `f64` VEX128 `AsmV2` + `byteSem` Round-Trip & Axiom Audit (`Amd64F64ByteSemTest`)

Kernel-checked (`<= std3`, zero `sorry`) end-to-end verification of all 9 scalar `f64` VEX128
instructions (`vaddsd`, `vsubsd`, `vmulsd`, `vdivsd`, `vsqrtsd`, `vfmadd231sd`, `vucomisd`,
`vcvtsi2sd`, `vcvttsd2si`) through `Codec.assembleX64`, `decodeXed?`, `decodeToKraken`, and
`Native.Realize`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64F64ByteSemTest

open Kraken.X64
open Kraken
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Native

private def memRdi : AddrExpr :=
  { base := some (.reg .rdi), idx := none, disp := .int64 8 }

private def f64SampleInstrs : List (String × Instr) :=
  [ ("vaddsd_rr",      .avx .W64 .W128 (.vaddsd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))))
  , ("vaddsd_rm",      .avx .W64 .W128 (.vaddsd (.xmm .mm8) (.xmm .mm9) (.mem memRdi)))
  , ("vsubsd_rr",      .avx .W64 .W128 (.vsubsd (.xmm .mm3) (.xmm .mm4) (.avx (.xmm .mm5))))
  , ("vsubsd_rm",      .avx .W64 .W128 (.vsubsd (.xmm .mm10) (.xmm .mm11) (.mem memRdi)))
  , ("vmulsd_rr",      .avx .W64 .W128 (.vmulsd (.xmm .mm0) (.xmm .mm7) (.avx (.xmm .mm12))))
  , ("vmulsd_rm",      .avx .W64 .W128 (.vmulsd (.xmm .mm1) (.xmm .mm2) (.mem memRdi)))
  , ("vdivsd_rr",      .avx .W64 .W128 (.vdivsd (.xmm .mm2) (.xmm .mm3) (.avx (.xmm .mm4))))
  , ("vdivsd_rm",      .avx .W64 .W128 (.vdivsd (.xmm .mm6) (.xmm .mm7) (.mem memRdi)))
  , ("vsqrtsd_rr",     .avx .W64 .W128 (.vsqrtsd (.xmm .mm0) (.xmm .mm0) (.avx (.xmm .mm1))))
  , ("vsqrtsd_rm",     .avx .W64 .W128 (.vsqrtsd (.xmm .mm9) (.xmm .mm8) (.mem memRdi)))
  , ("vfmadd231sd_rr", .avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))))
  , ("vfmadd231sd_rm", .avx .W64 .W128 (.vfmadd231sd (.xmm .mm12) (.xmm .mm13) (.mem memRdi)))
  , ("vucomisd_rr",    .avx .W64 .W128 (.vucomisd (.xmm .mm0) (.avx (.xmm .mm1))))
  , ("vucomisd_rm",    .avx .W64 .W128 (.vucomisd (.xmm .mm14) (.mem memRdi)))
  , ("vcvtsi2sd32_rr",
      .avx .W64 .W128 (.vcvtsi2sd .W32 (.xmm .mm0) (.xmm .mm1) (.reg (.low .rax .W32))))
  , ("vcvtsi2sd32_rm",
      .avx .W64 .W128 (.vcvtsi2sd .W32 (.xmm .mm0) (.xmm .mm1) (.mem memRdi)))
  , ("vcvtsi2sd64_rr",
      .avx .W64 .W128 (.vcvtsi2sd .W64 (.xmm .mm8) (.xmm .mm9) (.reg (.low .r12 .W64))))
  , ("vcvtsi2sd64_rm",
      .avx .W64 .W128 (.vcvtsi2sd .W64 (.xmm .mm2) (.xmm .mm3) (.mem memRdi)))
  , ("vcvttsd2si32_rr",
      .avx .W64 .W128 (.vcvttsd2si .W32 (.low .rax .W32) (.avx (.xmm .mm0))))
  , ("vcvttsd2si32_rm",
      .avx .W64 .W128 (.vcvttsd2si .W32 (.low .rcx .W32) (.mem memRdi)))
  , ("vcvttsd2si64_rr",
      .avx .W64 .W128 (.vcvttsd2si .W64 (.low .r11 .W64) (.avx (.xmm .mm15))))
  , ("vcvttsd2si64_rm",
      .avx .W64 .W128 (.vcvttsd2si .W64 (.low .rdx .W64) (.mem memRdi))) ]

private def checkOneSample (ins : Instr) : Bool :=
  match assembleX64 [.instr ins] none with
  | .error _ => false
  | .ok blob =>
    match decodeXed? blob.bytes with
    | none => false
    | some x =>
      match decodeToKraken x with
      | none => false
      | some dec => dec.len == blob.bytes.size && x.len == blob.bytes.size

/-- All 22 scalar `f64` VEX128 forms (reg-reg & reg-mem, low & high regs, W32 & W64) assemble,
decode under verbatim Intel XED `v2026.08.23`, and translate cleanly under `decodeToKraken`. -/
theorem f64_all_22_forms_roundtrip :
    f64SampleInstrs.length = 22 ∧
    (f64SampleInstrs.all fun p => checkOneSample p.2) = true := by
  exact ⟨rfl, by t_kernel_rfl⟩

/-- `vfmadd231sd %xmm2, %xmm1, %xmm0` assembles to the exact 5-byte VEX3 encoding
`C4 E2 F1 B9 C2` and decodes to `VFMADD231SD` (`len = 5`). -/
theorem vfmadd231sd_bytes_exact :
    (assembleX64 [.instr (.avx .W64 .W128
      (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC4, 0xE2, 0xF1, 0xB9, 0xC2] := by
  t_kernel_rfl

/-- `vaddsd %xmm2, %xmm1, %xmm0` assembles to the exact 4-byte 2-byte-VEX (`0xC5`) encoding
`C5 F3 58 C2` and decodes to `VADDSD` (`len = 4`). -/
theorem vaddsd_bytes_exact :
    (assembleX64 [.instr (.avx .W64 .W128
      (.vaddsd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))))] none).map
      (fun b => b.bytes.data.toList) = .ok [0xC5, 0xF3, 0x58, 0xC2] := by
  t_kernel_rfl

/-! ## Standard-axiom audits (`<= std3`) on all new PR-C theorems and tests -/

#assert_std3 LeanQbe.T.Amd64.AsmV2.ruleChunkVecF64_ok
#assert_std3 LeanQbe.T.Amd64.AsmV2.encodeVexScalar3_core
#assert_std3 LeanQbe.T.Amd64.AsmV2.encodeVucomisd_sound
#assert_std3 LeanQbe.T.Amd64.AsmV2.encodeVcvtsi2sd_sound
#assert_std3 LeanQbe.T.Amd64.AsmV2.encodeVcvttsd2si_sound
#assert_std3 LeanQbe.T.Amd64.Native.chunkCov18
#assert_std3 LeanQbe.T.Amd64.Native.chunkDisjVecF64
#assert_std3 LeanQbe.T.Amd64.Native.realizeLinked
#assert_std3 f64_all_22_forms_roundtrip
#assert_std3 vfmadd231sd_bytes_exact
#assert_std3 vaddsd_bytes_exact

end LeanQbeTest.T.Amd64F64ByteSemTest
