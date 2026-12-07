module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.Examples.FiatCrypto.P256ADX
import LeanQbe.T.Examples.FiatCrypto.P256Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainHints
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.P256ADX
meta import LeanQbe.T.Examples.FiatCrypto.P256Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 `Realization byteSem`, DOIT Audit & `.s` Emitter for `P256ADX`

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
1. `p256X64Cert` / `p256X64Img` / `p256X64Real : Realization byteSem p256Unit`:
   closed host-free x86-64 realization exporting `["p256_mul_limbs", "p256_sqr_limbs"]`.
2. `p256CabiX64Cert` / `p256CabiX64Img`: standalone C-ABI `p256Mod` certificate exporting
   `["p256_mul", "p256_sqr"]`, verified `x64ProgIsDoit = true` and `0` branches (`NoCtl` body).
3. `p256X64Asm : String`: ELF + DWARF CFI AT&T `.s` emission of `p256CabiX64Cert.code`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoP256X64Cert

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.P256ADX LeanQbe.T.Examples.FiatCrypto.P256Cert
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 `Realization byteSem p256Unit` (`p256_mul_limbs`, `p256_sqr_limbs`) -/

open scoped LeanQbe.T in
linked_seg_cert! p256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean p256Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256X64Img := p256X64Cert.code
  exports ["p256_mul_limbs", "p256_sqr_limbs"]

private theorem p256X64_abiClean : abiClean p256X64Cert.code = true := by
  t_kernel_rfl

private theorem p256X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + p256X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (p256X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck p256X64Img.check base).prog = true
  rw [(checkImage_loaded p256X64Img.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `p256Unit` (`0` build hypotheses, `<= std3`). -/
noncomputable def p256X64Real : Realization byteSem p256Unit :=
  realizeLinked p256Unit p256X64Cert (by decide)
    p256X64Img ["p256_mul_limbs", "p256_sqr_limbs"]
    (ImageOk.of_checkValidNat p256X64Img.valid)
    p256X64Img.hostOf p256X64Img.loaded p256X64_abiClean p256X64_noBareRelLabel

theorem p256Mul_x64_spec :
    p256X64Img.Spec byteSem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  p256X64Real.lift (by decide) p256Mul_callSpec

theorem p256Sqr_x64_spec :
    p256X64Img.Spec byteSem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  p256X64Real.lift (by decide) p256Sqr_callSpec

theorem p256Mul_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom (fun _ _ => False) :=
  p256X64Real.consistent (P := p256MulProc) (by decide) (p256MulDom_sized32 a b)

theorem p256Sqr_x64_consistent (a : Nat) :
    ¬ QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom (fun _ _ => False) :=
  p256X64Real.consistent (P := p256SqrProc) (by decide) (p256SqrDom_sized32 a)

theorem p256Mul_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256X64Img.Returns byteSem "p256_mul_limbs" p256MulAbi ins obs ∧
      p256MulProc.Returns ins obs ∧ p256MulPost ins obs :=
  p256X64Real.exists_returns (P := p256MulProc) (by decide) (p256MulDom_sized32 a b)

theorem p256Sqr_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256X64Img.Returns byteSem "p256_sqr_limbs" p256SqrAbi ins obs ∧
      p256SqrProc.Returns ins obs ∧ p256SqrPost ins obs :=
  p256X64Real.exists_returns (P := p256SqrProc) (by decide) (p256SqrDom_sized32 a)

/-! ## 2. Standalone C-ABI `p256Mod` Cert (`p256_mul`, `p256_sqr`), DOIT Audit & `.s` Emitter -/

open scoped LeanQbe.T in
linked_seg_cert! p256CabiX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean p256Mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256CabiX64Img := p256CabiX64Cert.code
  exports ["p256_mul", "p256_sqr"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

theorem p256CabiX64_abiClean : abiClean p256CabiX64Cert.code = true := by
  t_kernel_rfl

/-- Every emitted x86-64 instruction of `p256_mul` & `p256_sqr` is DOIT constant-time safe. -/
theorem p256CabiX64_doit : x64ProgIsDoit p256CabiX64Cert.code = true := by
  t_kernel_rfl

/-- Straight-line guarantee: excluding final `ret`, `p256_mul` & `p256_sqr` have `0` branches,
`0` jumps, and `0` calls. -/
theorem p256CabiX64_noBranches :
    x64ProgNoCtl (p256CabiX64Cert.code.filter (fun d => !isX64RetDir d)) = true := by
  t_kernel_rfl

/-- Computable AT&T x86-64 assembly emitter for `p256_mul` and `p256_sqr` using live hints. -/
def emitX64P256Asm : Except String String := do
  let hs := p256Mod.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget p256Mod.fns hs
  pure (emitX64DebugAsm p256Mod.fns code (some hs))

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 p256X64Real
#assert_std3 p256Mul_x64_spec
#assert_std3 p256Sqr_x64_spec
#assert_std3 p256Mul_x64_consistent
#assert_std3 p256Sqr_x64_consistent
#assert_std3 p256Mul_x64_exists_returns
#assert_std3 p256Sqr_x64_exists_returns
#assert_std3 p256CabiX64_abiClean
#assert_std3 p256CabiX64_doit
#assert_std3 p256CabiX64_noBranches

end LeanQbeTest.T.FiatCryptoP256X64Cert
