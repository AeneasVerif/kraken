module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Arm64.DebugAsm
import LeanQbe.T.Examples.FiatCrypto.P256ADX
import LeanQbe.T.Examples.FiatCrypto.P256Cert
import LeanQbe.T.Examples.FiatCrypto.P256Flat
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainHints
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.P256ADX
meta import LeanQbe.T.Examples.FiatCrypto.P256Cert
meta import LeanQbe.T.Examples.FiatCrypto.P256Flat
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `Realization byteSem`, `FEAT_DIT` Audit & `.s` Emitter for `P256ADX`

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
1. `p256Arm64FlatCert` / `p256Arm64Cert` / `p256Arm64Img` /
   `p256Arm64Real : Realization byteSem p256Unit`:
   single shared certificate on arch-free `p256NativeFlatMod` (first-order flat kernel path),
   exporting `["p256_mul", "p256_sqr", "p256_mul_limbs", "p256_sqr_limbs"]`.
2. C-ABI `p256Mod` (`p256_mul`, `p256_sqr`) `FEAT_DIT` + branchless audit on the first `2` chunks
   (`chunksCode (p256Arm64Cert.chunks.take 2)`), eliminating duplicate compilation.
3. `emitArm64P256Asm`: computable AAPCS64 `.s` emitter.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoP256Arm64Cert

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.P256ADX LeanQbe.T.Examples.FiatCrypto.P256Cert
open LeanQbe.T.Examples.FiatCrypto.P256Flat
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed AArch64 `Realization byteSem p256Unit` (`p256_mul`, `p256_sqr`, `p256_*_limbs`) -/

open scoped LeanQbe.T in
linked_seg_cert! p256Arm64FlatCert
  armTarget armLayout armLegalTarget armLabelClean p256NativeFlatMod
  (hints := live) (chunkSize := 1)

/-- Transport `p256Arm64FlatCert` from `p256NativeFlatMod` to `p256Unit.mod` (`p256NativeMod`). -/
noncomputable def p256Arm64Cert :=
  p256Arm64FlatCert.castModule (mod₂ := p256Unit.mod) p256NativeFlatMod_eq

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256Arm64Img := p256Arm64Cert.code
  exports ["p256_mul", "p256_sqr", "p256_mul_limbs", "p256_sqr_limbs"]

private theorem p256Arm64_abiClean : abiClean p256Arm64Cert.code = true := by
  t_kernel_rfl

private theorem p256Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + p256Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf p256Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

/-- Closed host-free AArch64 realization of `p256Unit` (`0` build hypotheses, `<= std3`). -/
noncomputable def p256Arm64Real : Realization byteSem p256Unit :=
  realizeLinked p256Unit p256Arm64Cert (by decide)
    p256Arm64Img.image ["p256_mul_limbs", "p256_sqr_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256Arm64Img.core))
    (imageHostOf p256Arm64Img.core) p256Arm64Img.hosts p256Arm64_abiClean p256Arm64_noLitAddr

theorem p256Mul_arm64_spec :
    p256Arm64Img.image.Spec byteSem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  p256Arm64Real.lift (by decide) p256Mul_callSpec

theorem p256Sqr_arm64_spec :
    p256Arm64Img.image.Spec byteSem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  p256Arm64Real.lift (by decide) p256Sqr_callSpec

theorem p256Mul_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom (fun _ _ => False) :=
  p256Arm64Real.consistent (P := p256MulProc) (by decide) (p256MulDom_sized32 a b)

theorem p256Sqr_arm64_consistent (a : Nat) :
    ¬ QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom (fun _ _ => False) :=
  p256Arm64Real.consistent (P := p256SqrProc) (by decide) (p256SqrDom_sized32 a)

theorem p256Mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256Arm64Img.image.Returns byteSem "p256_mul_limbs" p256MulAbi ins obs ∧
      p256MulProc.Returns ins obs ∧ p256MulPost ins obs :=
  p256Arm64Real.exists_returns (P := p256MulProc) (by decide) (p256MulDom_sized32 a b)

theorem p256Sqr_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256Arm64Img.image.Returns byteSem "p256_sqr_limbs" p256SqrAbi ins obs ∧
      p256SqrProc.Returns ins obs ∧ p256SqrPost ins obs :=
  p256Arm64Real.exists_returns (P := p256SqrProc) (by decide) (p256SqrDom_sized32 a)

/-! ## 2. C-ABI `p256Mod` Slice (`p256_mul`, `p256_sqr`), `FEAT_DIT` & `.s` Emitter -/

private def isArm64RetDir : armTarget.toIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

/-- The first `2` chunks of `p256Arm64Cert` correspond to `p256Mod.fns` (`p256_mul`, `p256_sqr`). -/
theorem p256CabiArm64_fns_eq : chunksFns (p256Arm64Cert.chunks.take 2) = p256Mod.fns :=
  calc
    chunksFns (p256Arm64Cert.chunks.take 2) = (chunksFns p256Arm64Cert.chunks).take 2 := rfl
    _ = p256Unit.mod.fns.take 2 := congrArg (List.take 2) p256Arm64Cert.fns_eq.symm
    _ = p256Mod.fns := rfl

/-- All C-ABI `p256Mod` instructions (`p256Arm64Cert.chunks.take 2`) pass `abiClean`. -/
theorem p256CabiArm64_abiClean :
    abiClean (chunksCode (p256Arm64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

/-- Every emitted AArch64 instruction of `p256_mul` & `p256_sqr` is `FEAT_DIT` safe. -/
theorem p256CabiArm64_doit :
    armProgIsDoit (chunksCode (p256Arm64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

/-- Straight-line guarantee: excluding final `ret`, `p256_mul` & `p256_sqr` have `0` branches
and `0` calls. -/
theorem p256CabiArm64_noBranches :
    armProgNoCtl ((chunksCode (p256Arm64Cert.chunks.take 2)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

/-- Computable AAPCS64 assembly emitter for `p256_mul` and `p256_sqr` using live hints. -/
def emitArm64P256Asm : Except String String := do
  let hs := p256Mod.fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let code ← compile armTarget.toIsa armLegalTarget p256Mod.fns hs
  pure (emitArm64DebugAsm p256Mod.fns code (some hs))

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 p256Arm64Real
#assert_std3 p256Mul_arm64_spec
#assert_std3 p256Sqr_arm64_spec
#assert_std3 p256Mul_arm64_consistent
#assert_std3 p256Sqr_arm64_consistent
#assert_std3 p256Mul_arm64_exists_returns
#assert_std3 p256Sqr_arm64_exists_returns
#assert_std3 p256CabiArm64_fns_eq
#assert_std3 p256CabiArm64_abiClean
#assert_std3 p256CabiArm64_doit
#assert_std3 p256CabiArm64_noBranches

end LeanQbeTest.T.FiatCryptoP256Arm64Cert
