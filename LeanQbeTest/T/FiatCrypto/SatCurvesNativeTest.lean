module

import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Spec
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Native
import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSub
import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
import LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math
import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448
import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Spec
import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Native
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Dual-Arch `byteSem`, DOIT, `2^16+` Parity & Cycles/Op for Saturated Curve25519/P-256/P-384/C448

Leaf test module (all-private imports per M6, `<= std3`):
1. Composes closed x86-64 and AArch64 `byteSem` realizations simultaneously with zero `_root_.Host`
   collision into `fe64DualCert`, `p256AddSubDualCert`, and `p384C448DualCert`, proving dual-arch
   `CodeImage.Spec`, byte-for-byte cross-arch agreement (`obsX = obsA`), `abiClean`, syntactic
   DOIT/`FEAT_DIT`, branchless straight-line guarantees, and 2-run `Func.ct_noninterference`.
2. Kernel-checked IR structural counts (`umulw` & `0` branches across all 14 core kernels) and
   `#assert_std3` across every headline theorem.
3. W^X-`mmap`s the exact `byteSem`-verified x86-64 `CodeImage.text` bytes of `Fe64`, `P256AddSub`,
   and `P384C448`, runs SysV ABI probes on all 14 kernels, executes `65,536` (`2^16`) PRNG + edge
   + all-4-aliasing limb-exact differential parity tests + `*_limbs` accept/reject checks, and
   benchmarks pinned serialized `rdtsc` CryptOpt-style 31-batch cycles/op vs `clang -O3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.SatCurvesNativeTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P384Curve448

private abbrev X64Fe64   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.x64ByteSem
private abbrev Arm64Fe64 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.arm64ByteSem
private abbrev X64P256   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.x64ByteSem
private abbrev Arm64P256 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.arm64ByteSem
private abbrev X64Wide   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.x64ByteSem
private abbrev Arm64Wide := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.arm64ByteSem

/-! ## 1. Closed Dual-Arch (`x86-64` & `AArch64`) `byteSem` Certificate Bundles -/

private def fe64DualCert : DualArchFe64Cert X64Fe64 Arm64Fe64 where
  hx64Arch   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.x64ByteSem_arch
  harm64Arch := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.arm64ByteSem_arch
  x64Real    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real
  arm64Real  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real
  hx64Mul    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  hx64Sqr    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  hx64Add    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  hx64Sub    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  harmMul    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  harmSqr    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  harmAdd    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide
  harmSub    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_exports]; decide

private def p256AddSubDualCert : DualArchP256AddSubCert X64P256 Arm64P256 where
  hx64Arch   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.x64ByteSem_arch
  harm64Arch := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.arm64ByteSem_arch
  x64Real    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal
  arm64Real  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal
  hx64Add    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  hx64Sub    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  hx64Opp    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  hx64Sel    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  harmAdd    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  harmSub    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  harmOpp    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide
  harmSel    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_exports]; decide

private def p384C448DualCert : DualArchP384C448Cert X64Wide Arm64Wide where
  hx64Arch    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.x64ByteSem_arch
  harm64Arch  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.arm64ByteSem_arch
  x64Real     := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real
  arm64Real   := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real
  hx64P384Mul := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  hx64P384Add := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  hx64P384Sub := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  hx64C448Mul := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  hx64C448Add := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  hx64C448Sub := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmP384Mul := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmP384Add := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmP384Sub := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmC448Mul := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmC448Add := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide
  harmC448Sub := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_exports]; decide

private theorem fe64_dual_specs :
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec X64Fe64 fe64Dom
      "fe64_mul_limbs" fe64Abi fe64MulPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec Arm64Fe64 fe64Dom
      "fe64_mul_limbs" fe64Abi fe64MulPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec X64Fe64 fe64UnaryDom
      "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec Arm64Fe64 fe64UnaryDom
      "fe64_sqr_limbs" fe64UnaryAbi fe64SqrPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec X64Fe64 fe64Dom
      "fe64_add_limbs" fe64Abi fe64AddPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec Arm64Fe64 fe64Dom
      "fe64_add_limbs" fe64Abi fe64AddPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec X64Fe64 fe64Dom
      "fe64_sub_limbs" fe64Abi fe64SubPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Spec Arm64Fe64 fe64Dom
      "fe64_sub_limbs" fe64Abi fe64SubPost) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [fe64DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using fe64DualCert.mul_dual_spec
  · simpa [fe64DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using fe64DualCert.sqr_dual_spec
  · simpa [fe64DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using fe64DualCert.add_dual_spec
  · simpa [fe64DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using fe64DualCert.sub_dual_spec

private theorem p256AS_dual_specs :
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec X64P256
      p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec Arm64P256
      p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec X64P256
      p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec Arm64P256
      p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec X64P256
      p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec Arm64P256
      p256ASUnaryDom "p256_opp_limbs" p256ASUnaryAbi p256OppPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec X64P256
      p256SelectznzDom "p256_selectznz_limbs" p256SelectznzAbi p256SelectznzPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Spec Arm64P256
      p256SelectznzDom "p256_selectznz_limbs" p256SelectznzAbi p256SelectznzPost) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [p256AddSubDualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image]
      using p256AddSubDualCert.add_dual_spec
  · simpa [p256AddSubDualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image]
      using p256AddSubDualCert.sub_dual_spec
  · simpa [p256AddSubDualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image]
      using p256AddSubDualCert.opp_dual_spec
  · simpa [p256AddSubDualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image]
      using p256AddSubDualCert.selectznz_dual_spec

private theorem p384C448_dual_specs :
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      p384Dom "p384_mul_limbs" p384Abi p384MulPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      p384Dom "p384_mul_limbs" p384Abi p384MulPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      p384Dom "p384_add_limbs" p384Abi p384AddPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      p384Dom "p384_add_limbs" p384Abi p384AddPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      p384Dom "p384_sub_limbs" p384Abi p384SubPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      p384Dom "p384_sub_limbs" p384Abi p384SubPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      c448Dom "c448_mul_limbs" c448Abi c448MulPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      c448Dom "c448_mul_limbs" c448Abi c448MulPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      c448Dom "c448_add_limbs" c448Abi c448AddPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      c448Dom "c448_add_limbs" c448Abi c448AddPost) ∧
    (LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec X64Wide
      c448Dom "c448_sub_limbs" c448Abi c448SubPost ∧
     LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Spec Arm64Wide
      c448Dom "c448_sub_limbs" c448Abi c448SubPost) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.p384_mul_dual_spec
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.p384_add_dual_spec
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.p384_sub_dual_spec
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.c448_mul_dual_spec
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.c448_add_dual_spec
  · simpa [p384C448DualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image]
      using p384C448DualCert.c448_sub_dual_spec

private theorem fe64_dual_mul_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : fe64Dom ins = true) (hsz : 1 < ins.size) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Returns
      X64Fe64 "fe64_mul_limbs" fe64Abi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage.Returns
      Arm64Fe64 "fe64_mul_limbs" fe64Abi ins obsA) :
    obsX = obsA :=
  fe64DualCert.mul_cross_arch_eq hdom hsz
    (by simpa [fe64DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using hrX)
    (by simpa [fe64DualCert, LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Real_image]
      using hrA)

private theorem p256AS_dual_selectznz_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : p256SelectznzDom ins = true) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Returns
      X64P256 "p256_selectznz_limbs" p256SelectznzAbi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage.Returns
      Arm64P256 "p256_selectznz_limbs" p256SelectznzAbi ins obsA) :
    obsX = obsA :=
  (p256AddSubDualCert.selectznz_cross_arch_eq hdom
    (by simpa [p256AddSubDualCert,
          LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image] using hrX)
    (by simpa [p256AddSubDualCert,
          LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubReal_image] using hrA)).1

private theorem p384_dual_mul_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Returns
      X64Wide "p384_mul_limbs" p384Abi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Returns
      Arm64Wide "p384_mul_limbs" p384Abi ins obsA) :
    obsX = obsA :=
  (p384C448DualCert.p384_mul_cross_arch_eq hdom
    (by simpa [p384C448DualCert,
          LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image] using hrX)
    (by simpa [p384C448DualCert,
          LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image] using hrA)).1

private theorem c448_dual_mul_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Returns
      X64Wide "c448_mul_limbs" c448Abi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage.Returns
      Arm64Wide "c448_mul_limbs" c448Abi ins obsA) :
    obsX = obsA :=
  (p384C448DualCert.c448_mul_cross_arch_eq hdom
    (by simpa [p384C448DualCert,
          LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image] using hrX)
    (by simpa [p384C448DualCert,
          LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Real_image] using hrA)).1

private theorem sat_curves_dual_arch_doit_and_branchless :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64X64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64X64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64X64CoreBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Arm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Arm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64Arm64CoreBranchless = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256ASX64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256ASX64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256ASX64CoreBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256ASArm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256ASArm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256ASArm64CoreBranchless = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448X64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448X64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448X64CoreBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Arm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Arm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448Arm64CoreBranchless = true :=
  ⟨LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64_x64_core_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64_arm64_core_branchless,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AS_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AS_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AS_x64_core_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AS_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AS_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AS_arm64_core_branchless,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448_x64_core_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448_arm64_core_branchless⟩

private theorem p256Selectznz_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64 × BitVec 64} {sec₁ sec₂ : P256SelectznzSec}
    (hv₁ : sec₁.as.length = 4 ∧ sec₁.bs.length = 4 ∧ sec₁.out0.length = 4 ∧
      (array64 pub.1 sec₁.out0 ⋆ array64 pub.2.1 sec₁.as ⋆
        array64 pub.2.2 sec₁.bs ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.as.length = 4 ∧ sec₂.bs.length = 4 ∧ sec₂.out0.length = 4 ∧
      (array64 pub.1 sec₂.out0 ⋆ array64 pub.2.1 sec₂.as ⋆
        array64 pub.2.2 sec₂.bs ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      p256Selectznz.wpGen ObsSem.ct Γ (pub.1, sec₁.cond, pub.2.1, pub.2.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Selectznz.wpGen ObsSem.ct Γ (pub.1, sec₂.cond, pub.2.1, pub.2.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (p256Selectznz_isCT Γ) hv₁ hv₂

private theorem c448Mul_ct_noninterference (Γ : WpEnvG LeakTrace)
    {pub : BitVec 64 × BitVec 64 × BitVec 64} {sec₁ sec₂ : C448BinSec}
    (hv₁ : C448BinCtValid pub sec₁) (hv₂ : C448BinCtValid pub sec₂) :
    ∃ L : LeakTrace,
      c448Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      c448Mul.wpGen ObsSem.ct Γ (pub.1, pub.2.1, pub.2.2, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (c448Mul_isCT Γ) hv₁ hv₂

/-! ## 2. Static IR Structural Checks (`umulw` Counts & `0` Branches) -/

private def isUmulwCode {sig rs : List Ty} : OpCode sig rs → Nat
  | .umulw _ => 1
  | _ => 0

private def countUmulw : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ op k => isUmulwCode op.code + countUmulw k
  | _, .load _ _ k => countUmulw k
  | _, .store _ _ k => countUmulw k
  | _, .call _ _ _ k _ => countUmulw k
  | _, .jnz _ t e => countUmulw t + countUmulw e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countUmulw k
  | _, .roAddr _ k | _, .fnAddr _ k | _, .callTable _ _ _ _ k | _, .callInd _ _ _ k => countUmulw k
  | _, .stackalloc _ _ _ body k => countUmulw body + countUmulw k

private def countJnz : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k => countJnz k
  | _, .load _ _ k => countJnz k
  | _, .store _ _ k => countJnz k
  | _, .call _ _ _ k _ => countJnz k
  | _, .jnz _ t e => 1 + countJnz t + countJnz e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countJnz k
  | _, .roAddr _ k | _, .fnAddr _ k | _, .callTable _ _ _ _ k | _, .callInd _ _ _ k => countJnz k
  | _, .stackalloc _ _ _ body k => countJnz body + countJnz k

private theorem sat_curves_ir_counts :
    countUmulw (reifyFunc fe64Mul) = 20 ∧ countJnz (reifyFunc fe64Mul) = 0 ∧
    countUmulw (reifyFunc fe64Sqr) = 14 ∧ countJnz (reifyFunc fe64Sqr) = 0 ∧
    countUmulw (reifyFunc fe64Add) = 0 ∧ countJnz (reifyFunc fe64Add) = 0 ∧
    countUmulw (reifyFunc fe64Sub) = 0 ∧ countJnz (reifyFunc fe64Sub) = 0 ∧
    countUmulw (reifyFunc p256Add) = 0 ∧ countJnz (reifyFunc p256Add) = 0 ∧
    countUmulw (reifyFunc p256Sub) = 0 ∧ countJnz (reifyFunc p256Sub) = 0 ∧
    countUmulw (reifyFunc p256Opp) = 0 ∧ countJnz (reifyFunc p256Opp) = 0 ∧
    countUmulw (reifyFunc p256Selectznz) = 0 ∧ countJnz (reifyFunc p256Selectznz) = 0 ∧
    countUmulw (reifyFunc p384Mul) = 72 ∧ countJnz (reifyFunc p384Mul) = 0 ∧
    countUmulw (reifyFunc p384Add) = 0 ∧ countJnz (reifyFunc p384Add) = 0 ∧
    countUmulw (reifyFunc p384Sub) = 0 ∧ countJnz (reifyFunc p384Sub) = 0 ∧
    countUmulw (reifyFunc c448Mul) = 64 ∧ countJnz (reifyFunc c448Mul) = 0 ∧
    countUmulw (reifyFunc c448Add) = 0 ∧ countJnz (reifyFunc c448Add) = 0 ∧
    countUmulw (reifyFunc c448Sub) = 0 ∧ countJnz (reifyFunc c448Sub) = 0 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 3. Strict `<= std3` Axiom Assertions -/

-- Curve25519 4×64 arch-free WP, ModuleOk, CT, & NativeProc
#assert_std3 fe64_mul_correct
#assert_std3 fe64_sqr_correct
#assert_std3 fe64_add_correct
#assert_std3 fe64_sub_correct
#assert_std3 fe64_moduleOk
#assert_std3 fe64Mul_doitSafe
#assert_std3 fe64Sqr_doitSafe
#assert_std3 fe64Add_doitSafe
#assert_std3 fe64Sub_doitSafe
#assert_std3 fe64Mul_isCT
#assert_std3 fe64Sqr_isCT
#assert_std3 fe64Add_isCT
#assert_std3 fe64Sub_isCT
#assert_std3 fe64NativeMod_ok
#assert_std3 fe64Unit
#assert_std3 fe64MulProc
#assert_std3 fe64SqrProc
#assert_std3 fe64AddProc
#assert_std3 fe64SubProc

-- P-256 Add/Sub/Opp/Selectznz arch-free WP, ModuleOk, CT, & NativeProc
#assert_std3 p256_add_correct
#assert_std3 p256_sub_correct
#assert_std3 p256_opp_correct
#assert_std3 p256_selectznz_correct
#assert_std3 p256AddSub_moduleOk
#assert_std3 p256Add_doitSafe
#assert_std3 p256Sub_doitSafe
#assert_std3 p256Opp_doitSafe
#assert_std3 p256Selectznz_doitSafe
#assert_std3 p256Add_isCT
#assert_std3 p256Sub_isCT
#assert_std3 p256Opp_isCT
#assert_std3 p256Selectznz_isCT
#assert_std3 p256AddSubNativeMod_ok
#assert_std3 p256AddSubUnit
#assert_std3 p256AddProc
#assert_std3 p256SubProc
#assert_std3 p256OppProc
#assert_std3 p256SelectznzProc

-- P-384 6×64 & Curve448 8×56 arch-free WP, ModuleOk, CT, & NativeProc
#assert_std3 p384_mul_correct
#assert_std3 p384_add_correct
#assert_std3 p384_sub_correct
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``c448_mul_correct, ``c448_add_correct, ``c448_sub_correct, ``p384C448_moduleOk,
  ``p384Mul_doitSafe, ``p384Add_doitSafe, ``p384Sub_doitSafe, ``c448Mul_doitSafe,
  ``c448Add_doitSafe, ``c448Sub_doitSafe, ``p384Mul_isCT, ``p384Add_isCT, ``p384Sub_isCT,
  ``c448Mul_isCT, ``c448Add_isCT, ``c448Sub_isCT, ``p384C448NativeMod_ok, ``p384C448Unit,
  ``p384MulProc, ``p384AddProc, ``p384SubProc, ``c448MulProc, ``c448AddProc, ``c448SubProc]

-- Dual-arch x86-64 & AArch64 byteSem, DOIT, cross-arch agreement, noninterference, & IR counts
#assert_std3 fe64DualCert
#assert_std3 p256AddSubDualCert
#assert_std3 p384C448DualCert
#assert_std3 fe64_dual_specs
#assert_std3 p256AS_dual_specs
#assert_std3 p384C448_dual_specs
#assert_std3 fe64_dual_mul_cross_arch_eq
#assert_std3 p256AS_dual_selectznz_cross_arch_eq
#assert_std3 p384_dual_mul_cross_arch_eq
#assert_std3 c448_dual_mul_cross_arch_eq
#assert_std3 sat_curves_dual_arch_doit_and_branchless
#assert_std3 p256Selectznz_ct_noninterference
#assert_std3 c448Mul_ct_noninterference
#assert_std3 sat_curves_ir_counts

/-! ## 4. W^X `byteSem` Native `2^16+` Parity, Aliasing & Pinned `rdtsc` Benchmark -/

meta section

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHexArrayC (name : String) (ba : ByteArray) : String := Id.run do
  let mut parts : Array String := #[s!"static const uint8_t {name}[{ba.size}] = \{\n"]
  let mut i := 0
  while i < ba.size do
    let mut line := "  "
    let stop := min (i + 16) ba.size
    for j in [i:stop] do
      let b := ba.get! j
      let hi := hexDigit (b.toNat / 16)
      let lo := hexDigit (b.toNat % 16)
      line := line ++ s!"0x{hi}{lo},"
    parts := parts.push (line ++ "\n")
    i := stop
  parts := parts.push "};\n"
  String.join parts.toList

private def refMathC : String :=
  "typedef void (*sel4_fn)(uint64_t*, uint64_t, const uint64_t*, const uint64_t*);\n" ++
  "typedef uint64_t (*limbs_bin_fn)(uint64_t*, const uint64_t*, uint64_t,\n" ++
  "  const uint64_t*, uint64_t);\n" ++
  "typedef uint64_t (*limbs_un_fn)(uint64_t*, const uint64_t*, uint64_t);\n" ++
  "typedef uint64_t (*limbs_sel_fn)(uint64_t*, const uint64_t*, const uint64_t*,\n" ++
  "  uint64_t, const uint64_t*, uint64_t);\n\n" ++
  "static void* mmap_rx(const uint8_t* src, size_t len) {\n" ++
  "  size_t sz = (len + 4095) & ~(size_t)4095;\n" ++
  "  void* p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(1); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, sz, PROT_READ | PROT_EXEC) != 0) { perror(\"mprotect\"); exit(1); }\n" ++
  "  return p;\n}\n\n" ++
  "#if defined(__x86_64__)\n" ++
  "extern uint64_t probe_abi_sel4(sel4_fn fn, uint64_t* out, uint64_t cond,\n" ++
  "  const uint64_t* a, const uint64_t* b);\n" ++
  "__asm__(\".text\\n.p2align 4\\n.globl probe_abi_sel4\\nprobe_abi_sel4:\\n\"\n" ++
  "  \"pushq %rbx\\npushq %rbp\\npushq %r12\\npushq %r13\\npushq %r14\\npushq %r15\\n\"\n" ++
  "  \"subq $24, %rsp\\nmovq %rsp, (%rsp)\\n\"\n" ++
  "  \"movq %rdi, %rax\\nmovq %rsi, %rdi\\nmovq %rdx, %rsi\\n\"\n" ++
  "  \"movq %rcx, %rdx\\nmovq %r8, %rcx\\n\"\n" ++
  "  \"movabsq $0x1111111111111111, %rbx\\nmovabsq $0x2222222222222222, %rbp\\n\"\n" ++
  "  \"movabsq $0x3333333333333333, %r12\\nmovabsq $0x4444444444444444, %r13\\n\"\n" ++
  "  \"movabsq $0x5555555555555555, %r14\\nmovabsq $0x6666666666666666, %r15\\n\"\n" ++
  "  \"callq *%rax\\nxorl %eax, %eax\\n\"\n" ++
  "  \"movabsq $0x1111111111111111, %rcx\\ncmpq %rcx, %rbx\\nje 1f\\norl $1, %eax\\n1:\\n\"\n" ++
  "  \"movabsq $0x2222222222222222, %rcx\\ncmpq %rcx, %rbp\\nje 2f\\norl $2, %eax\\n2:\\n\"\n" ++
  "  \"movabsq $0x3333333333333333, %rcx\\ncmpq %rcx, %r12\\nje 3f\\norl $4, %eax\\n3:\\n\"\n" ++
  "  \"movabsq $0x4444444444444444, %rcx\\ncmpq %rcx, %r13\\nje 4f\\norl $8, %eax\\n4:\\n\"\n" ++
  "  \"movabsq $0x5555555555555555, %rcx\\ncmpq %rcx, %r14\\nje 5f\\norl $16, %eax\\n5:\\n\"\n" ++
  "  \"movabsq $0x6666666666666666, %rcx\\ncmpq %rcx, %r15\\nje 6f\\norl $32, %eax\\n6:\\n\"\n" ++
  "  \"cmpq (%rsp), %rsp\\nje 7f\\norl $64, %eax\\nmovq (%rsp), %rsp\\n7:\\n\"\n" ++
  "  \"addq $24, %rsp\\npopq %r15\\npopq %r14\\npopq %r13\\npopq %r12\\n\"\n" ++
  "  \"popq %rbp\\npopq %rbx\\nretq\\n.previous\\n\");\n" ++
  "#else\n" ++
  "static uint64_t probe_abi_sel4(sel4_fn fn, uint64_t* out, uint64_t cond,\n" ++
  "  const uint64_t* a, const uint64_t* b) { fn(out, cond, a, b); return 0; }\n" ++
  "#endif\n\n" ++
  "/* 1. Curve25519 4x64 saturated Solinas reference (matches Fe64Math & fiat-c) */\n" ++
  "static inline void ref_fe64_fold8(uint64_t out[4], const uint64_t t[8]) {\n" ++
  "  u128 w = (u128)t[0] + (u128)t[4] * 38ULL;\n" ++
  "  uint64_t u0 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)t[1] + (u128)t[5] * 38ULL; uint64_t u1 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)t[2] + (u128)t[6] * 38ULL; uint64_t u2 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)t[3] + (u128)t[7] * 38ULL;\n" ++
  "  uint64_t u3 = (uint64_t)w, u4 = (uint64_t)(w >> 64);\n" ++
  "  w = (u128)u0 + u4 * 38ULL; uint64_t v0 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)u1; uint64_t v1 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)u2; uint64_t v2 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)u3; uint64_t v3 = (uint64_t)w, c3 = (uint64_t)(w >> 64);\n" ++
  "  out[0] = v0 + (c3 ? 38ULL : 0ULL); out[1] = v1; out[2] = v2; out[3] = v3;\n}\n" ++
  "__attribute__((noinline)) static void ref_fe64_mul(\n" ++
  "    uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  uint64_t p[8] = {0};\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    u128 c = 0;\n" ++
  "    for (int j = 0; j < 4; j++) {\n" ++
  "      u128 w = (u128)a[j] * b[i] + p[i + j] + c;\n" ++
  "      p[i + j] = (uint64_t)w; c = w >> 64;\n" ++
  "    }\n" ++
  "    p[i + 4] = (uint64_t)c;\n" ++
  "  }\n" ++
  "  ref_fe64_fold8(out, p);\n}\n" ++
  "__attribute__((noinline)) static void ref_fe64_sqr(uint64_t out[4], const uint64_t a[4]) {\n" ++
  "  u128 c = (u128)a[0]*a[1]; uint64_t m1 = (uint64_t)c; c >>= 64;\n" ++
  "  c += (u128)a[0]*a[2]; uint64_t m2 = (uint64_t)c; c >>= 64;\n" ++
  "  c += (u128)a[0]*a[3]; uint64_t t3 = (uint64_t)c; c >>= 64;\n" ++
  "  u128 d = (u128)a[1]*a[2], s3 = (u128)t3 + (uint64_t)d;\n" ++
  "  uint64_t m3 = (uint64_t)s3, o3 = (uint64_t)(s3 >> 64);\n" ++
  "  c += (d >> 64); uint64_t t4 = (uint64_t)c; c >>= 64;\n" ++
  "  d = (u128)a[1]*a[3]; u128 s4 = (u128)t4 + (uint64_t)d + o3;\n" ++
  "  uint64_t m4 = (uint64_t)s4, o4 = (uint64_t)(s4 >> 64);\n" ++
  "  c += (d >> 64); uint64_t t5 = (uint64_t)c; c >>= 64;\n" ++
  "  d = (u128)a[2]*a[3]; u128 s5 = (u128)t5 + (uint64_t)d + o4;\n" ++
  "  uint64_t m5 = (uint64_t)s5, o5 = (uint64_t)(s5 >> 64);\n" ++
  "  uint64_t m6 = (uint64_t)(c + (d >> 64) + o5);\n" ++
  "  uint64_t dbl[8] = {0, m1<<1, (m2<<1)|(m1>>63), (m3<<1)|(m2>>63),\n" ++
  "    (m4<<1)|(m3>>63), (m5<<1)|(m4>>63), (m6<<1)|(m5>>63), m6>>63};\n" ++
  "  u128 q0 = (u128)a[0]*a[0], q1 = (u128)a[1]*a[1];\n" ++
  "  u128 q2 = (u128)a[2]*a[2], q3 = (u128)a[3]*a[3];\n" ++
  "  uint64_t p[8]; p[0] = (uint64_t)q0;\n" ++
  "  u128 w = (u128)dbl[1] + (q0 >> 64); p[1] = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)dbl[2] + (uint64_t)q1; p[2] = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)dbl[3] + (q1 >> 64); p[3] = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)dbl[4] + (uint64_t)q2; p[4] = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)dbl[5] + (q2 >> 64); p[5] = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)dbl[6] + (uint64_t)q3; p[6] = (uint64_t)w; w >>= 64;\n" ++
  "  p[7] = (uint64_t)(w + dbl[7] + (q3 >> 64));\n" ++
  "  ref_fe64_fold8(out, p);\n}\n" ++
  "__attribute__((noinline)) static void ref_fe64_add(\n" ++
  "    uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  u128 w = (u128)a[0] + b[0]; uint64_t s0 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)a[1] + b[1]; uint64_t s1 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)a[2] + b[2]; uint64_t s2 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)a[3] + b[3]; uint64_t s3 = (uint64_t)w, c = (uint64_t)(w >> 64);\n" ++
  "  w = (u128)s0 + (c ? 38ULL : 0ULL); uint64_t t0 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)s1; uint64_t t1 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)s2; uint64_t t2 = (uint64_t)w; w >>= 64;\n" ++
  "  w += (u128)s3; uint64_t t3 = (uint64_t)w, c2 = (uint64_t)(w >> 64);\n" ++
  "  out[0] = t0 + (c2 ? 38ULL : 0ULL); out[1] = t1; out[2] = t2; out[3] = t3;\n}\n" ++
  "__attribute__((noinline)) static void ref_fe64_sub(\n" ++
  "    uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  uint64_t bw = 0, d[4], e[4];\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    u128 w = (u128)a[i] - b[i] - bw; d[i] = (uint64_t)w; bw = (uint64_t)(w >> 127);\n" ++
  "  }\n" ++
  "  uint64_t bw2 = 0, k1 = bw ? 38ULL : 0ULL;\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    u128 w = (u128)d[i] - (i == 0 ? k1 : 0ULL) - bw2;\n" ++
  "    e[i] = (uint64_t)w; bw2 = (uint64_t)(w >> 127);\n" ++
  "  }\n" ++
  "  out[0] = e[0] - (bw2 ? 38ULL : 0ULL); out[1] = e[1]; out[2] = e[2]; out[3] = e[3];\n}\n\n" ++
  "/* 2. NIST P-256 add/sub/opp/selectznz reference */\n" ++
  "static const uint64_t P256[4] = {\n" ++
  "  0xffffffffffffffffULL, 0x00000000ffffffffULL,\n" ++
  "  0x0000000000000000ULL, 0xffffffff00000001ULL };\n" ++
  "__attribute__((noinline)) static void ref_p256_add(\n" ++
  "    uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  uint64_t s[4], d[4]; u128 w = 0;\n" ++
  "  for (int i = 0; i < 4; i++) { w += (u128)a[i] + b[i]; s[i] = (uint64_t)w; w >>= 64; }\n" ++
  "  uint64_t c = (uint64_t)w, bw = 0;\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    u128 t = (u128)s[i] - P256[i] - bw; d[i] = (uint64_t)t; bw = (uint64_t)(t >> 127);\n" ++
  "  }\n" ++
  "  u128 t4 = (u128)c - bw; uint64_t use_s = (uint64_t)(t4 >> 127);\n" ++
  "  for (int i = 0; i < 4; i++) out[i] = use_s ? s[i] : d[i];\n}\n" ++
  "__attribute__((noinline)) static void ref_p256_sub(\n" ++
  "    uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  uint64_t d[4], s[4], bw = 0;\n" ++
  "  for (int i = 0; i < 4; i++) {\n" ++
  "    u128 t = (u128)a[i] - b[i] - bw; d[i] = (uint64_t)t; bw = (uint64_t)(t >> 127);\n" ++
  "  }\n" ++
  "  u128 w = 0;\n" ++
  "  for (int i = 0; i < 4; i++) { w += (u128)d[i] + P256[i]; s[i] = (uint64_t)w; w >>= 64; }\n" ++
  "  for (int i = 0; i < 4; i++) out[i] = bw ? s[i] : d[i];\n}\n" ++
  "__attribute__((noinline)) static void ref_p256_opp(uint64_t out[4], const uint64_t a[4]) {\n" ++
  "  uint64_t z[4] = {0, 0, 0, 0}; ref_p256_sub(out, z, a);\n}\n" ++
  "__attribute__((noinline)) static void ref_p256_selectznz(\n" ++
  "    uint64_t out[4], uint64_t cond, const uint64_t a[4], const uint64_t b[4]) {\n" ++
  "  uint64_t m = cond ? ~0ULL : 0ULL;\n" ++
  "  for (int i = 0; i < 4; i++) out[i] = (a[i] & ~m) | (b[i] & m);\n}\n\n" ++
  "/* 3. NIST P-384 6x64 & Curve448 8x56 reference */\n" ++
  "static const uint64_t P384[6] = {\n" ++
  "  0x00000000ffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL,\n" ++
  "  0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL };\n" ++
  "static inline void ref_p384_condsub7(uint64_t out[6], const uint64_t u[7]) {\n" ++
  "  uint64_t d[6], bw = 0;\n" ++
  "  for (int i = 0; i < 6; i++) {\n" ++
  "    u128 t = (u128)u[i] - P384[i] - bw; d[i] = (uint64_t)t; bw = (uint64_t)(t >> 127);\n" ++
  "  }\n" ++
  "  u128 t6 = (u128)u[6] - bw; uint64_t use_u = (uint64_t)(t6 >> 127);\n" ++
  "  for (int i = 0; i < 6; i++) out[i] = use_u ? u[i] : d[i];\n}\n" ++
  "__attribute__((noinline)) static void ref_p384_mul(\n" ++
  "    uint64_t out[6], const uint64_t a[6], const uint64_t b[6]) {\n" ++
  "  uint64_t acc[7] = {0};\n" ++
  "  for (int i = 0; i < 6; i++) {\n" ++
  "    u128 w = 0; uint64_t u[7];\n" ++
  "    for (int j = 0; j < 6; j++) {\n" ++
  "      w += (u128)acc[j] + (u128)a[i] * b[j]; u[j] = (uint64_t)w; w >>= 64;\n" ++
  "    }\n" ++
  "    w += (u128)acc[6]; u[6] = (uint64_t)w; uint64_t u7 = (uint64_t)(w >> 64);\n" ++
  "    uint64_t q = u[0] + (u[0] << 32);\n" ++
  "    u128 m = (u128)u[0] + (u128)q * P384[0]; m >>= 64;\n" ++
  "    for (int j = 1; j < 6; j++) {\n" ++
  "      m += (u128)u[j] + (u128)q * P384[j]; acc[j - 1] = (uint64_t)m; m >>= 64;\n" ++
  "    }\n" ++
  "    m += (u128)u[6]; acc[5] = (uint64_t)m; acc[6] = (uint64_t)(m >> 64) + u7;\n" ++
  "  }\n" ++
  "  ref_p384_condsub7(out, acc);\n}\n" ++
  "__attribute__((noinline)) static void ref_p384_add(\n" ++
  "    uint64_t out[6], const uint64_t a[6], const uint64_t b[6]) {\n" ++
  "  uint64_t u[7]; u128 w = 0;\n" ++
  "  for (int i = 0; i < 6; i++) { w += (u128)a[i] + b[i]; u[i] = (uint64_t)w; w >>= 64; }\n" ++
  "  u[6] = (uint64_t)w; ref_p384_condsub7(out, u);\n}\n" ++
  "__attribute__((noinline)) static void ref_p384_sub(\n" ++
  "    uint64_t out[6], const uint64_t a[6], const uint64_t b[6]) {\n" ++
  "  uint64_t d[6], s[6], bw = 0;\n" ++
  "  for (int i = 0; i < 6; i++) {\n" ++
  "    u128 t = (u128)a[i] - b[i] - bw; d[i] = (uint64_t)t; bw = (uint64_t)(t >> 127);\n" ++
  "  }\n" ++
  "  u128 w = 0;\n" ++
  "  for (int i = 0; i < 6; i++) { w += (u128)d[i] + P384[i]; s[i] = (uint64_t)w; w >>= 64; }\n" ++
  "  for (int i = 0; i < 6; i++) out[i] = bw ? s[i] : d[i];\n}\n" ++
  "static inline void ref_c448_carry(uint64_t out[8], const u128 c[8]) {\n" ++
  "  const uint64_t M56 = (1ULL << 56) - 1ULL;\n" ++
  "  uint64_t t[8]; u128 k = 0;\n" ++
  "  for (int i = 0; i < 8; i++) {\n" ++
  "    u128 s = c[i] + k; t[i] = (uint64_t)s & M56; k = s >> 56;\n" ++
  "  }\n" ++
  "  uint64_t q7 = (uint64_t)k, w0 = t[0] + q7, w4 = t[4] + q7;\n" ++
  "  out[0] = w0 & M56; out[1] = t[1] + (w0 >> 56); out[2] = t[2]; out[3] = t[3];\n" ++
  "  out[4] = w4 & M56; out[5] = t[5] + (w4 >> 56); out[6] = t[6]; out[7] = t[7];\n}\n" ++
  "__attribute__((noinline)) static void ref_c448_mul(\n" ++
  "    uint64_t out[8], const uint64_t a[8], const uint64_t b[8]) {\n" ++
  "  u128 p[15] = {0};\n" ++
  "  for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) p[i + j] += (u128)a[i] * b[j];\n" ++
  "  u128 c[8] = {\n" ++
  "    p[0] + p[8] + p[12], p[1] + p[9] + p[13], p[2] + p[10] + p[14], p[3] + p[11],\n" ++
  "    p[4] + p[8] + 2*p[12], p[5] + p[9] + 2*p[13], p[6] + p[10] + 2*p[14], p[7] + p[11] };\n" ++
  "  ref_c448_carry(out, c);\n}\n" ++
  "__attribute__((noinline)) static void ref_c448_add(\n" ++
  "    uint64_t out[8], const uint64_t a[8], const uint64_t b[8]) {\n" ++
  "  u128 c[8]; for (int i = 0; i < 8; i++) c[i] = (u128)a[i] + b[i];\n" ++
  "  ref_c448_carry(out, c);\n}\n" ++
  "__attribute__((noinline)) static void ref_c448_sub(\n" ++
  "    uint64_t out[8], const uint64_t a[8], const uint64_t b[8]) {\n" ++
  "  static const uint64_t BAL[8] = {\n" ++
  "    0x3fffffffffffffcULL, 0x3fffffffffffffcULL, 0x3fffffffffffffcULL, 0x3fffffffffffffcULL,\n" ++
  "    0x3fffffffffffff8ULL, 0x3fffffffffffffcULL, 0x3fffffffffffffcULL,\n" ++
  "    0x3fffffffffffffcULL };\n" ++
  "  u128 c[8]; for (int i = 0; i < 8; i++) c[i] = (u128)a[i] + BAL[i] - b[i];\n" ++
  "  ref_c448_carry(out, c);\n}\n\n"

private def harnessHelpersC : String :=
  "static uint64_t sm64(uint64_t* s) {\n" ++
  "  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);\n" ++
  "  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;\n" ++
  "  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;\n" ++
  "  return z ^ (z >> 31);\n}\n" ++
  "static int lt_n(int n, const uint64_t* a, const uint64_t* p) {\n" ++
  "  for (int i = n - 1; i >= 0; i--) { if (a[i] != p[i]) return a[i] < p[i]; }\n" ++
  "  return 0;\n}\n" ++
  "static void rand_lt_p(int n, uint64_t* dst, const uint64_t* p, uint64_t* rng) {\n" ++
  "  do { for (int i = 0; i < n; i++) dst[i] = sm64(rng); } while (!lt_n(n, dst, p));\n}\n" ++
  "typedef struct { sel4_fn fn; uint64_t cond; uint64_t a[4]; uint64_t b[4]; } sel_ctx_t;\n" ++
  "static void sel_batch(void* vctx, size_t iters, volatile uint64_t* sink) {\n" ++
  "  sel_ctx_t* c = (sel_ctx_t*)vctx;\n" ++
  "  uint64_t o[4] = {0}, a[4], b[4];\n" ++
  "  memcpy(a, c->a, 32); memcpy(b, c->b, 32);\n" ++
  "  for (size_t i = 0; i < iters; i++) c->fn(o, c->cond ^ (i & 1), a, b);\n" ++
  "  *sink ^= o[0] ^ o[3];\n}\n" ++
  "static void bench_pair(const fiat_timer_t* t, const char* label, int arity,\n" ++
  "    fiat_bin_fn lq_b, fiat_un_fn lq_u, fiat_bin_fn fc_b, fiat_un_fn fc_u,\n" ++
  "    size_t nlimbs, const uint64_t* ia, const uint64_t* ib, volatile uint64_t* sink) {\n" ++
  "  fiat_cand_t cs[2]; memset(cs, 0, sizeof(cs));\n" ++
  "  cs[0].name = \"leanqbe\"; cs[0].arity = arity;\n" ++
  "  cs[0].fn_bin = lq_b; cs[0].fn_un = lq_u;\n" ++
  "  cs[0].n_limbs = nlimbs; cs[0].init_a = ia; cs[0].init_b = ib;\n" ++
  "  cs[1].name = \"fiat-c\"; cs[1].arity = arity;\n" ++
  "  cs[1].fn_bin = fc_b; cs[1].fn_un = fc_u;\n" ++
  "  cs[1].n_limbs = nlimbs; cs[1].init_a = ia; cs[1].init_b = ib;\n" ++
  "  size_t bs[2];\n" ++
  "  bs[0] = fiat_calibrate_bs(t, &cs[0], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  bs[1] = fiat_calibrate_bs(t, &cs[1], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  fiat_stats_t st[2];\n" ++
  "  fiat_measure_cryptopt(t, cs, 2, bs, 31, FIAT_MODE_TPUT, 0xfeedfaceULL, st, sink);\n" ++
  "  double k = (t->tsc_per_core_cycle > 0.0) ? t->tsc_per_core_cycle : 1.0;\n" ++
  "  printf(\"BENCH %s lq_core=%.2f fc_core=%.2f ratio=%.3fx\\n\",\n" ++
  "    label, st[0].median_cycles / k, st[1].median_cycles / k,\n" ++
  "    st[0].median_cycles / st[1].median_cycles);\n}\n" ++
  "static void bench_sel(const fiat_timer_t* t, sel4_fn lq_s, sel4_fn fc_s,\n" ++
  "    const uint64_t ia[4], const uint64_t ib[4], volatile uint64_t* sink) {\n" ++
  "  sel_ctx_t c0, c1;\n" ++
  "  c0.fn = lq_s; c0.cond = 1; memcpy(c0.a, ia, 32); memcpy(c0.b, ib, 32);\n" ++
  "  c1.fn = fc_s; c1.cond = 1; memcpy(c1.a, ia, 32); memcpy(c1.b, ib, 32);\n" ++
  "  fiat_cand_t cs[2]; memset(cs, 0, sizeof(cs));\n" ++
  "  cs[0].name = \"leanqbe\"; cs[0].arity = FIAT_ARITY_CUSTOM;\n" ++
  "  cs[0].custom_tput = sel_batch; cs[0].custom_ctx = &c0;\n" ++
  "  cs[1].name = \"fiat-c\"; cs[1].arity = FIAT_ARITY_CUSTOM;\n" ++
  "  cs[1].custom_tput = sel_batch; cs[1].custom_ctx = &c1;\n" ++
  "  size_t bs[2];\n" ++
  "  bs[0] = fiat_calibrate_bs(t, &cs[0], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  bs[1] = fiat_calibrate_bs(t, &cs[1], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  fiat_stats_t st[2];\n" ++
  "  fiat_measure_cryptopt(t, cs, 2, bs, 31, FIAT_MODE_TPUT, 0xfeedfaceULL, st, sink);\n" ++
  "  double k = (t->tsc_per_core_cycle > 0.0) ? t->tsc_per_core_cycle : 1.0;\n" ++
  "  printf(\"BENCH p256_addsub:selectznz lq_core=%.2f fc_core=%.2f ratio=%.3fx\\n\",\n" ++
  "    st[0].median_cycles / k, st[1].median_cycles / k,\n" ++
  "    st[0].median_cycles / st[1].median_cycles);\n}\n\n"

private structure ImgOffs where
  fMul : Nat
  fSqr : Nat
  fAdd : Nat
  fSub : Nat
  fMulL : Nat
  pAdd : Nat
  pSub : Nat
  pOpp : Nat
  pSel : Nat
  pAddL : Nat
  pSelL : Nat
  wP384Mul : Nat
  wP384Add : Nat
  wP384Sub : Nat
  wC448Mul : Nat
  wC448Add : Nat
  wC448Sub : Nat
  wP384MulL : Nat
  wC448MulL : Nat

private def mkHarnessC (fe64Text p256Text wideText : ByteArray) (o : ImgOffs) : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <sys/mman.h>\n#include \"measure.h\"\n\n" ++
  "typedef unsigned __int128 u128;\n\n" ++
  bytesToHexArrayC "FE64_X64_TEXT" fe64Text ++ "\n" ++
  bytesToHexArrayC "P256AS_X64_TEXT" p256Text ++ "\n" ++
  bytesToHexArrayC "P384C448_X64_TEXT" wideText ++ "\n" ++
  refMathC ++ harnessHelpersC ++
  "int main(void) {\n" ++
  "  uint8_t* pf = (uint8_t*)mmap_rx(FE64_X64_TEXT, sizeof(FE64_X64_TEXT));\n" ++
  "  uint8_t* pp = (uint8_t*)mmap_rx(P256AS_X64_TEXT, sizeof(P256AS_X64_TEXT));\n" ++
  "  uint8_t* pw = (uint8_t*)mmap_rx(P384C448_X64_TEXT, sizeof(P384C448_X64_TEXT));\n" ++
  s!"  fiat_bin_fn lq_fe64_mul = (fiat_bin_fn)(pf + {o.fMul});\n" ++
  s!"  fiat_un_fn  lq_fe64_sqr = (fiat_un_fn)(pf + {o.fSqr});\n" ++
  s!"  fiat_bin_fn lq_fe64_add = (fiat_bin_fn)(pf + {o.fAdd});\n" ++
  s!"  fiat_bin_fn lq_fe64_sub = (fiat_bin_fn)(pf + {o.fSub});\n" ++
  s!"  limbs_bin_fn lq_fe64_mulL = (limbs_bin_fn)(pf + {o.fMulL});\n" ++
  s!"  fiat_bin_fn lq_p256_add = (fiat_bin_fn)(pp + {o.pAdd});\n" ++
  s!"  fiat_bin_fn lq_p256_sub = (fiat_bin_fn)(pp + {o.pSub});\n" ++
  s!"  fiat_un_fn  lq_p256_opp = (fiat_un_fn)(pp + {o.pOpp});\n" ++
  s!"  sel4_fn     lq_p256_sel = (sel4_fn)(pp + {o.pSel});\n" ++
  s!"  limbs_bin_fn lq_p256_addL = (limbs_bin_fn)(pp + {o.pAddL});\n" ++
  s!"  limbs_sel_fn lq_p256_selL = (limbs_sel_fn)(pp + {o.pSelL});\n" ++
  s!"  fiat_bin_fn lq_p384_mul = (fiat_bin_fn)(pw + {o.wP384Mul});\n" ++
  s!"  fiat_bin_fn lq_p384_add = (fiat_bin_fn)(pw + {o.wP384Add});\n" ++
  s!"  fiat_bin_fn lq_p384_sub = (fiat_bin_fn)(pw + {o.wP384Sub});\n" ++
  s!"  fiat_bin_fn lq_c448_mul = (fiat_bin_fn)(pw + {o.wC448Mul});\n" ++
  s!"  fiat_bin_fn lq_c448_add = (fiat_bin_fn)(pw + {o.wC448Add});\n" ++
  s!"  fiat_bin_fn lq_c448_sub = (fiat_bin_fn)(pw + {o.wC448Sub});\n" ++
  s!"  limbs_bin_fn lq_p384_mulL = (limbs_bin_fn)(pw + {o.wP384MulL});\n" ++
  s!"  limbs_bin_fn lq_c448_mulL = (limbs_bin_fn)(pw + {o.wC448MulL});\n" ++
  "  /* 1. SysV ABI probes on all 14 core kernels */\n" ++
  "  uint64_t a8[8]={1,2,3,4,5,6,7,8}, b8[8]={9,10,11,12,13,14,15,16}, o8[8];\n" ++
  "  if (fiat_abi_probe_bin(lq_fe64_mul, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_un(lq_fe64_sqr, o8, a8) ||\n" ++
  "      fiat_abi_probe_bin(lq_fe64_add, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_fe64_sub, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_p256_add, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_p256_sub, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_un(lq_p256_opp, o8, a8) ||\n" ++
  "      probe_abi_sel4(lq_p256_sel, o8, 1, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_p384_mul, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_p384_add, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_p384_sub, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_c448_mul, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_c448_add, o8, a8, b8) ||\n" ++
  "      fiat_abi_probe_bin(lq_c448_sub, o8, a8, b8)) {\n" ++
  "    fprintf(stderr, \"ABI_PROBE_FAIL\\n\"); return 2;\n  }\n" ++
  "  /* 2. 65536 (2^16) PRNG + edge + all-4-aliasing limb-exact parity tests */\n" ++
  "  uint64_t rng = 0x25519256384448ULL;\n" ++
  "  const uint64_t M57 = (1ULL << 57) - 1ULL;\n" ++
  "  for (int it = 0; it < 65536; it++) {\n" ++
  "    uint64_t fa[4], fb[4], fg[4], fr[4], fal[4], fbl[4];\n" ++
  "    for (int i = 0; i < 4; i++) {\n" ++
  "      fa[i] = (it==0)?0 : (it==1)?~0ULL : (it==2)?(i==0?~18ULL:~0ULL) : sm64(&rng);\n" ++
  "      fb[i] = (it==0)?0 : (it==1)?~0ULL : (it==2)?~0ULL : sm64(&rng);\n" ++
  "    }\n" ++
  "    lq_fe64_mul(fg, fa, fb); ref_fe64_mul(fr, fa, fb);\n" ++
  "    if (memcmp(fg, fr, 32)) return 3;\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(fal, fa, 32); lq_fe64_mul(fal, fal, fb); if (memcmp(fal, fr, 32)) return 4;\n" ++
  "      memcpy(fbl, fb, 32); lq_fe64_mul(fbl, fa, fbl); if (memcmp(fbl, fr, 32)) return 5;\n" ++
  "      memcpy(fal, fa, 32); lq_fe64_mul(fal, fal, fal); ref_fe64_mul(fr, fa, fa);\n" ++
  "      if (memcmp(fal, fr, 32)) return 6;\n" ++
  "    }\n" ++
  "    lq_fe64_sqr(fg, fa); ref_fe64_sqr(fr, fa); if (memcmp(fg, fr, 32)) return 7;\n" ++
  "    lq_fe64_add(fg, fa, fb); ref_fe64_add(fr, fa, fb); if (memcmp(fg, fr, 32)) return 8;\n" ++
  "    lq_fe64_sub(fg, fa, fb); ref_fe64_sub(fr, fa, fb); if (memcmp(fg, fr, 32)) return 9;\n" ++
  "    uint64_t pa[4], pb[4], pg[4], pr[4], pal[4];\n" ++
  "    if (it == 0) { memset(pa, 0, 32); memset(pb, 0, 32); }\n" ++
  "    else if (it == 1) {\n" ++
  "      memcpy(pa, P256, 32); pa[0]--; memcpy(pb, P256, 32); pb[0]--;\n" ++
  "    } else { rand_lt_p(4, pa, P256, &rng); rand_lt_p(4, pb, P256, &rng); }\n" ++
  "    lq_p256_add(pg, pa, pb); ref_p256_add(pr, pa, pb); if (memcmp(pg, pr, 32)) return 10;\n" ++
  "    lq_p256_sub(pg, pa, pb); ref_p256_sub(pr, pa, pb); if (memcmp(pg, pr, 32)) return 11;\n" ++
  "    lq_p256_opp(pg, pa); ref_p256_opp(pr, pa); if (memcmp(pg, pr, 32)) return 12;\n" ++
  "    uint64_t cond = (it & 1) ? sm64(&rng) : 0ULL;\n" ++
  "    lq_p256_sel(pg, cond, pa, pb); ref_p256_selectznz(pr, cond, pa, pb);\n" ++
  "    if (memcmp(pg, pr, 32)) return 13;\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(pal, pa, 32); lq_p256_add(pal, pal, pb); ref_p256_add(pr, pa, pb);\n" ++
  "      if (memcmp(pal, pr, 32)) return 14;\n" ++
  "      memcpy(pal, pa, 32); lq_p256_sel(pal, cond, pal, pb);\n" ++
  "      ref_p256_selectznz(pr, cond, pa, pb); if (memcmp(pal, pr, 32)) return 15;\n" ++
  "    }\n" ++
  "    uint64_t q3a[6], q3b[6], q3g[6], q3r[6], q3l[6];\n" ++
  "    if (it == 0) { memset(q3a, 0, 48); memset(q3b, 0, 48); }\n" ++
  "    else if (it == 1) {\n" ++
  "      memcpy(q3a, P384, 48); q3a[0]--; memcpy(q3b, P384, 48); q3b[0]--;\n" ++
  "    } else { rand_lt_p(6, q3a, P384, &rng); rand_lt_p(6, q3b, P384, &rng); }\n" ++
  "    lq_p384_mul(q3g, q3a, q3b); ref_p384_mul(q3r, q3a, q3b);\n" ++
  "    if (memcmp(q3g, q3r, 48)) return 16;\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(q3l, q3a, 48); lq_p384_mul(q3l, q3l, q3b);\n" ++
  "      if (memcmp(q3l, q3r, 48)) return 17;\n" ++
  "      memcpy(q3l, q3b, 48); lq_p384_mul(q3l, q3a, q3l);\n" ++
  "      if (memcmp(q3l, q3r, 48)) return 18;\n" ++
  "      memcpy(q3l, q3a, 48); lq_p384_mul(q3l, q3l, q3l); ref_p384_mul(q3r, q3a, q3a);\n" ++
  "      if (memcmp(q3l, q3r, 48)) return 19;\n" ++
  "    }\n" ++
  "    lq_p384_add(q3g, q3a, q3b); ref_p384_add(q3r, q3a, q3b);\n" ++
  "    if (memcmp(q3g, q3r, 48)) return 20;\n" ++
  "    lq_p384_sub(q3g, q3a, q3b); ref_p384_sub(q3r, q3a, q3b);\n" ++
  "    if (memcmp(q3g, q3r, 48)) return 21;\n" ++
  "    uint64_t c4a[8], c4b[8], c4g[8], c4r[8], c4l[8];\n" ++
  "    for (int i = 0; i < 8; i++) {\n" ++
  "      c4a[i] = (it==0)?0 : (it==1)?M57 : (sm64(&rng) & M57);\n" ++
  "      c4b[i] = (it==0)?0 : (it==1)?M57 : (sm64(&rng) & M57);\n" ++
  "    }\n" ++
  "    lq_c448_mul(c4g, c4a, c4b); ref_c448_mul(c4r, c4a, c4b);\n" ++
  "    if (memcmp(c4g, c4r, 64)) return 22;\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(c4l, c4a, 64); lq_c448_mul(c4l, c4l, c4b);\n" ++
  "      if (memcmp(c4l, c4r, 64)) return 23;\n" ++
  "      memcpy(c4l, c4b, 64); lq_c448_mul(c4l, c4a, c4l);\n" ++
  "      if (memcmp(c4l, c4r, 64)) return 24;\n" ++
  "      memcpy(c4l, c4a, 64); lq_c448_mul(c4l, c4l, c4l); ref_c448_mul(c4r, c4a, c4a);\n" ++
  "      if (memcmp(c4l, c4r, 64)) return 25;\n" ++
  "    }\n" ++
  "    lq_c448_add(c4g, c4a, c4b); ref_c448_add(c4r, c4a, c4b);\n" ++
  "    if (memcmp(c4g, c4r, 64)) return 26;\n" ++
  "    lq_c448_sub(c4g, c4a, c4b); ref_c448_sub(c4r, c4a, c4b);\n" ++
  "    if (memcmp(c4g, c4r, 64)) return 27;\n" ++
  "  }\n" ++
  "  /* 3. Wrapper *_limbs accept/reject checks */\n" ++
  "  uint64_t cond1 = 1, bad448[8] = {M57 + 1, 0,0,0,0,0,0,0};\n" ++
  "  if (lq_fe64_mulL(o8, a8, 32, b8, 32) != 1 || lq_fe64_mulL(o8, a8, 31, b8, 32) != 0 ||\n" ++
  "      lq_p256_addL(o8, a8, 32, b8, 32) != 1 || lq_p256_addL(o8, P256, 32, b8, 32) != 0 ||\n" ++
  "      lq_p256_selL(o8, &cond1, a8, 32, b8, 32) != 1 ||\n" ++
  "      lq_p256_selL(o8, &cond1, a8, 31, b8, 32) != 0 ||\n" ++
  "      lq_p384_mulL(o8, a8, 48, b8, 48) != 1 || lq_p384_mulL(o8, P384, 48, b8, 48) != 0 ||\n" ++
  "      lq_c448_mulL(o8, a8, 64, b8, 64) != 1 ||\n" ++
  "      lq_c448_mulL(o8, bad448, 64, b8, 64) != 0) {\n" ++
  "    fprintf(stderr, \"WRAPPER_CHECK_FAIL\\n\"); return 28;\n  }\n" ++
  "  printf(\"PARITY_65536_OK abi=OK aliasing=OK wrappers=OK\\n\");\n" ++
  "  /* 4. Pinned serialized rdtsc 31-batch CryptOpt benchmark */\n" ++
  "  (void)fiat_pin_cpu(0); fiat_warmup_cpu(50.0);\n" ++
  "  fiat_timer_t timer; fiat_timer_init(&timer); volatile uint64_t sink = 0;\n" ++
  "  uint64_t s8a[8] = {0x123456789abcdeULL, 0x23456789abcdefULL, 0x3456789abcdef0ULL,\n" ++
  "    0x456789abcdef01ULL, 0x56789abcdef012ULL, 0x6789abcdef0123ULL,\n" ++
  "    0x789abcdef01234ULL, 0x89abcdef012345ULL};\n" ++
  "  uint64_t s8b[8] = {0x9abcdef0123456ULL, 0xabcdef01234567ULL, 0xbcdef012345678ULL,\n" ++
  "    0xcdef0123456789ULL, 0xdef0123456789aULL, 0xef0123456789abULL,\n" ++
  "    0xf0123456789abcULL, 0x0123456789abcdULL};\n" ++
  "  bench_pair(&timer, \"curve25519_fe64:mul\", FIAT_ARITY_BINARY, lq_fe64_mul, NULL,\n" ++
  "    ref_fe64_mul, NULL, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve25519_fe64:sqr\", FIAT_ARITY_UNARY, NULL, lq_fe64_sqr,\n" ++
  "    NULL, ref_fe64_sqr, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve25519_fe64:add\", FIAT_ARITY_BINARY, lq_fe64_add, NULL,\n" ++
  "    ref_fe64_add, NULL, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve25519_fe64:sub\", FIAT_ARITY_BINARY, lq_fe64_sub, NULL,\n" ++
  "    ref_fe64_sub, NULL, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p256_addsub:add\", FIAT_ARITY_BINARY, lq_p256_add, NULL,\n" ++
  "    ref_p256_add, NULL, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p256_addsub:sub\", FIAT_ARITY_BINARY, lq_p256_sub, NULL,\n" ++
  "    ref_p256_sub, NULL, 4, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p256_addsub:opp\", FIAT_ARITY_UNARY, NULL, lq_p256_opp,\n" ++
  "    NULL, ref_p256_opp, 4, s8a, s8b, &sink);\n" ++
  "  bench_sel(&timer, lq_p256_sel, ref_p256_selectznz, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p384_sat:mul\", FIAT_ARITY_BINARY, lq_p384_mul, NULL,\n" ++
  "    ref_p384_mul, NULL, 6, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p384_sat:add\", FIAT_ARITY_BINARY, lq_p384_add, NULL,\n" ++
  "    ref_p384_add, NULL, 6, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"p384_sat:sub\", FIAT_ARITY_BINARY, lq_p384_sub, NULL,\n" ++
  "    ref_p384_sub, NULL, 6, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve448_8x56:mul\", FIAT_ARITY_BINARY, lq_c448_mul, NULL,\n" ++
  "    ref_c448_mul, NULL, 8, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve448_8x56:add\", FIAT_ARITY_BINARY, lq_c448_add, NULL,\n" ++
  "    ref_c448_add, NULL, 8, s8a, s8b, &sink);\n" ++
  "  bench_pair(&timer, \"curve448_8x56:sub\", FIAT_ARITY_BINARY, lq_c448_sub, NULL,\n" ++
  "    ref_c448_sub, NULL, 8, s8a, s8b, &sink);\n" ++
  "  printf(\"BENCH_DONE sink=%llu tsc_per_core=%.4f\\n\",\n" ++
  "    (unsigned long long)sink, timer.tsc_per_core_cycle);\n" ++
  "  fiat_timer_close(&timer);\n" ++
  "  return 0;\n}\n"

private def pickCC : IO String := do
  let envCc ← IO.getEnv "CC"
  let cands := match envCc with
    | some c => #[c, "clang", "cc", "gcc"]
    | none => #["clang", "cc", "gcc"]
  for c in cands do
    let r ← try
      let o ← IO.Process.output { cmd := c, args := #["--version"] }
      pure (o.exitCode == 0)
    catch _ => pure false
    if r then return c
  throw <| IO.userError "no C compiler found"

private def reqEntry (img : CodeImage) (sym : String) : IO Nat := do
  match img.entry? sym with
  | some off => pure off
  | none => throw <| IO.userError s!"missing symbol {sym}"

end

open LeanQbeTest.T.Common.StrUtil (runCmdIO)

#eval show IO Unit from do
  let x64F := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe64.fe64CodeImage
  let armF := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe64.fe64CodeImage
  let x64P := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage
  let armP := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256AddSub.p256AddSubCodeImage
  let x64W := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage
  let armW := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP384C448.p384C448CodeImage
  let o : ImgOffs := {
    fMul := ← reqEntry x64F "fe64_mul"
    fSqr := ← reqEntry x64F "fe64_sqr"
    fAdd := ← reqEntry x64F "fe64_add"
    fSub := ← reqEntry x64F "fe64_sub"
    fMulL := ← reqEntry x64F "fe64_mul_limbs"
    pAdd := ← reqEntry x64P "p256_add"
    pSub := ← reqEntry x64P "p256_sub"
    pOpp := ← reqEntry x64P "p256_opp"
    pSel := ← reqEntry x64P "p256_selectznz"
    pAddL := ← reqEntry x64P "p256_add_limbs"
    pSelL := ← reqEntry x64P "p256_selectznz_limbs"
    wP384Mul := ← reqEntry x64W "p384_mul"
    wP384Add := ← reqEntry x64W "p384_add"
    wP384Sub := ← reqEntry x64W "p384_sub"
    wC448Mul := ← reqEntry x64W "c448_mul"
    wC448Add := ← reqEntry x64W "c448_add"
    wC448Sub := ← reqEntry x64W "c448_sub"
    wP384MulL := ← reqEntry x64W "p384_mul_limbs"
    wC448MulL := ← reqEntry x64W "c448_mul_limbs"
  }
  for s in ["fe64_mul", "fe64_sqr", "fe64_add", "fe64_sub",
      "fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"] do
    let _ ← reqEntry armF s
  for s in ["p256_add", "p256_sub", "p256_opp", "p256_selectznz",
      "p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"] do
    let _ ← reqEntry armP s
  for s in ["p384_mul", "p384_add", "p384_sub", "c448_mul", "c448_add", "c448_sub",
      "p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
      "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"] do
    let _ ← reqEntry armW s
  IO.println <| s!"[Dual-Arch Images] fe64: x64={x64F.text.size}B arm64={armF.text.size}B | " ++
    s!"p256AS: x64={x64P.text.size}B arm64={armP.text.size}B | " ++
    s!"p384c448: x64={x64W.text.size}B arm64={armW.text.size}B"
  let cc ← pickCC
  let src := mkHarnessC x64F.text x64P.text x64W.text o
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/fc2b_wire_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "harness.c"
    let exe := dir / "harness"
    IO.FS.writeFile cFile src
    let _ ← runCmdIO cc #[
      "-std=c11", "-O3", "-march=native", "-I", "bench/fiat",
      cFile.toString, "-lm", "-o", exe.toString
    ]
    let out ← runCmdIO exe.toString #[]
    unless (out.splitOn "PARITY_65536_OK").length > 1 do
      throw <| IO.userError s!"parity failed:\n{out}"
    IO.println out.trimAscii.toString
  finally
    IO.FS.removeDirAll dir

end LeanQbeTest.T.FiatCrypto.SatCurvesNativeTest
