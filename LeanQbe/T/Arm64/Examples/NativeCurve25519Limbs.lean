module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization of Curve25519 Limb Kernels (`NativeCurve25519Limbs`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `curve25519Cert`: verified AArch64 compiler certificate for all `6` functions of
  `curve25519Unit.mod` (`mul4x4`, `addMod25519`, `subMod25519`, and their three `*_limbs` entries).
- `curve25519Img`: kernel-validated `Nat`-literal image exporting all three entry points
  (`["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]`) inside **one** `mmap`ped image.
- `curve25519Real : Realization byteSem curve25519Unit`: single closed host-free realization
  serving `mul4x4Proc`, `addMod25519Proc`, and `subMod25519Proc` (`abiClean` checked).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

open scoped LeanQbe.T in
linked_seg_cert! curve25519Cert
  armTarget armLayout armLegalTarget armLabelClean curve25519Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check curve25519Img := curve25519Cert.code
  exports ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]

public theorem curve25519_abiClean : abiClean curve25519Cert.code = true := by
  t_kernel_rfl

public theorem curve25519_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + curve25519Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf curve25519Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

/-- Closed host-free AArch64 realization of `curve25519Unit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction), shared across all three Curve25519 entries. -/
@[expose, native_realization] public noncomputable def curve25519Real :
    Realization byteSem curve25519Unit :=
  realizeLinked curve25519Unit curve25519Cert (by decide)
    curve25519Img.image ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat curve25519Img.core))
    (imageHostOf curve25519Img.core) curve25519Img.hosts curve25519_abiClean curve25519_noLitAddr

/-- Closed host-free AArch64 `CodeImage.Spec` for `mul4x4_limbs` on the shared image. -/
public theorem mul4x4_arm64_spec :
    curve25519Img.image.Spec byteSem (curve25519Dom 64) "mul4x4_limbs"
      (curve25519Abi 64) mul4x4Post :=
  curve25519Real.lift (by decide) mul4x4_callSpec

/-- Closed host-free AArch64 `CodeImage.Spec` for `addMod25519_limbs` on the shared image. -/
public theorem addMod25519_arm64_spec :
    curve25519Img.image.Spec byteSem (curve25519Dom 32)
      "addMod25519_limbs" (curve25519Abi 32) addMod25519Post :=
  curve25519Real.lift (by decide) addMod25519_callSpec

/-- Closed host-free AArch64 `CodeImage.Spec` for `subMod25519_limbs` on the shared image. -/
public theorem subMod25519_arm64_spec :
    curve25519Img.image.Spec byteSem (curve25519Dom 32)
      "subMod25519_limbs" (curve25519Abi 32) subMod25519Post :=
  curve25519Real.lift (by decide) subMod25519_callSpec

/-- Consistency of `mul4x4_limbs` on any `32`-byte inputs. -/
public theorem mul4x4_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "mul4x4_limbs" (curve25519Abi 64) (curve25519Dom 64)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := mul4x4Proc) (by decide)
    (curve25519Dom_sized32 64 a b (by decide))

/-- Consistency of `addMod25519_limbs` on any `32`-byte inputs. -/
public theorem addMod25519_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "addMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := addMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Consistency of `subMod25519_limbs` on any `32`-byte inputs. -/
public theorem subMod25519_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "subMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := subMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Totality on AArch64: every `(a, b)` has a `byteSem` observation satisfying `mul4x4Post`. -/
public theorem mul4x4_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.image.Returns byteSem "mul4x4_limbs" (curve25519Abi 64) ins obs ∧
      mul4x4Proc.Returns ins obs ∧ mul4x4Post ins obs :=
  curve25519Real.exists_returns (P := mul4x4Proc) (by decide)
    (curve25519Dom_sized32 64 a b (by decide))

/-- Totality on AArch64: every `(a, b)` has a `byteSem` observation satisfying
`addMod25519Post`. -/
public theorem addMod25519_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.image.Returns byteSem "addMod25519_limbs" (curve25519Abi 32) ins obs ∧
      addMod25519Proc.Returns ins obs ∧ addMod25519Post ins obs :=
  curve25519Real.exists_returns (P := addMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Totality on AArch64: every `(a, b)` has a `byteSem` observation satisfying
`subMod25519Post`. -/
public theorem subMod25519_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.image.Returns byteSem "subMod25519_limbs" (curve25519Abi 32) ins obs ∧
      subMod25519Proc.Returns ins obs ∧ subMod25519Post ins obs :=
  curve25519Real.exists_returns (P := subMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

end LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
