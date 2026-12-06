module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization of Curve25519 Limb Kernels (`NativeCurve25519Limbs`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `curve25519Cert`: verified x86-64 compiler certificate for all `6` functions of
  `curve25519Unit.mod` (`mul4x4`, `addMod25519`, `subMod25519`, and their three `*_limbs` entries).
- `curve25519Img`: kernel-validated `Nat`-literal image exporting all three entry points
  (`["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]`) inside **one** `mmap`ped image.
- `curve25519Real : Realization byteSem curve25519Unit`: single closed host-free realization
  serving `mul4x4Proc`, `addMod25519Proc`, and `subMod25519Proc` (`abiClean` checked).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open scoped LeanQbe.T in
linked_seg_cert! curve25519Cert
  x64Target x64Layout x64LegalTarget x64LabelClean curve25519Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image curve25519Img := curve25519Cert.code
  exports ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]

public theorem curve25519_abiClean : abiClean curve25519Cert.code = true := by
  t_kernel_rfl

public theorem curve25519_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + curve25519Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (curve25519Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck curve25519Img.check base).prog = true
  rw [(checkImage_loaded curve25519Img.check base hfit).1]
  t_kernel_rfl

/-- Closed host-free x86-64 realization of `curve25519Unit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction), shared across all three Curve25519 entries. -/
@[expose, native_realization] public noncomputable def curve25519Real :
    Realization byteSem curve25519Unit :=
  realizeLinked curve25519Unit curve25519Cert (by decide)
    curve25519Img ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"]
    (ImageOk.of_checkValidNat curve25519Img.valid)
    curve25519Img.hostOf curve25519Img.loaded curve25519_abiClean curve25519_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` for `mul4x4_limbs` on the shared image. -/
public theorem mul4x4_x64_spec :
    curve25519Img.Spec byteSem (curve25519Dom 64) "mul4x4_limbs"
      (curve25519Abi 64) mul4x4Post :=
  curve25519Real.lift (by decide) mul4x4_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `addMod25519_limbs` on the shared image. -/
public theorem addMod25519_x64_spec :
    curve25519Img.Spec byteSem (curve25519Dom 32) "addMod25519_limbs"
      (curve25519Abi 32) addMod25519Post :=
  curve25519Real.lift (by decide) addMod25519_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `subMod25519_limbs` on the shared image. -/
public theorem subMod25519_x64_spec :
    curve25519Img.Spec byteSem (curve25519Dom 32) "subMod25519_limbs"
      (curve25519Abi 32) subMod25519Post :=
  curve25519Real.lift (by decide) subMod25519_callSpec

/-- Consistency of `mul4x4_limbs` on any `32`-byte inputs. -/
public theorem mul4x4_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "mul4x4_limbs" (curve25519Abi 64) (curve25519Dom 64)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := mul4x4Proc) (by decide)
    (curve25519Dom_sized32 64 a b (by decide))

/-- Consistency of `addMod25519_limbs` on any `32`-byte inputs. -/
public theorem addMod25519_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "addMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := addMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Consistency of `subMod25519_limbs` on any `32`-byte inputs. -/
public theorem subMod25519_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec curve25519Unit "subMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
        (fun _ _ => False) :=
  curve25519Real.consistent (P := subMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `mul4x4Post`. -/
public theorem mul4x4_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.Returns byteSem "mul4x4_limbs" (curve25519Abi 64) ins obs ∧
      mul4x4Proc.Returns ins obs ∧ mul4x4Post ins obs :=
  curve25519Real.exists_returns (P := mul4x4Proc) (by decide)
    (curve25519Dom_sized32 64 a b (by decide))

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `addMod25519Post`. -/
public theorem addMod25519_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.Returns byteSem "addMod25519_limbs" (curve25519Abi 32) ins obs ∧
      addMod25519Proc.Returns ins obs ∧ addMod25519Post ins obs :=
  curve25519Real.exists_returns (P := addMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

/-- Totality on x86-64: every `(a, b)` has a `byteSem` observation satisfying `subMod25519Post`. -/
public theorem subMod25519_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, curve25519Img.Returns byteSem "subMod25519_limbs" (curve25519Abi 32) ins obs ∧
      subMod25519Proc.Returns ins obs ∧ subMod25519Post ins obs :=
  curve25519Real.exists_returns (P := subMod25519Proc) (by decide)
    (curve25519Dom_sized32 32 a b (by decide))

end LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
