/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Frontend.Bare.Vm.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.Realize
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Frontend.Bare.Vm.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realization for Universal `BareVM` (`BareVmArm64Test`)

Kept separate from `BareVmTest.lean` (x86-64) because `Kraken.X64.Syntax` and
`Kraken.AArch64.Syntax` are mutually exclusive in a single Lean module.
M6-isolated leaf test (`0` public imports, `0` x86-64 imports, `<= std3`, `0` sorry):
* `bareVmArm64Cert`: verified AArch64 `LinkedCert` for all 31 C0 functions of `bareVmFlatMod`
* `bareVmArm64Img`: kernel-validated `Nat`-literal AArch64 machine-code image exporting
  `["bare_validate_exact", "bare_decode_tape", "bare_encode_tape"]`
* `bareVmArm64Real : Realization Arm64.Native.byteSem bareVmUnit` (`abiClean = true`,
  `noLitAddrProg = true`) + `#assert_std3` audits
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BareVmArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Frontend.Bare.Vm
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

private def bareVmExports : List Sym :=
  ["bare_validate_exact", "bare_decode_tape", "bare_encode_tape"]

private meta def bareVmArm64Hints : List armIsa.Hints :=
  bareVmFlatFns.map fun f =>
    let ef := earlyOptFlat f
    let (mf, cd) := midStageSynthesizeCrossFlat {} armLegalTarget true ef
      (midStagePreCrossFlat {} armLegalTarget ef)
    { spillHintsFn armIsa mf.toFn with crossData := cd }

open scoped LeanQbe.T in
linked_seg_cert! bareVmArm64Cert
  armTarget armLayout armLegalTarget armLabelClean bareVmFlatMod
  (hints := bareVmArm64Hints) (chunkSize := 4) (staged := true) (compile := false)

private theorem bareVmArm64Code_unique : ∀ (i j : Nat) (l : String),
    bareVmArm64Cert.code[i]? = some (.label l) →
    bareVmArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts bareVmArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    bareVmArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check bareVmArm64Img := bareVmArm64Cert.code
  exports ["bare_validate_exact", "bare_decode_tape", "bare_encode_tape"]
  unique bareVmArm64Code_unique

theorem bareVm_arm64_abiClean : abiClean bareVmArm64Cert.code = true := by
  t_kernel_rfl

theorem bareVm_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + bareVmArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf bareVmArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def bareVmArm64RealRaw : Realization byteSem bareVmUnit :=
  realizeLinked bareVmUnit bareVmArm64Cert (by decide)
    bareVmArm64Img.image bareVmExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat bareVmArm64Img.core))
    (imageHostOf bareVmArm64Img.core) bareVmArm64Img.hosts
    bareVm_arm64_abiClean bareVm_arm64_noLitAddr

theorem bareVmArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ bareVmExports →
      QbeCallSpec bareVmUnit fn abi dom post →
      bareVmArm64Img.image.Spec byteSem dom fn abi post :=
  bareVmArm64RealRaw.lift

def bareVmArm64Real : Realization byteSem bareVmUnit :=
  Realization.mk bareVmArm64Img.image bareVmExports bareVmArm64Real_lift

theorem bareVm_arm64_validateExact_spec (workLen : Nat := 16384) :
    bareVmArm64Img.image.Spec byteSem (bareValidateExactDom workLen)
      "bare_validate_exact" (bareValidateExactAbi workLen) (bareValidateExactPost workLen) :=
  bareVmReal_validateExact_spec bareVmArm64Real List.mem_cons_self workLen

theorem bareVm_arm64_validateExact_consistent :
    ¬ QbeCallSpec bareVmUnit "bare_validate_exact" (bareValidateExactAbi 16384)
        (bareValidateExactDom 16384) (fun _ _ => False) :=
  bareVmReal_validateExact_consistent bareVmArm64Real List.mem_cons_self 16384 (by decide)

theorem bareVm_arm64_decodeTape_spec (workLen : Nat := 16384) :
    bareVmArm64Img.image.Spec byteSem (bareDecodeTapeDom workLen)
      "bare_decode_tape" (bareDecodeTapeAbi workLen) (bareDecodeTapePost workLen) :=
  bareVmReal_decodeTape_spec bareVmArm64Real (List.mem_cons_of_mem _ List.mem_cons_self) workLen

theorem bareVm_arm64_encodeTape_spec (outCap : Nat := 16384) :
    bareVmArm64Img.image.Spec byteSem (bareEncodeTapeDom outCap)
      "bare_encode_tape" (bareEncodeTapeAbi outCap) (bareEncodeTapePost outCap) :=
  bareVmReal_encodeTape_spec bareVmArm64Real
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) outCap

#assert_std3 bareVm_arm64_abiClean
#assert_std3 bareVm_arm64_noLitAddr
#assert_std3 bareVmArm64Real
#assert_std3 bareVm_arm64_validateExact_spec
#assert_std3 bareVm_arm64_validateExact_consistent
#assert_std3 bareVm_arm64_decodeTape_spec
#assert_std3 bareVm_arm64_encodeTape_spec

end LeanQbeTest.T.BareVmArm64Test
