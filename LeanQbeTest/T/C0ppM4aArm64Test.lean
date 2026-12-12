/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.C0ppM4aDualCommon
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.C0ppM4aDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `C0PP-M4a` (`C0ppM4aArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, all private imports per M6,
`<= std3`, `0` `@[extern]`):
1. Certifies AAPCS64 AArch64 machine code for `m4aGrowableMod` (`6` fns) and `m4aLeanNatMod`
   (`6` fns) from `C0ppM4aDualCommon`.
2. Builds closed, zero-hypothesis AAPCS64 AArch64 `arm64_image_check` + `Realization
   Arm64.Native.byteSem` and proves `end_to_end`, `consistent`, `exists_run` plus `#assert_std3`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0ppM4aArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.C0ppM4aDualCommon

-- Architecture-isolation guard: 0 X64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "C0ppM4aArm64Test leaked X64 imports: {x64.toList}"

#guard m4aGrowableMod.fns.length == 6
#guard m4aGrowableMod.checkAcyclic == true
#guard m4aLeanNatMod.fns.length == 6
#guard m4aLeanNatMod.checkAcyclic == true

open scoped LeanQbe.T in
linked_seg_cert! m4aGrowableArm64Cert
  armTarget armLayout armLegalTarget armLabelClean m4aGrowableMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! m4aLeanNatArm64Cert
  armTarget armLayout armLegalTarget armLabelClean m4aLeanNatMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check m4aGrowableArm64Img := (LeanQbe.T.LinkedCert.code m4aGrowableArm64Cert)
  exports ["m4a_growable_rc_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check m4aLeanNatArm64Img := (LeanQbe.T.LinkedCert.code m4aLeanNatArm64Cert)
  exports ["m4a_leannat_sb_native"]

theorem m4aGrowableArm64_abiClean : abiClean m4aGrowableArm64Cert.code = true := by
  t_kernel_rfl

theorem m4aLeanNatArm64_abiClean : abiClean m4aLeanNatArm64Cert.code = true := by
  t_kernel_rfl

private theorem m4aGrowableArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + m4aGrowableArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf m4aGrowableArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem m4aLeanNatArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + m4aLeanNatArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf m4aLeanNatArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `Growable` + `RC`. -/
private noncomputable def m4aGrowableArm64Real : Realization byteSem m4aGrowableUnit :=
  realizeLinked m4aGrowableUnit m4aGrowableArm64Cert (by decide) m4aGrowableArm64Img.image
    m4aGrowableExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat m4aGrowableArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf m4aGrowableArm64Img.core)
    m4aGrowableArm64Img.hosts m4aGrowableArm64_abiClean m4aGrowableArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LeanNat` + `SizedBytes`. -/
private noncomputable def m4aLeanNatArm64Real : Realization byteSem m4aLeanNatUnit :=
  realizeLinked m4aLeanNatUnit m4aLeanNatArm64Cert (by decide) m4aLeanNatArm64Img.image
    m4aLeanNatExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat m4aLeanNatArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf m4aLeanNatArm64Img.core)
    m4aLeanNatArm64Img.hosts m4aLeanNatArm64_abiClean m4aLeanNatArm64_noLitAddr

theorem growable_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : growableDom ins = true)
    (r : m4aGrowableArm64Img.image.Returns byteSem "m4a_growable_rc_native" growableAbi ins obs) :
    obs.rc = 0x40100#64 :=
  growable_end_to_end_of m4aGrowableArm64Real List.mem_cons_self hdom r

theorem growable_arm64_consistent :
    ¬ QbeCallSpec m4aGrowableUnit "m4a_growable_rc_native" growableAbi growableDom
        (fun _ _ => False) :=
  growable_consistent_of m4aGrowableArm64Real List.mem_cons_self

theorem growable_arm64_exists_run :
    ∃ obs, m4aGrowableArm64Img.image.Returns byteSem "m4a_growable_rc_native" growableAbi #[] obs ∧
      obs.rc = 0x40100#64 :=
  growable_exists_run_of m4aGrowableArm64Real List.mem_cons_self

theorem leannat_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : leanNatDom ins = true)
    (r : m4aLeanNatArm64Img.image.Returns byteSem "m4a_leannat_sb_native" leanNatAbi ins obs) :
    obs.rc = 0x30001#64 :=
  leannat_end_to_end_of m4aLeanNatArm64Real List.mem_cons_self hdom r

theorem leannat_arm64_consistent :
    ¬ QbeCallSpec m4aLeanNatUnit "m4a_leannat_sb_native" leanNatAbi leanNatDom
        (fun _ _ => False) :=
  leannat_consistent_of m4aLeanNatArm64Real List.mem_cons_self

theorem leannat_arm64_exists_run :
    ∃ obs, m4aLeanNatArm64Img.image.Returns byteSem "m4a_leannat_sb_native" leanNatAbi #[] obs ∧
      obs.rc = 0x30001#64 :=
  leannat_exists_run_of m4aLeanNatArm64Real List.mem_cons_self

#assert_std3 m4aGrowableMod_moduleOk
#assert_std3 m4aLeanNatMod_moduleOk
#assert_std3 growable_callSpec
#assert_std3 leanNat_callSpec

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``m4aGrowableArm64_abiClean, ``m4aLeanNatArm64_abiClean
  , ``growable_arm64_end_to_end, ``growable_arm64_consistent, ``growable_arm64_exists_run
  , ``leannat_arm64_end_to_end, ``leannat_arm64_consistent, ``leannat_arm64_exists_run ]

end LeanQbeTest.T.C0ppM4aArm64Test
