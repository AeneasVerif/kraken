/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk2bCoreDualCommon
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
meta import LeanQbeTest.T.Lk2bCoreDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2b` (`Lk2bCoreArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies AAPCS64 AArch64 machine code for `lk2bDataNativeMod` (`16` fns) and
   `lk2bReplaceNativeMod` (`6` fns) from `Lk2bCoreDualCommon`.
2. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2bCoreArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Lk2bCoreDualCommon

-- Architecture-isolation guard: 0 x86-64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2bCoreArm64Test leaked Amd64 imports: {x64.toList}"

#guard lk2bDataNativeMod.fns.length == 16
#guard lk2bDataNativeMod.checkAcyclic == true
#guard lk2bReplaceNativeMod.fns.length == 6
#guard lk2bReplaceNativeMod.checkAcyclic == true

open scoped LeanQbe.T in
linked_seg_cert! lk2bDataArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2bDataNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2bReplaceArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2bReplaceNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2bDataArm64Img := lk2bDataArm64Cert.code
  exports ["lk2b_name_level_expr_data_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2bReplaceArm64Img := lk2bReplaceArm64Cert.code
  exports ["lk2b_replace_cache_native"]

theorem lk2bDataArm64_abiClean : abiClean lk2bDataArm64Cert.code = true := by t_kernel_rfl
theorem lk2bReplaceArm64_abiClean : abiClean lk2bReplaceArm64Cert.code = true := by
  t_kernel_rfl

private theorem lk2bDataArm64_noLitAddr (base : Int64)
    (_hfit : base.toUInt64.toNat + lk2bDataArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2bDataArm64Img.core base).prog = true := by
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2bReplaceArm64_noLitAddr (base : Int64)
    (_hfit : base.toUInt64.toNat + lk2bReplaceArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2bReplaceArm64Img.core base).prog = true := by
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2b` Name/Level/Expr Data. -/
private noncomputable def lk2bDataArm64Real : Realization byteSem lk2bDataUnit :=
  realizeLinked lk2bDataUnit lk2bDataArm64Cert (by decide) lk2bDataArm64Img.image
    lk2bDataExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2bDataArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2bDataArm64Img.core)
    lk2bDataArm64Img.hosts lk2bDataArm64_abiClean lk2bDataArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2b` 16-slot `replace_cache`. -/
private noncomputable def lk2bReplaceArm64Real : Realization byteSem lk2bReplaceUnit :=
  realizeLinked lk2bReplaceUnit lk2bReplaceArm64Cert (by decide) lk2bReplaceArm64Img.image
    lk2bReplaceExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2bReplaceArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2bReplaceArm64Img.core)
    lk2bReplaceArm64Img.hosts lk2bReplaceArm64_abiClean lk2bReplaceArm64_noLitAddr

theorem lk2b_data_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : dataDom ins = true)
    (r : lk2bDataArm64Img.image.Returns byteSem
      "lk2b_name_level_expr_data_native" dataAbi ins obs) :
    obs.rc = 0x202714008AD#64 :=
  lk2b_data_end_to_end_of lk2bDataArm64Real List.mem_cons_self hdom r

theorem lk2b_data_arm64_consistent :
    ¬ QbeCallSpec lk2bDataUnit "lk2b_name_level_expr_data_native" dataAbi dataDom
        (fun _ _ => False) :=
  lk2b_data_consistent_of lk2bDataArm64Real List.mem_cons_self

theorem lk2b_data_arm64_exists_run :
    ∃ obs, lk2bDataArm64Img.image.Returns byteSem
        "lk2b_name_level_expr_data_native" dataAbi #[] obs ∧
      obs.rc = 0x202714008AD#64 :=
  lk2b_data_exists_run_of lk2bDataArm64Real List.mem_cons_self

theorem lk2b_replace_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : replaceDom ins = true)
    (r : lk2bReplaceArm64Img.image.Returns byteSem "lk2b_replace_cache_native" replaceAbi ins obs) :
    obs.rc = 0x2001#64 :=
  lk2b_replace_end_to_end_of lk2bReplaceArm64Real List.mem_cons_self hdom r

theorem lk2b_replace_arm64_consistent :
    ¬ QbeCallSpec lk2bReplaceUnit "lk2b_replace_cache_native" replaceAbi replaceDom
        (fun _ _ => False) :=
  lk2b_replace_consistent_of lk2bReplaceArm64Real List.mem_cons_self

theorem lk2b_replace_arm64_exists_run :
    ∃ obs, lk2bReplaceArm64Img.image.Returns byteSem
        "lk2b_replace_cache_native" replaceAbi #[] obs ∧
      obs.rc = 0x2001#64 :=
  lk2b_replace_exists_run_of lk2bReplaceArm64Real List.mem_cons_self

#assert_std3 lk2bDataNativeMod_moduleOk
#assert_std3 lk2bReplaceNativeMod_moduleOk
#assert_std3 data_callSpec
#assert_std3 replace_callSpec

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lk2bDataArm64_abiClean, ``lk2bReplaceArm64_abiClean
  , ``lk2b_data_arm64_end_to_end, ``lk2b_data_arm64_consistent, ``lk2b_data_arm64_exists_run
  , ``lk2b_replace_arm64_end_to_end, ``lk2b_replace_arm64_consistent
  , ``lk2b_replace_arm64_exists_run ]

end LeanQbeTest.T.Lk2bCoreArm64Test
