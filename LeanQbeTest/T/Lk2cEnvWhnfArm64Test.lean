/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk2cEnvWhnfDualCommon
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
meta import LeanQbeTest.T.Lk2cEnvWhnfDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2c` (`Lk2cEnvWhnfArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies AAPCS64 AArch64 machine code for `lk2cDeclHintsNativeMod` (`15` fns) and
   `lk2cEnvWhnfNativeMod` (`15` fns) from `Lk2cEnvWhnfDualCommon`.
2. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2cEnvWhnfArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Lk2cEnvWhnfDualCommon

-- Architecture-isolation guard: 0 x86-64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2cEnvWhnfArm64Test leaked Amd64 imports: {x64.toList}"

#guard lk2cDeclHintsNativeMod.fns.length == 15
#guard lk2cDeclHintsNativeMod.checkAcyclic == true
#guard lk2cEnvWhnfNativeMod.fns.length == 15
#guard lk2cEnvWhnfNativeMod.checkAcyclic == true

open scoped LeanQbe.T in
linked_seg_cert! lk2cDeclHintsArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2cDeclHintsNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2cEnvWhnfArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2cEnvWhnfNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2cDeclHintsArm64Img := (LeanQbe.T.LinkedCert.code lk2cDeclHintsArm64Cert)
  exports ["lk2c_decl_hints_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2cEnvWhnfArm64Img := (LeanQbe.T.LinkedCert.code lk2cEnvWhnfArm64Cert)
  exports ["lk2c_env_whnf_native"]

theorem lk2cDeclHintsArm64_abiClean : abiClean lk2cDeclHintsArm64Cert.code = true := by
  t_kernel_rfl

theorem lk2cEnvWhnfArm64_abiClean : abiClean lk2cEnvWhnfArm64Cert.code = true := by
  t_kernel_rfl

private theorem lk2cDeclHintsArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2cDeclHintsArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2cDeclHintsArm64Img.core base).prog =
          true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2cEnvWhnfArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2cEnvWhnfArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2cEnvWhnfArm64Img.core base).prog =
          true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2c` Decl/Hints. -/
private noncomputable def lk2cDeclHintsArm64Real : Realization byteSem lk2cDeclHintsUnit :=
  realizeLinked lk2cDeclHintsUnit lk2cDeclHintsArm64Cert (by decide) lk2cDeclHintsArm64Img.image
    lk2cDeclHintsExports
    (ImageOk.of_checkValidNat
      (AsmV2.ImageCheck.checkImageCore_validNat lk2cDeclHintsArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2cDeclHintsArm64Img.core)
    lk2cDeclHintsArm64Img.hosts lk2cDeclHintsArm64_abiClean lk2cDeclHintsArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2c` Env & WHNF Cache. -/
private noncomputable def lk2cEnvWhnfArm64Real : Realization byteSem lk2cEnvWhnfUnit :=
  realizeLinked lk2cEnvWhnfUnit lk2cEnvWhnfArm64Cert (by decide) lk2cEnvWhnfArm64Img.image
    lk2cEnvWhnfExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2cEnvWhnfArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2cEnvWhnfArm64Img.core)
    lk2cEnvWhnfArm64Img.hosts lk2cEnvWhnfArm64_abiClean lk2cEnvWhnfArm64_noLitAddr

theorem lk2c_decl_hints_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : declHintsDom ins = true)
    (r : lk2cDeclHintsArm64Img.image.Returns byteSem
      "lk2c_decl_hints_native" declHintsAbi ins obs) :
    obs.rc = 0x109110710#64 :=
  lk2c_decl_hints_end_to_end_of lk2cDeclHintsArm64Real List.mem_cons_self hdom r

theorem lk2c_decl_hints_arm64_consistent :
    ¬ QbeCallSpec lk2cDeclHintsUnit "lk2c_decl_hints_native" declHintsAbi declHintsDom
        (fun _ _ => False) :=
  lk2c_decl_hints_consistent_of lk2cDeclHintsArm64Real List.mem_cons_self

theorem lk2c_decl_hints_arm64_exists_run :
    ∃ obs, lk2cDeclHintsArm64Img.image.Returns byteSem
        "lk2c_decl_hints_native" declHintsAbi #[] obs ∧
      obs.rc = 0x109110710#64 :=
  lk2c_decl_hints_exists_run_of lk2cDeclHintsArm64Real List.mem_cons_self

theorem lk2c_env_whnf_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : envWhnfDom ins = true)
    (r : lk2cEnvWhnfArm64Img.image.Returns byteSem
      "lk2c_env_whnf_native" envWhnfAbi ins obs) :
    obs.rc = 0x2017#64 :=
  lk2c_env_whnf_end_to_end_of lk2cEnvWhnfArm64Real List.mem_cons_self hdom r

theorem lk2c_env_whnf_arm64_consistent :
    ¬ QbeCallSpec lk2cEnvWhnfUnit "lk2c_env_whnf_native" envWhnfAbi envWhnfDom
        (fun _ _ => False) :=
  lk2c_env_whnf_consistent_of lk2cEnvWhnfArm64Real List.mem_cons_self

theorem lk2c_env_whnf_arm64_exists_run :
    ∃ obs, lk2cEnvWhnfArm64Img.image.Returns byteSem
        "lk2c_env_whnf_native" envWhnfAbi #[] obs ∧
      obs.rc = 0x2017#64 :=
  lk2c_env_whnf_exists_run_of lk2cEnvWhnfArm64Real List.mem_cons_self

#assert_std3 lk2cDeclHintsNativeMod_moduleOk
#assert_std3 lk2cEnvWhnfNativeMod_moduleOk
#assert_std3 declHints_callSpec
#assert_std3 envWhnf_callSpec

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lk2cDeclHintsArm64_abiClean, ``lk2cEnvWhnfArm64_abiClean
  , ``lk2c_decl_hints_arm64_end_to_end, ``lk2c_decl_hints_arm64_consistent
  , ``lk2c_decl_hints_arm64_exists_run
  , ``lk2c_env_whnf_arm64_end_to_end, ``lk2c_env_whnf_arm64_consistent
  , ``lk2c_env_whnf_arm64_exists_run ]

end LeanQbeTest.T.Lk2cEnvWhnfArm64Test
