/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk2cEnvWhnfDualCommon
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Lk2cEnvWhnfDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End SysV x86-64 `byteSem` Native Realization for `LK-2c` (`Lk2cEnvWhnfX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies SysV x86-64 machine code for `lk2cDeclHintsNativeMod` (`15` fns) and
   `lk2cEnvWhnfNativeMod` (`15` fns) from `Lk2cEnvWhnfDualCommon`.
2. Builds closed, host-free SysV x86-64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2cEnvWhnfX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk2cEnvWhnfDualCommon

-- Architecture-isolation guard: 0 Arm64 / Kraken.AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "Lk2cEnvWhnfX64Test leaked Arm64 imports: {arm.toList}"

#guard lk2cDeclHintsNativeMod.fns.length == 15
#guard lk2cDeclHintsNativeMod.checkAcyclic == true
#guard lk2cEnvWhnfNativeMod.fns.length == 20
#guard lk2cEnvWhnfNativeMod.checkAcyclic == true

open scoped LeanQbe.T in
linked_seg_cert! lk2cDeclHintsX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2cDeclHintsNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

open scoped LeanQbe.T in
linked_seg_cert! lk2cEnvWhnfX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2cEnvWhnfNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

x64_native_image lk2cDeclHintsX64Img := lk2cDeclHintsX64Cert.code exports ["lk2c_decl_hints_native"]
x64_native_image lk2cEnvWhnfX64Img := lk2cEnvWhnfX64Cert.code exports ["lk2c_env_whnf_native"]

theorem lk2cDeclHintsX64Img_ok : ImageOk lk2cDeclHintsX64Img lk2cDeclHintsExports :=
  ImageOk.of_checkValidNat lk2cDeclHintsX64Img.valid

theorem lk2cEnvWhnfX64Img_ok : ImageOk lk2cEnvWhnfX64Img lk2cEnvWhnfExports :=
  ImageOk.of_checkValidNat lk2cEnvWhnfX64Img.valid

private theorem lk2cDeclHintsX64_abiClean : abiClean lk2cDeclHintsX64Cert.code = true := by
  t_kernel_rfl

private theorem lk2cEnvWhnfX64_abiClean : abiClean lk2cEnvWhnfX64Cert.code = true := by
  t_kernel_rfl

private theorem lk2cDeclHintsX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2cDeclHintsX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2cDeclHintsX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2cDeclHintsX64Img.check base).prog = true
  rw [(checkImage_loaded lk2cDeclHintsX64Img.check base hfit).1]
  t_kernel_rfl

private theorem lk2cEnvWhnfX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2cEnvWhnfX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2cEnvWhnfX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2cEnvWhnfX64Img.check base).prog = true
  rw [(checkImage_loaded lk2cEnvWhnfX64Img.check base hfit).1]
  t_kernel_rfl

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2c` Decl/ConstantInfo/Hints. -/
private noncomputable def lk2cDeclHintsX64Real : Realization byteSem lk2cDeclHintsUnit :=
  realizeLinked lk2cDeclHintsUnit lk2cDeclHintsX64Cert (by decide) lk2cDeclHintsX64Img
    lk2cDeclHintsExports lk2cDeclHintsX64Img_ok lk2cDeclHintsX64Img.hostOf
    lk2cDeclHintsX64Img.loaded lk2cDeclHintsX64_abiClean lk2cDeclHintsX64_noBareRelLabel

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2c` Env & WHNF Cache. -/
private noncomputable def lk2cEnvWhnfX64Real : Realization byteSem lk2cEnvWhnfUnit :=
  realizeLinked lk2cEnvWhnfUnit lk2cEnvWhnfX64Cert (by decide) lk2cEnvWhnfX64Img
    lk2cEnvWhnfExports lk2cEnvWhnfX64Img_ok lk2cEnvWhnfX64Img.hostOf
    lk2cEnvWhnfX64Img.loaded lk2cEnvWhnfX64_abiClean lk2cEnvWhnfX64_noBareRelLabel

theorem lk2c_decl_hints_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : declHintsDom ins = true)
    (r : lk2cDeclHintsX64Img.Returns byteSem "lk2c_decl_hints_native" declHintsAbi ins obs) :
    obs.rc = 0x109110710#64 :=
  lk2c_decl_hints_end_to_end_of lk2cDeclHintsX64Real List.mem_cons_self hdom r

theorem lk2c_decl_hints_x64_consistent :
    ¬ QbeCallSpec lk2cDeclHintsUnit "lk2c_decl_hints_native" declHintsAbi declHintsDom
        (fun _ _ => False) :=
  lk2c_decl_hints_consistent_of lk2cDeclHintsX64Real List.mem_cons_self

theorem lk2c_decl_hints_x64_exists_run :
    ∃ obs, lk2cDeclHintsX64Img.Returns byteSem "lk2c_decl_hints_native" declHintsAbi #[] obs ∧
      obs.rc = 0x109110710#64 :=
  lk2c_decl_hints_exists_run_of lk2cDeclHintsX64Real List.mem_cons_self

theorem lk2c_env_whnf_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : envWhnfDom ins = true)
    (r : lk2cEnvWhnfX64Img.Returns byteSem "lk2c_env_whnf_native" envWhnfAbi ins obs) :
    obs.rc = 0x2017#64 :=
  lk2c_env_whnf_end_to_end_of lk2cEnvWhnfX64Real List.mem_cons_self hdom r

theorem lk2c_env_whnf_x64_consistent :
    ¬ QbeCallSpec lk2cEnvWhnfUnit "lk2c_env_whnf_native" envWhnfAbi envWhnfDom
        (fun _ _ => False) :=
  lk2c_env_whnf_consistent_of lk2cEnvWhnfX64Real List.mem_cons_self

theorem lk2c_env_whnf_x64_exists_run :
    ∃ obs, lk2cEnvWhnfX64Img.Returns byteSem "lk2c_env_whnf_native" envWhnfAbi #[] obs ∧
      obs.rc = 0x2017#64 :=
  lk2c_env_whnf_exists_run_of lk2cEnvWhnfX64Real List.mem_cons_self

#assert_std3 lk2cDeclHintsNativeMod_moduleOk
#assert_std3 lk2cEnvWhnfNativeMod_moduleOk
#assert_std3 declHints_callSpec
#assert_std3 envWhnf_callSpec

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lk2cDeclHintsX64Img_ok, ``lk2cEnvWhnfX64Img_ok
  , ``lk2c_decl_hints_x64_end_to_end, ``lk2c_decl_hints_x64_consistent
  , ``lk2c_decl_hints_x64_exists_run
  , ``lk2c_env_whnf_x64_end_to_end, ``lk2c_env_whnf_x64_consistent
  , ``lk2c_env_whnf_x64_exists_run ]

end LeanQbeTest.T.Lk2cEnvWhnfX64Test
