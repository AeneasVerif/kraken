/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk2bCoreDualCommon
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
meta import LeanQbeTest.T.Lk2bCoreDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End SysV x86-64 `byteSem` Native Realization for `LK-2b` (`Lk2bCoreX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Certifies SysV x86-64 machine code for `lk2bDataNativeMod` (`16` fns) and
   `lk2bReplaceNativeMod` (`6` fns) from `Lk2bCoreDualCommon`.
2. Builds closed, host-free SysV x86-64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom hygiene checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2bCoreX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk2bCoreDualCommon

-- Architecture-isolation guard: 0 Arm64 / Kraken.AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "Lk2bCoreX64Test leaked Arm64 imports: {arm.toList}"

#guard lk2bDataNativeMod.fns.length == 16
#guard lk2bDataNativeMod.checkAcyclic == true
#guard lk2bReplaceNativeMod.fns.length == 6
#guard lk2bReplaceNativeMod.checkAcyclic == true

open scoped LeanQbe.T in
linked_seg_cert! lk2bDataX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2bDataNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

open scoped LeanQbe.T in
linked_seg_cert! lk2bReplaceX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2bReplaceNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

x64_native_image lk2bDataX64Img := lk2bDataX64Cert.code exports ["lk2b_name_level_expr_data_native"]
x64_native_image lk2bReplaceX64Img := lk2bReplaceX64Cert.code exports ["lk2b_replace_cache_native"]

theorem lk2bDataX64Img_ok : ImageOk lk2bDataX64Img lk2bDataExports :=
  ImageOk.of_checkValidNat lk2bDataX64Img.valid

theorem lk2bReplaceX64Img_ok : ImageOk lk2bReplaceX64Img lk2bReplaceExports :=
  ImageOk.of_checkValidNat lk2bReplaceX64Img.valid

private theorem lk2bDataX64_abiClean : abiClean lk2bDataX64Cert.code = true := by t_kernel_rfl
private theorem lk2bReplaceX64_abiClean : abiClean lk2bReplaceX64Cert.code = true := by t_kernel_rfl

private theorem lk2bDataX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2bDataX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2bDataX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2bDataX64Img.check base).prog = true
  rw [(checkImage_loaded lk2bDataX64Img.check base hfit).1]
  t_kernel_rfl

private theorem lk2bReplaceX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2bReplaceX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2bReplaceX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2bReplaceX64Img.check base).prog = true
  rw [(checkImage_loaded lk2bReplaceX64Img.check base hfit).1]
  t_kernel_rfl

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2b` Name/Level/Expr Data. -/
private noncomputable def lk2bDataX64Real : Realization byteSem lk2bDataUnit :=
  realizeLinked lk2bDataUnit lk2bDataX64Cert (by decide) lk2bDataX64Img
    lk2bDataExports lk2bDataX64Img_ok lk2bDataX64Img.hostOf lk2bDataX64Img.loaded
    lk2bDataX64_abiClean lk2bDataX64_noBareRelLabel

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2b` 16-slot `replace_cache`. -/
private noncomputable def lk2bReplaceX64Real : Realization byteSem lk2bReplaceUnit :=
  realizeLinked lk2bReplaceUnit lk2bReplaceX64Cert (by decide) lk2bReplaceX64Img
    lk2bReplaceExports lk2bReplaceX64Img_ok lk2bReplaceX64Img.hostOf lk2bReplaceX64Img.loaded
    lk2bReplaceX64_abiClean lk2bReplaceX64_noBareRelLabel

theorem lk2b_data_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : dataDom ins = true)
    (r : lk2bDataX64Img.Returns byteSem "lk2b_name_level_expr_data_native" dataAbi ins obs) :
    obs.rc = 0x202714008AD#64 :=
  lk2b_data_end_to_end_of lk2bDataX64Real List.mem_cons_self hdom r

theorem lk2b_data_x64_consistent :
    ¬ QbeCallSpec lk2bDataUnit "lk2b_name_level_expr_data_native" dataAbi dataDom
        (fun _ _ => False) :=
  lk2b_data_consistent_of lk2bDataX64Real List.mem_cons_self

theorem lk2b_data_x64_exists_run :
    ∃ obs, lk2bDataX64Img.Returns byteSem "lk2b_name_level_expr_data_native" dataAbi #[] obs ∧
      obs.rc = 0x202714008AD#64 :=
  lk2b_data_exists_run_of lk2bDataX64Real List.mem_cons_self

theorem lk2b_replace_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : replaceDom ins = true)
    (r : lk2bReplaceX64Img.Returns byteSem "lk2b_replace_cache_native" replaceAbi ins obs) :
    obs.rc = 0x2001#64 :=
  lk2b_replace_end_to_end_of lk2bReplaceX64Real List.mem_cons_self hdom r

theorem lk2b_replace_x64_consistent :
    ¬ QbeCallSpec lk2bReplaceUnit "lk2b_replace_cache_native" replaceAbi replaceDom
        (fun _ _ => False) :=
  lk2b_replace_consistent_of lk2bReplaceX64Real List.mem_cons_self

theorem lk2b_replace_x64_exists_run :
    ∃ obs, lk2bReplaceX64Img.Returns byteSem "lk2b_replace_cache_native" replaceAbi #[] obs ∧
      obs.rc = 0x2001#64 :=
  lk2b_replace_exists_run_of lk2bReplaceX64Real List.mem_cons_self

#assert_std3 lk2bDataNativeMod_moduleOk
#assert_std3 lk2bReplaceNativeMod_moduleOk
#assert_std3 data_callSpec
#assert_std3 replace_callSpec

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lk2bDataX64Img_ok, ``lk2bReplaceX64Img_ok
  , ``lk2b_data_x64_end_to_end, ``lk2b_data_x64_consistent, ``lk2b_data_x64_exists_run
  , ``lk2b_replace_x64_end_to_end, ``lk2b_replace_x64_consistent
  , ``lk2b_replace_x64_exists_run ]

end LeanQbeTest.T.Lk2bCoreX64Test
