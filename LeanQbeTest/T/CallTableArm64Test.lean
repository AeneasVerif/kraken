/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.CallTableDualCommon
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.Arm64.BlockLayoutLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Indirect Jump-Table (`callTable`) Backend & `ByteSem` Tests
(`CallTableArm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` x86-64 imports, `0` `public import`, `<= std3`)
instantiating `CallTableDualCommon` onto `armTarget`, Pitfall 5 empty-table frame check,
`arm64_image_check`, closed host-free `Arm64.Native.byteSem` execution, and `#assert_std3` audits.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableArm64Test

open Kraken.AArch64
open Kraken LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.CallTableDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "CallTableArm64Test"
end

/-! ## 1. `armFrame`, `abiClean`, & Pitfall 5 Checks -/

private theorem armFrame_callTable_config :
    armFrame.callIdxReg? = some (.reg .X9) ∧
    armFrame.tableStride = 4 ∧
    abiClean (armFrame.callTable "arith_tbl" (.reg .X9)) = true ∧
    abiClean (armFrame.emitTable arithTbl) = true ∧
    noLitAddrProg (armFrame.callTable "arith_tbl" (.reg .X9)) = true ∧
    noLitAddrProg (armFrame.emitTable arithTbl) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem arm_pitfall5_empty_table_nonZeroLeaf :
    let hArm : armTarget.toIsa.Hints := {}
    Rega.isZeroLeaf armTarget.toIsa hArm emptyExt [] = true ∧
    Rega.effFrame armTarget.toIsa hArm emptyExt [] = 0 ∧
    Rega.isZeroLeaf armTarget.toIsa hArm emptyExt [emptyTbl] = false ∧
    Rega.effFrame armTarget.toIsa hArm emptyExt [emptyTbl] = 16 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Closed Indirect-Call Program, `arm64_image_check`, & `Arm64.Native.byteSem` -/

private def incHints : armTarget.toIsa.Hints := { dest := .insert .empty 1 (.gpr (.reg .X0)) }
private def decHints : armTarget.toIsa.Hints := incHints
private def dispatchHints : armTarget.toIsa.Hints := { dest := .insert .empty 2 (.gpr (.reg .X9)) }

private abbrev incDirs : List Directive :=
  lowerFlatPost armTarget.toIsa incHints emptyExt incFlat []
private abbrev decDirs : List Directive :=
  lowerFlatPost armTarget.toIsa decHints emptyExt decFlat []
private abbrev dispatchDirs : List Directive :=
  lowerFlatPost armTarget.toIsa dispatchHints arithExt dispatchFlat [arithTbl]
private abbrev tblDirs : List Directive := armFrame.emitTable arithTbl

private def dispatchProg : Kraken.AArch64.Program :=
  incDirs ++ decDirs ++ dispatchDirs ++ tblDirs

private theorem dispatchProg_abiClean : abiClean dispatchProg = true := rfl
private theorem dispatchProg_noLitAddr : noLitAddrProg dispatchProg = true := rfl

arm64_image_check dispatchImg := dispatchProg exports ["dispatch", "fn_inc", "fn_dec"]

private theorem dispatchImg_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + dispatchImg.image.text.size < 2 ^ 64) :
    armTarget.TablesOk (imageHostOf dispatchImg.core base) [arithTbl] := by
  obtain ⟨hinf, hload⟩ := dispatchImg.hosts base hfit
  refine arm64_tablesOk_of_codeImage hload fun tbl hmem => ?_
  simp only [List.mem_singleton] at hmem; subst hmem
  exact ⟨0 + (incDirs.length + decDirs.length + dispatchDirs.length),
    infix_of_sub_prefix (infix_tail4 incDirs decDirs dispatchDirs tblDirs) hinf (by decide)⟩

private theorem dispatchProg_armLayout_tablesOk :
    armTarget.TablesOk (armLayout.layoutOf dispatchProg (by decide)) [arithTbl] :=
  armLayout_tablesOk (by decide) (by decide) fun tbl hmem => by
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨_, infix_tail4 incDirs decDirs dispatchDirs tblDirs⟩

local instance : PostPairOkTables armTarget where
  label_mem _ := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_correct _ := armPostPair_lowerFn_tables_correct

private theorem dispatchImg_fnSpecs (base : Int64)
    (hfit : base.toUInt64.toNat + dispatchImg.image.text.size < 2 ^ 64) :
    let h := imageHostOf dispatchImg.core base
    armTarget.FnSpec h "fn_inc" (Func.spec dispatchEnv incFn.body) 0 0 ∧
    armTarget.FnSpec h "fn_dec" (Func.spec dispatchEnv decFn.body) 0 0 ∧
    armTarget.FnSpec h "dispatch" (Func.spec dispatchEnv dispatchFn.body) 16 0 := by
  obtain ⟨hinf, hload⟩ := dispatchImg.hosts base hfit
  exact prog4_fnSpecs (T := armTarget) incHints decHints dispatchHints dispatchFlat dispatchEnv
    (fun _ _ _ _ => dispatchEnv_inc) (fun _ _ _ _ => dispatchEnv_dec) dispatchFlat_wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (imageHostOf dispatchImg.core base) hinf
    (fun i j l hi hj => hload.labels_unique i j l hi hj) (dispatchImg_tablesOk base hfit)

private theorem dispatchImg_imageOk : ImageOk dispatchImg.image ["dispatch", "fn_inc", "fn_dec"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat dispatchImg.core)

private theorem dispatch0_byteSem_spec :
    dispatchImg.image.Spec byteSem (nativeArenaDom dispatch0Abi) "dispatch" dispatch0Abi
      (fun _ obs => obs.rc = 42#64) :=
  spec_byteSem_of_pinned dispatchImg_imageOk.size_lt
    (fun base _ => noLitAddrProg_imageHostOf dispatchImg.core dispatchProg_noLitAddr base)
    (spec_of_nativeFnSpec dispatchImg_imageOk (bound := 16) (nX := 0) (by decide)
      List.mem_cons_self dispatch0_qbeCallSpec fun base hfit =>
        ⟨dispatchImg.loaded base hfit,
         dispatch_nativeFnSpec_of (dispatchImg_fnSpecs base hfit).2.2 (.imm 0) (.imm 41)⟩)

private theorem dispatch1_byteSem_spec :
    dispatchImg.image.Spec byteSem (nativeArenaDom dispatch1Abi) "dispatch" dispatch1Abi
      (fun _ obs => obs.rc = 40#64) :=
  spec_byteSem_of_pinned dispatchImg_imageOk.size_lt
    (fun base _ => noLitAddrProg_imageHostOf dispatchImg.core dispatchProg_noLitAddr base)
    (spec_of_nativeFnSpec dispatchImg_imageOk (bound := 16) (nX := 0) (by decide)
      List.mem_cons_self dispatch1_qbeCallSpec fun base hfit =>
        ⟨dispatchImg.loaded base hfit,
         dispatch_nativeFnSpec_of (dispatchImg_fnSpecs base hfit).2.2 (.imm 1) (.imm 41)⟩)

private theorem dispatch_both_slots_run_byteSem :
    (∃ obs, dispatchImg.image.Returns byteSem "dispatch" dispatch0Abi #[] obs ∧ obs.rc = 42#64) ∧
    (∃ obs, dispatchImg.image.Returns byteSem "dispatch" dispatch1Abi #[] obs ∧ obs.rc = 40#64) :=
  ⟨CodeImage.exists_returns_of_spec dispatch0_byteSem_spec (by decide),
   CodeImage.exists_returns_of_spec dispatch1_byteSem_spec (by decide)⟩

/-! ## 3. `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.Arm64.armAdr_spec
#assert_std3 LeanQbe.T.Arm64.armCallReg_spec
#assert_std3 LeanQbe.T.Arm64.armEmitTable_tablesOk
#assert_std3 LeanQbe.T.Arm64.armPostPair_lowerFn_tables_correct
#assert_std3 LeanQbe.T.Arm64.armLayout_tablesOk
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_codeImage
#assert_std3 armFrame_callTable_config
#assert_std3 arm_pitfall5_empty_table_nonZeroLeaf
#assert_std3 dispatchProg_abiClean
#assert_std3 dispatchImg_tablesOk
#assert_std3 dispatchProg_armLayout_tablesOk
#assert_std3 dispatchImg_fnSpecs
#assert_std3 dispatch0_byteSem_spec
#assert_std3 dispatch1_byteSem_spec
#assert_std3 dispatch_both_slots_run_byteSem

/-- Exported root witness referencing all private `CallTableArm64Test` theorems (`<= std3`). -/
public theorem ic4c_arm64_test_suite_std3 : True :=
  let _ := @armFrame_callTable_config
  let _ := @arm_pitfall5_empty_table_nonZeroLeaf
  let _ := @dispatchImg_tablesOk
  let _ := @dispatchProg_armLayout_tablesOk
  let _ := @dispatchImg_fnSpecs
  let _ := @dispatch0_byteSem_spec
  let _ := @dispatch1_byteSem_spec
  let _ := @dispatch_both_slots_run_byteSem
  trivial

#assert_std3 ic4c_arm64_test_suite_std3

end LeanQbeTest.T.CallTableArm64Test
