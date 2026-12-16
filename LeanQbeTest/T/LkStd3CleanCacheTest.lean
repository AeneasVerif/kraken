/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache
import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Concrete Non-Vacuity & Adversarial Tests for `Spec/Std3CleanCache` (`LkStd3CleanCacheTest`)

Strict arch-free (`checkEnvNoArm` + `checkEnvNoX64`), `<= std3`, `0` `sorry` verification suite:
1. Compile-time dual arch-isolation guards (`checkEnvNoArm` + `checkEnvNoX64`),
2. **Positive Witness 1 (`nv_pos1_incremental_prelude_faithful_fastpath`)**:
   - Incremental build of `envPreludeFullStd3` + `envFaithfulLqb0` fragment (`False`, `True`,
     `Bool`, `Eq`, `Quot`, `Nat`, `Iff`, `Nonempty`, `propext`, `Quot.sound`, `Classical.choice`,
     `def idBool`, `thm ok : CallSafeWithin progRet0 emptyInBuf 0 4`),
   - Preserves `Std3CleanInv` AND `TrEnvStd3` into `envFaithfulOk`, genuinely firing BOTH
     `const_proof_fastpath_sound_bounded` AND `const_proof_fastpath_sound_unbounded`, plus Mode 3A
     `moduleDag_preserves_Std3CleanInv`,
3. **Positive Witness 2 (`nv_pos2_mutual_inductive_even_odd`)**:
   - Mutual inductive block (`Even`/`Odd`) verified atomically in BOTH incremental mode AND Mode 3B
     `verifyModuleCleanHints` (plus proving `.single Even` alone fails),
4. **Adversarial Negative Witnesses 1–5**:
   - `nv_neg1_forged_hint_sorryAx_rejected`: forged `hint = true` on `sorryAx` & `thm bad`,
   - `nv_neg2_forged_hint_spoofed_propext_rejected`: forged `hint = true` on `axiom propext : False`
     and shadowed `def Quot : Prop := False`,
   - `nv_neg3_forged_hint_cyclic_defns_rejected`: forged `hint = true` on cyclic `def a := b;
     def b := a` (all schedules, `.inductBlock` smuggling, and universal over all `blocks`) +
     self-cycle `def loop := loop`,
   - `nv_neg4_forged_hint_pruned_thm_body_rejected`: forged `hint = true` on pruned theorem body
     (`body? = none`) vs unpruned acceptance,
   - `nv_neg5_check0_overwrite_invalidates`: `check == 0` overwrite attack (`sorryAx` overwriting
     clean `thm good`) invalidating `cleanValid := false` & `pinsVerified := false`,
5. `#assert_std3` on ALL exported theorems of `Spec/Std3CleanCache` AND ALL witnesses!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkStd3CleanCacheTest

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Spec.Std3CleanCache
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest

/-! ## 1. Compile-Time Arch-Isolation Gate (`0` X64 / Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "LkStd3CleanCacheTest"
  checkEnvNoX64 "LkStd3CleanCacheTest"
end

/-! ## 2. Name Distinctness & `LkName` Reduction Helpers (Avoid Opaque `String.toUTF8` `decide`) -/

private theorem lkStr1_ne {a b : String} (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := fun heq => by
  unfold lkStrName1 at heq; injection heq with _ hb; exact h (String.toUTF8_toList_inj hb)

private theorem lkStr1_ne_str2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := fun h => by
  unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem lkStr2_ne_fst {a b c d : String} (h : a ≠ c) :
    lkStrName2 a b ≠ lkStrName2 c d := fun heq => by
  unfold lkStrName2 at heq; injection heq with h1 _; exact lkStr1_ne h h1

private theorem lkStr2_ne_snd {a b c d : String} (h : b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := fun heq => by
  unfold lkStrName2 at heq; injection heq with _ h2; exact h (String.toUTF8_toList_inj h2)

private theorem lkStr1_beq_false {a b : String} (h : a ≠ b) :
    (lkStrName1 a == lkStrName1 b) = false := beq_false_of_ne (lkStr1_ne h)

private theorem lkStr1_str2_beq_false (a b c : String) :
    (lkStrName1 a == lkStrName2 b c) = false := beq_false_of_ne (lkStr1_ne_str2 a b c)

private theorem lkStr2_str1_beq_false (a b c : String) :
    (lkStrName2 a b == lkStrName1 c) = false := beq_false_of_ne (lkStr1_ne_str2 c a b).symm

private theorem lkStr2_beq_false_fst {a b c d : String} (h : a ≠ c) :
    (lkStrName2 a b == lkStrName2 c d) = false := beq_false_of_ne (lkStr2_ne_fst h)

private theorem lkStr2_beq_false_snd {a b c d : String} (h : b ≠ d) :
    (lkStrName2 a b == lkStrName2 c d) = false := beq_false_of_ne (lkStr2_ne_snd h)

private theorem not_quotPrimBool_str1 (s : String) (h : s ≠ "Quot") :
    lkNameIsQuotPrimitiveBool (lkStrName1 s) = false := by
  simp [lkNameIsQuotPrimitiveBool, lkStr1_beq_false h, lkStr1_str2_beq_false]

private theorem not_quotPrimBool_str2 (a b : String) (h : a ≠ "Quot") :
    lkNameIsQuotPrimitiveBool (lkStrName2 a b) = false := by
  simp [lkNameIsQuotPrimitiveBool, lkStr2_str1_beq_false, lkStr2_beq_false_fst h]

private theorem vName_ne_of_root' {n1 n2 : VName} {s1 s2 : String}
    (h1 : vNameRoot n1 = some s1.toUTF8.toList) (h2 : vNameRoot n2 = some s2.toUTF8.toList)
    (hne : s1 ≠ s2) : n1 ≠ n2 := fun h => by
  subst h; rw [h1] at h2; injection h2 with heq; exact hne (String.toUTF8_toList_inj heq)

private theorem lkExprClosed_ground_nil {e : LkExpr} (h : lkExprIsGround e = true) :
    lkExprClosedInLParams [] e = true := lkExprClosedInLParams_of_isGround [] h

/-! ## 3. Positive Witness 1: Incremental Prelude + `envFaithfulLqb0` Fragment + Fast Path -/

private def vNameIdBool : VName := VName.mkStr1 "idBool"
private def vNameOk : VName := VName.mkStr1 "ok"
private def vIdBoolType : VExpr := .forallE (.const vNameBool []) (.const vNameBool [])
private def vIdBoolVal : VExpr := .lam (.const vNameBool []) (.bvar 0)
private def vIdBoolDefEq : VDefEq := ⟨0, .const vNameIdBool [], vIdBoolVal, vIdBoolType⟩
private def vOkType : VExpr := vCallSafeWithinApp {} progRet0 emptyInBuf 0 4
private def vOkVal : VExpr :=
  VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameBool [], .const vNameBoolTrue []]

private def envFaithfulId : SpecVEnv :=
  (envFaithfulLqb0.addConstRaw vNameIdBool ⟨0, vIdBoolType⟩).addDefEq vIdBoolDefEq

private def budFaithfulId8 : VBudget :=
  { okConst := fun c us => if c = vNameIdBool then True else budFaithfulLqb0_8.okConst c us
  , okDefEq := fun df us => if df = vIdBoolDefEq then True else budFaithfulLqb0_8.okDefEq df us }

private def envFaithfulOk : SpecVEnv := envFaithfulId.addConstRaw vNameOk ⟨0, vOkType⟩

private def budFaithfulOk8 : VBudget :=
  { okConst := fun c us => if c = vNameOk then True else budFaithfulId8.okConst c us
  , okDefEq := budFaithfulId8.okDefEq }

private theorem envFaithfulLqb0_none_of_root {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (hAcc : rk ≠ "Accel") (hEq : rk ≠ "Eq") (hQ : rk ≠ "Quot") (hN : rk ≠ "Nat")
    (hB : rk ≠ "Bool") (hP : rk ≠ "Prod") (hPU : rk ≠ "PUnit") (hF : rk ≠ "False")
    (hT : rk ≠ "True") (hId : rk ≠ "id") (hIdR : rk ≠ "id_rfl") (hIff : rk ≠ "Iff")
    (hNe : rk ≠ "Nonempty") (hPr : rk ≠ "propext") (hCl : rk ≠ "Classical") (hEx : rk ≠ "Exists")
    (hL : rk ≠ "List") (hR : rk ≠ "Res") :
    envFaithfulLqb0.constants k = none := by
  have hneAcc : ∀ s, k ≠ accelName s := fun s => vName_ne_of_root' hk rfl hAcc
  dsimp only [envFaithfulLqb0, envLqb0Csw, envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw,
    vNameCallSafe, vNameCallSafeWithin, vNameRunSafeLqb0]
  simp only [hneAcc "CallSafe", hneAcc "CallSafeWithin", hneAcc "runSafeLqb0", ↓reduceIte]
  have hBase := envLqb0Base_const_none_of_root hk hEq hQ hN hB hP hPU hF hT hId hIdR hIff hNe
    hPr hCl hEx hL hR
  have hgo : ∀ {sig : List SConst} (ds : SDefEnv sig),
      (∀ nm ∈ ds.names, vNameRoot nm = some "Accel".toUTF8.toList) →
      (ds.toVEnv envLqb0Base).constants k = none := by
    intro sig ds hrt; induction ds with
    | base => exact hBase
    | defn prev nm τ body ih =>
      have hne : k ≠ nm := vName_ne_of_root' hk (hrt nm List.mem_cons_self) hAcc
      simp only [SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
      exact ih fun c hc => hrt c (List.mem_cons_of_mem nm hc)
  exact hgo lqb0DefEnv lqb0DefEnv_allAccelFresh.2

private theorem envLqb0Base_le_envFaithfulLqb0 : envLqb0Base.LE envFaithfulLqb0 := by
  have hBaseAcc : ∀ s : String, envLqb0Base.constants (accelName s) = none := fun _ =>
    envLqb0Base_const_none_of_root (rk := "Accel") rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hNotMem : ∀ s : String,
      s ∉ ["s_runSafeLqb0Core", "s_initState", "s_fnsRegsOk", "s_runSteps", "s_stepMod0",
        "s_stepCtrl", "s_stepAluMem", "s_evalBinOp", "s_storeLE", "s_loadLE", "s_sliceRegs",
        "s_listLenInstr", "s_getInstr", "s_getFn", "s_decodeMod0", "s_decodeFns",
        "s_decodeInstrs", "s_readWord64", "s_encodeBytesNat", "s_decodeBytesNatAux",
        "s_sizedBytesLen", "s_sizedBytesLenAux", "s_setNat", "s_nthNat",
        "s_listTakeNat", "s_listDropNat", "s_listRepZero", "s_listAppNat", "s_listLenNat",
        "s_bitOp", "s_bitAux", "s_shr", "s_shl", "s_pow2", "s_mod", "s_div", "s_divAux",
        "s_beq", "s_ble", "s_mul", "s_sub", "s_pred", "s_add"] →
      envLqb0Core.constants (accelName s) = none := fun s hs => by
    have hnot : accelName s ∉ lqb0DefEnv.names := fun hm => by
      have hN : lqb0DefEnv.names =
          (["s_runSafeLqb0Core", "s_initState", "s_fnsRegsOk", "s_runSteps", "s_stepMod0",
            "s_stepCtrl", "s_stepAluMem", "s_evalBinOp", "s_storeLE", "s_loadLE", "s_sliceRegs",
            "s_listLenInstr", "s_getInstr", "s_getFn", "s_decodeMod0", "s_decodeFns",
            "s_decodeInstrs", "s_readWord64", "s_encodeBytesNat", "s_decodeBytesNatAux",
            "s_sizedBytesLen", "s_sizedBytesLenAux", "s_setNat", "s_nthNat",
            "s_listTakeNat", "s_listDropNat", "s_listRepZero", "s_listAppNat", "s_listLenNat",
            "s_bitOp", "s_bitAux", "s_shr", "s_shl", "s_pow2", "s_mod", "s_div", "s_divAux",
            "s_beq", "s_ble", "s_mul", "s_sub", "s_pred", "s_add"]).map accelName := rfl
      rw [hN] at hm; obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
      exact hs (accelName_inj heq ▸ ht)
    have hgo : ∀ {sig : List SConst} (ds : SDefEnv sig),
        accelName s ∉ ds.names → (ds.toVEnv envLqb0Base).constants (accelName s) = none := by
      intro sig ds hnm; induction ds with
      | base => exact hBaseAcc s
      | defn prev nm τ body ih =>
        have hne : accelName s ≠ nm := fun h => hnm (h ▸ List.mem_cons_self)
        simp only [SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
        exact ih fun hm => hnm (List.mem_cons_of_mem nm hm)
    exact hgo lqb0DefEnv hnot
  have hNoneRun : envLqb0Core.constants vNameRunSafeLqb0 = none := hNotMem "runSafeLqb0" (by decide)
  have hNoneCsw : envLqb0Run.constants vNameCallSafeWithin = none := by
    have hne : vNameCallSafeWithin ≠ vNameRunSafeLqb0 := fun h =>
      (by decide : "CallSafeWithin" ≠ "runSafeLqb0") (accelName_inj h)
    simp only [envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
    exact hNotMem "CallSafeWithin" (by decide)
  have hNoneCs : envLqb0Csw.constants vNameCallSafe = none := by
    have hne1 : vNameCallSafe ≠ vNameCallSafeWithin := fun h =>
      (by decide : "CallSafe" ≠ "CallSafeWithin") (accelName_inj h)
    have hne2 : vNameCallSafe ≠ vNameRunSafeLqb0 := fun h =>
      (by decide : "CallSafe" ≠ "runSafeLqb0") (accelName_inj h)
    simp only [envLqb0Csw, envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, ↓reduceIte]
    exact hNotMem "CallSafe" (by decide)
  exact VEnv.le_trans (lqb0DefEnv.wf_and_le lqb0DefEnv_allAccelFresh).2.2.1
    (VEnv.le_trans (VEnv.le_trans (VEnv.le_addConstRaw hNoneRun) (VEnv.le_addDefEq _ _))
      (VEnv.le_trans (VEnv.le_trans (VEnv.le_addConstRaw hNoneCsw) (VEnv.le_addDefEq _ _))
        (VEnv.le_trans (VEnv.le_addConstRaw hNoneCs) (VEnv.le_addDefEq _ _))))

private theorem envEq_le_envLqb0Base' : envEq.LE envLqb0Base :=
  VEnv.le_trans (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
    (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))))
    (VEnv.le_trans envPrelude_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Base)

private theorem envFaithfulOk_bundle :
    WFStd3B (fun k => k ≤ 8) budFaithfulOk8 envFaithfulOk ∧
    WFStd3StdHooks envFaithfulOk ∧
    envFaithfulLqb0.LE envFaithfulOk ∧
    VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulOk8 envFaithfulOk ∧
    VEnvFaithfulLqb0 (fun _ => True) {} VBudget.top envFaithfulOk := by
  have hF := envFaithfulLqb0_faithful_bud8
  have hIdNone : envFaithfulLqb0.constants vNameIdBool = none :=
    envFaithfulLqb0_none_of_root (rk := "idBool") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hBoolTyB : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hF.has_bool.bool_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hF.has_bool.ok_bool
  have hIdValTyB : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      vIdBoolVal vIdBoolType := .lamDF (by decide) hBoolTyB (.bvar .zero)
  have hIdTySort :
      envFaithfulLqb0.HasType 0 [] vIdBoolType (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF hBoolTyB.toIsDefEq
      (VEnv.HasType.const hF.has_bool.bool_const rfl (fun _ h => nomatch h))
  have hIdHooks : RespectsStdHooks (.defn vNameIdBool 0 vIdBoolType vIdBoolVal) :=
    respectsStdHooks_of_root_ne (root := "idBool")
      (fun c hc => by simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hIdHC : vIdBoolType.hasConst (fun n => (envFaithfulLqb0.constants n).isNone) = false := by
    simp [vIdBoolType, VExpr.hasConst, hF.has_bool.bool_const]
  have hIdValHC : vIdBoolVal.hasConst (fun n => (envFaithfulLqb0.constants n).isNone) = false := by
    simp [vIdBoolVal, VExpr.hasConst, hF.has_bool.bool_const]
  have hIdWfB : WFStd3B (fun k => k ≤ 8) budFaithfulId8 envFaithfulId :=
    .decl envFaithfulLqb0_wfStd3B8 (.defn hIdNone hIdHooks
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide)) hIdHC hIdValHC
      (fun c us hne hok => by simp only [budFaithfulId8, hne, ↓reduceIte] at hok; exact hok)
      (fun df us hne hok => by
        have hne' : df ≠ vIdBoolDefEq := hne
        simp only [budFaithfulId8, hne', ↓reduceIte] at hok; exact hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hIdValTyB))
  have hIdWfU : WFStd3StdHooks envFaithfulId :=
    .decl (d := .defn vNameIdBool 0 vIdBoolType vIdBoolVal) envFaithfulLqb0_wfStd3StdHooks
      trivial hIdHooks
      (.defn hIdNone hIdTySort hIdValTyB.toIsDefEq
        (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide)))
  have hLeId : envFaithfulLqb0.LE envFaithfulId :=
    VEnv.le_trans (VEnv.le_addConstRaw hIdNone) (VEnv.le_addDefEq _ _)
  have hBudLeId : budFaithfulLqb0_8.LE budFaithfulId8 :=
    ⟨fun c us h => by
       dsimp only [budFaithfulId8]; split
       · trivial
       · exact h,
     fun df us h => by
       dsimp only [budFaithfulId8]; split
       · trivial
       · exact h⟩
  have hOkNone : envFaithfulId.constants vNameOk = none := by
    have hne : vNameOk ≠ vNameIdBool :=
      vName_ne_of_root' (s1 := "ok") (s2 := "idBool") rfl rfl (by decide)
    simp only [envFaithfulId, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
    exact envFaithfulLqb0_none_of_root (rk := "ok") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hOkHooks : RespectsStdHooks (.thm vNameOk 0 vOkType vOkVal) :=
    respectsStdHooks_of_root_ne (root := "ok")
      (fun c hc => by simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOkValB : HasTypeB (fun k => k ≤ 8) budFaithfulId8 envFaithfulId 0 (fun _ => 0) []
      vOkVal vOkType := nv_faithful_lqb0_safe_inhabited.1.mono_env hBudLeId hLeId
  have hCswInId : envFaithfulId.constants vNameCallSafeWithin = some ⟨0, vCallSafeWithinType⟩ :=
    hLeId.1 _ _ (by
      have hne : vNameCallSafeWithin ≠ vNameCallSafe := fun h =>
        (by decide : "CallSafeWithin" ≠ "CallSafe") (accelName_inj h)
      simp [envFaithfulLqb0, envLqb0Csw, VEnv.addDefEq, VEnv.addConstRaw, hne])
  have hOkTyProp : envFaithfulId.HasType 0 [] vOkType (.sort .zero) := by
    have hZeroC := hLeId.1 _ _ hF.has_nat.zero_const
    have hSuccC := hLeId.1 _ _ hF.has_nat.succ_const
    have hLitTy : ∀ n : Nat, envFaithfulId.HasType 0 [] (trNatLit n) (.const vNameNat []) := by
      intro n; induction n with
      | zero => exact VEnv.HasType.const (ls := []) hZeroC rfl (fun _ h => nomatch h)
      | succ _ ih =>
        exact .appDF (VEnv.HasType.const (ls := []) hSuccC rfl (fun _ h => nomatch h)) ih
    have hCswTy : envFaithfulId.HasType 0 [] (.const vNameCallSafeWithin [])
        vCallSafeWithinType := by
      have h0 : envFaithfulId.HasType 0 [] (.const vNameCallSafeWithin [])
          (vCallSafeWithinType.instL []) := VEnv.HasType.const hCswInId rfl (fun _ h => nomatch h)
      have hinst : vCallSafeWithinType.instL [] = vCallSafeWithinType :=
        VExpr.instL_id (U := 0)
          (VExpr.wf_of_wfBool (by decide : vCallSafeWithinType.wfBool 0 0 = true)).1
      rwa [hinst] at h0
    exact .appDF (.appDF (.appDF (.appDF hCswTy (hLitTy _)) (hLitTy _)) (hLitTy _)) (hLitTy _)
  have hTrNatHC : ∀ n : Nat,
      (trNatLit n).hasConst (fun c => (envFaithfulId.constants c).isNone) = false := by
    intro n; induction n with
    | zero => simp [trNatLit, vNatZero, VExpr.hasConst, hLeId.1 _ _ hF.has_nat.zero_const]
    | succ _ ih =>
      simp [trNatLit, vNatSucc, VExpr.hasConst, hLeId.1 _ _ hF.has_nat.succ_const, ih]
  have hOkTyHC : vOkType.hasConst (fun n => (envFaithfulId.constants n).isNone) = false := by
    have hCswEq : lkNameToVName ({} : LkAccelNames).callSafeWithinName = vNameCallSafeWithin := rfl
    simp [vOkType, vCallSafeWithinApp, VExpr.apps, VExpr.hasConst, hCswEq, hCswInId, hTrNatHC]
  have hEqReflIn : envFaithfulId.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    hLeId.1 _ _
      (envLqb0Base_le_envFaithfulLqb0.1 _ _ (envEq_le_envLqb0Base'.1 _ _ nv_quot_precond.2.1))
  have hOkValHC : vOkVal.hasConst (fun n => (envFaithfulId.constants n).isNone) = false := by
    simp [vOkVal, VExpr.apps, VExpr.hasConst, hEqReflIn,
      hLeId.1 _ _ hF.has_bool.bool_const, hLeId.1 _ _ hF.has_bool.true_const]
  have hOkTyWf : vOkType.WF 0 0 :=
    ⟨⟨⟨⟨⟨(fun _ h => nomatch h), (trNatLit_wf 0 0 _).1⟩, (trNatLit_wf 0 0 _).1⟩,
      (trNatLit_wf 0 0 _).1⟩, (trNatLit_wf 0 0 _).1⟩,
     ⟨⟨⟨⟨trivial, (trNatLit_wf 0 0 _).2⟩, (trNatLit_wf 0 0 _).2⟩, (trNatLit_wf 0 0 _).2⟩,
      (trNatLit_wf 0 0 _).2⟩⟩
  have hOkWfB : WFStd3B (fun k => k ≤ 8) budFaithfulOk8 envFaithfulOk :=
    .decl hIdWfB (.thm hOkNone hOkHooks hOkTyWf (VExpr.wf_of_wfBool (by decide)) hOkTyHC hOkValHC
      (fun c us hne hok => by simp only [budFaithfulOk8, hne, ↓reduceIte] at hok; exact hok)
      (fun _ _ hok => hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hOkValB))
  have hOkWfU : WFStd3StdHooks envFaithfulOk :=
    .decl (d := .thm vNameOk 0 vOkType vOkVal) hIdWfU trivial hOkHooks
      (.thm hOkNone hOkTyProp hOkValB.toIsDefEq hOkTyWf (VExpr.wf_of_wfBool (by decide)))
  have hLeOk : envFaithfulLqb0.LE envFaithfulOk :=
    VEnv.le_trans hLeId (VEnv.le_addConstRaw hOkNone)
  have hBudLeOk : budFaithfulLqb0_8.LE budFaithfulOk8 :=
    ⟨fun c us h => by
       dsimp only [budFaithfulOk8]; split
       · trivial
       · exact hBudLeId.1 c us h,
     hBudLeId.2⟩
  have hFaithB : VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulOk8 envFaithfulOk :=
    { natName_eq := hF.natName_eq
    , has_eq := by
        cases hf : envFaithfulLqb0.constants vNameEq with
        | none => have h0 := hF.has_eq; simp [hf] at h0
        | some ci => rw [hLeOk.1 _ _ hf]; rfl
    , has_bool := hF.has_bool.mono hBudLeOk hLeOk
    , has_nat := hF.has_nat.mono hBudLeOk hLeOk
    , has_exists := hF.has_exists.mono hBudLeOk hLeOk
    , callSafeWithin_unfold := hF.callSafeWithin_unfold.mono_env hBudLeOk hLeOk
    , callSafe_unfold := hF.callSafe_unfold.mono_env hBudLeOk hLeOk
    , runSafeLqb0_isOk_defEq := fun p i s f =>
        (hF.runSafeLqb0_isOk_defEq p i s f).mono_env hBudLeOk hLeOk }
  have hFT := envFaithfulLqb0_faithful_top
  have hTopB : VBudget.top.LE VBudget.top := ⟨fun _ _ h => h, fun _ _ h => h⟩
  have hFaithT : VEnvFaithfulLqb0 (fun _ => True) {} VBudget.top envFaithfulOk :=
    { natName_eq := hFT.natName_eq, has_eq := hFaithB.has_eq
    , has_bool := hFT.has_bool.mono hTopB hLeOk, has_nat := hFT.has_nat.mono hTopB hLeOk
    , has_exists := hFT.has_exists.mono hTopB hLeOk
    , callSafeWithin_unfold := hFT.callSafeWithin_unfold.mono_env hTopB hLeOk
    , callSafe_unfold := hFT.callSafe_unfold.mono_env hTopB hLeOk
    , runSafeLqb0_isOk_defEq := fun p i s f =>
        (hFT.runSafeLqb0_isOk_defEq p i s f).mono_env hTopB hLeOk }
  exact ⟨hOkWfB, hOkWfU, hLeOk, hFaithB, hFaithT⟩

/-! ### Incremental Kernel Fragment (`False`, `True`, `Bool`, `Eq`, `Quot`, `Nat`, `idBool`) -/

private def lkNmU : LkName := lkStrName1 "u"
private def lkNmV : LkName := lkStrName1 "v"

private def lkNatFragInd : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Nat", [], .sort (.succ .zero)⟩
    numParams := 0, numIndices := 0, all := [lkStrName1 "Nat"], ctors := []
    numNested := 0, isRec := false, isUnsafe := false }

private def lkQuotFragType : LkQuotVal :=
  { toConstantVal := ⟨lkStrName1 "Quot", [lkNmU],
      .forallE .anonymous (.sort (.param lkNmU))
        (.forallE .anonymous (.forallE .anonymous (.bvar 0)
          (.forallE .anonymous (.bvar 1) (.sort .zero) .default) .default)
          (.sort (.max (.succ .zero) (.param lkNmU))) .default) .default⟩
    kind := .type }

private def lkQuotFragMk : LkQuotVal :=
  { toConstantVal := ⟨lkStrName2 "Quot" "mk", [lkNmU],
      .forallE .anonymous (.sort (.param lkNmU))
        (.forallE .anonymous (.forallE .anonymous (.bvar 0)
          (.forallE .anonymous (.bvar 1) (.sort .zero) .default) .default)
          (.forallE .anonymous (.bvar 1)
            (.app (.app (.const (lkStrName1 "Quot") [.param lkNmU]) (.bvar 2)) (.bvar 1))
            .default) .default) .default⟩
    kind := .ctor }

private def lkQuotFragLift : LkQuotVal :=
  { toConstantVal := ⟨lkStrName2 "Quot" "lift", [lkNmU, lkNmV],
      .forallE .anonymous (.sort (.param lkNmU))
        (.forallE .anonymous (.forallE .anonymous (.bvar 0)
          (.forallE .anonymous (.bvar 1) (.sort .zero) .default) .default)
          (.forallE .anonymous (.sort (.param lkNmV))
            (.forallE .anonymous (.forallE .anonymous (.bvar 2) (.bvar 1) .default)
              (.forallE .anonymous
                (.forallE .anonymous (.bvar 3)
                  (.forallE .anonymous (.bvar 4)
                    (.forallE .anonymous (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                      (.app (.app (.app (.const (lkStrName1 "Eq") [.param lkNmV]) (.bvar 4))
                        (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))) .default)
                    .default) .default)
                (.forallE .anonymous
                  (.app (.app (.const (lkStrName1 "Quot") [.param lkNmU]) (.bvar 4)) (.bvar 3))
                  (.bvar 3) .default) .default) .default) .default) .default) .default⟩
    kind := .lift }

private def lkQuotFragInd : LkQuotVal :=
  { toConstantVal := ⟨lkStrName2 "Quot" "ind", [lkNmU],
      .forallE .anonymous (.sort (.param lkNmU))
        (.forallE .anonymous (.forallE .anonymous (.bvar 0)
          (.forallE .anonymous (.bvar 1) (.sort .zero) .default) .default)
          (.forallE .anonymous
            (.forallE .anonymous
              (.app (.app (.const (lkStrName1 "Quot") [.param lkNmU]) (.bvar 1)) (.bvar 0))
              (.sort .zero) .default)
            (.forallE .anonymous
              (.forallE .anonymous (.bvar 2)
                (.app (.bvar 1)
                  (.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param lkNmU]) (.bvar 3))
                    (.bvar 2)) (.bvar 0))) .default)
              (.forallE .anonymous
                (.app (.app (.const (lkStrName1 "Quot") [.param lkNmU]) (.bvar 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)) .default) .default) .default) .default) .default⟩
    kind := .ind }

/-- Abstract predicate signature of `Accel.CallSafeWithin : Nat → Nat → Nat → Nat → Prop` in the
compact fragment `lkEnvFrag` (whose full 43-defn compiled semantics live in `envFaithfulOk`). -/
private def lkCswFragDecl : LkInductiveVal :=
  let natTy := LkExpr.const (lkStrName1 "Nat") []
  { toConstantVal := ⟨lkStrName2 "Accel" "CallSafeWithin", [],
      .forallE .anonymous natTy (.forallE .anonymous natTy
        (.forallE .anonymous natTy (.forallE .anonymous natTy (.sort .zero) .default) .default)
        .default) .default⟩
    numParams := 4, numIndices := 0, all := [lkStrName2 "Accel" "CallSafeWithin"], ctors := []
    numNested := 0, isRec := false, isUnsafe := false }

private def lkIdBoolDef : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "idBool", [],
      .forallE .anonymous (.const (lkStrName1 "Bool") []) (.const (lkStrName1 "Bool") []) .default⟩
    value := .lam .anonymous (.const (lkStrName1 "Bool") []) (.bvar 0) .default
    hints := .regularHint 1#32, safety := .safeDef, all := [lkStrName1 "idBool"] }

private def lkOkThm : LkTheoremVal :=
  { toConstantVal := ⟨lkStrName1 "ok", [], lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4⟩
    value := hCleanEqReflBoolTrue, all := [lkStrName1 "ok"] }

private def lkEnvFragPrelude : LkEnv :=
  { constants :=
      [ (lkStrName2 "Accel" "CallSafeWithin", .inductInfo lkCswFragDecl)
      , (lkStrName1 "Nat", .inductInfo lkNatFragInd)
      , (lkStrName2 "Quot" "ind", .quotInfo lkQuotFragInd)
      , (lkStrName2 "Quot" "lift", .quotInfo lkQuotFragLift)
      , (lkStrName2 "Quot" "mk", .quotInfo lkQuotFragMk)
      , (lkStrName1 "Quot", .quotInfo lkQuotFragType)
      , (lkStrName2 "Eq" "refl", .ctorInfo lkEqReflCtorVal)
      , (lkStrName1 "Eq", .inductInfo lkEqIndVal)
      , (lkStrName2 "Bool" "true", .ctorInfo lkBoolTrueCtorVal)
      , (lkStrName2 "Bool" "false", .ctorInfo lkBoolFalseCtorVal)
      , (lkStrName1 "Bool", .inductInfo lkBoolIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName1 "False", .inductInfo lkFalseIndVal) ]
  , quotInit := true }

private def lkEnvFrag : LkEnv :=
  { constants :=
      (lkStrName1 "ok", .thmInfo lkOkThm) ::
      (lkStrName1 "idBool", .defnInfo lkIdBoolDef) ::
      lkEnvFragPrelude.constants
  , quotInit := true }

private def fragIncEvents : List LkCacheEvent :=
  [ .addInductBlock [lkStrName1 "False"]
  , .addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"]
  , .addInductBlock [lkStrName1 "Bool", lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]
  , .addInductBlock [lkStrName1 "Eq", lkStrName2 "Eq" "refl"]
  , .addQuotBlock
  , .addInductBlock [lkStrName1 "Nat"]
  , .addInductBlock [lkStrName2 "Accel" "CallSafeWithin"]
  , .addSingle (lkStrName1 "idBool")
  , .addSingle (lkStrName1 "ok") ]

private def stFragPrelude : LkCleanCacheState :=
  (fragIncEvents.take 7).foldl (fun st ev => lkCleanCacheStep lkEnvFragPrelude ev st)
    LkCleanCacheState.empty

private def stFrag : LkCleanCacheState :=
  fragIncEvents.foldl (fun st ev => lkCleanCacheStep lkEnvFrag ev st) LkCleanCacheState.empty

private theorem lkEnvFrag_constExt_prelude : LkEnvConstExt lkEnvFragPrelude lkEnvFrag := by
  intro nm ci hf
  have h1 : (lkStrName1 "ok" == nm) = false := by
    cases h : (lkStrName1 "ok" == nm) with
    | false => rfl
    | true =>
      have heq := eq_of_beq h; subst heq
      simp [lkEnvFragPrelude, LkEnv.find?, lkStr2_str1_beq_false,
        lkStr1_beq_false (by decide : "Nat" ≠ "ok"),
        lkStr1_beq_false (by decide : "Quot" ≠ "ok"),
        lkStr1_beq_false (by decide : "Eq" ≠ "ok"),
        lkStr1_beq_false (by decide : "Bool" ≠ "ok"),
        lkStr1_beq_false (by decide : "True" ≠ "ok"),
        lkStr1_beq_false (by decide : "False" ≠ "ok")] at hf
  have h2 : (lkStrName1 "idBool" == nm) = false := by
    cases h : (lkStrName1 "idBool" == nm) with
    | false => rfl
    | true =>
      have heq := eq_of_beq h; subst heq
      simp [lkEnvFragPrelude, LkEnv.find?, lkStr2_str1_beq_false,
        lkStr1_beq_false (by decide : "Nat" ≠ "idBool"),
        lkStr1_beq_false (by decide : "Quot" ≠ "idBool"),
        lkStr1_beq_false (by decide : "Eq" ≠ "idBool"),
        lkStr1_beq_false (by decide : "Bool" ≠ "idBool"),
        lkStr1_beq_false (by decide : "True" ≠ "idBool"),
        lkStr1_beq_false (by decide : "False" ≠ "idBool")] at hf
  simpa [lkEnvFrag, LkEnv.find?, h1, h2] using hf

private theorem lkEnvFrag_find?_ok :
    lkEnvFrag.find? (lkStrName1 "ok") = some (.thmInfo lkOkThm) := by
  simp [lkEnvFrag, LkEnv.find?]

private theorem lkEnvFrag_find?_idBool :
    lkEnvFrag.find? (lkStrName1 "idBool") = some (.defnInfo lkIdBoolDef) := by
  simp [lkEnvFrag, LkEnv.find?, lkStr1_beq_false (by decide : "ok" ≠ "idBool")]

private theorem lkEnvFrag_find?_csw :
    lkEnvFrag.find? (lkStrName2 "Accel" "CallSafeWithin") = some (.inductInfo lkCswFragDecl) := by
  simp [lkEnvFrag, lkEnvFragPrelude, LkEnv.find?, lkStr1_str2_beq_false]

private theorem lkEnvFrag_find?_nat :
    lkEnvFrag.find? (lkStrName1 "Nat") = some (.inductInfo lkNatFragInd) := by
  simp [lkEnvFrag, lkEnvFragPrelude, LkEnv.find?, lkStr2_str1_beq_false,
    lkStr1_beq_false (by decide : "ok" ≠ "Nat"), lkStr1_beq_false (by decide : "idBool" ≠ "Nat")]

private theorem lkEnvFrag_find?_quot :
    lkEnvFrag.find? (lkStrName1 "Quot") = some (.quotInfo lkQuotFragType) ∧
    lkEnvFrag.find? (lkStrName2 "Quot" "mk") = some (.quotInfo lkQuotFragMk) ∧
    lkEnvFrag.find? (lkStrName2 "Quot" "lift") = some (.quotInfo lkQuotFragLift) ∧
    lkEnvFrag.find? (lkStrName2 "Quot" "ind") = some (.quotInfo lkQuotFragInd) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [lkEnvFrag, lkEnvFragPrelude, LkEnv.find?, lkStr1_str2_beq_false, lkStr2_str1_beq_false,
      lkStr1_beq_false (by decide : "ok" ≠ "Quot"),
      lkStr1_beq_false (by decide : "idBool" ≠ "Quot"),
      lkStr1_beq_false (by decide : "Nat" ≠ "Quot"),
      lkStr2_beq_false_fst (by decide : "Accel" ≠ "Quot"),
      lkStr2_beq_false_snd (by decide : "ind" ≠ "mk"),
      lkStr2_beq_false_snd (by decide : "ind" ≠ "lift"),
      lkStr2_beq_false_snd (by decide : "lift" ≠ "mk")]

private theorem lkEnvFrag_find?_eq_bool_true_false :
    lkEnvFrag.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndVal) ∧
    lkEnvFrag.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflCtorVal) ∧
    lkEnvFrag.find? (lkStrName1 "Bool") = some (.inductInfo lkBoolIndVal) ∧
    lkEnvFrag.find? (lkStrName2 "Bool" "false") = some (.ctorInfo lkBoolFalseCtorVal) ∧
    lkEnvFrag.find? (lkStrName2 "Bool" "true") = some (.ctorInfo lkBoolTrueCtorVal) ∧
    lkEnvFrag.find? (lkStrName1 "True") = some (.inductInfo lkTrueIndVal) ∧
    lkEnvFrag.find? (lkStrName2 "True" "intro") = some (.ctorInfo lkTrueIntroCtorVal) ∧
    lkEnvFrag.find? (lkStrName1 "False") = some (.inductInfo lkFalseIndVal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [lkEnvFrag, lkEnvFragPrelude, LkEnv.find?, lkStr1_str2_beq_false, lkStr2_str1_beq_false,
      lkStr1_beq_false (by decide : "ok" ≠ "Eq"), lkStr1_beq_false (by decide : "idBool" ≠ "Eq"),
      lkStr1_beq_false (by decide : "Nat" ≠ "Eq"), lkStr1_beq_false (by decide : "Quot" ≠ "Eq"),
      lkStr1_beq_false (by decide : "ok" ≠ "Bool"),
      lkStr1_beq_false (by decide : "idBool" ≠ "Bool"),
      lkStr1_beq_false (by decide : "Nat" ≠ "Bool"), lkStr1_beq_false (by decide : "Quot" ≠ "Bool"),
      lkStr1_beq_false (by decide : "Eq" ≠ "Bool"),
      lkStr1_beq_false (by decide : "ok" ≠ "True"),
      lkStr1_beq_false (by decide : "idBool" ≠ "True"),
      lkStr1_beq_false (by decide : "Nat" ≠ "True"), lkStr1_beq_false (by decide : "Quot" ≠ "True"),
      lkStr1_beq_false (by decide : "Eq" ≠ "True"), lkStr1_beq_false (by decide : "Bool" ≠ "True"),
      lkStr1_beq_false (by decide : "ok" ≠ "False"),
      lkStr1_beq_false (by decide : "idBool" ≠ "False"),
      lkStr1_beq_false (by decide : "Nat" ≠ "False"),
      lkStr1_beq_false (by decide : "Quot" ≠ "False"),
      lkStr1_beq_false (by decide : "Eq" ≠ "False"),
      lkStr1_beq_false (by decide : "Bool" ≠ "False"),
      lkStr1_beq_false (by decide : "True" ≠ "False"),
      lkStr2_beq_false_fst (by decide : "Accel" ≠ "Eq"),
      lkStr2_beq_false_fst (by decide : "Quot" ≠ "Eq"),
      lkStr2_beq_false_fst (by decide : "Accel" ≠ "Bool"),
      lkStr2_beq_false_fst (by decide : "Quot" ≠ "Bool"),
      lkStr2_beq_false_fst (by decide : "Eq" ≠ "Bool"),
      lkStr2_beq_false_snd (by decide : "true" ≠ "false"),
      lkStr2_beq_false_fst (by decide : "Accel" ≠ "True"),
      lkStr2_beq_false_fst (by decide : "Quot" ≠ "True"),
      lkStr2_beq_false_fst (by decide : "Eq" ≠ "True"),
      lkStr2_beq_false_fst (by decide : "Bool" ≠ "True")]

private theorem stFrag_inv_and_clean :
    LkCleanCacheInv lkEnvFrag stFrag ∧ stFrag.cleanValid = true ∧
    LkCleanCacheInv lkEnvFragPrelude stFragPrelude ∧ stFragPrelude.cleanValid = true ∧
    stFrag.clean (lkStrName1 "False") = true ∧
    stFrag.clean (lkStrName1 "True") = true ∧
    stFrag.clean (lkStrName1 "Bool") = true ∧
    stFrag.clean (lkStrName1 "Eq") = true ∧
    stFrag.clean (lkStrName1 "Quot") = true ∧
    stFrag.clean (lkStrName1 "idBool") = true ∧
    stFrag.clean (lkStrName1 "ok") = true := by
  have hFoldInv : ∀ (env : LkEnv) (evs : List LkCacheEvent) (st : LkCleanCacheState),
      LkCleanCacheInv env st →
      LkCleanCacheInv env (evs.foldl (fun s e => lkCleanCacheStep env e s) st) := by
    intro env evs; induction evs with
    | nil => intro _ h; exact h
    | cons ev rest ih =>
      intro st h
      exact ih _ (lkCleanCacheStep_preserves_inv_mono (lkEnvConstExt_refl env) h)
  have hInv : LkCleanCacheInv lkEnvFrag stFrag :=
    hFoldInv lkEnvFrag fragIncEvents LkCleanCacheState.empty
      (fun _ => std3CleanInv_mono_env
        (fun nm ci (h : ({} : LkEnv).find? nm = some ci) => nomatch h) std3CleanInv_empty)
  have hInvPre : LkCleanCacheInv lkEnvFragPrelude stFragPrelude :=
    hFoldInv lkEnvFragPrelude (fragIncEvents.take 7) LkCleanCacheState.empty
      (fun _ => std3CleanInv_mono_env
        (fun nm ci (h : ({} : LkEnv).find? nm = some ci) => nomatch h) std3CleanInv_empty)
  have hQ := lkEnvFrag_find?_quot
  have hE := lkEnvFrag_find?_eq_bool_true_false
  -- Step-by-step evaluation of the 9 incremental cache steps!
  let s0 := LkCleanCacheState.empty
  let s1 := lkCleanCacheStep lkEnvFrag (.addInductBlock [lkStrName1 "False"]) s0
  let s2 := lkCleanCacheStep lkEnvFrag
    (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"]) s1
  let s3 := lkCleanCacheStep lkEnvFrag
    (.addInductBlock [lkStrName1 "Bool", lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]) s2
  let s4 := lkCleanCacheStep lkEnvFrag
    (.addInductBlock [lkStrName1 "Eq", lkStrName2 "Eq" "refl"]) s3
  let s5 := lkCleanCacheStep lkEnvFrag .addQuotBlock s4
  let s6 := lkCleanCacheStep lkEnvFrag (.addInductBlock [lkStrName1 "Nat"]) s5
  let s7 := lkCleanCacheStep lkEnvFrag (.addInductBlock [lkStrName2 "Accel" "CallSafeWithin"]) s6
  let s8 := lkCleanCacheStep lkEnvFrag (.addSingle (lkStrName1 "idBool")) s7
  let s9 := lkCleanCacheStep lkEnvFrag (.addSingle (lkStrName1 "ok")) s8
  have hChk1 : checkInductBlockClean lkEnvFrag s0.clean [lkStrName1 "False"] = true := by
    simp [checkInductBlockClean, hE.2.2.2.2.2.2.2, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "False" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkFalseIndVal, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hv0 : s0.cleanValid = true := rfl
  have hs1 : s1 = { s0 with clean := markBlockClean s0.clean [lkStrName1 "False"] } := by
    dsimp only [s1, lkCleanCacheStep]; simp only [hv0, hChk1, ↓reduceIte]
  have hChk2 : checkInductBlockClean lkEnvFrag s1.clean
      [lkStrName1 "True", lkStrName2 "True" "intro"] = true := by
    simp [checkInductBlockClean, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "True" (by decide), not_quotPrimBool_str2 "True" "intro" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkTrueIndVal, lkTrueIntroCtorVal, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  let trueBlock : List LkName := [lkStrName1 "True", lkStrName2 "True" "intro"]
  have hs2 : s2 = { s1 with clean := markBlockClean s1.clean trueBlock } := by
    have hv1 : s1.cleanValid = true := by rw [hs1]; rfl
    dsimp only [s2, lkCleanCacheStep]; simp only [hv1, hChk2, ↓reduceIte]; rfl
  have hChk3 : checkInductBlockClean lkEnvFrag s2.clean
      [lkStrName1 "Bool", lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"] = true := by
    simp [checkInductBlockClean, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "Bool" (by decide), not_quotPrimBool_str2 "Bool" "false" (by decide),
      not_quotPrimBool_str2 "Bool" "true" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectDeps, lkConstInfoDirectNames, lkBoolIndVal,
      lkBoolFalseCtorVal, lkBoolTrueCtorVal, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  let boolBlock : List LkName :=
    [lkStrName1 "Bool", lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]
  have hs3 : s3 = { s2 with clean := markBlockClean s2.clean boolBlock } := by
    have hv2 : s2.cleanValid = true := by rw [hs2, hs1]; rfl
    dsimp only [s3, lkCleanCacheStep]; simp only [hv2, hChk3, ↓reduceIte]; rfl
  have hChk4 : checkInductBlockClean lkEnvFrag s3.clean
      [lkStrName1 "Eq", lkStrName2 "Eq" "refl"] = true := by
    simp [checkInductBlockClean, hE.1, hE.2.1, lkConstInfoIsInductFamily, lkConstInfoSafeStd3Bool,
      lkConstInfoIsSafeDeclBool, not_quotPrimBool_str1 "Eq" (by decide),
      not_quotPrimBool_str2 "Eq" "refl" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectDeps, lkConstInfoDirectNames, lkEqIndVal,
      lkEqReflCtorVal, lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
      lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar]
  let eqBlock : List LkName := [lkStrName1 "Eq", lkStrName2 "Eq" "refl"]
  have hs4 : s4 = { s3 with clean := markBlockClean s3.clean eqBlock } := by
    have hv3 : s3.cleanValid = true := by rw [hs3, hs2, hs1]; rfl
    dsimp only [s4, lkCleanCacheStep]; simp only [hv3, hChk4, ↓reduceIte]; rfl
  have hs4Eq : s4.clean (lkStrName1 "Eq") = true := by
    rw [hs4]; exact markBlockClean_of_mem List.mem_cons_self
  have hChk5 : checkQuotBlockClean lkEnvFrag s4.clean = true := by
    simp [checkQuotBlockClean, lkQuotBlockNames, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2,
      lkConstInfoIsQuot, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      lkQuotNameMatchesKindBool, lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs,
      lkConstInfoDirectDeps, lkConstInfoDirectNames, lkQuotFragType, lkQuotFragMk, lkQuotFragLift,
      lkQuotFragInd, lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
      lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar, hs4Eq]
  have hs5 : s5 = { s4 with clean := markBlockClean s4.clean lkQuotBlockNames } := by
    have hv4 : s4.cleanValid = true := by rw [hs4, hs3, hs2, hs1]; rfl
    dsimp only [s5, lkCleanCacheStep]; simp only [hv4, hChk5, ↓reduceIte]
  have hChk6 : checkInductBlockClean lkEnvFrag s5.clean [lkStrName1 "Nat"] = true := by
    simp [checkInductBlockClean, lkEnvFrag_find?_nat, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "Nat" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectDeps, lkConstInfoDirectNames, lkNatFragInd,
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts,
      LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar]
  have hs6 : s6 = { s5 with clean := markBlockClean s5.clean [lkStrName1 "Nat"] } := by
    have hv5 : s5.cleanValid = true := by rw [hs5, hs4, hs3, hs2, hs1]; rfl
    dsimp only [s6, lkCleanCacheStep]; simp only [hv5, hChk6, ↓reduceIte]
  have hs6Nat : s6.clean (lkStrName1 "Nat") = true := by
    rw [hs6]; exact markBlockClean_of_mem List.mem_cons_self
  have hChk7 : checkInductBlockClean lkEnvFrag s6.clean
      [lkStrName2 "Accel" "CallSafeWithin"] = true := by
    simp [checkInductBlockClean, lkEnvFrag_find?_csw, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str2 "Accel" "CallSafeWithin" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectDeps, lkConstInfoDirectNames, lkCswFragDecl,
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts,
      LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar, hs6Nat]
  have hs7 :
      s7 = { s6 with clean := markBlockClean s6.clean [lkStrName2 "Accel" "CallSafeWithin"] } := by
    have hv6 : s6.cleanValid = true := by rw [hs6, hs5, hs4, hs3, hs2, hs1]; rfl
    dsimp only [s7, lkCleanCacheStep]; simp only [hv6, hChk7, ↓reduceIte]
  have hs7Bool : s7.clean (lkStrName1 "Bool") = true := by
    rw [hs7, hs6, hs5, hs4, hs3]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self))))
  have hChk8 : checkSingleDeclClean lkEnvFrag s7.clean (lkStrName1 "idBool") = true := by
    simp [checkSingleDeclClean, lkEnvFrag_find?_idBool, lkConstInfoIsSingleNonInd,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "idBool" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectNames, lkIdBoolDef, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, hs7Bool]
  have hs8 : s8 = { s7 with clean := markBlockClean s7.clean [lkStrName1 "idBool"] } := by
    have hv7 : s7.cleanValid = true := by rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl
    dsimp only [s8, lkCleanCacheStep]; simp only [hv7, hChk8, ↓reduceIte]
  have hs8Csw : s8.clean (lkStrName2 "Accel" "CallSafeWithin") = true := by
    rw [hs8, hs7]; exact markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self)
  have hs8EqRefl : s8.clean (lkStrName2 "Eq" "refl") = true := by
    rw [hs8, hs7, hs6, hs5, hs4]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_mem (by simp [eqBlock])))))
  have hs8Bool : s8.clean (lkStrName1 "Bool") = true := by
    rw [hs8]; exact markBlockClean_of_old hs7Bool
  have hs8BoolTrue : s8.clean (lkStrName2 "Bool" "true") = true := by
    rw [hs8, hs7, hs6, hs5, hs4, hs3]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_old
        (markBlockClean_of_mem (by simp [boolBlock]))))))
  have hChk9 : checkSingleDeclClean lkEnvFrag s8.clean (lkStrName1 "ok") = true := by
    simp [checkSingleDeclClean, lkEnvFrag_find?_ok, lkConstInfoIsSingleNonInd,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "ok" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectNames, lkOkThm, lkMkCallSafeWithinType,
      lkMkAppSpine, hCleanEqReflBoolTrue, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar, hs8Csw, hs8EqRefl, hs8Bool, hs8BoolTrue]
  have hs9 : s9 = { s8 with clean := markBlockClean s8.clean [lkStrName1 "ok"] } := by
    have hv8 : s8.cleanValid = true := by rw [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl
    dsimp only [s9, lkCleanCacheStep]; simp only [hv8, hChk9, ↓reduceIte]
  have hStEq : stFrag = s9 := rfl
  have hValPre : stFragPrelude.cleanValid = true := by
    have hStepVal : ∀ (env : LkEnv) (ev : LkCacheEvent) (st : LkCleanCacheState),
        ev ≠ .uncheckedOrAttachDetach → st.cleanValid = true →
        (lkCleanCacheStep env ev st).cleanValid = true := by
      intro env ev st hne hv; cases ev with
      | uncheckedOrAttachDetach => exact False.elim (hne rfl)
      | addUnclean => exact hv
      | addSingle _ | addInductBlock _ | addQuotBlock => simp [lkCleanCacheStep, hv]
    dsimp only [stFragPrelude, fragIncEvents, List.take, List.foldl]
    exact hStepVal _ _ _ (fun h => by cases h) (hStepVal _ _ _ (fun h => by cases h)
      (hStepVal _ _ _ (fun h => by cases h) (hStepVal _ _ _ (fun h => by cases h)
        (hStepVal _ _ _ (fun h => by cases h) (hStepVal _ _ _ (fun h => by cases h)
          (hStepVal _ _ _ (fun h => by cases h) rfl))))))
  refine ⟨hInv, by rw [hStEq, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl,
    hInvPre, hValPre, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStEq, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
        (markBlockClean_of_old (markBlockClean_of_old
          (markBlockClean_of_mem List.mem_cons_self))))))))
  · rw [hStEq, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
        (markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self)))))))
  · rw [hStEq, hs9]; exact markBlockClean_of_old hs8Bool
  · rw [hStEq, hs9, hs8, hs7, hs6, hs5]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_old hs4Eq))))
  · rw [hStEq, hs9, hs8, hs7, hs6, hs5]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self))))
  · rw [hStEq, hs9, hs8]; exact markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self)
  · rw [hStEq, hs9]; exact markBlockClean_of_mem List.mem_cons_self

private theorem trEnvStd3_lkEnvFrag_envFaithfulOk : TrEnvStd3 lkEnvFrag envFaithfulOk := by
  have hWfU := envFaithfulOk_bundle.2.1
  have hLeF := envFaithfulOk_bundle.2.2.1
  have hLeBaseOk : envLqb0Base.LE envFaithfulOk := VEnv.le_trans envLqb0Base_le_envFaithfulLqb0 hLeF
  have hLeEqOk : envEq.LE envFaithfulOk := VEnv.le_trans envEq_le_envLqb0Base' hLeBaseOk
  have hLePreOk : envPrelude.LE envFaithfulOk :=
    VEnv.le_trans envPrelude_le_envPreludeFullStd3
      (VEnv.le_trans envPreludeFullStd3_le_envLqb0Base hLeBaseOk)
  have hLeQuotOk : envQuot.LE envFaithfulOk :=
    VEnv.le_trans (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))) hLePreOk
  have hLeFalseOk : envFalse.LE envFaithfulOk :=
    VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
      (VEnv.le_trans (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le) hLePreOk)
  have hLeTrueOk : envTrue.LE envFaithfulOk :=
    VEnv.le_trans (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le) hLePreOk
  have hQInit0 : QuotInitialized envQuot := envEq.quotInitialized_addQuot
  have hQInit : QuotInitialized envFaithfulOk :=
    ⟨hLeQuotOk.1 _ _ hQInit0.1, hLeQuotOk.1 _ _ hQInit0.2.1, hLeQuotOk.1 _ _ hQInit0.2.2.1,
     hLeQuotOk.1 _ _ hQInit0.2.2.2.1, hLeQuotOk.2 _ hQInit0.2.2.2.2.1,
     hLeQuotOk.2 _ hQInit0.2.2.2.2.2⟩
  have hEqC := hLeEqOk.1 _ _ nv_quot_precond.1
  have hEqReflC := hLeEqOk.1 _ _ nv_quot_precond.2.1
  have hF := envFaithfulOk_bundle.2.2.2.1
  have hS0 : ∀ U Γ, envFaithfulOk.HasType U Γ (.sort .zero) (.sort (.succ .zero)) := fun _ _ =>
    .sortDF trivial trivial (fun _ => rfl)
  have hS1 : ∀ U Γ, envFaithfulOk.HasType U Γ (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    fun _ _ => .sortDF trivial trivial (fun _ => rfl)
  have hSU0 : ∀ Γ, envFaithfulOk.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    fun _ => .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
  have hNatTy : ∀ Γ, envFaithfulOk.HasType 0 Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hF.has_nat.nat_const rfl rfl (fun _ h => nomatch h)
      (fun _ h => nomatch h) .nil
  have hBoolTy : ∀ Γ, envFaithfulOk.HasType 0 Γ (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hF.has_bool.bool_const rfl rfl (fun _ h => nomatch h)
      (fun _ h => nomatch h) .nil
  have hNd1 : [lkNmU].Nodup := .cons (fun _ h => nomatch h) .nil
  have hNd2 : [lkNmU, lkNmV].Nodup :=
    List.nodup_cons.mpr ⟨fun h => lkStr1_ne (by decide : "u" ≠ "v") (List.mem_singleton.mp h),
      .cons (fun _ h => nomatch h) .nil⟩
  have hIdC : envFaithfulOk.constants vNameIdBool = some ⟨0, vIdBoolType⟩ := by
    have hne : vNameIdBool ≠ vNameOk :=
      vName_ne_of_root' (s1 := "idBool") (s2 := "ok") rfl rfl (by decide)
    simp [envFaithfulOk, envFaithfulId, VEnv.addDefEq, VEnv.addConstRaw, hne]
  have hOkC : envFaithfulOk.constants vNameOk = some ⟨0, vOkType⟩ := by
    simp [envFaithfulOk, VEnv.addConstRaw]
  have hCswC : envFaithfulOk.constants vNameCallSafeWithin = some ⟨0, vCallSafeWithinType⟩ :=
    hLeF.1 _ _ (by
      have hne : vNameCallSafeWithin ≠ vNameCallSafe := fun h =>
        (by decide : "CallSafeWithin" ≠ "CallSafe") (accelName_inj h)
      simp [envFaithfulLqb0, envLqb0Csw, VEnv.addDefEq, VEnv.addConstRaw, hne])
  have hFalseC : envFaithfulOk.constants vNameFalse = some ⟨0, .sort .zero⟩ :=
    hLeFalseOk.1 _ _ (by
      simpa [envFalse, vFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
        (addInduct_const_lookup vFalseDecl_wf).1 0 (by simp [vFalseDecl]))
  have hTrueC : envFaithfulOk.constants vNameTrue = some ⟨0, .sort .zero⟩ :=
    hLeTrueOk.1 _ _ (by
      simpa [envTrue, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
        (addInduct_const_lookup vTrueDecl_wf).1 0 (by simp [vTrueDecl]))
  have hTrueIntroC : envFaithfulOk.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
    hLeTrueOk.1 _ _ (by
      simpa [envTrue, vTrueDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps, VExpr.bvars,
        VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
        (addInduct_const_lookup vTrueDecl_wf).2.1 0 (by simp [vTrueDecl]) 0 (by simp [vTrueDecl]))
  have hOkIsTy : envFaithfulOk.IsType 0 [] vOkType := by
    have hLitTy : ∀ n : Nat, envFaithfulOk.HasType 0 [] (trNatLit n) (.const vNameNat []) := by
      intro n; induction n with
      | zero => exact VEnv.HasType.const (ls := []) hF.has_nat.zero_const rfl (fun _ h => nomatch h)
      | succ _ ih =>
        exact .appDF
          (VEnv.HasType.const (ls := []) hF.has_nat.succ_const rfl (fun _ h => nomatch h)) ih
    have hCswT :
        envFaithfulOk.HasType 0 [] (.const vNameCallSafeWithin []) vCallSafeWithinType := by
      have h0 : envFaithfulOk.HasType 0 [] (.const vNameCallSafeWithin [])
          (vCallSafeWithinType.instL []) := VEnv.HasType.const hCswC rfl (fun _ h => nomatch h)
      have hinst : vCallSafeWithinType.instL [] = vCallSafeWithinType :=
        VExpr.instL_id (U := 0)
          (VExpr.wf_of_wfBool (by decide : vCallSafeWithinType.wfBool 0 0 = true)).1
      rwa [hinst] at h0
    exact ⟨.zero,
      .appDF (.appDF (.appDF (.appDF hCswT (hLitTy _)) (hLitTy _)) (hLitTy _)) (hLitTy _)⟩
  have hFragMem : ∀ nm ci, lkEnvFrag.find? nm = some ci → (nm, ci) ∈ lkEnvFrag.constants := by
    intro nm ci hf; unfold LkEnv.find? at hf
    cases hfl : lkEnvFrag.constants.find? (fun p => p.1 == nm) with
    | none => rw [hfl] at hf; cases hf
    | some p =>
      rw [hfl] at hf; injection hf with hci
      have hmem := List.mem_of_find?_eq_some hfl
      have hbeq := List.find?_some hfl
      have hnm : p.1 = nm := eq_of_beq hbeq
      cases p; simp only at hnm hci; subst hnm hci; exact hmem
  have hU0 : lkLevelToVLevel [lkNmU] (.param lkNmU) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hU2 : lkLevelToVLevel [lkNmU, lkNmV] (.param lkNmU) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hV2 : lkLevelToVLevel [lkNmU, lkNmV] (.param lkNmV) = some (.param 1) := by
    have hne : lkNmU ≠ lkNmV := lkStr1_ne (by decide : "u" ≠ "v")
    simp [lkLevelToVLevel, lkLookupParamIdx, hne]
  have hQTyAt : ∀ U Γ, 0 < U → envFaithfulOk.HasType U Γ (.const vNameQuot [.param 0]) vQuotType :=
    fun _ Γ hU => by
      have hEq : vQuotType.instL [.param 0] = vQuotType := rfl
      rw [← hEq]
      exact VEnv.HasType.const (Γ := Γ) hQInit.1 rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hU)
  refine
    { env_wf := hWfU.toWFStd3.toWF, env_wfStd3 := hWfU.toWFStd3, quot_tr := fun _ => hQInit
    , consts_tr := fun nm ci hf => by
        have hmem := hFragMem nm ci hf
        simp only [lkEnvFrag, lkEnvFragPrelude, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          injection h with hnm hci <;> subst hnm hci
        · exact ⟨⟨0, vOkType⟩, hOkC, .nil, rfl,
            trExprS_callSafeWithinType_build envFaithfulOk lkEnvFrag {} progRet0 emptyInBuf 0 4,
            hOkIsTy⟩
        · exact ⟨⟨0, vIdBoolType⟩, hIdC, .nil, rfl, .forallE (.const rfl) (.const rfl),
            ⟨_, .forallEDF (hBoolTy _) (hBoolTy _)⟩⟩
        · exact ⟨⟨0, vCallSafeWithinType⟩, hCswC, .nil, rfl,
            .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
              (.forallE (.const rfl) (.sort rfl)))),
            ⟨_, .forallEDF (hNatTy _) (.forallEDF (hNatTy _) (.forallEDF (hNatTy _)
              (.forallEDF (hNatTy _) (hS0 _ _))))⟩⟩
        · exact ⟨⟨0, .sort (.succ .zero)⟩, hF.has_nat.nat_const, .nil, rfl, .sort rfl, ⟨_, hS1 _ _⟩⟩
        · -- `Quot.ind`
          have hQMkAt : ∀ Γ,
              envFaithfulOk.HasType 1 Γ (.const vNameQuotMk [.param 0]) vQuotMkType := fun Γ => by
            have hEq : vQuotMkType.instL [.param 0] = vQuotMkType := rfl
            rw [← hEq]
            exact VEnv.HasType.const (Γ := Γ) hQInit.2.1 rfl
              (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
          have hRelTy : envFaithfulOk.HasType 1 [.sort (.param 0)] vQuotRelTy _ :=
            .forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero)) (hS0 _ _))
          have hQ2 : envFaithfulOk.HasType 1 [vQuotRelTy, .sort (.param 0)]
              (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0])
              (.sort (.max (.succ .zero) (.param 0))) := by
            have h1 := VEnv.IsDefEq.appDF (hQTyAt 1 [vQuotRelTy, .sort (.param 0)] Nat.zero_lt_one)
              (.bvar (.succ .zero))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h2
          let betaTy :=
            VExpr.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0])
              (.sort .zero)
          let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
          have hMkA : envFaithfulOk.HasType 1 [.bvar 2, betaTy, vQuotRelTy, .sort (.param 0)]
              mkApp4 (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) := by
            have h1 := VEnv.IsDefEq.appDF (hQMkAt [.bvar 2, betaTy, vQuotRelTy, .sort (.param 0)])
              (.bvar (.succ (.succ (.succ .zero))))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ (.succ .zero)))
            have h3 := VEnv.IsDefEq.appDF h2 (.bvar .zero)
            simpa [VEnv.HasType, mkApp4, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
          have hQ4 : envFaithfulOk.HasType 1
              [.forallE (.bvar 2) (.app (.bvar 1) mkApp4), betaTy, vQuotRelTy, .sort (.param 0)]
              (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2])
              (.sort (.max (.succ .zero) (.param 0))) := by
            have h1 := VEnv.IsDefEq.appDF (hQTyAt 1
              [.forallE (.bvar 2) (.app (.bvar 1) mkApp4), betaTy, vQuotRelTy, .sort (.param 0)]
              Nat.zero_lt_one) (.bvar (.succ (.succ (.succ .zero))))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ (.succ .zero)))
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h2
          have hRetInd : envFaithfulOk.HasType 1
              [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2],
               .forallE (.bvar 2) (.app (.bvar 1) mkApp4), betaTy, vQuotRelTy, .sort (.param 0)]
              (.app (.bvar 2) (.bvar 0)) (.sort .zero) := by
            have hB : envFaithfulOk.HasType 1
                [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2],
                 .forallE (.bvar 2) (.app (.bvar 1) mkApp4), betaTy, vQuotRelTy, .sort (.param 0)]
                (.bvar 2)
                (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
                  (.sort .zero)) :=
              VEnv.HasType.bvar (.succ (.succ .zero))
            have hQ0 : envFaithfulOk.HasType 1
                [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2],
                 .forallE (.bvar 2) (.app (.bvar 1) mkApp4), betaTy, vQuotRelTy, .sort (.param 0)]
                (.bvar 0) (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) :=
              VEnv.HasType.bvar .zero
            simpa [VEnv.HasType, VExpr.inst] using VEnv.IsDefEq.appDF hB hQ0
          have hLsU0 : lkLevelsToVLevels [lkNmU] [.param lkNmU] = some [.param 0] := by
            simp [lkLevelsToVLevels, hU0]
          refine ⟨⟨1, vQuotIndType⟩, hQInit.2.2.2.1, hNd1, rfl, ?_,
            ⟨_, .forallEDF (hSU0 _) (.forallEDF hRelTy (.forallEDF (.forallEDF hQ2 (hS0 _ _))
              (.forallEDF (.forallEDF (.bvar (.succ (.succ .zero)))
                (.appDF (.bvar (.succ .zero)) hMkA))
                (.forallEDF hQ4 hRetInd))))⟩⟩
          exact .forallE (.sort hU0) (.forallE (.forallE (.bvar rfl)
            (.forallE (.bvar rfl) (.sort rfl)))
            (.forallE (.forallE (.app (.app (.const hLsU0) (.bvar rfl)) (.bvar rfl)) (.sort rfl))
              (.forallE (.forallE (.bvar rfl) (.app (.bvar rfl)
                (.app (.app (.app (.const hLsU0) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))
                (.forallE (.app (.app (.const hLsU0) (.bvar rfl)) (.bvar rfl))
                  (.app (.bvar rfl) (.bvar rfl))))))
        · -- `Quot.lift`
          have hEqAt : ∀ Γ, envFaithfulOk.HasType 2 Γ (.const vNameEq [.param 1])
              (.forallE (.sort (.param 1))
                (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := fun Γ => by
            have hEq : vEqType.instL [.param 1] =
                .forallE (.sort (.param 1))
                  (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) := rfl
            rw [← hEq]
            exact VEnv.HasType.const (Γ := Γ) hEqC rfl (fun l hl => by
              simp only [List.mem_singleton] at hl; subst hl; exact (by decide : 1 < 2))
          have hRelTy : envFaithfulOk.HasType 2 [.sort (.param 0)] vQuotRelTy _ :=
            .forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero)) (hS0 _ _))
          let ΓL4 : List VExpr :=
            [.forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
          have hRab : envFaithfulOk.HasType 2 (.bvar 4 :: .bvar 3 :: ΓL4)
              (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0]) (.sort .zero) := by
            have hR : envFaithfulOk.HasType 2 (.bvar 4 :: .bvar 3 :: ΓL4) (.bvar 4)
                (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
              VEnv.HasType.bvar (.succ (.succ (.succ (.succ .zero))))
            have h1 := VEnv.IsDefEq.appDF hR (.bvar (.succ .zero))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h2
          have hEqFaFb : envFaithfulOk.HasType 2
              (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
              (VExpr.apps (.const vNameEq [.param 1])
                [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]) (.sort .zero) := by
            have hFun : envFaithfulOk.HasType 2
                (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) :=
              VEnv.HasType.bvar (.succ (.succ (.succ .zero)))
            have hBeta : envFaithfulOk.HasType 2
                (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                (.bvar 4) (.sort (.param 1)) :=
              VEnv.HasType.bvar (.succ (.succ (.succ (.succ .zero))))
            have h1 : envFaithfulOk.HasType 2
                (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                (.app (.const vNameEq [.param 1]) (.bvar 4))
                (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
              simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using
                VEnv.IsDefEq.appDF (hEqAt _) hBeta
            have hFa : envFaithfulOk.HasType 2
                (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
              have hA : envFaithfulOk.HasType 2
                  (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                  (.bvar 2) (.bvar 6) := VEnv.HasType.bvar (.succ (.succ .zero))
              simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.appDF hFun hA
            have hFb : envFaithfulOk.HasType 2
                (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
              have hB : envFaithfulOk.HasType 2
                  (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: ΓL4)
                  (.bvar 1) (.bvar 6) := VEnv.HasType.bvar (.succ .zero)
              simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.appDF hFun hB
            have h2 := VEnv.IsDefEq.appDF h1 hFa
            have h3 := VEnv.IsDefEq.appDF h2 hFb
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
          have hQ5 : envFaithfulOk.HasType 2 (vQuotLiftSanity :: ΓL4)
              (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
              (.sort (.max (.succ .zero) (.param 0))) := by
            have h1 := VEnv.IsDefEq.appDF
              (hQTyAt 2 (vQuotLiftSanity :: ΓL4) (by decide))
              (.bvar (.succ (.succ (.succ (.succ .zero)))))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h2
          have hLsU2 : lkLevelsToVLevels [lkNmU, lkNmV] [.param lkNmU] = some [.param 0] := by
            simp [lkLevelsToVLevels, hU2]
          have hLsV2 : lkLevelsToVLevels [lkNmU, lkNmV] [.param lkNmV] = some [.param 1] := by
            simp [lkLevelsToVLevels, hV2]
          refine ⟨⟨2, vQuotLiftType⟩, hQInit.2.2.1, hNd2, rfl, ?_,
            ⟨_, .forallEDF (.sortDF (by decide : 0 < 2) (by decide : 0 < 2) (fun _ => rfl))
              (.forallEDF hRelTy
              (.forallEDF (.sortDF (by decide : 1 < 2) (by decide : 1 < 2) (fun _ => rfl))
                (.forallEDF (.forallEDF (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)))
                  (.forallEDF (.forallEDF (.bvar (.succ (.succ (.succ .zero))))
                    (.forallEDF (.bvar (.succ (.succ (.succ (.succ .zero)))))
                      (.forallEDF hRab hEqFaFb)))
                    (.forallEDF hQ5 (.bvar (.succ (.succ (.succ .zero)))))))))⟩⟩
          exact .forallE (.sort hU2) (.forallE (.forallE (.bvar rfl)
            (.forallE (.bvar rfl) (.sort rfl)))
            (.forallE (.sort hV2) (.forallE (.forallE (.bvar rfl) (.bvar rfl))
              (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl)
                (.forallE (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))
                  (.app (.app (.app (.const hLsV2) (.bvar rfl))
                    (.app (.bvar rfl) (.bvar rfl))) (.app (.bvar rfl) (.bvar rfl))))))
                (.forallE (.app (.app (.const hLsU2) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))))
        · -- `Quot.mk`
          have hQ3 : envFaithfulOk.HasType 1 [.bvar 1, vQuotRelTy, .sort (.param 0)]
              (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1])
              (.sort (.max (.succ .zero) (.param 0))) := by
            have h1 := VEnv.IsDefEq.appDF
              (hQTyAt 1 [.bvar 1, vQuotRelTy, .sort (.param 0)] Nat.zero_lt_one)
              (.bvar (.succ (.succ .zero)))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ .zero))
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h2
          have hLsU0 : lkLevelsToVLevels [lkNmU] [.param lkNmU] = some [.param 0] := by
            simp [lkLevelsToVLevels, hU0]
          refine ⟨⟨1, vQuotMkType⟩, hQInit.2.1, hNd1, rfl,
            .forallE (.sort hU0) (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
              (.forallE (.bvar rfl) (.app (.app (.const hLsU0) (.bvar rfl)) (.bvar rfl)))),
            ⟨_, .forallEDF (hSU0 _) (.forallEDF (.forallEDF (.bvar .zero)
              (.forallEDF (.bvar (.succ .zero)) (hS0 _ _)))
              (.forallEDF (.bvar (.succ .zero)) hQ3))⟩⟩
        · -- `Quot`
          have hMaxL : lkLevelToVLevel [lkNmU] (.max (.succ .zero) (.param lkNmU)) =
              some (.max (.succ .zero) (.param 0)) := by
            simp [lkLevelToVLevel, lkLookupParamIdx]
          refine ⟨⟨1, vQuotType⟩, hQInit.1, hNd1, rfl,
            .forallE (.sort hU0) (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
              (.sort hMaxL)),
            ⟨_, .forallEDF (hSU0 _) (.forallEDF (.forallEDF (.bvar .zero)
              (.forallEDF (.bvar (.succ .zero)) (hS0 _ _)))
              (.sortDF ⟨trivial, Nat.zero_lt_one⟩ ⟨trivial, Nat.zero_lt_one⟩ (fun _ => rfl)))⟩⟩
        · -- `Eq.refl`
          have hEqAt : envFaithfulOk.HasType 1 [.bvar 0, .sort (.param 0)]
              (.const vNameEq [.param 0]) vEqType := by
            have hEq : vEqType.instL [.param 0] = vEqType := rfl
            rw [← hEq]
            exact VEnv.HasType.const (Γ := [.bvar 0, .sort (.param 0)]) hEqC rfl
              (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
          have hEqApp : envFaithfulOk.HasType 1 [.bvar 0, .sort (.param 0)]
              (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0])
              (.sort .zero) := by
            have h1 := VEnv.IsDefEq.appDF hEqAt (.bvar (.succ .zero))
            have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
            have h3 := VEnv.IsDefEq.appDF h2 (.bvar .zero)
            simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
          have hLsEq : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] =
              some [.param 0] := by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
          refine ⟨⟨1, vEqReflType⟩, hEqReflC, hNd1, rfl,
            .forallE (.sort hU0) (.forallE (.bvar rfl)
              (.app (.app (.app (.const hLsEq) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))),
            ⟨_, .forallEDF (hSU0 _) (.forallEDF (.bvar .zero) hEqApp)⟩⟩
        · -- `Eq`
          refine ⟨⟨1, vEqType⟩, hEqC, hNd1, rfl,
            .forallE (.sort hU0) (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))),
            ⟨_, .forallEDF (hSU0 _) (.forallEDF (.bvar .zero)
              (.forallEDF (.bvar (.succ .zero)) (hS0 _ _)))⟩⟩
        · exact ⟨⟨0, .const vNameBool []⟩, hF.has_bool.true_const, .nil, rfl, .const rfl,
            ⟨_, hBoolTy _⟩⟩
        · exact ⟨⟨0, .const vNameBool []⟩, hF.has_bool.false_const, .nil, rfl, .const rfl,
            ⟨_, hBoolTy _⟩⟩
        · exact ⟨⟨0, .sort (.succ .zero)⟩, hF.has_bool.bool_const, .nil, rfl, .sort rfl,
            ⟨_, hS1 _ _⟩⟩
        · exact ⟨⟨0, .const vNameTrue []⟩, hTrueIntroC, .nil, rfl, .const rfl,
            ⟨_, .constDF hTrueC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil⟩⟩
        · exact ⟨⟨0, .sort .zero⟩, hTrueC, .nil, rfl, .sort rfl, ⟨_, hS0 _ _⟩⟩
        · exact ⟨⟨0, .sort .zero⟩, hFalseC, .nil, rfl, .sort rfl, ⟨_, hS0 _ _⟩⟩
    , defns_tr := fun nm dv hf _ => by
        have hfind : lkEnvFrag.find? nm = some (.defnInfo dv) := by
          unfold LkEnv.findDefn? at hf
          cases h0 : lkEnvFrag.find? nm with
          | none => rw [h0] at hf; cases hf
          | some ci => rw [h0] at hf; cases ci <;> cases hf; rfl
        have hmem := hFragMem nm (.defnInfo dv) hfind
        simp only [lkEnvFrag, lkEnvFragPrelude, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          cases h
        have hUnf : envFaithfulOk.IsDefEq 0 [] (.const vNameIdBool []) vIdBoolVal vIdBoolType := by
          have h0 : envFaithfulOk.IsDefEq 0 [] ((VExpr.const vNameIdBool []).instL [])
              (vIdBoolVal.instL []) (vIdBoolType.instL []) :=
            VEnv.IsDefEq.extra (df := vIdBoolDefEq) (Or.inr rfl) rfl (fun _ h => nomatch h)
          have h1 : (VExpr.const vNameIdBool []).instL [] = .const vNameIdBool [] := rfl
          have h2 : vIdBoolVal.instL [] = vIdBoolVal := VExpr.instL_id (U := 0)
            (VExpr.wf_of_wfBool (by decide : vIdBoolVal.wfBool 0 0 = true)).1
          have h3 : vIdBoolType.instL [] = vIdBoolType := VExpr.instL_id (U := 0)
            (VExpr.wf_of_wfBool (by decide : vIdBoolType.wfBool 0 0 = true)).1
          rw [h1, h2, h3] at h0; exact h0
        exact ⟨⟨0, vIdBoolType⟩, vIdBoolVal, hIdC, .lam (.const rfl) (.bvar rfl), hUnf⟩ }

/-- **Positive Witness 1 (`nv_pos1_incremental_prelude_faithful_fastpath`, `<= std3`):**
Incrementally builds `False`, `True`, `Bool`, `Eq`, `Quot`, `Nat`, `Accel.CallSafeWithin`,
`def idBool`, and `thm ok : CallSafeWithin progRet0 emptyInBuf 0 4 := Eq.refl.{1} Bool Bool.true`,
certifies `Std3CleanInv` + `TrEnvStd3 lkEnvFrag envFaithfulOk`, **fires BOTH
`const_proof_fastpath_sound_bounded` AND `const_proof_fastpath_sound_unbounded`** on
`h = .const "ok" []` (discharging `LkExprClosedStd3`, `HasTypeB`, `HasType`, `lkTrSpecGateB8`,
`lkTrSpecGate`, and `CallSafeWithin progRet0 emptyInBuf 0 4` in $O(1)$!), AND verifies Mode 3A
`moduleDag_preserves_Std3CleanInv` across the prelude → user-module boundary! -/
theorem nv_pos1_incremental_prelude_faithful_fastpath (H : OmegaInaccessible) :
    let h := LkExpr.const (lkStrName1 "ok") []
    let ty := lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4
    Std3CleanInv lkEnvFrag stFrag.clean ∧
    stFrag.clean (lkStrName1 "False") = true ∧
    stFrag.clean (lkStrName1 "True") = true ∧
    stFrag.clean (lkStrName1 "Bool") = true ∧
    stFrag.clean (lkStrName1 "Eq") = true ∧
    stFrag.clean (lkStrName1 "Quot") = true ∧
    stFrag.clean (lkStrName1 "idBool") = true ∧
    stFrag.clean (lkStrName1 "ok") = true ∧
    LkExprClosedStd3 lkEnvFrag h ∧
    HasTypeB (fun k => k ≤ 8) budFaithfulOk8 envFaithfulOk 0 (fun _ => 0) []
      (.const vNameOk []) (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) ∧
    envFaithfulOk.HasType 0 []
      (.const vNameOk []) (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) ∧
    lkTrSpecGateB8 budFaithfulOk8 envFaithfulOk lkEnvFrag h ty ∧
    lkTrSpecGate envFaithfulOk lkEnvFrag h ty ∧
    CallSafeWithin progRet0 emptyInBuf 0 4 ∧
    (let cleanDag := verifyModuleCleanHints lkEnvFrag (lkFullBodyMap lkEnvFrag)
        (mergeCleanMaps [stFragPrelude.clean])
        [⟨.single (lkStrName1 "idBool"), true⟩, ⟨.single (lkStrName1 "ok"), true⟩]
     Std3CleanInv lkEnvFrag cleanDag) := by
  obtain ⟨hInv, hVal, hInvPre, hValPre, hF, hT, hB, hE, hQ, hId, hOk⟩ := stFrag_inv_and_clean
  obtain ⟨hWfB, hWfU, _, hFaithB, hFaithT⟩ := envFaithfulOk_bundle
  have hTr := trEnvStd3_lkEnvFrag_envFaithfulOk
  have hEqv : (LkConstInfo.thmInfo lkOkThm).type.eqv
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4) = true := by
    simp [LkConstInfo.type, LkConstInfo.toConstantVal, lkOkThm, lkMkCallSafeWithinType,
      lkMkAppSpine, LkExpr.eqv, LkExpr.eqWith]
  have hOkBud : budFaithfulOk8.okConst (lkNameToVName (lkStrName1 "ok")) [] := by
    have hEq : lkNameToVName (lkStrName1 "ok") = vNameOk := rfl
    rw [hEq]; simp [budFaithfulOk8]
  have hFastB := const_proof_fastpath_sound_bounded hTr hWfB hFaithB hInv hVal hOk
    lkEnvFrag_find?_ok rfl hEqv hOkBud
  have hFastU := const_proof_fastpath_sound_unbounded H hTr hWfU hFaithT hInv hVal hOk
    lkEnvFrag_find?_ok rfl hEqv
  have hDag := moduleDag_preserves_Std3CleanInv
    (imports := [(lkEnvFragPrelude, stFragPrelude.clean)]) (mergedBase := lkEnvFragPrelude)
    (envM := lkEnvFrag)
    (fun m hm => by
      simp only [List.mem_singleton] at hm; subst hm
      exact ⟨hInvPre hValPre, lkEnvConstExt_refl _⟩)
    lkEnvFrag_constExt_prelude [.single (lkStrName1 "idBool"), .single (lkStrName1 "ok")]
  exact ⟨hInv hVal, hF, hT, hB, hE, hQ, hId, hOk, hFastB.1, hFastB.2.2.2.1, hFastB.2.2.2.2.1,
    hFastB.2.2.2.2.2.1, hFastU.2.2.2.2.1, hFastB.2.2.2.2.2.2, hDag⟩

/-! ### Positive Witness 1b: All 3 Canonical `std3` Axioms -/

private def lkIffStd3 : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Iff", [],
      .forallE .anonymous (.sort .zero) (.forallE .anonymous (.sort .zero) (.sort .zero) .default)
        .default⟩
    numParams := 2, numIndices := 0, all := [lkStrName1 "Iff"], ctors := []
    numNested := 0, isRec := false, isUnsafe := false }

private def lkNonemptyStd3 : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Nonempty", [lkNmU],
      .forallE .anonymous (.sort (.param lkNmU)) (.sort .zero) .default⟩
    numParams := 1, numIndices := 0, all := [lkStrName1 "Nonempty"], ctors := []
    numNested := 0, isRec := false, isUnsafe := false }

private def lkPropextAx : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "propext", [], lkCanonPropextType⟩, isUnsafe := false }

private def lkQuotSoundAx : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName2 "Quot" "sound", [lkNmU],
      lkCanonQuotSoundType lkNmU (.max (.succ .zero) (.param lkNmU))⟩, isUnsafe := false }

private def lkClassicalChoiceAx : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName2 "Classical" "choice", [lkNmU],
      lkCanonClassicalChoiceType lkNmU⟩, isUnsafe := false }

private def envStd3Axioms : LkEnv :=
  { constants :=
      [ (lkStrName2 "Classical" "choice", .axInfo lkClassicalChoiceAx)
      , (lkStrName2 "Quot" "sound", .axInfo lkQuotSoundAx)
      , (lkStrName1 "propext", .axInfo lkPropextAx)
      , (lkStrName1 "Nonempty", .inductInfo lkNonemptyStd3)
      , (lkStrName1 "Iff", .inductInfo lkIffStd3)
      , (lkStrName2 "Quot" "ind", .quotInfo lkQuotFragInd)
      , (lkStrName2 "Quot" "lift", .quotInfo lkQuotFragLift)
      , (lkStrName2 "Quot" "mk", .quotInfo lkQuotFragMk)
      , (lkStrName1 "Quot", .quotInfo lkQuotFragType)
      , (lkStrName2 "Eq" "refl", .ctorInfo lkEqReflCtorVal)
      , (lkStrName1 "Eq", .inductInfo lkEqIndVal) ]
  , quotInit := true }

/-- Positive verification that ALL THREE canonical `std3` axioms (`propext`, `Quot.sound`,
`Classical.choice`) pass canonical AST shape checking and `verifyModuleCleanHints`! -/
theorem nv_pos1b_all_three_std3_axioms_clean :
    let blocks : List LkHintedBlock :=
      [ ⟨.inductBlock [lkStrName1 "Eq", lkStrName2 "Eq" "refl"], true⟩
      , ⟨.quotBlock, true⟩
      , ⟨.inductBlock [lkStrName1 "Iff"], true⟩
      , ⟨.inductBlock [lkStrName1 "Nonempty"], true⟩
      , ⟨.single (lkStrName1 "propext"), true⟩
      , ⟨.single (lkStrName2 "Quot" "sound"), true⟩
      , ⟨.single (lkStrName2 "Classical" "choice"), true⟩ ]
    let cl := verifyModuleCleanHints envStd3Axioms (lkFullBodyMap envStd3Axioms)
      (fun _ => false) blocks
    Std3CleanInv envStd3Axioms cl ∧
    cl (lkStrName1 "propext") = true ∧
    cl (lkStrName2 "Quot" "sound") = true ∧
    cl (lkStrName2 "Classical" "choice") = true := by
  have hSnd := verifyModuleCleanHints_sound (baseEnv := {}) (env' := envStd3Axioms)
    (fun _ _ h => nomatch h) std3CleanInv_empty (lkFullBodyMap envStd3Axioms)
    [ ⟨.inductBlock [lkStrName1 "Eq", lkStrName2 "Eq" "refl"], true⟩, ⟨.quotBlock, true⟩
    , ⟨.inductBlock [lkStrName1 "Iff"], true⟩, ⟨.inductBlock [lkStrName1 "Nonempty"], true⟩
    , ⟨.single (lkStrName1 "propext"), true⟩, ⟨.single (lkStrName2 "Quot" "sound"), true⟩
    , ⟨.single (lkStrName2 "Classical" "choice"), true⟩ ]
  have hFPr : envStd3Axioms.find? (lkStrName1 "propext") = some (.axInfo lkPropextAx) := by
    simp [envStd3Axioms, LkEnv.find?, lkStr2_str1_beq_false]
  have hFQs : envStd3Axioms.find? (lkStrName2 "Quot" "sound") = some (.axInfo lkQuotSoundAx) := by
    simp [envStd3Axioms, LkEnv.find?, lkStr2_beq_false_fst (by decide : "Classical" ≠ "Quot")]
  have hFCc : envStd3Axioms.find? (lkStrName2 "Classical" "choice") =
      some (.axInfo lkClassicalChoiceAx) := by simp [envStd3Axioms, LkEnv.find?]
  have hFNe : envStd3Axioms.find? (lkStrName1 "Nonempty") = some (.inductInfo lkNonemptyStd3) := by
    simp [envStd3Axioms, LkEnv.find?, lkStr2_str1_beq_false,
      lkStr1_beq_false (by decide : "propext" ≠ "Nonempty")]
  have hFIff : envStd3Axioms.find? (lkStrName1 "Iff") = some (.inductInfo lkIffStd3) := by
    simp [envStd3Axioms, LkEnv.find?, lkStr2_str1_beq_false,
      lkStr1_beq_false (by decide : "propext" ≠ "Iff"),
      lkStr1_beq_false (by decide : "Nonempty" ≠ "Iff")]
  have hFQ : envStd3Axioms.find? (lkStrName1 "Quot") = some (.quotInfo lkQuotFragType) ∧
      envStd3Axioms.find? (lkStrName2 "Quot" "mk") = some (.quotInfo lkQuotFragMk) ∧
      envStd3Axioms.find? (lkStrName2 "Quot" "lift") = some (.quotInfo lkQuotFragLift) ∧
      envStd3Axioms.find? (lkStrName2 "Quot" "ind") = some (.quotInfo lkQuotFragInd) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [envStd3Axioms, LkEnv.find?, lkStr1_str2_beq_false, lkStr2_str1_beq_false,
        lkStr1_beq_false (by decide : "propext" ≠ "Quot"),
        lkStr1_beq_false (by decide : "Nonempty" ≠ "Quot"),
        lkStr1_beq_false (by decide : "Iff" ≠ "Quot"),
        lkStr2_beq_false_fst (by decide : "Classical" ≠ "Quot"),
        lkStr2_beq_false_snd (by decide : "sound" ≠ "mk"),
        lkStr2_beq_false_snd (by decide : "sound" ≠ "lift"),
        lkStr2_beq_false_snd (by decide : "sound" ≠ "ind"),
        lkStr2_beq_false_snd (by decide : "ind" ≠ "mk"),
        lkStr2_beq_false_snd (by decide : "ind" ≠ "lift"),
        lkStr2_beq_false_snd (by decide : "lift" ≠ "mk")]
  have hFEq : envStd3Axioms.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndVal) ∧
      envStd3Axioms.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflCtorVal) := by
    refine ⟨?_, ?_⟩ <;>
      simp [envStd3Axioms, LkEnv.find?, lkStr1_str2_beq_false, lkStr2_str1_beq_false,
        lkStr1_beq_false (by decide : "propext" ≠ "Eq"),
        lkStr1_beq_false (by decide : "Nonempty" ≠ "Eq"),
        lkStr1_beq_false (by decide : "Iff" ≠ "Eq"),
        lkStr1_beq_false (by decide : "Quot" ≠ "Eq"),
        lkStr2_beq_false_fst (by decide : "Classical" ≠ "Eq"),
        lkStr2_beq_false_fst (by decide : "Quot" ≠ "Eq")]
  let c0 : LkName → Bool := fun _ => false
  let c1 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c0
    ⟨.inductBlock [lkStrName1 "Eq", lkStrName2 "Eq" "refl"], true⟩
  let c2 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c1 ⟨.quotBlock, true⟩
  let c3 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c2
    ⟨.inductBlock [lkStrName1 "Iff"], true⟩
  let c4 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c3
    ⟨.inductBlock [lkStrName1 "Nonempty"], true⟩
  let c5 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c4
    ⟨.single (lkStrName1 "propext"), true⟩
  let c6 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c5
    ⟨.single (lkStrName2 "Quot" "sound"), true⟩
  let c7 := verifyBlockCleanHint envStd3Axioms (lkFullBodyMap envStd3Axioms) c6
    ⟨.single (lkStrName2 "Classical" "choice"), true⟩
  have hc1 : c1 = markBlockClean c0 [lkStrName1 "Eq", lkStrName2 "Eq" "refl"] := by
    simp [c1, verifyBlockCleanHint, checkInductBlockClean, hFEq.1, hFEq.2,
      lkConstInfoIsInductFamily, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "Eq" (by decide), not_quotPrimBool_str2 "Eq" "refl" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkEqIndVal, lkEqReflCtorVal, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hc1Eq : c1 (lkStrName1 "Eq") = true := by
    rw [hc1]; exact markBlockClean_of_mem List.mem_cons_self
  have hc2 : c2 = markBlockClean c1 lkQuotBlockNames := by
    simp [c2, verifyBlockCleanHint, checkQuotBlockClean, lkQuotBlockNames, hFQ.1, hFQ.2.1,
      hFQ.2.2.1, hFQ.2.2.2, lkConstInfoIsQuot, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      lkQuotNameMatchesKindBool, lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs,
      lkConstInfoDirectDeps, lkConstInfoDirectNames, lkQuotFragType, lkQuotFragMk, lkQuotFragLift,
      lkQuotFragInd, lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
      lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar, hc1Eq]
  have hc3 : c3 = markBlockClean c2 [lkStrName1 "Iff"] := by
    simp [c3, verifyBlockCleanHint, checkInductBlockClean, hFIff, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool, not_quotPrimBool_str1 "Iff" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkIffStd3, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hc4 : c4 = markBlockClean c3 [lkStrName1 "Nonempty"] := by
    simp [c4, verifyBlockCleanHint, checkInductBlockClean, hFNe, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "Nonempty" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectDeps, lkConstInfoDirectNames, lkNonemptyStd3,
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts,
      LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar]
  have hc4Iff : c4 (lkStrName1 "Iff") = true := by
    rw [hc4, hc3]; exact markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self)
  have hc4Eq : c4 (lkStrName1 "Eq") = true := by
    rw [hc4, hc3, hc2]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old hc1Eq))
  have hc5 : c5 = markBlockClean c4 [lkStrName1 "propext"] := by
    simp [c5, verifyBlockCleanHint, hFPr, lkOleanHasUnprunedBody, checkSingleDeclClean,
      lkConstInfoIsSingleNonInd, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      lkIsCanonStd3AxiomBool, lkIsCanonPropextAxiomBool,
      not_quotPrimBool_str1 "propext" (by decide), lkConstInfoClosedInLParamsBool,
      lkConstInfoDeclExprs, lkConstInfoDirectNames, lkPropextAx, lkCanonPropextType, lkMkAppSpine,
      LkExpr.eqv, LkExpr.eqWith, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar, hc4Iff, hc4Eq]
  have hc5Q : c5 (lkStrName1 "Quot") = true := by
    rw [hc5, hc4, hc3, hc2]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_mem List.mem_cons_self)))
  have hc5QMk : c5 (lkStrName2 "Quot" "mk") = true := by
    rw [hc5, hc4, hc3, hc2]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_old
      (markBlockClean_of_mem (by simp [lkQuotBlockNames]))))
  have hc5Eq : c5 (lkStrName1 "Eq") = true := by rw [hc5]; exact markBlockClean_of_old hc4Eq
  have hc6 : c6 = markBlockClean c5 [lkStrName2 "Quot" "sound"] := by
    have hQsSafe : lkIsCanonQuotSoundAxiomBool lkQuotSoundAx = true := by
      simp [lkIsCanonQuotSoundAxiomBool, lkQuotSoundAx, lkCanonQuotSoundType, lkMkAppSpine,
        LkExpr.eqv, LkExpr.eqWith]
    have hNotQ : lkNameIsQuotPrimitiveBool (lkStrName2 "Quot" "sound") = false := by
      simp [lkNameIsQuotPrimitiveBool, lkStr2_str1_beq_false,
        lkStr2_beq_false_snd (by decide : "sound" ≠ "mk"),
        lkStr2_beq_false_snd (by decide : "sound" ≠ "lift"),
        lkStr2_beq_false_snd (by decide : "sound" ≠ "ind")]
    have hChk6 : checkSingleDeclClean envStd3Axioms c5 (lkStrName2 "Quot" "sound") = true := by
      have hSafe6 : lkConstInfoSafeStd3Bool (lkStrName2 "Quot" "sound")
          (.axInfo lkQuotSoundAx) = true := by
        have hDecl6 : lkConstInfoIsSafeDeclBool (lkStrName2 "Quot" "sound")
            (.axInfo lkQuotSoundAx) = true := by
          simp [lkConstInfoIsSafeDeclBool, lkIsCanonStd3AxiomBool, lkQuotSoundAx, hNotQ,
            lkIsCanonQuotSoundAxiomBool, lkCanonQuotSoundType, lkMkAppSpine, LkExpr.eqv,
            LkExpr.eqWith]
        have hCl6 : lkConstInfoClosedInLParamsBool (.axInfo lkQuotSoundAx) = true := by
          simp [lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, LkConstInfo.levelParams,
            LkConstInfo.toConstantVal, lkQuotSoundAx, lkCanonQuotSoundType, lkMkAppSpine,
            lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
            LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
            LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
        simp [lkConstInfoSafeStd3Bool, hDecl6, hCl6]
      have hDeps6 : (lkConstInfoDeclExprs (.axInfo lkQuotSoundAx)).all
          (fun e => (lkExprConsts e).all c5) = true := by
        simp [lkConstInfoDeclExprs, lkQuotSoundAx, lkCanonQuotSoundType, lkMkAppSpine,
          lkExprConsts, hc5Q, hc5QMk, hc5Eq]
      simp [checkSingleDeclClean, hFQs, lkConstInfoIsSingleNonInd, hSafe6, lkConstInfoDirectNames,
        hDeps6]
    simp [c6, verifyBlockCleanHint, hFQs, lkOleanHasUnprunedBody, hChk6]
  have hc6Ne : c6 (lkStrName1 "Nonempty") = true := by
    rw [hc6, hc5, hc4]
    exact markBlockClean_of_old (markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self))
  have hc7 : c7 = markBlockClean c6 [lkStrName2 "Classical" "choice"] := by
    have hChk7 :
        checkSingleDeclClean envStd3Axioms c6 (lkStrName2 "Classical" "choice") = true := by
      have hDecl7 : lkConstInfoIsSafeDeclBool (lkStrName2 "Classical" "choice")
          (.axInfo lkClassicalChoiceAx) = true := by
        simp [lkConstInfoIsSafeDeclBool, lkIsCanonStd3AxiomBool, lkClassicalChoiceAx,
          not_quotPrimBool_str2 "Classical" "choice" (by decide),
          lkIsCanonClassicalChoiceAxiomBool, lkCanonClassicalChoiceType, LkExpr.eqv, LkExpr.eqWith]
      have hCl7 : lkConstInfoClosedInLParamsBool (.axInfo lkClassicalChoiceAx) = true := by
        simp [lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, LkConstInfo.levelParams,
          LkConstInfo.toConstantVal, lkClassicalChoiceAx, lkCanonClassicalChoiceType,
          lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
          LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
          LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
      have hSafe7 : lkConstInfoSafeStd3Bool (lkStrName2 "Classical" "choice")
          (.axInfo lkClassicalChoiceAx) = true := by simp [lkConstInfoSafeStd3Bool, hDecl7, hCl7]
      have hDeps7 : (lkConstInfoDeclExprs (.axInfo lkClassicalChoiceAx)).all
          (fun e => (lkExprConsts e).all c6) = true := by
        simp [lkConstInfoDeclExprs, lkClassicalChoiceAx, lkCanonClassicalChoiceType, lkExprConsts,
          hc6Ne]
      simp [checkSingleDeclClean, hFCc, lkConstInfoIsSingleNonInd, hSafe7, lkConstInfoDirectNames,
        hDeps7]
    simp [c7, verifyBlockCleanHint, hFCc, lkOleanHasUnprunedBody, hChk7]
  exact ⟨hSnd,
    by change c7 (lkStrName1 "propext") = true; rw [hc7, hc6, hc5]
       exact markBlockClean_of_old (markBlockClean_of_old
         (markBlockClean_of_mem List.mem_cons_self)),
    by change c7 (lkStrName2 "Quot" "sound") = true; rw [hc7, hc6]
       exact markBlockClean_of_old (markBlockClean_of_mem List.mem_cons_self),
    by change c7 (lkStrName2 "Classical" "choice") = true; rw [hc7]
       exact markBlockClean_of_mem List.mem_cons_self⟩

/-! ## 4. Positive Witness 2: Mutual Inductive Block (`Even` / `Odd`) -/

private def lkEvenNm : LkName := lkStrName1 "Even"
private def lkOddNm : LkName := lkStrName1 "Odd"
private def lkEvenZeroNm : LkName := lkStrName2 "Even" "zero"
private def lkEvenSuccNm : LkName := lkStrName2 "Even" "succ"
private def lkOddSuccNm : LkName := lkStrName2 "Odd" "succ"
private def lkEvenRecNm : LkName := lkStrName2 "Even" "rec"
private def lkOddRecNm : LkName := lkStrName2 "Odd" "rec"

private def lkEvenOddBlock : List LkName :=
  [lkEvenNm, lkOddNm, lkEvenZeroNm, lkEvenSuccNm, lkOddSuccNm, lkEvenRecNm, lkOddRecNm]

private def lkEvenInd : LkInductiveVal :=
  { toConstantVal := ⟨lkEvenNm, [], .sort .zero⟩
    numParams := 0, numIndices := 0, all := [lkEvenNm, lkOddNm]
    ctors := [lkEvenZeroNm, lkEvenSuccNm], numNested := 0, isRec := true, isUnsafe := false }

private def lkOddInd : LkInductiveVal :=
  { toConstantVal := ⟨lkOddNm, [], .sort .zero⟩
    numParams := 0, numIndices := 0, all := [lkEvenNm, lkOddNm]
    ctors := [lkOddSuccNm], numNested := 0, isRec := true, isUnsafe := false }

private def lkEvenZeroCtor : LkConstructorVal :=
  { toConstantVal := ⟨lkEvenZeroNm, [], .const lkEvenNm []⟩
    induct := lkEvenNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

private def lkEvenSuccCtor : LkConstructorVal :=
  { toConstantVal := ⟨lkEvenSuccNm, [],
      .forallE .anonymous (.const lkOddNm []) (.const lkEvenNm []) .default⟩
    induct := lkEvenNm, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false }

private def lkOddSuccCtor : LkConstructorVal :=
  { toConstantVal := ⟨lkOddSuccNm, [],
      .forallE .anonymous (.const lkEvenNm []) (.const lkOddNm []) .default⟩
    induct := lkOddNm, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false }

private def lkEvenRec : LkRecursorVal :=
  { toConstantVal := ⟨lkEvenRecNm, [],
      .forallE .anonymous (.sort .zero) (.forallE .anonymous (.sort .zero)
        (.forallE .anonymous (.const lkEvenNm []) (.bvar 2) .default) .default) .default⟩
    all := [lkEvenNm, lkOddNm], numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3
    rules := [⟨lkEvenZeroNm, 0, .const lkEvenNm []⟩, ⟨lkEvenSuccNm, 1, .const lkOddNm []⟩]
    k := false, isUnsafe := false }

private def lkOddRec : LkRecursorVal :=
  { toConstantVal := ⟨lkOddRecNm, [],
      .forallE .anonymous (.sort .zero) (.forallE .anonymous (.sort .zero)
        (.forallE .anonymous (.const lkOddNm []) (.bvar 1) .default) .default) .default⟩
    all := [lkEvenNm, lkOddNm], numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3
    rules := [⟨lkOddSuccNm, 1, .const lkEvenNm []⟩], k := false, isUnsafe := false }

private def envEvenOdd : LkEnv :=
  { constants :=
      [ (lkEvenNm, .inductInfo lkEvenInd), (lkOddNm, .inductInfo lkOddInd)
      , (lkEvenZeroNm, .ctorInfo lkEvenZeroCtor), (lkEvenSuccNm, .ctorInfo lkEvenSuccCtor)
      , (lkOddSuccNm, .ctorInfo lkOddSuccCtor), (lkEvenRecNm, .recInfo lkEvenRec)
      , (lkOddRecNm, .recInfo lkOddRec) ] }

/-- **Positive Witness 2 (`nv_pos2_mutual_inductive_even_odd`, `<= std3`):**
Mutual inductive block `Even`/`Odd` (7 constants) verified atomically in BOTH incremental mode
(`lkCleanCacheStep`) AND Mode 3B (`verifyModuleCleanHints`), while `.single Even` alone is
rejected! -/
theorem nv_pos2_mutual_inductive_even_odd :
    let stInc := lkCleanCacheStep envEvenOdd (.addInductBlock lkEvenOddBlock)
      LkCleanCacheState.empty
    let cl3B := verifyModuleCleanHints envEvenOdd (lkFullBodyMap envEvenOdd) (fun _ => false)
      [⟨.inductBlock lkEvenOddBlock, true⟩]
    Std3CleanInv envEvenOdd stInc.clean ∧
    (∀ c ∈ lkEvenOddBlock, stInc.clean c = true) ∧
    Std3CleanInv envEvenOdd cl3B ∧
    (∀ c ∈ lkEvenOddBlock, cl3B c = true) ∧
    checkSingleDeclClean envEvenOdd (fun _ => false) lkEvenNm = false := by
  have hExt : LkEnvConstExt {} envEvenOdd := fun _ _ h => nomatch h
  have hInc := lkCleanCacheStep_preserves_inv_mono (st := LkCleanCacheState.empty)
    (ev := .addInductBlock lkEvenOddBlock) hExt (fun _ => std3CleanInv_empty) rfl
  have h3B := verifyModuleCleanHints_sound hExt std3CleanInv_empty (lkFullBodyMap envEvenOdd)
    [⟨.inductBlock lkEvenOddBlock, true⟩]
  have hFinds :
      envEvenOdd.find? lkEvenNm = some (.inductInfo lkEvenInd) ∧
      envEvenOdd.find? lkOddNm = some (.inductInfo lkOddInd) ∧
      envEvenOdd.find? lkEvenZeroNm = some (.ctorInfo lkEvenZeroCtor) ∧
      envEvenOdd.find? lkEvenSuccNm = some (.ctorInfo lkEvenSuccCtor) ∧
      envEvenOdd.find? lkOddSuccNm = some (.ctorInfo lkOddSuccCtor) ∧
      envEvenOdd.find? lkEvenRecNm = some (.recInfo lkEvenRec) ∧
      envEvenOdd.find? lkOddRecNm = some (.recInfo lkOddRec) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [envEvenOdd, LkEnv.find?, lkEvenNm, lkOddNm, lkEvenZeroNm, lkEvenSuccNm, lkOddSuccNm,
        lkEvenRecNm, lkOddRecNm, lkStr1_str2_beq_false,
        lkStr1_beq_false (by decide : "Even" ≠ "Odd"),
        lkStr2_beq_false_fst (by decide : "Even" ≠ "Odd"),
        lkStr2_beq_false_fst (by decide : "Odd" ≠ "Even"),
        lkStr2_beq_false_snd (by decide : "zero" ≠ "succ"),
        lkStr2_beq_false_snd (by decide : "zero" ≠ "rec"),
        lkStr2_beq_false_snd (by decide : "succ" ≠ "rec")]
  have hChkB : checkInductBlockClean envEvenOdd (fun _ => false) lkEvenOddBlock = true := by
    simp only [checkInductBlockClean, lkEvenOddBlock, List.isEmpty_cons, Bool.not_false,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hFinds.1, hFinds.2.1,
      hFinds.2.2.1, hFinds.2.2.2.1, hFinds.2.2.2.2.1, hFinds.2.2.2.2.2.1, hFinds.2.2.2.2.2.2]
    simp [lkConstInfoIsInductFamily, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkEvenInd, lkOddInd, lkEvenZeroCtor, lkEvenSuccCtor, lkOddSuccCtor,
      lkEvenRec, lkOddRec, lkEvenNm, lkOddNm, lkEvenZeroNm, lkEvenSuccNm, lkOddSuccNm,
      lkEvenRecNm, lkOddRecNm, not_quotPrimBool_str1 "Even" (by decide),
      not_quotPrimBool_str1 "Odd" (by decide), not_quotPrimBool_str2 "Even" "zero" (by decide),
      not_quotPrimBool_str2 "Even" "succ" (by decide),
      not_quotPrimBool_str2 "Odd" "succ" (by decide),
      not_quotPrimBool_str2 "Even" "rec" (by decide),
      not_quotPrimBool_str2 "Odd" "rec" (by decide),
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts,
      LkConstInfo.levelParams, LkConstInfo.toConstantVal, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
      LkLevel.structHasMVar]
  have hSingleF : checkSingleDeclClean envEvenOdd (fun _ => false) lkEvenNm = false := by
    simp [checkSingleDeclClean, hFinds.1, lkConstInfoIsSingleNonInd]
  refine ⟨hInc, ?_, h3B, ?_, hSingleF⟩
  · intro c hc
    simp only [lkCleanCacheStep, LkCleanCacheState.empty, hChkB, ↓reduceIte]
    exact markBlockClean_of_mem hc
  · intro c hc
    simp only [verifyModuleCleanHints, List.foldl, verifyBlockCleanHint, Bool.not_true,
      Bool.false_eq_true, hChkB, ↓reduceIte]
    exact markBlockClean_of_mem hc

/-! ## 5. All 5 Adversarial Negative Witnesses (`<= std3`) -/

private def lkBadSorryThm : LkTheoremVal :=
  { toConstantVal := ⟨lkStrName1 "bad", [], .const (lkStrName1 "True") []⟩
    value := .app (.const (lkStrName1 "sorryAx") [.zero]) (.const (lkStrName1 "True") [])
    all := [lkStrName1 "bad"] }

private def envNegSorry : LkEnv :=
  { constants :=
      [ (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (lkStrName1 "sorryAx", .axInfo lkSorryAxPollutedVal)
      , (lkStrName1 "bad", .thmInfo lkBadSorryThm) ] }

/-- **Adversarial Negative Witness 1 (`nv_neg1_forged_hint_sorryAx_rejected`):**
Forged `hint = true` on `sorryAx` and `thm bad := sorryAx.{0} True` -> `verifyModuleCleanHints`
REJECTS both (`clean' sorryAx = false ∧ clean' bad = false`), preserves `Std3CleanInv`, AND any
forged map marking `sorryAx` or `bad` clean violates `Std3CleanInv`! -/
theorem nv_neg1_forged_hint_sorryAx_rejected :
    let blocks : List LkHintedBlock :=
      [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
      , ⟨.single (lkStrName1 "sorryAx"), true⟩
      , ⟨.single (lkStrName1 "bad"), true⟩ ]
    let clean' := verifyModuleCleanHints envNegSorry (lkFullBodyMap envNegSorry)
      (fun _ => false) blocks
    Std3CleanInv envNegSorry clean' ∧
    clean' (lkStrName1 "True") = true ∧
    clean' (lkStrName1 "sorryAx") = false ∧
    clean' (lkStrName1 "bad") = false ∧
    (∀ forged : LkName → Bool,
      forged (lkStrName1 "sorryAx") = true → ¬ Std3CleanInv envNegSorry forged) ∧
    (∀ forged : LkName → Bool,
      forged (lkStrName1 "bad") = true → ¬ Std3CleanInv envNegSorry forged) := by
  have hSnd := verifyModuleCleanHints_sound (baseEnv := {}) (env' := envNegSorry)
    (fun _ _ h => nomatch h) std3CleanInv_empty (lkFullBodyMap envNegSorry)
    [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
    , ⟨.single (lkStrName1 "sorryAx"), true⟩, ⟨.single (lkStrName1 "bad"), true⟩ ]
  have hFTrue : envNegSorry.find? (lkStrName1 "True") = some (.inductInfo lkTrueIndVal) := by
    simp [envNegSorry, LkEnv.find?]
  have hFIntro : envNegSorry.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo lkTrueIntroCtorVal) := by
    simp [envNegSorry, LkEnv.find?, lkStr1_str2_beq_false]
  have hFSorry :
      envNegSorry.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) := by
    simp [envNegSorry, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "sorryAx"),
      lkStr2_str1_beq_false]
  have hFBad : envNegSorry.find? (lkStrName1 "bad") = some (.thmInfo lkBadSorryThm) := by
    simp [envNegSorry, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "bad"),
      lkStr1_beq_false (by decide : "sorryAx" ≠ "bad"), lkStr2_str1_beq_false]
  have hSorryUnsafe :
      lkConstInfoSafeStd3Bool (lkStrName1 "sorryAx") (.axInfo lkSorryAxPollutedVal) = false := by
    simp [lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool, lkIsCanonStd3AxiomBool,
      lkStr1_beq_false (by decide : "sorryAx" ≠ "propext"), lkStr1_str2_beq_false]
  let c1 := verifyBlockCleanHint envNegSorry (lkFullBodyMap envNegSorry) (fun _ => false)
    ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
  have hc1 : c1 = markBlockClean (fun _ => false)
      [lkStrName1 "True", lkStrName2 "True" "intro"] := by
    simp [c1, verifyBlockCleanHint, checkInductBlockClean, hFTrue, hFIntro,
      lkConstInfoIsInductFamily, lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "True" (by decide), not_quotPrimBool_str2 "True" "intro" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkTrueIndVal, lkTrueIntroCtorVal, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hc1Sorry : c1 (lkStrName1 "sorryAx") = false := by
    rw [hc1]
    exact markBlockClean_of_not_mem (by
      simp [lkStr1_ne (by decide : "sorryAx" ≠ "True"), lkStr1_ne_str2])
  have hc1Bad : c1 (lkStrName1 "bad") = false := by
    rw [hc1]
    exact markBlockClean_of_not_mem (by
      simp [lkStr1_ne (by decide : "bad" ≠ "True"), lkStr1_ne_str2])
  let c2 := verifyBlockCleanHint envNegSorry (lkFullBodyMap envNegSorry) c1
    ⟨.single (lkStrName1 "sorryAx"), true⟩
  have hc2 : c2 = c1 := by
    simp [c2, verifyBlockCleanHint, hFSorry, checkSingleDeclClean, hSorryUnsafe]
  let c3 := verifyBlockCleanHint envNegSorry (lkFullBodyMap envNegSorry) c2
    ⟨.single (lkStrName1 "bad"), true⟩
  have hc3 : c3 = c2 := by
    have hChkBad : checkSingleDeclClean envNegSorry c2 (lkStrName1 "bad") = false := by
      rw [hc2]
      simp [checkSingleDeclClean, hFBad, lkConstInfoDeclExprs, lkBadSorryThm, lkExprConsts,
        hc1Sorry]
    simp [c3, verifyBlockCleanHint, hFBad, hChkBad]
  have hNoSorry : ∀ forged : LkName → Bool,
      forged (lkStrName1 "sorryAx") = true → ¬ Std3CleanInv envNegSorry forged := by
    intro forged hf hinv
    obtain ⟨_, _, hsafe, _⟩ := hinv (lkStrName1 "sorryAx") hf
    have hb := (lkConstSafeStd3_iff_bool hFSorry).mp hsafe
    rw [hSorryUnsafe] at hb; cases hb
  have hNoBad : ∀ forged : LkName → Bool,
      forged (lkStrName1 "bad") = true → ¬ Std3CleanInv envNegSorry forged := by
    intro forged hf hinv
    obtain ⟨_, _, _, hdeps⟩ := hinv (lkStrName1 "bad") hf
    have hstep : LkConstStep envNegSorry (lkStrName1 "bad") (lkStrName1 "sorryAx") :=
      ⟨_, hFBad, Or.inr ⟨lkBadSorryThm.value, by simp [lkConstInfoDeclExprs, lkBadSorryThm],
        by simp [lkBadSorryThm, lkExprConsts]⟩⟩
    exact hNoSorry forged (hdeps _ hstep) hinv
  exact ⟨hSnd,
    by change c3 (lkStrName1 "True") = true; rw [hc3, hc2, hc1]
       exact markBlockClean_of_mem List.mem_cons_self,
    by change c3 (lkStrName1 "sorryAx") = false; rw [hc3, hc2]; exact hc1Sorry,
    by change c3 (lkStrName1 "bad") = false; rw [hc3, hc2]; exact hc1Bad,
    hNoSorry, hNoBad⟩

private def lkSpoofedPropext : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "propext", [], .const (lkStrName1 "False") []⟩, isUnsafe := false }

private def lkShadowedQuotDef : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "Quot", [], .sort .zero⟩
    value := .const (lkStrName1 "False") [], hints := .abbrevHint, safety := .safeDef
    all := [lkStrName1 "Quot"] }

private def envNegSpoofPropext : LkEnv :=
  { constants :=
      [ (lkStrName1 "False", .inductInfo lkFalseIndVal)
      , (lkStrName1 "propext", .axInfo lkSpoofedPropext)
      , (lkStrName1 "Quot", .defnInfo lkShadowedQuotDef) ] }

/-- **Adversarial Negative Witness 2 (`nv_neg2_forged_hint_spoofed_propext_rejected`):**
Forged `hint = true` on `axiom propext : False` and shadowed `def Quot : Prop := False` ->
REJECTED by BOTH Mode 3B AND incremental `lkCleanCacheStep`, and `¬ Std3CleanInv` for forged map!
-/
theorem nv_neg2_forged_hint_spoofed_propext_rejected :
    let blocks : List LkHintedBlock :=
      [ ⟨.inductBlock [lkStrName1 "False"], true⟩
      , ⟨.single (lkStrName1 "propext"), true⟩
      , ⟨.single (lkStrName1 "Quot"), true⟩ ]
    let clean' := verifyModuleCleanHints envNegSpoofPropext (lkFullBodyMap envNegSpoofPropext)
      (fun _ => false) blocks
    let stInc := lkCleanCacheStep envNegSpoofPropext (.addSingle (lkStrName1 "propext"))
      (lkCleanCacheStep envNegSpoofPropext (.addInductBlock [lkStrName1 "False"])
        LkCleanCacheState.empty)
    Std3CleanInv envNegSpoofPropext clean' ∧
    clean' (lkStrName1 "False") = true ∧
    clean' (lkStrName1 "propext") = false ∧
    clean' (lkStrName1 "Quot") = false ∧
    stInc.clean (lkStrName1 "propext") = false ∧
    (∀ forged : LkName → Bool, forged (lkStrName1 "propext") = true →
      ¬ Std3CleanInv envNegSpoofPropext forged) := by
  have hSnd := verifyModuleCleanHints_sound (baseEnv := {}) (env' := envNegSpoofPropext)
    (fun _ _ h => nomatch h) std3CleanInv_empty (lkFullBodyMap envNegSpoofPropext)
    [ ⟨.inductBlock [lkStrName1 "False"], true⟩, ⟨.single (lkStrName1 "propext"), true⟩
    , ⟨.single (lkStrName1 "Quot"), true⟩ ]
  have hFF : envNegSpoofPropext.find? (lkStrName1 "False") = some (.inductInfo lkFalseIndVal) := by
    simp [envNegSpoofPropext, LkEnv.find?]
  have hFP : envNegSpoofPropext.find? (lkStrName1 "propext") = some (.axInfo lkSpoofedPropext) := by
    simp [envNegSpoofPropext, LkEnv.find?, lkStr1_beq_false (by decide : "False" ≠ "propext")]
  have hFQ : envNegSpoofPropext.find? (lkStrName1 "Quot") = some (.defnInfo lkShadowedQuotDef) := by
    simp [envNegSpoofPropext, LkEnv.find?, lkStr1_beq_false (by decide : "False" ≠ "Quot"),
      lkStr1_beq_false (by decide : "propext" ≠ "Quot")]
  have hPropextBad : lkConstInfoSafeStd3Bool (lkStrName1 "propext") (.axInfo lkSpoofedPropext) =
      false := by
    simp [lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool, lkIsCanonStd3AxiomBool,
      lkIsCanonPropextAxiomBool, lkSpoofedPropext, lkCanonPropextType, LkExpr.eqv, LkExpr.eqWith,
      lkStr1_str2_beq_false]
  have hQuotBad : lkConstInfoSafeStd3Bool (lkStrName1 "Quot") (.defnInfo lkShadowedQuotDef) =
      false := by
    simp [lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool, lkNameIsQuotPrimitiveBool]
  have hChkF : checkInductBlockClean envNegSpoofPropext (fun _ => false) [lkStrName1 "False"] =
      true := by
    simp [checkInductBlockClean, hFF, lkConstInfoIsInductFamily, lkConstInfoSafeStd3Bool,
      lkConstInfoIsSafeDeclBool, not_quotPrimBool_str1 "False" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkFalseIndVal, lkExprClosedInLParams, lkExprLevelParamsScoped,
      lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams, LkConstInfo.toConstantVal,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hStepF : verifyBlockCleanHint envNegSpoofPropext (lkFullBodyMap envNegSpoofPropext)
      (fun _ => false) ⟨.inductBlock [lkStrName1 "False"], true⟩ =
      markBlockClean (fun _ => false) [lkStrName1 "False"] := by
    simp [verifyBlockCleanHint, hChkF]
  have hStepP : ∀ cl, verifyBlockCleanHint envNegSpoofPropext (lkFullBodyMap envNegSpoofPropext) cl
      ⟨.single (lkStrName1 "propext"), true⟩ = cl := fun cl => by
    simp [verifyBlockCleanHint, hFP, checkSingleDeclClean, hPropextBad]
  have hStepQ : ∀ cl, verifyBlockCleanHint envNegSpoofPropext (lkFullBodyMap envNegSpoofPropext) cl
      ⟨.single (lkStrName1 "Quot"), true⟩ = cl := fun cl => by
    simp [verifyBlockCleanHint, hFQ, checkSingleDeclClean, hQuotBad]
  have hNoPropext : ∀ forged : LkName → Bool, forged (lkStrName1 "propext") = true →
      ¬ Std3CleanInv envNegSpoofPropext forged := by
    intro forged hf hinv
    obtain ⟨_, _, hsafe, _⟩ := hinv (lkStrName1 "propext") hf
    have hb := (lkConstSafeStd3_iff_bool hFP).mp hsafe
    rw [hPropextBad] at hb; cases hb
  refine ⟨hSnd, ?_, ?_, ?_, ?_, hNoPropext⟩
  · simp [verifyModuleCleanHints, hStepF, hStepP, hStepQ, markBlockClean]
  · simp [verifyModuleCleanHints, hStepF, hStepP, hStepQ]
    exact markBlockClean_of_not_mem (by simp [lkStr1_ne (by decide : "propext" ≠ "False")])
  · simp [verifyModuleCleanHints, hStepF, hStepP, hStepQ]
    exact markBlockClean_of_not_mem (by simp [lkStr1_ne (by decide : "Quot" ≠ "False")])
  · simp [lkCleanCacheStep, LkCleanCacheState.empty, hChkF, checkSingleDeclClean, hFP, hPropextBad]
    exact markBlockClean_of_not_mem (by simp [lkStr1_ne (by decide : "propext" ≠ "False")])

private def lkCyclicA : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "a", [], .const (lkStrName1 "True") []⟩
    value := .const (lkStrName1 "b") [], hints := .regularHint 1#32, safety := .safeDef
    all := [lkStrName1 "a"] }

private def lkCyclicB : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "b", [], .const (lkStrName1 "True") []⟩
    value := .const (lkStrName1 "a") [], hints := .regularHint 1#32, safety := .safeDef
    all := [lkStrName1 "b"] }

private def lkSelfLoop : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "loop", [], .const (lkStrName1 "True") []⟩
    value := .const (lkStrName1 "loop") [], hints := .regularHint 1#32, safety := .safeDef
    all := [lkStrName1 "loop"] }

private def envNegCyclic : LkEnv :=
  { constants :=
      [ (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (lkStrName1 "a", .defnInfo lkCyclicA)
      , (lkStrName1 "b", .defnInfo lkCyclicB)
      , (lkStrName1 "loop", .defnInfo lkSelfLoop) ] }

/-- **Adversarial Negative Witness 3 (`nv_neg3_forged_hint_cyclic_defns_rejected`):**
Forged `hint = true` on cyclic `def a := b; def b := a` (and self-cyclic `def loop := loop`) is
REJECTED across EVERY adversarial block/hint schedule (including repeated `.single` passes AND
attempting to smuggle `[a, b]` inside `.inductBlock`)! -/
theorem nv_neg3_forged_hint_cyclic_defns_rejected (advBlocks : List LkHintedBlock) :
    let clUniv := verifyModuleCleanHints envNegCyclic (lkFullBodyMap envNegCyclic) (fun _ => false)
      advBlocks
    let clExplicit := verifyModuleCleanHints envNegCyclic (lkFullBodyMap envNegCyclic)
      (fun _ => false)
      [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
      , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
      , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
      , ⟨.inductBlock [lkStrName1 "a", lkStrName1 "b"], true⟩
      , ⟨.single (lkStrName1 "loop"), true⟩ ]
    clUniv (lkStrName1 "a") = false ∧ clUniv (lkStrName1 "b") = false ∧
    clExplicit (lkStrName1 "a") = false ∧ clExplicit (lkStrName1 "b") = false ∧
    clExplicit (lkStrName1 "loop") = false := by
  have hFA : envNegCyclic.find? (lkStrName1 "a") = some (.defnInfo lkCyclicA) := by
    simp [envNegCyclic, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "a"),
      lkStr2_str1_beq_false]
  have hFB : envNegCyclic.find? (lkStrName1 "b") = some (.defnInfo lkCyclicB) := by
    simp [envNegCyclic, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "b"),
      lkStr1_beq_false (by decide : "a" ≠ "b"), lkStr2_str1_beq_false]
  have hFL : envNegCyclic.find? (lkStrName1 "loop") = some (.defnInfo lkSelfLoop) := by
    simp [envNegCyclic, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "loop"),
      lkStr1_beq_false (by decide : "a" ≠ "loop"), lkStr1_beq_false (by decide : "b" ≠ "loop"),
      lkStr2_str1_beq_false]
  have hUniv := verifyModuleCleanHints_rejects_mutual_defn_cycle (env := envNegCyclic)
    (body? := lkFullBodyMap envNegCyclic) (baseClean := fun _ => false)
    (a := lkStrName1 "a") (b := lkStrName1 "b")
    (cia := .defnInfo lkCyclicA) (cib := .defnInfo lkCyclicB)
    (ea := .const (lkStrName1 "b") []) (eb := .const (lkStrName1 "a") [])
    hFA hFB rfl rfl rfl rfl rfl rfl
    (by simp [lkConstInfoDeclExprs, lkCyclicA]) (by simp [lkExprConsts])
    (by simp [lkConstInfoDeclExprs, lkCyclicB]) (by simp [lkExprConsts])
  have hExpAB := hUniv
    [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
    , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
    , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
    , ⟨.inductBlock [lkStrName1 "a", lkStrName1 "b"], true⟩
    , ⟨.single (lkStrName1 "loop"), true⟩ ]
  have hLoop := verifyModuleCleanHints_rejects_mutual_defn_cycle (env := envNegCyclic)
    (body? := lkFullBodyMap envNegCyclic) (baseClean := fun _ => false)
    (a := lkStrName1 "loop") (b := lkStrName1 "loop")
    (cia := .defnInfo lkSelfLoop) (cib := .defnInfo lkSelfLoop)
    (ea := .const (lkStrName1 "loop") []) (eb := .const (lkStrName1 "loop") [])
    hFL hFL rfl rfl rfl rfl rfl rfl
    (by simp [lkConstInfoDeclExprs, lkSelfLoop]) (by simp [lkExprConsts])
    (by simp [lkConstInfoDeclExprs, lkSelfLoop]) (by simp [lkExprConsts])
    [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
    , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
    , ⟨.single (lkStrName1 "a"), true⟩, ⟨.single (lkStrName1 "b"), true⟩
    , ⟨.inductBlock [lkStrName1 "a", lkStrName1 "b"], true⟩
    , ⟨.single (lkStrName1 "loop"), true⟩ ]
  exact ⟨(hUniv advBlocks).1, (hUniv advBlocks).2, hExpAB.1, hExpAB.2, hLoop.1⟩

private def lkPrunedThmVal : LkTheoremVal :=
  { toConstantVal := ⟨lkStrName1 "tPruned", [], .const (lkStrName1 "True") []⟩
    value := .const (lkStrName2 "True" "intro") [], all := [lkStrName1 "tPruned"] }

private def envNegPruned : LkEnv :=
  { constants :=
      [ (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (lkStrName1 "tPruned", .thmInfo lkPrunedThmVal) ] }

/-- **Adversarial Negative Witness 4 (`nv_neg4_forged_hint_pruned_thm_body_rejected`):**
Forged `hint = true` on a pruned theorem body (`body? tPruned = none`) is REJECTED fail-closed in
Mode 3B (`clean' tPruned = false`), contrasted with positive acceptance when unpruned! -/
theorem nv_neg4_forged_hint_pruned_thm_body_rejected :
    let blocks : List LkHintedBlock :=
      [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
      , ⟨.single (lkStrName1 "tPruned"), true⟩ ]
    let prunedBody? : LkName → Option LkExpr := fun nm =>
      if nm == lkStrName1 "tPruned" then none else lkFullBodyMap envNegPruned nm
    let clPruned := verifyModuleCleanHints envNegPruned prunedBody? (fun _ => false) blocks
    let clFull := verifyModuleCleanHints envNegPruned (lkFullBodyMap envNegPruned) (fun _ => false)
      blocks
    Std3CleanInv envNegPruned clPruned ∧
    clPruned (lkStrName1 "tPruned") = false ∧
    Std3CleanInv envNegPruned clFull ∧
    clFull (lkStrName1 "tPruned") = true := by
  dsimp only
  have hSndP := verifyModuleCleanHints_sound (baseEnv := {}) (env' := envNegPruned)
    (fun _ _ h => nomatch h) std3CleanInv_empty
    (fun nm => if nm == lkStrName1 "tPruned" then none else lkFullBodyMap envNegPruned nm)
    [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
    , ⟨.single (lkStrName1 "tPruned"), true⟩ ]
  have hSndF := verifyModuleCleanHints_sound (baseEnv := {}) (env' := envNegPruned)
    (fun _ _ h => nomatch h) std3CleanInv_empty (lkFullBodyMap envNegPruned)
    [ ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩
    , ⟨.single (lkStrName1 "tPruned"), true⟩ ]
  have hFTrue : envNegPruned.find? (lkStrName1 "True") = some (.inductInfo lkTrueIndVal) := by
    simp [envNegPruned, LkEnv.find?]
  have hFIntro : envNegPruned.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo lkTrueIntroCtorVal) := by
    simp [envNegPruned, LkEnv.find?, lkStr1_str2_beq_false]
  have hFPruned : envNegPruned.find? (lkStrName1 "tPruned") = some (.thmInfo lkPrunedThmVal) := by
    simp [envNegPruned, LkEnv.find?, lkStr1_beq_false (by decide : "True" ≠ "tPruned"),
      lkStr2_str1_beq_false]
  have hChkTI : checkInductBlockClean envNegPruned (fun _ => false)
      [lkStrName1 "True", lkStrName2 "True" "intro"] = true := by
    simp [checkInductBlockClean, hFTrue, hFIntro, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "True" (by decide), not_quotPrimBool_str2 "True" "intro" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkTrueIndVal, lkTrueIntroCtorVal, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hRej := verifyBlockCleanHint_rejects_pruned_thm
    (body? := fun nm => if nm == lkStrName1 "tPruned" then none else lkFullBodyMap envNegPruned nm)
    (clean := markBlockClean (fun _ => false) [lkStrName1 "True", lkStrName2 "True" "intro"])
    hFPruned (by simp) true
  have hFullBody := lkOleanHasUnprunedBody_full envNegPruned hFPruned
  have hChkThm : checkSingleDeclClean envNegPruned
      (markBlockClean (fun _ => false) [lkStrName1 "True", lkStrName2 "True" "intro"])
      (lkStrName1 "tPruned") = true := by
    simp [checkSingleDeclClean, hFPruned, lkConstInfoIsSingleNonInd, lkConstInfoSafeStd3Bool,
      lkConstInfoIsSafeDeclBool, not_quotPrimBool_str1 "tPruned" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectNames, lkPrunedThmVal,
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, markBlockClean]
  refine ⟨hSndP, ?_, hSndF, ?_⟩
  · have hStep1 : verifyBlockCleanHint envNegPruned
        (fun nm => if nm == lkStrName1 "tPruned" then none else lkFullBodyMap envNegPruned nm)
        (fun _ => false) ⟨.inductBlock [lkStrName1 "True", lkStrName2 "True" "intro"], true⟩ =
        markBlockClean (fun _ => false) [lkStrName1 "True", lkStrName2 "True" "intro"] := by
      simp [verifyBlockCleanHint, hChkTI]
    simp only [verifyModuleCleanHints, List.foldl, hStep1, hRej]
    exact markBlockClean_of_not_mem (by
      simp [lkStr1_ne (by decide : "tPruned" ≠ "True"), lkStr1_ne_str2])
  · simp [verifyModuleCleanHints, verifyBlockCleanHint, hChkTI, hFPruned, hFullBody, hChkThm,
      markBlockClean]

private def lkGoodThmVal : LkTheoremVal :=
  { toConstantVal := ⟨lkStrName1 "good", [], .const (lkStrName1 "True") []⟩
    value := .const (lkStrName2 "True" "intro") [], all := [lkStrName1 "good"] }

private def lkOverwrittenBadThmVal : LkTheoremVal :=
  { toConstantVal := ⟨lkStrName1 "good", [], .const (lkStrName1 "True") []⟩
    value := .app (.const (lkStrName1 "sorryAx") [.zero]) (.const (lkStrName1 "True") [])
    all := [lkStrName1 "good"] }

private def envCleanBeforeOverwrite : LkEnv :=
  { constants :=
      [ (lkStrName1 "good", .thmInfo lkGoodThmVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (lkStrName1 "True", .inductInfo lkTrueIndVal) ] }

private def envAfterCheck0Overwrite : LkEnv :=
  (envCleanBeforeOverwrite.setConst (.axInfo lkSorryAxPollutedVal)).setConst
    (.thmInfo lkOverwrittenBadThmVal)

/-- **Adversarial Negative Witness 5 (`nv_neg5_check0_overwrite_invalidates`):**
A `check == 0` overwrite attack replacing clean `thm good` with a `sorryAx`-based proof invalidates
the old `clean` map (`¬ Std3CleanInv env2 st1.clean`) AND breaks pin tables (`¬ LkPinTableMatches`),
while `uncheckedOrAttachDetach` clears `cleanValid := false`, `pinsVerified := false`, and
`clean := fun _ => false`, preserving `LkCleanCacheContractGen` vacuously! -/
theorem nv_neg5_check0_overwrite_invalidates :
    let pins : List (LkName × LkConstInfo) := [(lkStrName1 "good", .thmInfo lkGoodThmVal)]
    let st0 := lkCleanCacheStep envCleanBeforeOverwrite
      (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"]) LkCleanCacheState.empty
    let st1 := { lkCleanCacheStep envCleanBeforeOverwrite (.addSingle (lkStrName1 "good")) st0 with
      pinsVerified := true }
    let st2 := lkCleanCacheStep envAfterCheck0Overwrite .uncheckedOrAttachDetach st1
    LkCleanCacheContractGen (LkPinTableMatches pins) envCleanBeforeOverwrite st1 ∧
    st1.cleanValid = true ∧ st1.pinsVerified = true ∧ st1.clean (lkStrName1 "good") = true ∧
    (¬ Std3CleanInv envAfterCheck0Overwrite st1.clean) ∧
    (¬ LkPinTableMatches pins envAfterCheck0Overwrite) ∧
    st2.cleanValid = false ∧ st2.pinsVerified = false ∧ st2.clean (lkStrName1 "good") = false ∧
    LkCleanCacheContractGen (LkPinTableMatches pins) envAfterCheck0Overwrite st2 := by
  let pins : List (LkName × LkConstInfo) := [(lkStrName1 "good", .thmInfo lkGoodThmVal)]
  have hExt : LkEnvConstExt {} envCleanBeforeOverwrite := fun _ _ h => nomatch h
  have hInv0 := lkCleanCacheStep_preserves_inv_mono (st := LkCleanCacheState.empty)
    (ev := .addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"]) hExt
    (fun _ => std3CleanInv_empty)
  have hInv1 := lkCleanCacheStep_preserves_inv_mono (ev := .addSingle (lkStrName1 "good"))
    (lkEnvConstExt_refl envCleanBeforeOverwrite) hInv0
  have hFGood :
      envCleanBeforeOverwrite.find? (lkStrName1 "good") = some (.thmInfo lkGoodThmVal) := by
    simp [envCleanBeforeOverwrite, LkEnv.find?]
  have hFIntro : envCleanBeforeOverwrite.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo lkTrueIntroCtorVal) := by
    simp [envCleanBeforeOverwrite, LkEnv.find?, lkStr1_str2_beq_false]
  have hFTrue : envCleanBeforeOverwrite.find? (lkStrName1 "True") =
      some (.inductInfo lkTrueIndVal) := by
    simp [envCleanBeforeOverwrite, LkEnv.find?, lkStr1_beq_false (by decide : "good" ≠ "True"),
      lkStr2_str1_beq_false]
  have hPin1 : LkPinTableMatches pins envCleanBeforeOverwrite := fun p hp => by
    simp only [pins, List.mem_singleton] at hp; subst hp; exact hFGood
  have hCon1 := lkCleanCache_setPinsVerified hInv1 hPin1
  have hChk0 : checkInductBlockClean envCleanBeforeOverwrite (fun _ => false)
      [lkStrName1 "True", lkStrName2 "True" "intro"] = true := by
    simp [checkInductBlockClean, hFTrue, hFIntro, lkConstInfoIsInductFamily,
      lkConstInfoSafeStd3Bool, lkConstInfoIsSafeDeclBool,
      not_quotPrimBool_str1 "True" (by decide), not_quotPrimBool_str2 "True" "intro" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectDeps,
      lkConstInfoDirectNames, lkTrueIndVal, lkTrueIntroCtorVal, lkExprClosedInLParams,
      lkExprLevelParamsScoped, lkLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, LkLevel.structHasMVar]
  have hChk1 : checkSingleDeclClean envCleanBeforeOverwrite
      (markBlockClean (fun _ => false) [lkStrName1 "True", lkStrName2 "True" "intro"])
      (lkStrName1 "good") = true := by
    simp [checkSingleDeclClean, hFGood, lkConstInfoIsSingleNonInd, lkConstInfoSafeStd3Bool,
      lkConstInfoIsSafeDeclBool, not_quotPrimBool_str1 "good" (by decide),
      lkConstInfoClosedInLParamsBool, lkConstInfoDeclExprs, lkConstInfoDirectNames, lkGoodThmVal,
      lkExprClosedInLParams, lkExprLevelParamsScoped, lkExprConsts, LkConstInfo.levelParams,
      LkConstInfo.toConstantVal, LkExpr.structHasFVar, LkExpr.structHasExprMVar,
      LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange, markBlockClean]
  have hClean1 :
      (lkCleanCacheStep envCleanBeforeOverwrite (.addSingle (lkStrName1 "good"))
        (lkCleanCacheStep envCleanBeforeOverwrite
          (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"])
          LkCleanCacheState.empty)).clean =
      markBlockClean (markBlockClean (fun _ => false)
        [lkStrName1 "True", lkStrName2 "True" "intro"]) [lkStrName1 "good"] := by
    simp [lkCleanCacheStep, LkCleanCacheState.empty, hChk0, hChk1]
  have hGoodT :
      (lkCleanCacheStep envCleanBeforeOverwrite (.addSingle (lkStrName1 "good"))
        (lkCleanCacheStep envCleanBeforeOverwrite
          (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"])
          LkCleanCacheState.empty)).clean (lkStrName1 "good") = true := by
    rw [hClean1]; exact markBlockClean_of_mem List.mem_cons_self
  have hOverGood : envAfterCheck0Overwrite.find? (lkStrName1 "good") =
      some (.thmInfo lkOverwrittenBadThmVal) := by
    simp [envAfterCheck0Overwrite, LkEnv.setConst, LkEnv.find?, LkConstInfo.name,
      LkConstInfo.toConstantVal, lkOverwrittenBadThmVal]
  have hStaleUnsound :
      ¬ Std3CleanInv envAfterCheck0Overwrite
          (lkCleanCacheStep envCleanBeforeOverwrite (.addSingle (lkStrName1 "good"))
            (lkCleanCacheStep envCleanBeforeOverwrite
              (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"])
              LkCleanCacheState.empty)).clean := by
    intro hinv
    obtain ⟨_, _, _, hdeps⟩ := hinv (lkStrName1 "good") hGoodT
    have hstep : LkConstStep envAfterCheck0Overwrite (lkStrName1 "good") (lkStrName1 "sorryAx") :=
      ⟨.thmInfo lkOverwrittenBadThmVal, hOverGood,
        Or.inr ⟨lkOverwrittenBadThmVal.value,
          by simp [lkConstInfoDeclExprs, lkOverwrittenBadThmVal],
          by simp [lkOverwrittenBadThmVal, lkExprConsts]⟩⟩
    have hsorryT := hdeps _ hstep
    rw [hClean1] at hsorryT
    rw [markBlockClean_of_not_mem (by simp [lkStr1_ne (by decide : "sorryAx" ≠ "good")]),
      markBlockClean_of_not_mem (by
        simp [lkStr1_ne (by decide : "sorryAx" ≠ "True"), lkStr1_ne_str2])] at hsorryT
    cases hsorryT
  have hPinBroken : ¬ LkPinTableMatches pins envAfterCheck0Overwrite := by
    intro hm
    have h0 := hm (lkStrName1 "good", .thmInfo lkGoodThmVal) List.mem_cons_self
    rw [hOverGood] at h0; cases h0
  have hFail := lkCleanCacheStep_unchecked_failClosed (LkPinTableMatches pins)
    envAfterCheck0Overwrite
    { lkCleanCacheStep envCleanBeforeOverwrite (.addSingle (lkStrName1 "good"))
        (lkCleanCacheStep envCleanBeforeOverwrite
          (.addInductBlock [lkStrName1 "True", lkStrName2 "True" "intro"])
          LkCleanCacheState.empty) with pinsVerified := true }
  exact ⟨hCon1, by simp [lkCleanCacheStep, LkCleanCacheState.empty, hChk0, hChk1], rfl, hGoodT,
    hStaleUnsound, hPinBroken, hFail.1, hFail.2.1, hFail.2.2.1 _, hFail.2.2.2⟩

/-! ## 6. `#assert_std3` Axiom Hygiene Audit (ALL Exported Theorems + ALL Witnesses) -/

-- All 8 concrete witnesses
#assert_std3 nv_pos1_incremental_prelude_faithful_fastpath
#assert_std3 nv_pos1b_all_three_std3_axioms_clean
#assert_std3 nv_pos2_mutual_inductive_even_odd
#assert_std3 nv_neg1_forged_hint_sorryAx_rejected
#assert_std3 nv_neg2_forged_hint_spoofed_propext_rejected
#assert_std3 nv_neg3_forged_hint_cyclic_defns_rejected
#assert_std3 nv_neg4_forged_hint_pruned_thm_body_rejected
#assert_std3 nv_neg5_check0_overwrite_invalidates

-- All 86 exported theorems from `Spec/Std3CleanCache.lean`
#assert_std3 mem_lkConstInfoDirectDeps_iff
#assert_std3 lkConstStep_iff_directDeps
#assert_std3 lkNameIsQuotPrimitiveBool_iff
#assert_std3 lkQuotNameMatchesKindBool_iff
#assert_std3 lkIsCanonPropextAxiomBool_iff
#assert_std3 lkIsCanonQuotSoundAxiomBool_iff
#assert_std3 lkIsCanonClassicalChoiceAxiomBool_iff
#assert_std3 lkIsCanonStd3AxiomBool_iff
#assert_std3 lkConstInfoIsSafeDeclBool_iff
#assert_std3 lkConstInfoClosedInLParamsBool_iff
#assert_std3 lkConstSafeStd3_of_bool
#assert_std3 lkConstSafeStd3_iff_bool
#assert_std3 std3CleanInv_empty
#assert_std3 std3CleanInv_find?_some
#assert_std3 std3CleanInv_false_of_find?_none
#assert_std3 std3CleanInv_reaches_clean
#assert_std3 std3CleanInv_reaches_safe
#assert_std3 std3CleanInv_direct_implies_LkExprClosedStd3
#assert_std3 lkExprDirectCleanCheck_sound
#assert_std3 std3CleanInv_const_nil_implies_LkExprClosedStd3
#assert_std3 lkEnvConstExt_refl
#assert_std3 lkEnvConstExt_trans
#assert_std3 lkEnvMonoExt_refl
#assert_std3 lkEnvMonoExt_trans
#assert_std3 lkEnv_addConst_find?_self
#assert_std3 lkEnv_addConst_find?_ne
#assert_std3 lkEnv_addConst_fresh
#assert_std3 lkEnv_addConst_monoExt
#assert_std3 lkEnvAddConstList_monoExt
#assert_std3 std3CleanInv_mono_env
#assert_std3 markBlockClean_of_mem
#assert_std3 markBlockClean_of_old
#assert_std3 markBlockClean_of_not_mem
#assert_std3 std3CleanInv_markBlockClean
#assert_std3 checkSingleDeclClean_preserves
#assert_std3 checkInductBlockClean_preserves
#assert_std3 checkQuotBlockClean_preserves
#assert_std3 checkSingleDeclClean_rejects_opaque
#assert_std3 checkSingleDeclClean_rejects_nonSafeDefn
#assert_std3 checkSingleDeclClean_rejects_nonCanonAxiom
#assert_std3 checkSingleDeclClean_forbids_self_cycle
#assert_std3 checkSingleDeclClean_forbids_mutual_cycle
#assert_std3 lkCleanCacheContractGen_empty
#assert_std3 lkCleanCacheStep_unchecked_failClosed
#assert_std3 lkCleanCacheStep_preserves_inv_mono
#assert_std3 lkCleanCache_setPinsVerified
#assert_std3 lkPinTableMatches_mono
#assert_std3 lkEnv_findDefn?_mono
#assert_std3 lkEnv_findCtor?_mono
#assert_std3 lkEnv_findThm?_mono
#assert_std3 lkUnfoldDefnPure_mono
#assert_std3 lkWhnfStep_mono
#assert_std3 lkWhnfRel_mono
#assert_std3 lkPiPeelsToProp_mono
#assert_std3 lkTypeIsProp_mono
#assert_std3 lkDefEqRel_mono
#assert_std3 lkEnvPinnedOn_mono
#assert_std3 lkEnvPinnedForLqb0_mono_of_conservative
#assert_std3 lkEnvPinnedForLqb0_mono_of_semHierarchy
#assert_std3 lkEnvPinnedForLqb0_mono_of_faithfulB8
#assert_std3 lkEnvPinnedForLqb0_mono_of_faithful_unbounded
#assert_std3 lkCleanCacheStep_preserves_contractGen
#assert_std3 lkCleanCacheStep_preserves_contractOn
#assert_std3 lkExpr_eqv_callSafeWithinType_eq
#assert_std3 lkExpr_eqv_callSafeType_eq
#assert_std3 trExprS_callSafeWithinType_build
#assert_std3 trExprS_callSafeType_build
#assert_std3 const_fastpath_typing_within
#assert_std3 const_fastpath_typing_safe
#assert_std3 const_proof_fastpath_sound_bounded
#assert_std3 const_proof_fastpath_sound_unbounded
#assert_std3 const_proof_fastpath_safe_sound_bounded
#assert_std3 const_proof_fastpath_safe_sound_unbounded
#assert_std3 lkConstFastPathGateB8_implies_lkTrSubEnvGateB8
#assert_std3 lkConstFastPathGate_implies_lkTrSubEnvGate
#assert_std3 lkConstFastPathKernel_topSpec_bounded
#assert_std3 lkConstFastPathKernel_topSpec_unbounded
#assert_std3 mergeCleanMaps_preserves_Std3CleanInv
#assert_std3 lkOleanHasUnprunedBody_full
#assert_std3 verifyBlockCleanHint_preserves_Std3CleanInv
#assert_std3 verifyModuleCleanHints_sound
#assert_std3 verifyModuleCleanHintsZip_sound
#assert_std3 moduleDag_preserves_Std3CleanInv
#assert_std3 verifyBlockCleanHint_rejects_pruned_thm
#assert_std3 verifyBlockCleanHint_rejects_pruned_defn
#assert_std3 verifyModuleCleanHints_rejects_mutual_defn_cycle

end LeanQbeTest.T.LkStd3CleanCacheTest
