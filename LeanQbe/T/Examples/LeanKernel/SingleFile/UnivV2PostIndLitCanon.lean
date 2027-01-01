/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndCanon
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Literal (`natVal` & `strVal`) Zero-Hyp — Shard 1b:
  Unified `v2PiLitSymTabInv`-Preserving Canonicalization (`SingleFile/UnivV2PostIndLitCanon`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Exports the three unified `v2PiLitSymTabInv`-preserving canonicalization theorems:
1. **`v2PiLit_indStep_canonicalize`**: inductive step across Regimes A & C (including `NativeBinWp`
   whose constructor type contains `.lit (.strVal ...)` and `.lit (.natVal ...)`!), updating `tab`
   with `v2PiLitIndEntries d`;
2. **`v2PiLit_quotStep_canonicalize`**: accepted & idempotent `.quotDecl` step preserving `tab`;
3. **`v2PiLit_defThmStep_canonicalize`**: post-inductive `.defnDecl` / `.thmDecl` step verified by
   `v2PiLitCheckDecl tab d = true` (supporting `.lit (.natVal n)`, `.lit (.strVal bs)`, `sortDF`,
   and dual-level `okZero` so `List.{u}`, `List.nil.{u}`, `List.cons.{u}` carry `okConst` /
   `okDefEq` at BOTH `[1]` AND `[0]`!), updating `tab` with `v2PiLitDeclEntries tab d`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLitCanon leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitCanon

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkEnvAddQuotPure lkQuotCheckEqTypePure lkQuotVal lkQuotMkVal lkQuotLiftVal
  lkQuotIndVal)
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
  LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
  LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (WFStd3CastB AddDeclCastB)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_addConst_cic lkEnvAddQuotPure_sound_trEnvCastB)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage2CheckOk v2Stage3CheckOk v2Stage6DeclOk
  v2Ind_extract_sound_all_regimes)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvAddQuotPure_quotInit_true vEnvContainsDecl_quot_of_quotInit
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv
  lkEnvContainsDecl_defn_of_addConst lkEnvContainsDecl_thm_of_addConst
  lkEnvContainsDecl_to_vEnv)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHyp_vExprToLkExpr)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypVNameEq_ne)
open UnivV2MultiIndQuotDom (v2MiqLkEnvRel v2MiqNatInv v2MiqNoEqReflInv v2MiqIsCanonNatDecl
  v2MiqDeclDeclaresEqRefl v2Miq_vExprToLkExpr_tr v2MiqLkEnvRel_trExprS)
open UnivV2PostIndLitTc

/-! ## 1. Private Helpers for `v2PiLitSymTabInv` Preservation -/

private theorem plc_apps_ne_const {f : VExpr} {as : List VExpr} (hne : as ≠ []) (c : VName)
    (ls : List VLevel) : VExpr.apps f as ≠ .const c ls := by
  induction as generalizing f with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [VExpr.apps]
    | cons _ _ => exact ih (by simp)

private theorem plc_lams_ne_const {tele : List VExpr} {body : VExpr}
    (h : tele ≠ [] ∨ ∀ c ls, body ≠ .const c ls) (c : VName) (ls : List VLevel) :
    VExpr.lams tele body ≠ .const c ls := by
  cases tele with
  | nil => exact (h.resolve_left (fun h0 => h0 rfl)) c ls
  | cons _ _ => simp [VExpr.lams]

private theorem plc_induct_defeq_lhs_ne_const (vdE : VInductDecl) (df : VDefEq)
    (c : VName) (ls : List VLevel) (hLhs : df.lhs = .const c ls) :
    ¬ (df ∈ vdE.iotaDefEqs ∨ df ∈ vdE.kDefEq?.toList) ∧
    ¬ (df ∈ vdE.structEtaDefEq?.toList ∨ df ∈ vdE.projRedDefEqs ∨
       df ∈ vdE.unitEqDefEq?.toList) := by
  have hIota : df ∉ vdE.iotaDefEqs := by
    intro hm; unfold VInductDecl.iotaDefEqs at hm
    have go : ∀ mi xs, df ∈ VInductDecl.iotaDefEqs.go vdE mi xs →
        ∃ d mi' it ct, df = vdE.mkIotaDefEq d mi' it ct := by
      intro mi xs; induction xs generalizing mi with
      | nil => intro h; cases h
      | cons p rest ih =>
        rcases p with ⟨d, ct⟩; intro h; unfold VInductDecl.iotaDefEqs.go at h
        cases hget : vdE.types[d]? with
        | none => rw [hget] at h; exact ih _ h
        | some it =>
          rw [hget] at h; rcases List.mem_cons.mp h with rfl | htl
          · exact ⟨d, mi, it, ct, rfl⟩
          · exact ih _ htl
    obtain ⟨d, mi', it, ct, rfl⟩ := go 0 vdE.allCtors hm
    exact plc_lams_ne_const (Or.inr fun c' ls' => plc_apps_ne_const (by simp) c' ls') c ls hLhs
  have hK : df ∉ vdE.kDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.kDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with
    | nil => rw [hts] at hm; cases hm
    | cons it tl =>
      cases tl with
      | cons _ _ => rw [hts] at hm; cases hm
      | nil =>
        rw [hts] at hm; dsimp only at hm
        cases hcs : it.ctors with
        | nil => rw [hcs] at hm; cases hm
        | cons ct tl2 =>
          cases tl2 with
          | cons _ _ => rw [hcs] at hm; cases hm
          | nil =>
            rw [hcs] at hm; dsimp only at hm
            injection hm with hEq; subst hEq
            exact plc_lams_ne_const (Or.inl (by simp)) c ls hLhs
  have hEta : df ∉ vdE.structEtaDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.structEtaDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with
    | nil => rw [hts] at hm; cases hm
    | cons it tl =>
      cases tl with
      | cons _ _ => rw [hts] at hm; cases hm
      | nil =>
        rw [hts] at hm; dsimp only at hm
        cases hcs : it.ctors with
        | nil => rw [hcs] at hm; cases hm
        | cons ct tl2 =>
          cases tl2 with
          | cons _ _ => rw [hcs] at hm; cases hm
          | nil =>
            rw [hcs] at hm; dsimp only at hm
            injection hm with hEq; subst hEq
            exact plc_lams_ne_const (Or.inl (by simp)) c ls hLhs
  have hProj : df ∉ vdE.projRedDefEqs := by
    intro hm; unfold VInductDecl.projRedDefEqs at hm
    split at hm; · cases hm
    cases hts : vdE.types with
    | nil => rw [hts] at hm; cases hm
    | cons it tl =>
      cases tl with
      | cons _ _ => rw [hts] at hm; cases hm
      | nil =>
        rw [hts] at hm; dsimp only at hm
        cases hcs : it.ctors with
        | nil => rw [hcs] at hm; cases hm
        | cons ct tl2 =>
          cases tl2 with
          | cons _ _ => rw [hcs] at hm; cases hm
          | nil =>
            rw [hcs] at hm; dsimp only at hm
            obtain ⟨i, _, hEq⟩ := List.mem_map.mp hm; subst hEq
            exact plc_lams_ne_const
              (Or.inr fun c' ls' => plc_apps_ne_const (by simp) c' ls') c ls hLhs
  have hUnit : df ∉ vdE.unitEqDefEq?.toList := by
    intro hm; simp only [Option.mem_toList] at hm; unfold VInductDecl.unitEqDefEq? at hm
    split at hm; · cases hm
    cases hts : vdE.types with
    | nil => rw [hts] at hm; cases hm
    | cons it tl =>
      cases tl with
      | cons _ _ => rw [hts] at hm; cases hm
      | nil =>
        rw [hts] at hm; dsimp only at hm
        injection hm with hEq; subst hEq
        exact plc_lams_ne_const (Or.inl (by simp)) c ls hLhs
  exact ⟨fun h => h.elim hIota hK, fun h => h.elim hEta (fun h2 => h2.elim hProj hUnit)⟩

private theorem plc_addInduct_pres_tab {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv' : LkEnv} {lps : List LkName} {lkIt : LkInductiveType} {vIt : VInductType}
    {vdE : VInductDecl}
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hUv : vdE.uvars = lps.length) (hTy : vdE.types = [vIt])
    (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCMap : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hwfE : vdE.WF env) (hleE : env.LE (vdE.addInduct env))
    (hIndTr : TrExprS (vdE.addIndTypes env) lkenv' lps .empty lkIt.type (vdE.indTypeExpr vIt))
    (hCtTr : ∀ (i : Nat) (hi1 : i < lkIt.ctors.length) (hi2 : i < vIt.ctors.length),
      TrExprS (vdE.addIndTypes env) lkenv' lps .empty (lkIt.ctors[i]'hi1).type
        (vdE.ctorTypeExpr vIt (vIt.ctors[i]'hi2))) :
    v2PiLitSymTabInv (v2PiLitIndEntries (.inductDecl lps vdE.params.length [lkIt] false) ++ tab)
      (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE (v2Obs_okInd1 lps))
      (vdE.addInduct env) := by
  have hEmpBv : ∀ i < VLCtx.empty.entries.length, VLCtx.empty.lookupBVar i = some (.bvar i) :=
    fun _ hi => nomatch hi
  have hEmpNone : ∀ i, VLCtx.empty.entries.length ≤ i → VLCtx.empty.lookupBVar i = none :=
    fun _ _ => rfl
  have hLk := addInduct_const_lookup hwfE
  have h0Lt : 0 < vdE.types.length := by rw [hTy]; simp
  have hT0 : vdE.types[0]'h0Lt = vIt := by simp [hTy]
  intro e he
  rcases List.mem_append.mp he with hNew | hOld
  · dsimp only [v2PiLitIndEntries] at hNew
    rcases List.mem_append.mp hNew with hIndM | hCtM
    · cases hTrI : v2PiLitLkExprToV2LitExpr lps lkIt.type with
      | none => rw [hTrI] at hIndM; cases hIndM
      | some ty' =>
        rw [hTrI] at hIndM; simp only [List.mem_singleton] at hIndM; subst hIndM
        have hTyEq : ty'.toVExpr = vdE.indTypeExpr vIt :=
          v2PiLitLkExprToV2LitExpr_eq_trExprS hTrI hIndTr hEmpBv hEmpNone
        have hC := hLk.1 0 h0Lt; rw [hT0, hNm, hUv] at hC
        have hInInd : vdE.indNames.contains (lkNameToVName lkIt.name) = true := by
          rw [List.contains_iff_mem]; unfold VInductDecl.indNames
          rw [hTy, List.map_cons, hNm]; exact List.mem_cons_self
        refine ⟨hTyEq ▸ hC, ?_, fun hEmp => ?_, fun _ h => by cases h⟩
        · dsimp only [addInductBudget]; rw [hInInd]; rfl
        · cases hl : lps with
          | cons _ _ => rw [hl] at hEmp; cases hEmp
          | nil => dsimp only [addInductBudget]; rw [hInInd]; rfl
    · obtain ⟨c, hcMem, hcMap⟩ := List.mem_filterMap.mp hCtM
      cases hTrC : v2PiLitLkExprToV2LitExpr lps c.type with
      | none => rw [hTrC] at hcMap; cases hcMap
      | some cty' =>
        rw [hTrC] at hcMap; simp only [Option.map_some, Option.some.injEq] at hcMap; subst hcMap
        obtain ⟨ci, hciLt, rfl⟩ := List.mem_iff_getElem.mp hcMem
        have hLenEq : vIt.ctors.length = lkIt.ctors.length := by
          have h := congrArg List.length hCMap; simpa only [List.length_map] using h
        have hciV : ci < vIt.ctors.length := hLenEq ▸ hciLt
        have hNmC : (vIt.ctors[ci]'hciV).name = lkNameToVName (lkIt.ctors[ci]'hciLt).name := by
          have h := congrArg (fun xs => xs[ci]?) hCMap
          simp only [List.getElem?_map, List.getElem?_eq_getElem hciV,
            List.getElem?_eq_getElem hciLt, Option.map_some] at h
          exact Option.some.inj h
        have hTyEq : cty'.toVExpr = vdE.ctorTypeExpr vIt (vIt.ctors[ci]'hciV) :=
          v2PiLitLkExprToV2LitExpr_eq_trExprS hTrC (hCtTr ci hciLt hciV) hEmpBv hEmpNone
        have hC := hLk.2.1 0 h0Lt ci (by rw [hT0]; exact hciV)
        simp only [hT0, hNmC, hUv] at hC
        have hInCt : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
            (lkNameToVName (lkIt.ctors[ci]'hciLt).name) = true := by
          rw [List.contains_iff_mem, hTy, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← hNmC]
          exact List.mem_map_of_mem (List.getElem_mem hciV)
        refine ⟨hTyEq ▸ hC, ?_, fun hEmp => ?_, fun _ h => by cases h⟩
        · dsimp only [addInductBudget]; rw [hInCt, Bool.or_true]; rfl
        · cases hl : lps with
          | cons _ _ => rw [hl] at hEmp; cases hEmp
          | nil => dsimp only [addInductBudget]; rw [hInCt, Bool.or_true]; rfl
  · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hTab0 e hOld
    have hNotDecl : e.1 ∉ vdE.allDeclaredNames := fun hm => by
      have hNone := hwfE.names_fresh e.1 hm; rw [hC] at hNone; cases hNone
    have hNot1 : (vdE.indNames.contains e.1 ||
        (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains e.1) = false := by
      simp only [Bool.or_eq_false_iff]
      refine ⟨Bool.eq_false_iff.mpr fun hm => hNotDecl ?_,
        Bool.eq_false_iff.mpr fun hm => hNotDecl ?_⟩
      · unfold VInductDecl.allDeclaredNames
        exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp hm))
      · unfold VInductDecl.allDeclaredNames
        exact List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp hm))
    have hNot2 : (vdE.types.map fun it => it.name.mkRec).contains e.1 = false :=
      Bool.eq_false_iff.mpr fun hm => hNotDecl (by
        unfold VInductDecl.allDeclaredNames
        exact List.mem_append_right _ (List.contains_iff_mem.mp hm))
    refine ⟨hleE.1 _ _ hC,
      by dsimp only [addInductBudget]; rw [hNot1, hNot2]; exact hOk1,
      fun h0 => by dsimp only [addInductBudget]; rw [hNot1, hNot2]; exact hOk0 h0,
      fun val hv => ?_⟩
    obtain ⟨hDf, hDOk1, hDOk0⟩ := hDef val hv
    have ⟨hn1, hn2⟩ := plc_induct_defeq_lhs_ne_const vdE
      ⟨e.2.1, .const e.1 (VLevel.params e.2.1), val.toVExpr, e.2.2.2.1.toVExpr⟩
      e.1 (VLevel.params e.2.1) rfl
    exact ⟨hleE.2 _ hDf,
      by dsimp only [addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]; exact hDOk1,
      fun h0 => by dsimp only [addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]
                   exact hDOk0 h0⟩

private def plc_vname_depth : VName → Nat
  | .anonymous => 0
  | .str p _ => 1 + plc_vname_depth p
  | .num p _ => 1 + plc_vname_depth p

private theorem plc_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem plc_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst; simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1; generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, eq_of_beq hp]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem plc_fresh_param_name (lps : List LkName) : ∃ u : LkName, u ∉ lps := by
  let maxN := lps.foldl (fun acc nm => Nat.max acc (match nm with | .num _ n => n | _ => 0)) 0
  refine ⟨.num .anonymous (maxN + 1), fun hmem => ?_⟩
  have hle : ∀ (xs : List LkName) (acc : Nat),
      acc ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro acc; exact Nat.le_refl acc
    | cons _ xs ih => intro acc; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hbound : ∀ (xs : List LkName) (acc n : Nat), .num .anonymous n ∈ xs →
      n ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro acc n h; rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hle xs _)
      · exact ih _ n htl
  have := hbound lps 0 (maxN + 1) hmem; omega

private theorem plc_addIndTypes_le_addInduct {env : Spec.VEnv} {vd : VInductDecl}
    (hwf : vd.WF env) : (vd.addIndTypes env).LE (vd.addInduct env) := by
  have hLk := addInduct_const_lookup hwf
  have hDfEq : (vd.addIndTypes env).defeqs = env.defeqs := by
    dsimp only [VInductDecl.addIndTypes]; generalize vd.types = ts; generalize env = e0
    induction ts generalizing e0 with | nil => rfl | cons _ _ ih => exact ih _
  refine ⟨fun nm ci hc => ?_, fun df hd => (VInductDecl.le_addInduct hwf).2 df (hDfEq ▸ hd)⟩
  dsimp only [VInductDecl.addIndTypes] at hc
  have hgo : ∀ (ts : List VInductType) (e0 : Spec.VEnv),
      (∀ c0 ci0, e0.constants c0 = some ci0 → (vd.addInduct env).constants c0 = some ci0) →
      (∀ it ∈ ts, (vd.addInduct env).constants it.name = some ⟨vd.uvars, vd.indTypeExpr it⟩) →
      (ts.foldl (fun e it => e.addConstRaw it.name ⟨vd.uvars, vd.indTypeExpr it⟩) e0).constants
        nm = some ci →
      (vd.addInduct env).constants nm = some ci := by
    intro ts; induction ts with
    | nil => intro e0 h0 _ h; exact h0 nm ci h
    | cons it rest ih =>
      intro e0 h0 hts h; dsimp only [List.foldl] at h
      refine ih _ (fun c0 ci0 hc0 => ?_) (fun t ht => hts t (List.mem_cons_of_mem _ ht)) h
      dsimp only [Spec.VEnv.addConstRaw] at hc0
      by_cases he : c0 = it.name
      · subst he; rw [ite_eq_left rfl] at hc0; injection hc0 with hEq; subst hEq
        exact hts it List.mem_cons_self
      · rw [ite_eq_right he] at hc0; exact h0 c0 ci0 hc0
  exact hgo vd.types env (VInductDecl.le_addInduct hwf).1
    (fun it hit => let ⟨d, hd, hEq⟩ := List.mem_iff_getElem.mp hit; hEq ▸ hLk.1 d hd) hc

private theorem plc_trExprS_setRec {env1 env2 : Spec.VEnv} {lkenv1 : LkEnv}
    {rv : LkRecursorVal} {lps : List LkName} (hle : env1.LE env2)
    (hIndNe : ∀ nm iv, lkenv1.find? nm = some (.inductInfo iv) → nm ≠ rv.toConstantVal.name)
    (hCtorNe : ∀ nm cv, lkenv1.find? nm = some (.ctorInfo cv) → nm ≠ rv.toConstantVal.name) :
    ∀ {Δ e e'}, TrExprS env1 lkenv1 lps Δ e e' →
      TrExprS env2 (lkenv1.setConst (.recInfo rv)) lps Δ e e' := by
  intro Δ e e' h; induction h with
  | bvar hb => exact .bvar hb
  | fvar hf => exact .fvar hf
  | sort hs => exact .sort hs
  | const hc => exact .const hc
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ hty hval _ ih1 ih2 ih3 =>
    exact .letE ih1 ih2 (hty.mono_env hle) (hval.mono_env hle) ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    exact .proj ih (hty.mono_env hle)
      ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf,
        (by rw [plc_lkenv_setConst_ne (hIndNe _ _ h1)]; exact h1), h2,
        (by rw [plc_lkenv_setConst_ne (hCtorNe _ _ h3)]; exact h3),
        h4, h5, h6, hle.1 _ _ h7, h8, h9, h10, h11,
        h12.mono_env hle, h13.mono_env hle, h14.mono_env hle (fun hz => hz)⟩

private theorem plc_indDecl_contains_of_vEnv {env env' : Spec.VEnv} {lkenv' : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {vIt : VInductType} {vd : VInductDecl}
    (hfr : EnvFreshAligned lkenv' env') (hEq : env' = vd.addInduct env) (hTypes : vd.types = [vIt])
    (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCMap : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name)) :
    LkEnvContainsDecl lkenv' (.inductDecl lps np [lkIt] false) ∧
    VEnvContainsDecl env' (.inductDecl lps np [lkIt] false) := by
  subst hEq
  have hMatch : ∀ it ∈ [lkIt], ∃ vit ∈ vd.types, vit.name = lkNameToVName it.name ∧
      ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name := by
    intro it hit; rcases List.mem_singleton.mp hit with rfl
    refine ⟨vIt, hTypes ▸ List.mem_cons_self, hNm, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hLen : vIt.ctors.length = it.ctors.length := by
      have h := congrArg List.length hCMap; simpa only [List.length_map] using h
    refine ⟨vIt.ctors[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    have hg := congrArg (fun xs => xs[i]?) hCMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < vIt.ctors.length),
      List.getElem?_eq_getElem hi, Option.map_some] at hg
    exact Option.some.inj hg
  have hVc := vEnvContainsDecl_induct_of_addInduct (env := env) (lps := lps) (np := np)
    (isU := false) hMatch
  exact ⟨vEnvContainsDecl_to_lkEnv hfr hVc, hVc⟩

private theorem plc_foldl_setConst_find_old {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
    {nm : LkName} (hNe : ∀ p ∈ cs, nm ≠ p.1) :
    ({ constants := cs ++ e0.constants, quotInit := e0.quotInit
     , trustLevel := e0.trustLevel } : LkEnv).find? nm = e0.find? nm := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    unfold LkEnv.find?
    have hbeq : (p.1 == nm) = false := beq_eq_false_iff_ne.mpr (hNe p List.mem_cons_self).symm
    simp only [List.cons_append, List.find?_cons, hbeq]
    exact ih fun q hq => hNe q (List.mem_cons_of_mem _ hq)

private theorem plc_foldl_setConst_find_mem {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
    (hNd : (cs.map Prod.fst).Nodup) :
    ∀ {p : LkName × LkConstInfo}, p ∈ cs →
      ({ constants := cs ++ e0.constants, quotInit := e0.quotInit
       , trustLevel := e0.trustLevel } : LkEnv).find? p.1 = some p.2 := by
  induction cs with
  | nil => intro _ h; cases h
  | cons p0 rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    intro p hp; unfold LkEnv.find?
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.map_some]
    · have hne : (p0.1 == p.1) = false :=
        beq_eq_false_iff_ne.mpr fun hEq => hNd.1 (hEq ▸ List.mem_map_of_mem htl)
      simp only [List.cons_append, List.find?_cons, hne]
      exact ih hNd.2 htl

private theorem plc_build_shadow_tmp {env : Spec.VEnv} {lkenv lkenvC lkenv' : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    (hRel : v2MiqLkEnvRel lkenv lkenvC)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hCtNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup)
    (hCtAbs : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
    (hIndNeRec : lkNameToVName lkIt.name ≠ (lkNameToVName lkIt.name).mkRec)
    (h6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB) :
    ∃ lkenvTmp : LkEnv,
      v2MiqLkEnvRel lkenv' lkenvTmp ∧
      v2Stage6DeclOk env lkenvC lkenvTmp lps lkIt params indices resLvl vCtors false isKB := by
  obtain ⟨hQuotEq, hPresOld, hDomClosed, ⟨iv, hivF, hivNd, hivUv, hivTr⟩, hCtors6,
    ⟨rv, hrvF, hrvEmpty, hrvNd, hrvUv, hrvTr⟩⟩ := h6
  have hCtorsLen : lkIt.ctors.length = vCtors.length := by
    have h := congrArg List.length hCMap; simpa only [List.length_map] using h.symm
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := false, isK := isKB }
  have hCtorExists : ∀ (c : LkConstructor), c ∈ lkIt.ctors →
      ∃ (ciIdx : Nat) (vC : VInductCtor) (cv : LkConstructorVal),
        lkIt.ctors[ciIdx]? = some c ∧ vCtors[ciIdx]? = some vC ∧
        lkNameToVName c.name = vC.name ∧ lkenv'.find? c.name = some (.ctorInfo cv) ∧
        cv.toConstantVal.levelParams.Nodup ∧ lps.length = cv.toConstantVal.levelParams.length ∧
        TrExprS (vd0.addIndTypes env) lkenv' cv.toConstantVal.levelParams .empty
          cv.toConstantVal.type (vd0.ctorTypeExpr vIt0 vC) := by
    intro c hc
    obtain ⟨ciIdx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
    have hltV : ciIdx < vCtors.length := hCtorsLen ▸ hlt
    obtain ⟨hNm, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ := hCtors6 ciIdx _ _
      (List.getElem?_eq_getElem hlt) (List.getElem?_eq_getElem hltV)
    exact ⟨ciIdx, vCtors[ciIdx]'hltV, cv, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hltV, hNm, hcvF, hcvNd, hcvUv, hcvTr⟩
  let recNm0 : LkName := vNameToLkName (lkNameToVName lkIt.name).mkRec
  let ctorPairs : List (LkName × LkConstInfo) :=
    lkIt.ctors.filterMap fun c => (lkenv'.find? c.name).map fun ci => (c.name, ci)
  let newPairs : List (LkName × LkConstInfo) :=
    (lkIt.name, .inductInfo iv) :: (recNm0, .recInfo rv) :: ctorPairs
  let lkenvTmp : LkEnv :=
    { constants := newPairs ++ lkenvC.constants, quotInit := lkenvC.quotInit
    , trustLevel := lkenvC.trustLevel }
  have hCtorInNew : ∀ c ∈ lkIt.ctors, ∀ cv, lkenv'.find? c.name = some (.ctorInfo cv) →
      (c.name, LkConstInfo.ctorInfo cv) ∈ ctorPairs := by
    intro c hc cv hcv; exact List.mem_filterMap.mpr ⟨c, hc, by simp [hcv]⟩
  have hCtorFromNew : ∀ p ∈ ctorPairs, ∃ c ∈ lkIt.ctors, ∃ cv, p = (c.name, .ctorInfo cv) ∧
      lkenv'.find? c.name = some (.ctorInfo cv) := by
    intro p hp
    obtain ⟨c, hc, hfp⟩ := List.mem_filterMap.mp hp
    obtain ⟨_, _, cv, _, _, _, hcvF, _⟩ := hCtorExists c hc
    rw [hcvF] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp
    exact ⟨c, hc, cv, rfl, hcvF⟩
  have hCtorMapNm : ctorPairs.map Prod.fst = lkIt.ctors.map LkConstructor.name := by
    have go : ∀ cs : List LkConstructor,
        (∀ c ∈ cs, ∃ cv, lkenv'.find? c.name = some (.ctorInfo cv)) →
        (cs.filterMap fun c => (lkenv'.find? c.name).map fun ci => (c.name, ci)).map Prod.fst =
          cs.map LkConstructor.name := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro hAll; obtain ⟨cv, hcvF⟩ := hAll c List.mem_cons_self
        simp only [List.filterMap_cons, hcvF, Option.map_some, List.map_cons]
        exact congrArg _ (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    exact go lkIt.ctors fun c hc => let ⟨_, _, cv, _, _, _, h1, _⟩ := hCtorExists c hc; ⟨cv, h1⟩
  have hCtNdLk : (lkIt.ctors.map LkConstructor.name).Nodup := by
    have hOfMap : ∀ (xs : List LkName), (xs.map lkNameToVName).Nodup → xs.Nodup := by
      intro xs; induction xs with
      | nil => intro _; exact .nil
      | cons a rest ih =>
        intro h; rw [List.map_cons, List.nodup_cons] at h
        exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    have hEq : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by rw [List.map_map]; rfl
    exact hOfMap _ (hEq ▸ hCtNd)
  have hNewNd : (newPairs.map Prod.fst).Nodup := by
    simp only [newPairs, List.map_cons, hCtorMapNm, List.nodup_cons, List.mem_cons, List.mem_map,
      not_or]
    refine ⟨⟨fun h => hIndNeRec (by
        have h1 := congrArg lkNameToVName h
        simpa only [recNm0, lkNameToVName_vNameToLkName] using h1),
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.1 (congrArg lkNameToVName hEq)⟩,
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.2 (by
        have h1 := congrArg lkNameToVName hEq
        simpa only [recNm0, lkNameToVName_vNameToLkName] using h1), hCtNdLk⟩
  have hNewNames : ∀ p ∈ newPairs, lkenv.find? p.1 = none := by
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · exact hIndAbs
    · exact hRecAbs
    · obtain ⟨c, hc, _, rfl, _⟩ := hCtorFromNew p hpC; exact (hCtAbs c hc).1
  have hFindOldTmp : ∀ nm, (∀ p ∈ newPairs, nm ≠ p.1) → lkenvTmp.find? nm = lkenvC.find? nm :=
    fun _ h => plc_foldl_setConst_find_old h
  have hFindMemTmp : ∀ p ∈ newPairs, lkenvTmp.find? p.1 = some p.2 :=
    fun _ hp => plc_foldl_setConst_find_mem hNewNd hp
  have hNewInLkenv' : ∀ p ∈ newPairs, lkenv'.find? p.1 = some p.2 := by
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · exact hivF
    · exact hrvF
    · obtain ⟨c, _, _, rfl, hcvF⟩ := hCtorFromNew p hpC; exact hcvF
  have hDomNewOrOld : ∀ nm ci, lkenv'.find? nm = some ci →
      lkenv.find? nm = some ci ∨ (nm, ci) ∈ newPairs := by
    intro nm ci hf
    rcases hDomClosed nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
    · exact Or.inl hold
    · cases d0 with
      | succ _ => simp at hIt0
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · rw [hivF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr List.mem_cons_self
        · obtain ⟨_, _, cv, _, _, _, hcvF, _⟩ := hCtorExists lkC (List.mem_of_getElem? hlkC)
          rw [hcvF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hCtorInNew lkC (List.mem_of_getElem? hlkC) cv hcvF)))
        · rw [hrvF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRelTmp : v2MiqLkEnvRel lkenv' lkenvTmp := by
    refine ⟨by rw [hQuotEq, hRel.1], ?_, ?_, ?_⟩
    · intro nm
      by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn; rw [hNewInLkenv' p hp, hFindMemTmp p hp]
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOldTmp nm hAllNe]; constructor
        · intro hNone; refine (hRel.2.1 nm).mp ?_
          cases hf : lkenv.find? nm with
          | none => rfl
          | some ci => rw [hPresOld nm ci hf] at hNone; cases hNone
        · intro hNoneC
          have hNone0 := (hRel.2.1 nm).mpr hNoneC
          cases hf : lkenv'.find? nm with
          | none => rfl
          | some ci =>
            rcases hDomNewOrOld nm ci hf with hold | hmem
            · rw [hNone0] at hold; cases hold
            · exact absurd rfl (hAllNe (nm, ci) hmem)
    · intro nm ci hf
      rcases hDomNewOrOld nm ci hf with hold | hmem
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hE => by
          subst hE; rw [hNewNames p hp] at hold; cases hold
        rw [hFindOldTmp nm hAllNe]; exact hRel.2.2.1 nm ci hold
      · exact Or.inr (hFindMemTmp (nm, ci) hmem)
    · intro nm ci hf
      by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn
        rw [hFindMemTmp p hp] at hf; injection hf with hEq; subst hEq
        exact Or.inr (hNewInLkenv' p hp)
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOldTmp nm hAllNe] at hf
        rcases hRel.2.2.2 nm ci hf with hRec | hOld
        · exact Or.inl hRec
        · exact Or.inr (hPresOld nm ci hOld)
  refine ⟨lkenvTmp, hRelTmp, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm ci hf
    have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => by
      subst hEq; have := (hRel.2.1 p.1).mp (hNewNames p hp); rw [this] at hf; cases hf
    rw [hFindOldTmp nm hAllNe]; exact hf
  · intro nm ci hf
    by_cases hIn : ∃ p ∈ newPairs, nm = p.1
    · obtain ⟨p, hp, rfl⟩ := hIn
      rw [hFindMemTmp p hp] at hf; injection hf with hEq; subst hEq
      simp only [newPairs, List.mem_cons] at hp
      rcases hp with rfl | rfl | hpC
      · exact Or.inr ⟨0, lkIt, rfl, Or.inl ⟨rfl, iv, rfl⟩⟩
      · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨rfl, rv, rfl⟩)⟩
      · obtain ⟨c, hc, cv, rfl, _⟩ := hCtorFromNew _ hpC
        obtain ⟨ciIdx, _, _, hlkC, _⟩ := hCtorExists c hc
        exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inl ⟨ciIdx, c, hlkC, rfl, cv, rfl⟩)⟩
    · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
      rw [hFindOldTmp nm hAllNe] at hf; exact Or.inl hf
  · exact ⟨iv, hFindMemTmp _ List.mem_cons_self, hivNd, hivUv,
      v2MiqLkEnvRel_trExprS hRelTmp hivTr⟩
  · intro ciIdx lkC vC hlkC hvC
    obtain ⟨hNm, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ := hCtors6 ciIdx lkC vC hlkC hvC
    exact ⟨hNm, cv,
      hFindMemTmp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hCtorInNew lkC (List.mem_of_getElem? hlkC) cv hcvF))),
      hcvNd, hcvUv, v2MiqLkEnvRel_trExprS hRelTmp hcvTr⟩
  · exact ⟨rv, hFindMemTmp _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hrvEmpty, hrvNd, hrvUv, v2MiqLkEnvRel_trExprS hRelTmp hrvTr⟩

/-! ## 2. Unified `v2PiLitSymTabInv`-Preserving Canonicalization Steps -/

public section

/-- **Inductive Step Canonicalizer with `v2PiLitSymTabInv` (`v2PiLit_indStep_canonicalize`):**
preserves and extends `v2PiLitSymTabInv` across Regimes A & C for ANY verified inductive
(including `NativeBinWp` whose constructor type carries `.lit (.strVal ...)` and `.lit (.natVal
...)`!). -/
theorem v2PiLit_indStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat : Bool} {tab : V2PiLitSymTab} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isRecB isImpredB isKB hasProjsB hasEtaB isNotZeroB : Bool}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2MiqLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hLpsNd : lps.Nodup)
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hS2 : v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB false
      isNotZeroB)
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false)
    (hS6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB)
    (hIndTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty lkIt.type (vd0.indTypeExpr vIt0))
    (hCtTr : ∀ (i : Nat) (hi1 : i < lkIt.ctors.length) (hi2 : i < vCtors.length),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty (lkIt.ctors[i]'hi1).type
        (vd0.ctorTypeExpr vIt0 (vCtors[i]'hi2)))
    (hNatTy : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      indices = [] ∧ resLvl = .succ .zero) :
    let d : LkDecl := .inductDecl lps params.length [lkIt] false
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
      v2PiLitSymTabInv (v2PiLitIndEntries d ++ tab) budSub' env' := by
  intro d
  have hIndNeRec : lkNameToVName lkIt.name ≠ (lkNameToVName lkIt.name).mkRec := fun h => by
    have h1 := congrArg plc_vname_depth h
    have hRec : plc_vname_depth (lkNameToVName lkIt.name).mkRec =
        1 + plc_vname_depth (lkNameToVName lkIt.name) := rfl
    rw [hRec] at h1; omega
  obtain ⟨lkenvTmp, hRelTmp, hS6C⟩ := plc_build_shadow_tmp hRel0 hS1.2.2.1 hS1.2.2.2.1 hS3.1
    hS3.2.1 hS3.2.2.1 hIndNeRec hS6
  have hS1C : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      (v2Obs_okInd1 lps) :=
    ⟨hS1.1, hS1.2.1, (hRel0.2.1 _).mp hS1.2.2.1, (hRel0.2.1 _).mp hS1.2.2.2.1,
     hS1.2.2.2.2.1, hS1.2.2.2.2.2⟩
  have hS3C : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false :=
    ⟨hS3.1, hS3.2.1, fun c hc => ⟨(hRel0.2.1 _).mp (hS3.2.2.1 c hc).1, (hS3.2.2.1 c hc).2⟩,
     hS3.2.2.2⟩
  have hOut := (v2Ind_extract_sound_all_regimes.{10} lps lkIt params indices resLvl vCtors
    isRecB isImpredB isKB hasProjsB hasEtaB false isNotZeroB (v2Obs_okInd1 lps)
    hTr0 hFresh0 hLpsNd hS1C hS2 hS3C hS6C).2
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := false, isK := isKB }
  have hNatUpd : ∀ (vdE : VInductDecl),
      vdE.uvars = lps.length → vdE.params = params → vdE.types = [vIt] → vdE.level = resLvl →
      vdE.WF env → env.LE (vdE.addInduct env) →
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d)
        (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE (v2Obs_okInd1 lps))
        (vdE.addInduct env) lkenv' := by
    intro vdE hUv hPa hTy hLv hwfE hleE hOr
    rcases Bool.or_eq_true_iff.mp hOr with hOld | hIsNat
    · obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hOld
      have hNotDecl : vNameNat ∉ vdE.allDeclaredNames := fun hm => by
        have hNone := hwfE.names_fresh vNameNat hm; rw [hC] at hNone; cases hNone
      have hNot1 : (vdE.indNames.contains vNameNat ||
          (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains vNameNat) =
          false := by
        simp only [Bool.or_eq_false_iff]
        refine ⟨Bool.eq_false_iff.mpr fun hm => hNotDecl ?_,
          Bool.eq_false_iff.mpr fun hm => hNotDecl ?_⟩
        · unfold VInductDecl.allDeclaredNames
          exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp hm))
        · unfold VInductDecl.allDeclaredNames
          exact List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp hm))
      have hNot2 : (vdE.types.map fun it => it.name.mkRec).contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => hNotDecl (by
          unfold VInductDecl.allDeclaredNames
          exact List.mem_append_right _ (List.contains_iff_mem.mp hm))
      exact ⟨hleE.1 _ _ hC, by dsimp only [addInductBudget]; rw [hNot1, hNot2]; exact hB,
        iv, hS6.2.1 _ _ hIv⟩
    · obtain ⟨hIdx0, hRes1⟩ := hNatTy hIsNat
      dsimp only [d] at hIsNat
      cases hLps0 : lps with
      | cons _ _ => rw [hLps0] at hIsNat; simp [v2MiqIsCanonNatDecl] at hIsNat
      | nil =>
        cases hPar0 : params with
        | cons _ _ => rw [hLps0, hPar0] at hIsNat; simp [v2MiqIsCanonNatDecl] at hIsNat
        | nil =>
          rw [hLps0, hPar0] at hIsNat
          simp only [List.length_nil, v2MiqIsCanonNatDecl, Bool.and_eq_true] at hIsNat
          have hNmEq : lkIt.name = lkStrName1 "Nat" :=
            v2All5ZeroHypNameEq_eq hIsNat.1.1.1.1.1.1.1
          have hVNmEq : vIt.name = vNameNat := by dsimp only [vIt]; rw [hNmEq]; rfl
          have h0Lt : 0 < vdE.types.length := by rw [hTy]; simp
          have hLk0 := (addInduct_const_lookup hwfE).1 0 h0Lt
          have hC0 : (vdE.addInduct env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
            have hT0 : vdE.types[0]'h0Lt = vIt := by simp [hTy]
            rw [hT0] at hLk0
            simpa [hUv, hPa, hLv, hLps0, hPar0, vIt, hIdx0, hRes1, hNmEq,
              VInductDecl.indTypeExpr, VExpr.foralls, lkNameToVName_lkStrName1, vNameNat] using hLk0
          have hInInd : vdE.indNames.contains vNameNat = true := by
            rw [List.contains_iff_mem]; unfold VInductDecl.indNames
            rw [hTy, List.map_cons, hVNmEq]; exact List.mem_cons_self
          have hB0 : (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE
              (v2Obs_okInd1 [])).okConst vNameNat [] := by
            dsimp only [addInductBudget]; rw [hInInd]; rfl
          obtain ⟨iv, hivF, _⟩ := hS6.2.2.2.1
          exact ⟨hC0, hB0, iv, hNmEq ▸ hivF⟩
  have hIndTr' : TrExprS (vd.addIndTypes env) lkenv lps .empty lkIt.type (vd.indTypeExpr vIt) :=
    hIndTr
  rcases hOut with hA | hD | hC
  · obtain ⟨hwfbA, _, _, hwf', htr', hle', hfr'⟩ := hA
    have ⟨hLkI, hVI⟩ := plc_indDecl_contains_of_vEnv (env := env) (vd := vd) (vIt := vIt)
      (lps := lps) (np := params.length) hfr' rfl rfl rfl hS3.1
    exact ⟨_, _, _, lkenvTmp, vd.addInduct env, hwf', htr', hRelTmp, hfr', hle', hLkI, hVI,
      hNatUpd vd rfl rfl rfl rfl hwfbA.wf hle',
      plc_addInduct_pres_tab hTab0 rfl rfl rfl hS3.1 hwfbA.wf hle' hIndTr' hCtTr⟩
  · exact False.elim (Bool.false_ne_true hD.1)
  · obtain ⟨_, isKC, _, hwfbC, _, _, hwfC, hleC, hfrC, _⟩ := hC
    let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    obtain ⟨uFresh, huFresh⟩ := plc_fresh_param_name lps
    have hLpsC : (uFresh :: lps).Nodup := List.nodup_cons.mpr ⟨huFresh, hLpsNd⟩
    have hLkC := addInduct_const_lookup hwfbC.wf
    have hRecWf : (vdC.recTypeExpr 0 vIt).WF (uFresh :: lps).length 0 := by
      have hCl := VInductDecl.closed_addInduct hTr0.wf_cast.closed hwfbC.wf
      have hConstWf := hCl.1 _ _ (hLkC.2.2 0 (by simp))
      have hUvEq : vdC.recUvars = (uFresh :: lps).length := by simp [VInductDecl.recUvars, vdC, vd]
      rwa [hUvEq] at hConstWf
    let recNm : LkName := vNameToLkName vIt.name.mkRec
    let rvLarge : LkRecursorVal :=
      { toConstantVal :=
          ⟨recNm, uFresh :: lps, v2All5ZeroHyp_vExprToLkExpr (uFresh :: lps)
            (vdC.recTypeExpr 0 vIt)⟩
      , all := [lkIt.name], numParams := params.length, numMotives := 1
      , numMinors := lkIt.ctors.length, numIndices := indices.length, rules := [], k := isKC
      , isUnsafe := false }
    let lkenvC' : LkEnv := lkenvTmp.setConst (.recInfo rvLarge)
    obtain ⟨hQuotEqC, hPresOldC0, hDomClosedC0, ⟨iv, hivF, hivNd, hivUv, hivTr⟩, hCtors6C, _⟩ :=
      hS6C
    have hRecNeInd : lkIt.name ≠ recNm := fun hEq => hIndNeRec (by
      have := congrArg lkNameToVName hEq; rwa [lkNameToVName_vNameToLkName] at this)
    have hRecNeCtor : ∀ c ∈ lkIt.ctors, c.name ≠ recNm := fun c hc hEq => (hS3.2.2.1 c hc).2.2 (by
      have := congrArg lkNameToVName hEq; rwa [lkNameToVName_vNameToLkName] at this)
    have hRecAbsent0 : lkenvC.find? recNm = none := (hRel0.2.1 _).mp hS1.2.2.2.1
    have hPresOldC : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci := by
      intro nm ci hf
      have hne : nm ≠ recNm := fun hEq => by subst hEq; rw [hRecAbsent0] at hf; cases hf
      rw [plc_lkenv_setConst_ne hne]; exact hPresOldC0 nm ci hf
    have hSetRecSelf : lkenvC'.find? recNm = some (.recInfo rvLarge) :=
      plc_lkenv_setConst_self (lkenv := lkenvTmp) (ci := .recInfo rvLarge)
    have hDomClosedC : AddInductDomainClosed lkenvC lkenvC' [lkIt] := by
      intro nm ci hf
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hf; injection hf with hEq; subst hEq
        exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨by dsimp only [recNm, vIt], rvLarge, rfl⟩)⟩
      · rw [plc_lkenv_setConst_ne hnm] at hf; exact hDomClosedC0 nm ci hf
    have hIndNeRec' : ∀ nm iv0, lkenvTmp.find? nm = some (.inductInfo iv0) → nm ≠ recNm := by
      intro nm iv0 hf hEq; subst hEq
      rcases hDomClosedC0 recNm (.inductInfo iv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨h1, _, _⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩
          · exact hRecNeInd h1.symm
          · cases hc
          · cases hc
    have hCtorNeRec' : ∀ nm cv0, lkenvTmp.find? nm = some (.ctorInfo cv0) → nm ≠ recNm := by
      intro nm cv0 hf hEq; subst hEq
      rcases hDomClosedC0 recNm (.ctorInfo cv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨_, _, hc⟩ | ⟨_, lkC, hlkC, h1, _, _⟩ | ⟨_, _, hc⟩
          · cases hc
          · exact hRecNeCtor lkC (List.mem_of_getElem? hlkC) h1.symm
          · cases hc
    have hEqInd : (vd.addIndTypes env).LE (vdC.addInduct env) :=
      plc_addIndTypes_le_addInduct hwfbC.wf
    have hCtorsLen : lkIt.ctors.length = vIt.ctors.length := by
      have h := congrArg List.length hS3.1; simpa only [vIt, List.length_map] using h.symm
    have hTrC' : TrEnvCastB (fun k => k ≤ 8) (addInductBudget (InBound := fun k => k ≤ 8)
        budSub vdC (v2Obs_okInd1 lps)) (addInductBudget (InBound := fun k => k ≤ 8) bud vdC
        (v2Obs_okInd1 lps)) (vdC.addInduct env) (fun I np ni nf nrecs curIdx =>
          oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vdC) I np ni nf nrecs curIdx)
        lkenvC' := by
      refine ⟨hwfC, ?_, ?_, ?_⟩
      · intro nm ci hf
        rcases hDomClosedC nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
        · obtain ⟨vc, hvc, hnd, huv, htrE⟩ := hTr0.consts_tr nm ci hold
          exact ⟨vc, hleC.1 _ _ hvc, hnd, huv, Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrE⟩
        · cases d0 with
          | succ _ => simp at hIt0
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
            rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
            · have hf1 : lkenvC'.find? lkIt.name = some (.inductInfo iv) := by
                rw [plc_lkenv_setConst_ne hRecNeInd]; exact hivF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.indTypeExpr vIt⟩,
                by simpa [vdC, vd, vIt] using hLkC.1 0 (by simp),
                hivNd, hivUv, plc_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec' hCtorNeRec'
                  hivTr⟩
            · have hcLt : ciIdx < vIt.ctors.length := by
                rw [← hCtorsLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
              let vC := vIt.ctors[ciIdx]'hcLt
              obtain ⟨hNmC, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ :=
                hCtors6C ciIdx lkC vC hlkC (List.getElem?_eq_getElem hcLt)
              have hf1 : lkenvC'.find? lkC.name = some (.ctorInfo cv) := by
                rw [plc_lkenv_setConst_ne (hRecNeCtor lkC (List.mem_of_getElem? hlkC))]; exact hcvF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.ctorTypeExpr vIt vC⟩,
                by rw [hNmC]; simpa [vdC, vd, vIt, vC] using
                  hLkC.2.1 0 (by simp) ciIdx (by simpa [vdC, vd, vIt] using hcLt),
                hcvNd, hcvUv, plc_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec' hCtorNeRec'
                  hcvTr⟩
            · rw [hSetRecSelf] at hf; injection hf with h1; injection h1 with h2; subst h2
              have hEmpBv : ∀ i < VLCtx.empty.entries.length,
                  VLCtx.empty.lookupBVar i = some (.bvar i) := fun _ hi => nomatch hi
              have hRecIn : (vdC.addInduct env).constants
                  (lkNameToVName (vNameToLkName (lkNameToVName lkIt.name).mkRec)) =
                  some ⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩ := by
                rw [lkNameToVName_vNameToLkName]
                simpa [vdC, vd, vIt] using hLkC.2.2 0 (by simp)
              exact ⟨⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩, hRecIn, hLpsC,
                by simp [VInductDecl.recUvars, vdC, vd, rvLarge, LkConstInfo.toConstantVal],
                v2Miq_vExprToLkExpr_tr hLpsC hRecWf hEmpBv⟩
      · intro hq'
        have hQiEq : lkenvC'.quotInit = lkenvC.quotInit := hQuotEqC
        rw [hQiEq] at hq'; have hq0 := hTr0.quot_tr hq'
        exact ⟨hleC.1 _ _ hq0.1, hleC.1 _ _ hq0.2.1, hleC.1 _ _ hq0.2.2.1, hleC.1 _ _ hq0.2.2.2.1,
          hleC.2 _ hq0.2.2.2.2.1, hleC.2 _ hq0.2.2.2.2.2⟩
      · intro nm dv hfd hs
        unfold LkEnv.findDefn? at hfd
        cases hf : lkenvC'.find? nm with
        | none => simp [hf] at hfd
        | some ci =>
          rw [hf] at hfd; cases ci with
          | defnInfo dv0 =>
            simp only [Option.some.injEq] at hfd; subst dv0
            rcases hDomClosedC nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
            · have hfd0 : lkenvC.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
              obtain ⟨vc, val', hvc, htrV, hdf0⟩ := hTr0.defns_tr nm dv hfd0 hs
              exact ⟨vc, val', hleC.1 _ _ hvc,
                Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrV, hleC.2 _ hdf0⟩
            · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
          | _ => simp at hfd
    have hfrC' : EnvFreshAligned lkenvC' (vdC.addInduct env) := by
      intro nm hnone
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hnone; cases hnone
      · rw [plc_lkenv_setConst_ne hnm] at hnone; exact hfrC nm hnone
    have hRelC' : v2MiqLkEnvRel lkenv' lkenvC' := by
      obtain ⟨rv', hrv'F, _⟩ := hS6.2.2.2.2.2
      refine ⟨hRelTmp.1, fun nm => ?_, fun nm ci hf => ?_, fun nm ci hf => ?_⟩
      · by_cases hnm : nm = recNm
        · subst hnm
          have hrv'F' : lkenv'.find? recNm = some (.recInfo rv') := hrv'F
          simp [hrv'F', hSetRecSelf]
        · rw [plc_lkenv_setConst_ne hnm]; exact hRelTmp.2.1 nm
      · by_cases hnm : nm = recNm
        · subst hnm; rw [hrv'F] at hf; injection hf with hEq; subst hEq; exact Or.inl ⟨rv', rfl⟩
        · rw [plc_lkenv_setConst_ne hnm]; exact hRelTmp.2.2.1 nm ci hf
      · by_cases hnm : nm = recNm
        · subst hnm; rw [hSetRecSelf] at hf; injection hf with hEq; subst hEq
          exact Or.inl ⟨rvLarge, rfl⟩
        · rw [plc_lkenv_setConst_ne hnm] at hf; exact hRelTmp.2.2.2 nm ci hf
    have ⟨hLkI, hVI⟩ := plc_indDecl_contains_of_vEnv (env := env) (vd := vdC) (vIt := vIt)
      (lps := lps) (np := params.length) hfrC' rfl rfl rfl hS3.1
    exact ⟨_, _, _, lkenvC', vdC.addInduct env, hwfC, hTrC', hRelC', hfrC', hleC, hLkI, hVI,
      hNatUpd vdC rfl rfl rfl rfl hwfbC.wf hleC,
      plc_addInduct_pres_tab hTab0 rfl rfl rfl hS3.1 hwfbC.wf hleC hIndTr' hCtTr⟩

/-- **Quotient Step Canonicalizer with `v2PiLitSymTabInv` (`v2PiLit_quotStep_canonicalize`):**
preserves `v2PiLitSymTabInv tab` across both fresh and idempotent `.quotDecl` acceptance! -/
theorem v2PiLit_quotStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat : Bool} {tab : V2PiLitSymTab}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2MiqLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hReflName : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hReflCtor : ∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv →
      ∀ rv, cv ≠ .recInfo rv)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' .quotDecl ∧
      VEnvContainsDecl env' .quotDecl ∧
      v2MiqNatInv hasNat budSub' env' lkenv' ∧
      v2PiLitSymTabInv tab budSub' env' := by
  cases hqi : lkenv.quotInit with
  | true =>
    have hEq : lkenv' = lkenv := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
      exact hqOk.symm
    subst hEq
    have hqiC : lkenvC.quotInit = true := hRel0.1.symm.trans hqi
    have hVCont : VEnvContainsDecl env .quotDecl := vEnvContainsDecl_quot_of_quotInit hTr0 hqiC
    have hLkCont : LkEnvContainsDecl lkenvC .quotDecl := vEnvContainsDecl_to_lkEnv hFresh0 hVCont
    exact ⟨budSub, bud, oc, lkenvC, env, hTr0.wf_cast, hTr0, hRel0, hFresh0,
      Spec.VEnv.le_refl _, hLkCont, hVCont, hNat0, hTab0⟩
  | false =>
    have hqiC : lkenvC.quotInit = false := hRel0.1.symm.trans hqi
    unfold lkEnvAddQuotPure at hqOk
    simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
    cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
    simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
    by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
        lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
    · simp [hdup] at hqOk
    simp only [hdup, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hqOk
    have hdupF := Bool.eq_false_iff.mpr hdup
    simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hdupF
    obtain ⟨⟨⟨hqF, hmkF⟩, hliftF⟩, hindF⟩ := hdupF
    have hqFC : lkenvC.find? (lkStrName1 "Quot") = none := (hRel0.2.1 _).mp hqF
    have hmkFC : lkenvC.find? (lkStrName2 "Quot" "mk") = none := (hRel0.2.1 _).mp hmkF
    have hliftFC : lkenvC.find? (lkStrName2 "Quot" "lift") = none := (hRel0.2.1 _).mp hliftF
    have hindFC : lkenvC.find? (lkStrName2 "Quot" "ind") = none := (hRel0.2.1 _).mp hindF
    have hEqAgree : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) := fun iv h =>
      (hRel0.2.2.1 _ _ h).resolve_left fun ⟨_, hc⟩ => by cases hc
    have hEqAgreeC : ∀ iv, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) := fun iv h =>
      (hRel0.2.2.2 _ _ h).resolve_left fun ⟨_, hc⟩ => by cases hc
    have hReflNameC : ∀ iv, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"] := fun iv h => hReflName iv (hEqAgreeC iv h)
    have hchkC : lkQuotCheckEqTypePure lkenvC = true := by
      unfold lkQuotCheckEqTypePure at hchk ⊢
      cases hfE : lkenv.find? (lkStrName1 "Eq") with
      | none => simp [hfE] at hchk
      | some ciE =>
        rw [hfE] at hchk; cases ciE with
        | inductInfo iv =>
          rw [hEqAgree iv hfE]; simp only [hReflName iv hfE] at hchk ⊢
          cases hlps : iv.toConstantVal.levelParams with
          | nil => simp [hlps] at hchk
          | cons uEq tl =>
            cases tl with
            | cons _ _ => simp [hlps] at hchk
            | nil =>
              simp only [hlps] at hchk ⊢
              split at hchk
              · rename_i heqv; rw [ite_eq_left heqv]
                cases hfR : lkenv.find? (lkStrName2 "Eq" "refl") with
                | none => simp [hfR] at hchk
                | some rci =>
                  have hfRC : lkenvC.find? (lkStrName2 "Eq" "refl") = some rci :=
                    (hRel0.2.2.1 _ _ hfR).resolve_left fun ⟨rv, hc⟩ => hReflCtor rci hfR rv hc
                  rw [hfR] at hchk; rw [hfRC]; exact hchk
              · cases hchk
        | _ => simp at hchk
    let lkenvC' : LkEnv :=
      { constants :=
          (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
          (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
          (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
          (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenvC.constants
      , quotInit := true
      , trustLevel := lkenvC.trustLevel }
    have hqOkC : lkEnvAddQuotPure lkenvC = .ok lkenvC' := by
      unfold lkEnvAddQuotPure
      simp only [hqiC, Bool.false_eq_true, ↓reduceIte, hchkC, Bool.not_true, LkEnv.contains,
        hqFC, hmkFC, hliftFC, hindFC, Option.isSome_none, Bool.or_self]
      rfl
    have hFrEnv : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
        env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none :=
      ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hFresh0 _ hqFC,
       by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hFresh0 _ hmkFC,
       by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hFresh0 _ hliftFC,
       by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hFresh0 _ hindFC⟩
    obtain ⟨_, hAddQ, _, htr', hle⟩ :=
      lkEnvAddQuotPure_sound_trEnvCastB hTr0 hqiC hReflNameC hFrEnv hqOkC
    have hFindSplit : ∀ (e0 : LkEnv) (nm : LkName),
        ({ constants :=
             (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
             (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
             (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
             (lkStrName1 "Quot", .quotInfo lkQuotVal) :: e0.constants
         , quotInit := true, trustLevel := e0.trustLevel } : LkEnv).find? nm =
        if lkStrName2 "Quot" "ind" == nm then some (.quotInfo lkQuotIndVal)
        else if lkStrName2 "Quot" "lift" == nm then some (.quotInfo lkQuotLiftVal)
        else if lkStrName2 "Quot" "mk" == nm then some (.quotInfo lkQuotMkVal)
        else if lkStrName1 "Quot" == nm then some (.quotInfo lkQuotVal)
        else e0.find? nm := by
      intro e0 nm; unfold LkEnv.find?; simp only [List.find?_cons]
      by_cases h1 : (lkStrName2 "Quot" "ind" == nm) = true
      · simp [h1]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (lkStrName2 "Quot" "lift" == nm) = true
        · simp [h2]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (lkStrName2 "Quot" "mk" == nm) = true
          · simp [h3]
          · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : (lkStrName1 "Quot" == nm) = true <;> simp [h4]
    have hRel' : v2MiqLkEnvRel lkenv' lkenvC' := by
      subst hqOk
      refine ⟨rfl, fun nm => ?_, fun nm ci hf => ?_, fun nm ci hf => ?_⟩
      · rw [hFindSplit lkenv nm, hFindSplit lkenvC nm]
        split; · simp
        split; · simp
        split; · simp
        split; · simp
        exact hRel0.2.1 nm
      · rw [hFindSplit lkenv nm] at hf; rw [hFindSplit lkenvC nm]
        split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
        · rename_i hc1; rw [ite_eq_right hc1]
          split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
          · rename_i hc2; rw [ite_eq_right hc2]
            split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
            · rename_i hc3; rw [ite_eq_right hc3]
              split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
              · rename_i hc4; rw [ite_eq_right hc4]; exact hRel0.2.2.1 nm ci hf
      · rw [hFindSplit lkenvC nm] at hf; rw [hFindSplit lkenv nm]
        split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
        · rename_i hc1; rw [ite_eq_right hc1]
          split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
          · rename_i hc2; rw [ite_eq_right hc2]
            split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
            · rename_i hc3; rw [ite_eq_right hc3]
              split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
              · rename_i hc4; rw [ite_eq_right hc4]; exact hRel0.2.2.2 nm ci hf
    have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
      vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOkC)
    have hFr' := envFreshAligned_addQuot hFresh0 hAddQ
    have hLkCont : LkEnvContainsDecl lkenvC' .quotDecl := vEnvContainsDecl_to_lkEnv hFr' hVCont
    have hNat' : v2MiqNatInv hasNat (Env.DeclCicBridge.budQuot8 budSub) env.addQuot lkenv' := by
      intro hN; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hN
      have hNatNeQ : ∀ s, lkenv.find? s = none → (s == lkStrName1 "Nat") = false := fun s hs =>
        beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hs] at hIv; cases hIv
      refine ⟨hle.1 _ _ hC, ?_, iv, ?_⟩
      · dsimp only [Env.DeclCicBridge.budQuot8]
        rw [ite_eq_right (by intro h; rcases h with h | h | h <;>
              exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h),
            ite_eq_right (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))]
        exact hB
      subst hqOk; rw [hFindSplit lkenv (lkStrName1 "Nat")]
      simp [hNatNeQ _ hindF, hNatNeQ _ hliftF, hNatNeQ _ hmkF, hNatNeQ _ hqF, hIv]
    have hTab' : v2PiLitSymTabInv tab (Env.DeclCicBridge.budQuot8 budSub) env.addQuot := by
      intro e he; obtain ⟨hC, hOk1, hOk0, hDef⟩ := hTab0 e he
      have hNeQ1 : ¬ (e.1 = vNameQuot ∨ e.1 = vNameQuotMk ∨ e.1 = vNameQuotInd) := fun h => by
        rcases h with h1 | h2 | h3
        · rw [h1, hFrEnv.1] at hC; cases hC
        · rw [h2, hFrEnv.2.1] at hC; cases hC
        · rw [h3, hFrEnv.2.2.2] at hC; cases hC
      have hNeQ2 : e.1 ≠ vNameQuotLift := fun h => by rw [h, hFrEnv.2.2.1] at hC; cases hC
      refine ⟨hle.1 _ _ hC,
        by dsimp only [Env.DeclCicBridge.budQuot8]
           rw [ite_eq_right hNeQ1, ite_eq_right hNeQ2]; exact hOk1,
        fun h0 => by dsimp only [Env.DeclCicBridge.budQuot8]
                     rw [ite_eq_right hNeQ1, ite_eq_right hNeQ2]; exact hOk0 h0,
        fun val hv => ?_⟩
      obtain ⟨hDf, hDOk1, hDOk0⟩ := hDef val hv
      have hNeD1 : (⟨e.2.1, .const e.1 (VLevel.params e.2.1), val.toVExpr,
          e.2.2.2.1.toVExpr⟩ : VDefEq) ≠ vQuotLiftDefEq := fun hEq => by
        have hL := congrArg VDefEq.lhs hEq; simp [vQuotLiftDefEq, VExpr.lams] at hL
      have hNeD2 : (⟨e.2.1, .const e.1 (VLevel.params e.2.1), val.toVExpr,
          e.2.2.2.1.toVExpr⟩ : VDefEq) ≠ vQuotIndDefEq := fun hEq => by
        have hL := congrArg VDefEq.lhs hEq; simp [vQuotIndDefEq, VExpr.lams] at hL
      exact ⟨hle.2 _ hDf,
        by dsimp only [Env.DeclCicBridge.budQuot8]
           rw [ite_eq_right hNeD1, ite_eq_right hNeD2]; exact hDOk1,
        fun h0 => by dsimp only [Env.DeclCicBridge.budQuot8]
                     rw [ite_eq_right hNeD1, ite_eq_right hNeD2]; exact hDOk0 h0⟩
    exact ⟨_, _, _, lkenvC', env.addQuot, htr'.wf_cast, htr', hRel', hFr', hle, hLkCont,
      hVCont, hNat', hTab'⟩

/-- **Post-Inductive Literal-Aware `.defnDecl` / `.thmDecl` Step Canonicalizer
(`v2PiLit_defThmStep_canonicalize`):**
extends ANY prior `(budSub, bud, env, oc, lkenv, lkenvC)` across ANY `.defnDecl dv` or
`.thmDecl tv` verified by `v2PiLitCheckDecl tab d = true` (supporting `.lit (.natVal n)`,
`.lit (.strVal bs)`, `sortDF`, and dual-level `okZero`!), preserving ALL loop invariants including
`v2PiLitSymTabInv (v2PiLitDeclEntries tab d ++ tab) budSub' env'`! -/
theorem v2PiLit_defThmStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat hasEqRefl : Bool} {tab : V2PiLitSymTab} {d : LkDecl} {ci : LkConstInfo}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2MiqLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab0 : v2PiLitSymTabInv tab budSub env)
    (hChk : v2PiLitCheckDecl tab d = true)
    (hCi : (∀ dv, d = .defnDecl dv → ci = .defnInfo dv) ∧
           (∀ tv, d = .thmDecl tv → ci = .thmInfo tv))
    (hHooks : (∀ dv ty' val', d = .defnDecl dv →
        RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val')) ∧
      (∀ tv ty' val', d = .thmDecl tv →
        RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val')))
    (hAdd : lkenv.addConst ci = some lkenv') :
    ∃ (budSub' bud' : VBudget) (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv hasNat budSub' env' lkenv' ∧
      v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
      v2PiLitSymTabInv (v2PiLitDeclEntries tab d ++ tab) budSub' env' := by
  have hAddProps : lkenv.find? ci.name = none ∧
      lkenv' = { lkenv with constants := (ci.name, ci) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd
    by_cases hc : lkenv.contains ci.name
    · rw [ite_eq_left hc] at hAdd; cases hAdd
    · rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
      have hNone : lkenv.find? ci.name = none := by
        unfold LkEnv.contains at hc
        cases hf : lkenv.find? ci.name with
        | none => rfl
        | some _ => simp [hf] at hc
      exact ⟨hNone, rfl⟩
  have hNoneC : lkenvC.find? ci.name = none := (hRel0.2.1 _).mp hAddProps.1
  let lkenvC' : LkEnv := { lkenvC with constants := (ci.name, ci) :: lkenvC.constants }
  have hAddC : lkenvC.addConst ci = some lkenvC' := by
    unfold LkEnv.addConst LkEnv.contains; simp [hNoneC, lkenvC']
  have hFindAdd : ∀ (e0 : LkEnv) (nm : LkName),
      ({ e0 with constants := (ci.name, ci) :: e0.constants } : LkEnv).find? nm =
      if ci.name == nm then some ci else e0.find? nm := by
    intro e0 nm; unfold LkEnv.find?; simp only [List.find?_cons]
    by_cases hc : (ci.name == nm) = true <;> simp [hc]
  have hRel' : v2MiqLkEnvRel lkenv' lkenvC' := by
    rw [hAddProps.2]
    refine ⟨hRel0.1, fun nm => ?_, fun nm c hf => ?_, fun nm c hf => ?_⟩
    · rw [hFindAdd lkenv nm, hFindAdd lkenvC nm]
      by_cases hc : (ci.name == nm) = true
      · simp [hc]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact hRel0.2.1 nm
    · rw [hFindAdd lkenv nm] at hf; rw [hFindAdd lkenvC nm]
      by_cases hc : (ci.name == nm) = true
      · rw [ite_eq_left hc] at hf ⊢; exact Or.inr hf
      · rw [ite_eq_right hc] at hf ⊢; exact hRel0.2.2.1 nm c hf
    · rw [hFindAdd lkenvC nm] at hf; rw [hFindAdd lkenv nm]
      by_cases hc : (ci.name == nm) = true
      · rw [ite_eq_left hc] at hf ⊢; exact Or.inr hf
      · rw [ite_eq_right hc] at hf ⊢; exact hRel0.2.2.2 nm c hf
  have hFreshV : env.constants (lkNameToVName ci.name) = none := hFresh0 ci.name hNoneC
  have hSubLE := hTr0.wf_cast.sub_le
  have hRep0 : ∀ uv : Nat, (fun i => (List.replicate uv 0).getD i 0) = v2PiVal0 := fun uv => by
    funext i; simp only [v2PiVal0, List.getD, List.getElem?_replicate]
    split <;> rfl
  rcases v2PiLitCheckDecl_sound (lkenvC := lkenvC) hTab0 hChk with
    ⟨dv, ty', val', rfl, _, hNd, hTrTyO, hTrValO, hTrTy, hTrVal, hTyWf, hValWf, hTyU, hValU,
     hValB1, hValB0⟩ |
    ⟨tv, ty', val', rfl, hNd, hTrTyO, _, hTrTy, _, hTyWf, hValWf, hTyU, hValU, hValB1, hValB0⟩
  · have hCiEq : ci = .defnInfo dv := hCi.1 dv rfl; subst hCiEq
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hFreshV
    let nm := lkNameToVName dv.toConstantVal.name
    let uv := dv.toConstantVal.levelParams.length
    let ok0B := dv.toConstantVal.levelParams.isEmpty ||
      v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel (.defnDecl dv)
    let dfNew : VDefEq := ⟨uv, .const nm (VLevel.params uv), val'.toVExpr, ty'.toVExpr⟩
    let env' := (env.addConstRaw nm ⟨uv, ty'.toVExpr⟩).addDefEq dfNew
    let ok10 : List Nat → Prop := fun us =>
      us = List.replicate uv 1 ∨ (ok0B = true ∧ us = List.replicate uv 0)
    let budSub' : VBudget :=
      { okConst := fun c us => if c = nm then ok10 us else budSub.okConst c us
      , okDefEq := fun df us => if df = dfNew then ok10 us else budSub.okDefEq df us }
    let bud' : VBudget :=
      { okConst := fun c us => if c = nm then ok10 us else bud.okConst c us
      , okDefEq := fun df us => if df = dfNew then ok10 us else bud.okDefEq df us }
    have hValB : ∀ us, ok10 us →
        HasTypeB (fun k => k ≤ 8) budSub env uv (fun i => us.getD i 0) [] val'.toVExpr
          ty'.toVExpr := fun us hok => by
      rcases hok with rfl | ⟨h0, rfl⟩
      · exact hValB1
      · rw [hRep0 uv]; exact hValB0 h0
    have hValCast : ∀ us, us.length = uv → ok10 us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val'.toVExpr
          ty'.toVExpr := fun us _ hok =>
      isDefEqB_to_castB ((hValB us hok).mono_env
        ⟨fun c ws h => hSubLE.1 ▸ h, fun df ws h => hSubLE.2 df ws h⟩ (Spec.VEnv.le_refl _))
    have hStep : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.defn nm uv ty'.toVExpr val'.toVExpr) budSub' bud' env' :=
      .defn hFreshV (hHooks.1 dv ty'.toVExpr val'.toVExpr rfl) hTyWf hValWf hTyU hValU
        (by funext c us; simp only [budSub', bud', hSubLE.1])
        (fun df us h => by
          dsimp only [budSub', bud'] at h ⊢
          by_cases hd : df = dfNew
          · rw [ite_eq_left hd] at h ⊢; exact h
          · rw [ite_eq_right hd] at h ⊢; exact hSubLE.2 df us h)
        (fun c us hne h => by dsimp only [bud'] at h; rwa [ite_eq_right hne] at h)
        (fun df us hne h => by dsimp only [bud'] at h; rwa [ite_eq_right hne] at h)
        (fun df us hne h => by dsimp only [budSub'] at h; rwa [ite_eq_right hne] at h)
        (fun us hlen hok => hValCast us hlen (hok.elim
          (fun hc => by dsimp only [bud'] at hc; rwa [ite_eq_left rfl] at hc)
          (fun hd => by dsimp only [bud'] at hd; rwa [ite_eq_left rfl] at hd)))
        (fun us _ hok => by
          dsimp only [budSub'] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hok)
    have hocEq : (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn nm uv ty'.toVExpr val'.toVExpr) I np ni nf nrecs curIdx) = oc :=
      by funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc :=
      hocEq ▸ WFStd3CastB.decl hTr0.wf_cast hStep
    have hle := hStep.le
    have hTr' : TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' :=
      trEnvCastB_addConst_cic hTr0 hwf' hle hAddC hNd hTrTy
        (by simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
          LkConstInfo.toConstantVal]; rw [ite_eq_left rfl])
        (fun dv0 hci _ => by
          injection hci with hEq; subst hEq; exact ⟨val'.toVExpr, hTrVal, Or.inr rfl⟩)
    have hFresh' : EnvFreshAligned lkenvC' env' := by
      intro x hNone; rw [hFindAdd lkenvC x] at hNone
      simp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hNone
      by_cases hx : (dv.toConstantVal.name == x) = true
      · simp [hx] at hNone
      · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte] at hNone
        have hne : lkNameToVName x ≠ nm := fun hEq =>
          hx (beq_iff_eq.mpr (lkNameToVName_inj hEq.symm))
        simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ite_eq_right hne]
        exact hFresh0 x hNone
    have hLkC := lkEnvContainsDecl_defn_of_addConst hAddC
    have hVC := lkEnvContainsDecl_to_vEnv hTr' hLkC
    have hNat' : v2MiqNatInv hasNat budSub' env' lkenv' := by
      intro hT; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hT
      have hNeNat : vNameNat ≠ nm := fun hEq => by rw [hEq, hFreshV] at hC; cases hC
      have hNeLk : (dv.toConstantVal.name == lkStrName1 "Nat") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => hNeNat (by dsimp only [nm]; rw [hEq]; rfl)
      exact ⟨hle.1 _ _ hC, by dsimp only [budSub']; rw [ite_eq_right hNeNat]; exact hB,
        iv, by
          rw [hAddProps.2, hFindAdd lkenv]
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hNeLk, Bool.false_eq_true,
            ↓reduceIte]; exact hIv⟩
    have hNoRf' :
        v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl (.defnDecl dv)) lkenv' := by
      intro hF; simp only [Bool.or_eq_false_iff, v2MiqDeclDeclaresEqRefl] at hF
      have hNe : (dv.toConstantVal.name == lkStrName2 "Eq" "refl") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => by
          rw [hEq] at hF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true :=
            by t_kernel_rfl
          rw [ht] at hF; cases hF.2
      rw [hAddProps.2, hFindAdd lkenv]
      simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hNe, Bool.false_eq_true, ↓reduceIte]
      exact hNoRf0 hF.1
    have hTab' : v2PiLitSymTabInv (v2PiLitDeclEntries tab (.defnDecl dv) ++ tab) budSub' env' := by
      intro e he
      rcases List.mem_append.mp he with hNew | hOld
      · simp only [v2PiLitDeclEntries, hTrTyO, hTrValO, List.mem_singleton] at hNew; subst hNew
        refine ⟨by simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
                   rw [ite_eq_left rfl],
          by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
          fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩,
          fun val hEq => ?_⟩
        injection hEq with hEq; subst hEq
        exact ⟨Or.inr rfl,
          by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
          fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩⟩
      · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hTab0 e hOld
        have hNeC : e.1 ≠ nm := fun hEq => by rw [hEq, hFreshV] at hC; cases hC
        refine ⟨hle.1 _ _ hC,
          by dsimp only [budSub']; rw [ite_eq_right hNeC]; exact hOk1,
          fun h0 => by dsimp only [budSub']; rw [ite_eq_right hNeC]; exact hOk0 h0,
          fun val hv => ?_⟩
        obtain ⟨hDf, hDOk1, hDOk0⟩ := hDef val hv
        have hNeD : (⟨e.2.1, .const e.1 (VLevel.params e.2.1), val.toVExpr,
            e.2.2.2.1.toVExpr⟩ : VDefEq) ≠ dfNew := fun hEq => hNeC (by
          have hL := congrArg VDefEq.lhs hEq
          simp only [dfNew, VExpr.const.injEq] at hL; exact hL.1)
        exact ⟨hle.2 _ hDf,
          by dsimp only [budSub']; rw [ite_eq_right hNeD]; exact hDOk1,
          fun h0 => by dsimp only [budSub']; rw [ite_eq_right hNeD]; exact hDOk0 h0⟩
    exact ⟨budSub', bud', lkenvC', env', hwf', hTr', hRel', hFresh', hle, hLkC, hVC,
      hNat', hNoRf', hTab'⟩
  · have hCiEq : ci = .thmInfo tv := hCi.2 tv rfl; subst hCiEq
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hFreshV
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    let ok0B := tv.toConstantVal.levelParams.isEmpty ||
      v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel (.thmDecl tv)
    let env' := env.addConstRaw nm ⟨uv, ty'.toVExpr⟩
    let ok10 : List Nat → Prop := fun us =>
      us = List.replicate uv 1 ∨ (ok0B = true ∧ us = List.replicate uv 0)
    let budSub' : VBudget :=
      { okConst := fun c us => if c = nm then ok10 us else budSub.okConst c us
      , okDefEq := budSub.okDefEq }
    let bud' : VBudget :=
      { okConst := fun c us => if c = nm then ok10 us else bud.okConst c us
      , okDefEq := bud.okDefEq }
    have hValCast : ∀ us, us.length = uv → ok10 us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val'.toVExpr
          ty'.toVExpr := fun us _ hok => by
      have hB : HasTypeB (fun k => k ≤ 8) budSub env uv (fun i => us.getD i 0) []
          val'.toVExpr ty'.toVExpr := by
        rcases hok with rfl | ⟨h0, rfl⟩
        · exact hValB1
        · rw [hRep0 uv]; exact hValB0 h0
      exact isDefEqB_to_castB (hB.mono_env
        ⟨fun c ws h => hSubLE.1 ▸ h, fun df ws h => hSubLE.2 df ws h⟩ (Spec.VEnv.le_refl _))
    have hStep : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.thm nm uv ty'.toVExpr val'.toVExpr) budSub' bud' env' :=
      .thm hFreshV (hHooks.2 tv ty'.toVExpr val'.toVExpr rfl) hTyWf hValWf hTyU hValU
        (by funext c us; simp only [budSub', bud', hSubLE.1])
        hSubLE.2
        (fun c us hne h => by dsimp only [bud'] at h; rwa [ite_eq_right hne] at h)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok =>
          hValCast us hlen (by dsimp only [bud'] at hok; rwa [ite_eq_left rfl] at hok))
    have hocEq : (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.thm nm uv ty'.toVExpr val'.toVExpr) I np ni nf nrecs curIdx) = oc :=
      by funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc :=
      hocEq ▸ WFStd3CastB.decl hTr0.wf_cast hStep
    have hle := hStep.le
    have hTr' : TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' :=
      trEnvCastB_addConst_cic hTr0 hwf' hle hAddC hNd hTrTy
        (by simp only [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal]
            rw [ite_eq_left rfl])
        (fun _ hci _ => by cases hci)
    have hFresh' : EnvFreshAligned lkenvC' env' := by
      intro x hNone; rw [hFindAdd lkenvC x] at hNone
      simp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hNone
      by_cases hx : (tv.toConstantVal.name == x) = true
      · simp [hx] at hNone
      · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte] at hNone
        have hne : lkNameToVName x ≠ nm := fun hEq =>
          hx (beq_iff_eq.mpr (lkNameToVName_inj hEq.symm))
        simp only [env', Spec.VEnv.addConstRaw, ite_eq_right hne]
        exact hFresh0 x hNone
    have hLkC := lkEnvContainsDecl_thm_of_addConst hAddC
    have hVC := lkEnvContainsDecl_to_vEnv hTr' hLkC
    have hNat' : v2MiqNatInv hasNat budSub' env' lkenv' := by
      intro hT; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hT
      have hNeNat : vNameNat ≠ nm := fun hEq => by rw [hEq, hFreshV] at hC; cases hC
      have hNeLk : (tv.toConstantVal.name == lkStrName1 "Nat") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => hNeNat (by dsimp only [nm]; rw [hEq]; rfl)
      exact ⟨hle.1 _ _ hC, by dsimp only [budSub']; rw [ite_eq_right hNeNat]; exact hB,
        iv, by
          rw [hAddProps.2, hFindAdd lkenv]
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hNeLk, Bool.false_eq_true,
            ↓reduceIte]; exact hIv⟩
    have hNoRf' : v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl (.thmDecl tv)) lkenv' := by
      intro hF; simp only [Bool.or_eq_false_iff, v2MiqDeclDeclaresEqRefl] at hF
      have hNe : (tv.toConstantVal.name == lkStrName2 "Eq" "refl") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => by
          rw [hEq] at hF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true :=
            by t_kernel_rfl
          rw [ht] at hF; cases hF.2
      rw [hAddProps.2, hFindAdd lkenv]
      simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hNe, Bool.false_eq_true, ↓reduceIte]
      exact hNoRf0 hF.1
    have hTab' : v2PiLitSymTabInv (v2PiLitDeclEntries tab (.thmDecl tv) ++ tab) budSub' env' := by
      intro e he
      rcases List.mem_append.mp he with hNew | hOld
      · simp only [v2PiLitDeclEntries, hTrTyO, List.mem_singleton] at hNew; subst hNew
        exact ⟨by simp only [env', Spec.VEnv.addConstRaw]; rw [ite_eq_left rfl],
          by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
          fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩,
          fun _ h => by cases h⟩
      · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hTab0 e hOld
        have hNeC : e.1 ≠ nm := fun hEq => by rw [hEq, hFreshV] at hC; cases hC
        exact ⟨hle.1 _ _ hC,
          by dsimp only [budSub']; rw [ite_eq_right hNeC]; exact hOk1,
          fun h0 => by dsimp only [budSub']; rw [ite_eq_right hNeC]; exact hOk0 h0,
          fun val hv => let ⟨hDf, hDOk1, hDOk0⟩ := hDef val hv; ⟨hle.2 _ hDf, hDOk1, hDOk0⟩⟩
    exact ⟨budSub', bud', lkenvC', env', hwf', hTr', hRel', hFresh', hle, hLkC, hVC,
      hNat', hNoRf', hTab'⟩

end

#assert_std3 v2PiLit_indStep_canonicalize
#assert_std3 v2PiLit_quotStep_canonicalize
#assert_std3 v2PiLit_defThmStep_canonicalize

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitCanon
