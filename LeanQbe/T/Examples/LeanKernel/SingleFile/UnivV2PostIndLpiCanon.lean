/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanonBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 3b:
  Unified `v2PiLpiSymTabInv`-Preserving Canonicalization (`SingleFile/UnivV2PostIndLpiCanon`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Exports `v2PiLpiQuotBudInv` and the three unified `v2PiLpiSymTabInv`-preserving canonicalizers:
1. **`v2PiLpi_indStep_canonicalize`**: inductive step across Regimes A & C (upgrading `Eq.{u}`
   to `okEq = ([1] ∨ [0])`, building canonical `lkenvC'` with `iv.ctors` and `cv.numFields` for
   `ByteArray` `.proj` & `Eq` `lkQuotCheckEqTypePure`, and populating `Nat.rec`/`Eq.rec`/
   `ByteArray.rec` + iota defeqs in `v2PiLpiSymTabInv`);
2. **`v2PiLpi_quotStep_canonicalize`**: fresh & idempotent `.quotDecl` step preserving
   `v2PiLpiSymTabInv` and `v2PiLpiQuotBudInv`;
3. **`v2PiLpi_defThmStep_canonicalize`**: post-inductive `.defnDecl`/`.thmDecl` step verified
   by `v2PiLpiCheckDecl st d = true` (supporting `.letE`, `.proj "ByteArray" 0`, recursor iota,
   `Quot.lift`, `eta`, and `proofIrrel`), preserving `v2PiLpiSymTabInv` and `v2PiLpiQuotBudInv`.
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiCanon leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkEnvAddQuotPure lkQuotCheckEqTypePure lkQuotVal lkQuotMkVal lkQuotLiftVal
  lkQuotIndVal lkExpectedEqType)
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
  LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
  LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (WFStd3CastB AddDeclCastB wfStd3CastB_model_exists_cast)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_addConst_cic lkEnvAddQuotPure_sound_trEnvCastB)
open UnivV2SimpleIndExtractChecks (v2Ind_extract_wfbSem_and_regimes)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage2CheckOk v2Stage3CheckOk v2Stage6DeclOk)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvAddQuotPure_quotInit_true vEnvContainsDecl_quot_of_quotInit
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv
  lkEnvContainsDecl_defn_of_addConst lkEnvContainsDecl_thm_of_addConst
  lkEnvContainsDecl_to_vEnv)
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHyp_vExprToLkExpr v2All5ZeroHypIndDecl
  v2All5ZeroHypZeroParamInd v2All5ZeroHypParam6Ind v2All5ZeroHypCtorOk)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypExprEq_eq
  v2All5ZeroHypIndDeclEq_eq v2All5ZeroHypVNameEq_ne)
open UnivV2MultiIndQuotDom (v2MiqNatInv v2MiqNoEqReflInv v2MiqIsCanonNatDecl v2MiqIsCanonEqDecl
  v2MiqIsCanonStringDecl v2MiqIsCanonByteArrayDecl v2MiqExtraIndDecl v2MiqIndDecl
  v2MiqDeclDeclaresEqRefl v2Miq_vExprToLkExpr_tr)
open UnivV2PostIndLitTc
open UnivV2PostIndLitDom (v2PiLitIndDecl v2PiLitIsNativeBinWpDecl)
open UnivV2PostIndLpiTcBase
open UnivV2PostIndLpiTc
open UnivV2PostIndLpiDom (v2PiLpiUpdateFlagsInd)
open UnivV2PostIndLpiCanonBase

public section

/-- Quotient budget invariant tied directly to `lkenv.quotInit = true` (vacuous while
`lkenv.quotInit = false`, established by `budQuot8` on fresh `.quotDecl`, preserved across all
subsequent declarations so idempotent `.quotDecl` always preserves `v2PiLpiSymTabInv`). -/
@[expose] def v2PiLpiQuotBudInv (lkenv : LkEnv) (budSub : VBudget) (env : Spec.VEnv) : Prop :=
  lkenv.quotInit = true →
    QuotInitialized env ∧
    (∀ u, u ≤ 8 → budSub.okConst vNameQuot [u] ∧ budSub.okConst vNameQuotMk [u] ∧
      budSub.okConst vNameQuotInd [u] ∧ budSub.okDefEq vQuotIndDefEq [u]) ∧
    (∀ u w, u ≤ 8 → w ≤ 8 → budSub.okConst vNameQuotLift [u, w] ∧
      budSub.okDefEq vQuotLiftDefEq [u, w])

end

/-! ## 1. Private Helpers for Canonical Shadow `lkenvC'` & Flag/Quotient Proofs -/

private def lpic_ctorPairs (lps : List LkName) (indNm : LkName) (np : Nat) :
    Nat → List LkConstructor → List VInductCtor → List (LkName × LkConstInfo)
  | _, [], _ => []
  | idx, c :: cs, v :: vs =>
    (c.name, .ctorInfo
      { toConstantVal := ⟨c.name, lps, c.type⟩, induct := indNm, cidx := idx
      , numParams := np, numFields := v.fields.length, isUnsafe := false }) ::
    lpic_ctorPairs lps indNm np (idx + 1) cs vs
  | _, _ :: _, [] => []

private theorem lpic_ctorPairs_map_fst (lps : List LkName) (indNm : LkName) (np : Nat) :
    ∀ idx cs vs, cs.length = vs.length →
      (lpic_ctorPairs lps indNm np idx cs vs).map Prod.fst = cs.map LkConstructor.name
  | _, [], [], _ => rfl
  | idx, c :: cs, v :: vs, hlen => by
    simp only [lpic_ctorPairs, List.map_cons, List.cons.injEq, true_and]
    exact lpic_ctorPairs_map_fst lps indNm np (idx + 1) cs vs (Nat.succ.inj hlen)
  | _, [], _ :: _, hlen => by cases hlen
  | _, _ :: _, [], hlen => by cases hlen

private theorem lpic_ctorPairs_getElem (lps : List LkName) (indNm : LkName) (np : Nat) :
    ∀ idx cs vs i c v, cs[i]? = some c → vs[i]? = some v →
      (c.name, LkConstInfo.ctorInfo
        { toConstantVal := ⟨c.name, lps, c.type⟩, induct := indNm, cidx := idx + i
        , numParams := np, numFields := v.fields.length, isUnsafe := false }) ∈
        lpic_ctorPairs lps indNm np idx cs vs
  | _, [], _, _, _, _, hc, _ => by cases hc
  | _, _ :: _, [], _, _, _, _, hv => by cases hv
  | idx, c0 :: cs, v0 :: vs, 0, c, v, hc, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hv; subst hc hv
    exact List.mem_cons_self
  | idx, _ :: cs, _ :: vs, i + 1, c, v, hc, hv => by
    simp only [List.getElem?_cons_succ] at hc hv
    have h := lpic_ctorPairs_getElem lps indNm np (idx + 1) cs vs i c v hc hv
    have hArith : idx + 1 + i = idx + (i + 1) := by omega
    rw [hArith] at h; exact List.mem_cons_of_mem _ h

private theorem lpic_ctorPairs_mem (lps : List LkName) (indNm : LkName) (np : Nat) :
    ∀ idx cs vs p, p ∈ lpic_ctorPairs lps indNm np idx cs vs →
      ∃ i c v, cs[i]? = some c ∧ vs[i]? = some v ∧
        p = (c.name, .ctorInfo
          { toConstantVal := ⟨c.name, lps, c.type⟩, induct := indNm, cidx := idx + i
          , numParams := np, numFields := v.fields.length, isUnsafe := false })
  | _, [], _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | idx, c0 :: cs, v0 :: vs, p, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨0, c0, v0, rfl, rfl, rfl⟩
    · obtain ⟨i, c, v, hc, hv, hEq⟩ := lpic_ctorPairs_mem lps indNm np (idx + 1) cs vs p htl
      have hArith : idx + 1 + i = idx + (i + 1) := by omega
      exact ⟨i + 1, c, v, hc, hv, hArith ▸ hEq⟩

private theorem lpic_foldl_find_old {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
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

private theorem lpic_foldl_find_mem {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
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
      simp only [List.cons_append, List.find?_cons, hne]; exact ih hNd.2 htl

private theorem lpic_fresh_param_name (lps : List LkName) : ∃ u : LkName, u ∉ lps := by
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

private theorem lpic_addIndTypes_le_addInduct {env : Spec.VEnv} {vd : VInductDecl}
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

private theorem lpic_indDecl_contains_of_vEnv {env env' : Spec.VEnv} {lkenv' : LkEnv}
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

private theorem lpic_name_ne {a b : LkName}
    (ht : v2All5ZeroHypNameEq a a = true) (hf : v2All5ZeroHypNameEq a b = false) : a ≠ b :=
  fun h => by subst h; rw [ht] at hf; cases hf

private theorem lpic_quotCheck_implies_some {lkenv : LkEnv}
    (hChk : lkQuotCheckEqTypePure lkenv = true)
    (hCt : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"]) :
    lkenv.find? (lkStrName1 "Eq") ≠ none ∧ lkenv.find? (lkStrName2 "Eq" "refl") ≠ none := by
  unfold lkQuotCheckEqTypePure at hChk
  cases hfE : lkenv.find? (lkStrName1 "Eq") with
  | none => simp [hfE] at hChk
  | some ci =>
    rw [hfE] at hChk; cases ci with
    | inductInfo iv =>
      refine ⟨by simp, ?_⟩
      dsimp only at hChk; rw [hCt iv hfE] at hChk
      cases hlps : iv.toConstantVal.levelParams with
      | nil => simp [hlps] at hChk
      | cons u tl =>
        cases tl with
        | cons _ _ => simp [hlps] at hChk
        | nil =>
          simp only [hlps] at hChk
          split at hChk
          · cases hfR : lkenv.find? (lkStrName2 "Eq" "refl") with
            | none => simp [hfR] at hChk
            | some _ => simp
          · cases hChk
    | _ => simp at hChk

private theorem lpic_quotCheck_congr {lkenv1 lkenv2 : LkEnv}
    (hEq : lkenv1.find? (lkStrName1 "Eq") = lkenv2.find? (lkStrName1 "Eq"))
    (hCt : ∀ iv, lkenv1.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hRf : lkenv1.find? (lkStrName2 "Eq" "refl") = lkenv2.find? (lkStrName2 "Eq" "refl")) :
    lkQuotCheckEqTypePure lkenv1 = lkQuotCheckEqTypePure lkenv2 := by
  unfold lkQuotCheckEqTypePure; rw [← hEq]
  cases hfE : lkenv1.find? (lkStrName1 "Eq") with
  | none => rfl
  | some ci =>
    cases ci with
    | inductInfo iv =>
      dsimp only; rw [hCt iv hfE]
      cases iv.toConstantVal.levelParams with
      | nil => rfl
      | cons u tl =>
        cases tl with
        | cons _ _ => rfl
        | nil => dsimp only; rw [hRf]
    | _ => rfl

private theorem lpic_ba_implies_hasNat {hasNat hasEqRefl : Bool} {tab : V2PiLitSymTab}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2PiLitIndDecl hasNat hasEqRefl tab (.inductDecl lps np [lkIt] false) = true)
    (hBA : v2MiqIsCanonByteArrayDecl (.inductDecl lps np [lkIt] false) = true) :
    hasNat = true := by
  cases lps with | cons _ _ => cases hBA | nil =>
  cases np with | succ _ => cases hBA | zero =>
  simp only [v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hBA
  have hNm := v2All5ZeroHypNameEq_eq hBA.1.1.1.1.1.1.1
  unfold v2PiLitIndDecl at hInd; rcases Bool.or_eq_true_iff.mp hInd with hMiq | hNb
  · unfold v2MiqIndDecl at hMiq; rcases Bool.or_eq_true_iff.mp hMiq with hA5 | hEx
    · unfold v2All5ZeroHypIndDecl at hA5; rcases Bool.or_eq_true_iff.mp hA5 with hZ | hP6
      · simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true, List.all_eq_true] at hZ
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hBA; simp at hBA
        | cons c0 tl =>
          cases tl with
          | cons _ _ => rw [hcs] at hBA; simp at hBA
          | nil =>
            rw [hcs] at hBA; dsimp only at hBA; simp only [Bool.and_eq_true] at hBA
            have hco := hZ.1.1.1.1.1.2 c0 (hcs ▸ List.mem_cons_self)
            unfold v2All5ZeroHypCtorOk at hco
            cases hct : c0.type with
            | forallE _ d b _ =>
              rw [hct] at hBA hco; simp only [Bool.and_eq_true] at hBA hco
              have hd1 := v2All5ZeroHypExprEq_eq hBA.2.2.1
              have hd2 := v2All5ZeroHypExprEq_eq hco.1
              rw [hd1, hNm] at hd2; injection hd2 with hN2 _
              exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
            | _ => rw [hct] at hBA; simp at hBA
      · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
        rcases hP6 with ((((hE | hE) | hE) | hE) | hE) | hE <;>
          (have hEq := v2All5ZeroHypIndDeclEq_eq hE; injection hEq with _ hnp _ _; cases hnp)
    · unfold v2MiqExtraIndDecl at hEx; simp only [Bool.or_eq_true, Bool.and_eq_true] at hEx
      rcases hEx with (⟨_, hE⟩ | hN) | ⟨hHN, _⟩
      · cases hE
      · simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hN
        have hN2 := v2All5ZeroHypNameEq_eq hN.1.1.1.1.1.1.1; rw [hNm] at hN2
        exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
      · exact hHN
  · simp only [Bool.and_eq_true, v2PiLitIsNativeBinWpDecl] at hNb
    have hW := v2All5ZeroHypNameEq_eq hNb.2.1.1.1.1.1.1.1; rw [hNm] at hW
    exact absurd hW (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))

private theorem lpic_eq_of_expectedEqType {hasNat hasEqRefl : Bool} {tab : V2PiLitSymTab}
    {env : Spec.VEnv} {lkenv lkenv' : LkEnv} {lps : List LkName} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool} {lkIt : LkInductiveType}
    {iv : LkInductiveVal} {uEq : LkName}
    (hInd : v2PiLitIndDecl hasNat hasEqRefl tab (.inductDecl lps params.length [lkIt] false) = true)
    (hNm : lkIt.name = lkStrName1 "Eq")
    (hIndTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv lps .empty lkIt.type (vd0.indTypeExpr vIt0))
    (hivTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := false, isK := isKB }
      TrExprS (vd0.addIndTypes env) lkenv' iv.toConstantVal.levelParams .empty
        iv.toConstantVal.type (vd0.indTypeExpr vIt0))
    (hEqv : (lkExpectedEqType uEq).eqv iv.toConstantVal.type = true) :
    v2MiqIsCanonEqDecl (.inductDecl lps params.length [lkIt] false) = true := by
  unfold v2PiLitIndDecl at hInd; rcases Bool.or_eq_true_iff.mp hInd with hMiq | hNb
  · unfold v2MiqIndDecl at hMiq; rcases Bool.or_eq_true_iff.mp hMiq with hA5 | hEx
    · unfold v2All5ZeroHypIndDecl at hA5; rcases Bool.or_eq_true_iff.mp hA5 with hZ | hP6
      · cases hpl : params.length with
        | succ _ => rw [hpl] at hZ; simp [v2All5ZeroHypZeroParamInd] at hZ
        | zero =>
          rw [hpl] at hZ; simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true] at hZ
          have hSort : ∃ l, lkIt.type = .sort l := by
            cases ht : lkIt.type with
            | sort l => exact ⟨l, rfl⟩
            | _ => rw [ht] at hZ; simp at hZ
          obtain ⟨l, hlt⟩ := hSort; rw [hlt] at hIndTr
          have hFor : ∃ n d b bi, iv.toConstantVal.type = .forallE n d b bi := by
            cases ht : iv.toConstantVal.type with
            | forallE n d b bi => exact ⟨n, d, b, bi, rfl⟩
            | _ => rw [ht] at hEqv; simp [lkExpectedEqType, LkExpr.eqv, LkExpr.eqWith] at hEqv
          obtain ⟨n, d, b, bi, hft⟩ := hFor; rw [hft] at hivTr
          dsimp only at hIndTr hivTr
          generalize hE1 : VInductDecl.indTypeExpr _ _ = e0 at hIndTr hivTr
          cases hIndTr; cases hivTr
      · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
        rcases hP6 with ((((hE | hE) | hE) | hE) | hE) | hE <;>
          (have hEq := v2All5ZeroHypIndDeclEq_eq hE; injection hEq with _ _ hts _;
           injection hts with hit _; have hN := congrArg LkInductiveType.name hit;
           rw [hNm] at hN; exact absurd hN (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl)))
    · unfold v2MiqExtraIndDecl at hEx; simp only [Bool.or_eq_true, Bool.and_eq_true] at hEx
      rcases hEx with (⟨_, hE⟩ | hN) | ⟨_, hS | hB⟩
      · exact hE
      · cases lps with | cons _ _ => cases hN | nil =>
        cases hpl : params.length with | succ _ => rw [hpl] at hN; cases hN | zero =>
        rw [hpl] at hN; simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hN
        have hN2 := v2All5ZeroHypNameEq_eq hN.1.1.1.1.1.1.1; rw [hNm] at hN2
        exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
      · cases lps with | cons _ _ => cases hS | nil =>
        cases hpl : params.length with | succ _ => rw [hpl] at hS; cases hS | zero =>
        rw [hpl] at hS; simp only [v2MiqIsCanonStringDecl, Bool.and_eq_true] at hS
        have hN2 := v2All5ZeroHypNameEq_eq hS.1.1.1.1.1.1.1; rw [hNm] at hN2
        exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
      · cases lps with | cons _ _ => cases hB | nil =>
        cases hpl : params.length with | succ _ => rw [hpl] at hB; cases hB | zero =>
        rw [hpl] at hB; simp only [v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hB
        have hN2 := v2All5ZeroHypNameEq_eq hB.1.1.1.1.1.1.1; rw [hNm] at hN2
        exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
  · simp only [Bool.and_eq_true] at hNb; have hW := hNb.2
    cases lps with | cons _ _ => cases hW | nil =>
    cases hpl : params.length with | succ _ => rw [hpl] at hW; cases hW | zero =>
    rw [hpl] at hW; simp only [v2PiLitIsNativeBinWpDecl, Bool.and_eq_true] at hW
    have hN2 := v2All5ZeroHypNameEq_eq hW.1.1.1.1.1.1.1; rw [hNm] at hN2
    exact absurd hN2 (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))

/-! ## 2. Unified Regime A/C Shadow-Builder for `v2PiLpi_indStep_canonicalize` -/

private theorem lpic_finish_ind_st
    {budSub : VBudget} {env : Spec.VEnv} {lkenv lkenvC lkenvC' : LkEnv}
    {hasNat hasEqRefl : Bool} {st : V2PiLpiSymTab} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isRecB isKB largeE isKE : Bool} {okInd : List Nat → Prop}
    {ivC : LkInductiveVal}
    (hUses : EnvUsesOnlyDeclared env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true)
    (hOk1 : okInd (List.replicate lps.length 1))
    (hOk0 : lps = [] → okInd [])
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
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
      indices = [] ∧ resLvl = .succ .zero)
    (hwfbE : InductWFB (fun k => k ≤ 8) budSub env
      { uvars := lps.length, params := params
      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
      , level := resLvl, largeElim := largeE, isK := isKE } okInd)
    (hPresOldC : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci)
    (hIvCEq : ivC =
      { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩
      , numParams := params.length, numIndices := indices.length
      , all := [lkIt.name], ctors := lkIt.ctors.map LkConstructor.name
      , numNested := 0, isRec := isRecB, isUnsafe := false, isReflexive := false })
    (hFindIv : lkenvC'.find? lkIt.name = some (.inductInfo ivC))
    (hFindCt : ∀ i c vC, lkIt.ctors[i]? = some c → vCtors[i]? = some vC →
      lkenvC'.find? c.name = some (.ctorInfo
        { toConstantVal := ⟨c.name, lps, c.type⟩, induct := lkIt.name, cidx := i
        , numParams := params.length, numFields := vC.fields.length, isUnsafe := false }))
    (hIsNatOk : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      largeE = true ∧ isKE = false)
    (hIsEqOk : v2MiqIsCanonEqDecl (.inductDecl lps params.length [lkIt] false) = true →
      { uvars := lps.length, params := params
      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
      , level := resLvl, largeElim := largeE, isK := isKE } = canonEqDecl ∧
      okInd [1] ∧ okInd [0])
    (hIsBAOk : v2MiqIsCanonByteArrayDecl (.inductDecl lps params.length [lkIt] false) = true →
      largeE = true ∧ isKE = false) :
    let d : LkDecl := .inductDecl lps params.length [lkIt] false
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vdE : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := largeE, isK := isKE }
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd
    v2PiLpiSymTabInv (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2)
      budSub' (vdE.addInduct env) lkenvC' := by
  intro d vIt vdE budSub'
  have hleE : env.LE (vdE.addInduct env) := VInductDecl.le_addInduct hwfbE.wf
  have hLkE := addInduct_const_lookup hwfbE.wf
  have hOldFl := v2Lpi_ind_pres_old_flags (okInd := okInd) hUses hSt0 hwfbE.wf hleE hPresOldC
  have hLit' := v2Lpi_addInduct_pres_litTab (lkenv' := lkenv) hUses hSt0.1 hOk1 hOk0 rfl rfl rfl
    hCMap hwfbE.wf hleE hIndTr hCtTr
  refine ⟨hLit', fun hN => ?_, fun hE => ?_, fun hB => ?_, fun hQ => hOldFl.2.2.2 hQ⟩
  · rcases Bool.or_eq_true_iff.mp hN with hOld | hNew
    · exact hOldFl.1 hOld
    · obtain ⟨hLE, hKE⟩ := hIsNatOk hNew; subst hLE hKE
      obtain ⟨hIdx0, hRes1⟩ := hNatTy hNew
      obtain ⟨hL0, hP0, hNmN, ⟨fs0, fs1, hVcs⟩, hRecTy, hIo0, hIoS⟩ :=
        v2Lpi_nat_vdC_eq hNew ⟨hIdx0, hRes1⟩ hCMap hCtTr
      have hC0 : (vdE.addInduct env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
        have h := hLkE.1 0 (by simp)
        simpa [vdE, vIt, hL0, hP0, hIdx0, hRes1, hNmN, VInductDecl.indTypeExpr, VExpr.foralls]
          using h
      have hCZ : (vdE.addInduct env).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
        have h := hLkE.2.1 0 (by simp) 0 (by simp [hVcs])
        simpa [vdE, vIt, hL0, hP0, hNmN, hVcs, VInductDecl.ctorTypeExpr, VExpr.foralls,
          VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams]
          using h
      have hCS : (vdE.addInduct env).constants vNameNatSucc =
          some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
        have h := hLkE.2.1 0 (by simp) 1 (by simp [hVcs])
        simpa [vdE, vIt, hL0, hP0, hNmN, hVcs, VInductDecl.ctorTypeExpr, VExpr.foralls,
          VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams]
          using h
      have hCR : (vdE.addInduct env).constants vNameNat.mkRec =
          some ⟨1, v2LpiNatRecTypeLit.toVExpr⟩ := by
        have h := hLkE.2.2 0 (by simp)
        have hUvR : vdE.recUvars = 1 := by simp [VInductDecl.recUvars, vdE, hL0]
        change (vdE.addInduct env).constants vIt.name.mkRec =
          some ⟨vdE.recUvars, vdE.recTypeExpr 0 vIt⟩ at h
        rw [hNmN, hUvR, hRecTy] at h; exact h
      have hInInd : vdE.indNames.contains vNameNat = true := by
        rw [List.contains_iff_mem]; unfold VInductDecl.indNames
        simp only [vdE, List.map_cons, List.mem_cons]; left; exact hNmN.symm
      have hInZ : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameNatZero = true := by
        rw [List.contains_iff_mem]; simp [vdE, vIt, hVcs]
      have hInS : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameNatSucc = true := by
        rw [List.contains_iff_mem]; simp [vdE, vIt, hVcs]
      have hNot1R : (vdE.indNames.contains vNameNat.mkRec ||
          (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains vNameNat.mkRec) =
          false := by
        rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · have hm := List.contains_iff_mem.mp hm
          unfold VInductDecl.indNames at hm
          simp only [vdE, List.map_cons, List.map_nil, List.mem_singleton] at hm
          exact v2Lpi_vname_ne_mkRec vNameNat (hNmN ▸ hm.symm)
        · have hm := List.contains_iff_mem.mp hm
          simp [vdE, vIt, hVcs] at hm
          rcases hm with h | h <;> exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h
      have hInR : (vdE.types.map fun it => it.name.mkRec).contains vNameNat.mkRec = true := by
        rw [List.contains_iff_mem]; simp only [vdE, List.map_cons, List.mem_cons]
        left; exact congrArg VName.mkRec hNmN.symm
      have hDef0 : (vdE.addInduct env).defeqs v2LpiNatIotaZeroDefEq := by
        right; unfold VInductDecl.allDefEqs; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl hIo0)))
      have hDefS : (vdE.addInduct env).defeqs v2LpiNatIotaSuccDefEq := by
        right; unfold VInductDecl.allDefEqs; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl hIoS)))
      refine ⟨hC0, hCZ, hCS, hCR,
        (by dsimp only [budSub', addInductBudget]; rw [hInInd]; exact hOk0 hL0),
        (by dsimp only [budSub', addInductBudget]; rw [hInZ, Bool.or_true]; exact hOk0 hL0),
        (by dsimp only [budSub', addInductBudget]; rw [hInS, Bool.or_true]; exact hOk0 hL0),
        hDef0, hDefS, fun u hu => ⟨?_, ?_, ?_⟩⟩
      · dsimp only [budSub', addInductBudget]; rw [hNot1R, hInR]; exact ⟨hOk0 hL0, hu⟩
      · dsimp only [budSub', addInductBudget]; rw [ite_eq_left (Or.inl hIo0)]; exact ⟨hOk0 hL0, hu⟩
      · dsimp only [budSub', addInductBudget]; rw [ite_eq_left (Or.inl hIoS)]; exact ⟨hOk0 hL0, hu⟩
  · rcases Bool.or_eq_true_iff.mp hE with hOld | hNew
    · exact hOldFl.2.1 hOld
    · obtain ⟨hCanon, hOkE1, hOkE0⟩ := hIsEqOk hNew
      have hVdC : vdE = canonEqDecl := hCanon
      have hLkC := addInduct_const_lookup (hCanon ▸ hwfbE.wf)
      have hCE : (vdE.addInduct env).constants vNameEq = some ⟨1, vEqType⟩ := by
        rw [hVdC]; exact hLkC.1 0 (by simp [canonEqDecl])
      have hCRf : (vdE.addInduct env).constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
        rw [hVdC]; exact hLkC.2.1 0 (by simp [canonEqDecl]) 0 (by simp [canonEqDecl])
      have hCR : (vdE.addInduct env).constants vNameEq.mkRec =
          some ⟨2, v2LpiEqRecTypeLit.toVExpr⟩ := by
        rw [hVdC, v2LpiEqRecType_eq_decl]; exact hLkC.2.2 0 (by simp [canonEqDecl])
      have hIoE : v2LpiEqIotaDefEq ∈ vdE.iotaDefEqs := by
        rw [hVdC, v2LpiEqIotaDefEq_eq_decl]
        simp only [canonEqDecl, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
          VInductDecl.allCtors, VInductDecl.allCtors.go, List.map_cons, List.map_nil,
          List.append_nil, List.getElem?_cons_zero, List.mem_cons]
        left; rfl
      have hInInd : vdE.indNames.contains vNameEq = true := by rw [hVdC]; t_kernel_rfl
      have hInRf : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameEqRefl = true := by rw [hVdC]; t_kernel_rfl
      have hNot1R : (vdE.indNames.contains vNameEq.mkRec ||
          (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains vNameEq.mkRec) =
          false := by rw [hVdC]; t_kernel_rfl
      have hInR : (vdE.types.map fun it => it.name.mkRec).contains vNameEq.mkRec = true := by
        rw [hVdC]; t_kernel_rfl
      refine ⟨hCE, hCRf, hCR,
        (by dsimp only [budSub', addInductBudget]; rw [hInInd]; exact hOkE1),
        (by dsimp only [budSub', addInductBudget]; rw [hInInd]; exact hOkE0),
        (by dsimp only [budSub', addInductBudget]; rw [hInRf, Bool.or_true]; exact hOkE1),
        (by dsimp only [budSub', addInductBudget]; rw [hInRf, Bool.or_true]; exact hOkE0),
        (by right; unfold VInductDecl.allDefEqs; simp only [List.mem_append]
            exact Or.inl (Or.inl (Or.inl (Or.inl hIoE)))),
        fun u hu => ⟨?_, ?_, ?_, ?_⟩⟩
      · dsimp only [budSub', addInductBudget]; rw [hNot1R, hInR, hVdC]; exact ⟨hOkE1, hu⟩
      · dsimp only [budSub', addInductBudget]; rw [hNot1R, hInR, hVdC]; exact ⟨hOkE0, hu⟩
      · dsimp only [budSub', addInductBudget]; rw [ite_eq_left (Or.inl hIoE), hVdC]
        exact ⟨hOkE1, hu⟩
      · dsimp only [budSub', addInductBudget]; rw [ite_eq_left (Or.inl hIoE), hVdC]
        exact ⟨hOkE0, hu⟩
  · rcases Bool.or_eq_true_iff.mp hB with hOld | hNew
    · exact hOldFl.2.2.1 hOld
    · obtain ⟨hLE, hKE⟩ := hIsBAOk hNew; subst hLE hKE
      obtain ⟨hL0, hP0, hI0, hR1, hNmBA, ⟨fs0, hVcs⟩, hRecTy, hIoBA, hNmLk, c0, hC0Eq,
        hC0Nm, hFlds1⟩ := v2Lpi_ba_vdC_eq hNew hCMap hIndTr hCtTr
      have hHasNat : hasNat = true := lpic_ba_implies_hasNat hIndD hNew
      obtain ⟨hNatC, hNatB, _, _⟩ := hNat0 hHasNat
      have hCBA : (vdE.addInduct env).constants vNameByteArray =
          some ⟨0, .sort (.succ .zero)⟩ := by
        have h := hLkE.1 0 (by simp)
        simpa [vdE, vIt, hL0, hP0, hI0, hR1, hNmBA, VInductDecl.indTypeExpr, VExpr.foralls]
          using h
      have hCMk : (vdE.addInduct env).constants vNameByteArrayMk =
          some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
        have h := hLkE.2.1 0 (by simp) 0 (by simp [hVcs])
        simpa [vdE, vIt, hL0, hP0, hNmBA, hVcs, VInductDecl.ctorTypeExpr, VExpr.foralls,
          VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams]
          using h
      have hCR : (vdE.addInduct env).constants vNameByteArray.mkRec =
          some ⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩ := by
        have h := hLkE.2.2 0 (by simp)
        have hUvR : vdE.recUvars = 1 := by simp [VInductDecl.recUvars, vdE, hL0]
        change (vdE.addInduct env).constants vIt.name.mkRec =
          some ⟨vdE.recUvars, vdE.recTypeExpr 0 vIt⟩ at h
        rw [hNmBA, hUvR, hRecTy] at h; exact h
      have hInInd : vdE.indNames.contains vNameByteArray = true := by
        rw [List.contains_iff_mem]; unfold VInductDecl.indNames
        simp only [vdE, List.map_cons, List.mem_cons]; left; exact hNmBA.symm
      have hInMk : (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
          vNameByteArrayMk = true := by
        rw [List.contains_iff_mem]; simp [vdE, vIt, hVcs]
      have hNot1R : (vdE.indNames.contains vNameByteArray.mkRec ||
          (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
            vNameByteArray.mkRec) = false := by
        rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · have hm := List.contains_iff_mem.mp hm
          unfold VInductDecl.indNames at hm
          simp only [vdE, List.map_cons, List.map_nil, List.mem_singleton] at hm
          exact v2Lpi_vname_ne_mkRec vNameByteArray (hNmBA ▸ hm.symm)
        · have hm := List.contains_iff_mem.mp hm
          simp [vdE, vIt, hVcs] at hm
          exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) hm
      have hInR : (vdE.types.map fun it => it.name.mkRec).contains vNameByteArray.mkRec = true := by
        rw [List.contains_iff_mem]; simp only [vdE, List.map_cons, List.mem_cons]
        left; exact congrArg VName.mkRec hNmBA.symm
      have hDefBA : (vdE.addInduct env).defeqs v2LpiByteArrayIotaDefEq := by
        right; unfold VInductDecl.allDefEqs; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl hIoBA)))
      have hvLt0 : 0 < vCtors.length := by rw [hVcs]; simp
      let cvBA : LkConstructorVal :=
        { toConstantVal := ⟨c0.name, lps, c0.type⟩, induct := lkIt.name, cidx := 0
        , numParams := params.length, numFields := (vCtors[0]'hvLt0).fields.length
        , isUnsafe := false }
      refine ⟨hleE.1 _ _ hNatC, hCBA, hCMk, hCR,
        v2Lpi_addInduct_pres_const_ok hwfbE.wf hNatC hNatB,
        (by dsimp only [budSub', addInductBudget]; rw [hInInd]; exact hOk0 hL0),
        (by dsimp only [budSub', addInductBudget]; rw [hInMk, Bool.or_true]; exact hOk0 hL0),
        hDefBA, fun u hu => ⟨by
          dsimp only [budSub', addInductBudget]; rw [hNot1R, hInR]; exact ⟨hOk0 hL0, hu⟩, by
          dsimp only [budSub', addInductBudget]; rw [ite_eq_left (Or.inl hIoBA)]
          exact ⟨hOk0 hL0, hu⟩⟩,
        ivC, cvBA, (by rw [← hNmLk]; exact hFindIv),
        (by rw [hIvCEq]; simp [hC0Eq, hC0Nm]), (by rw [hIvCEq]; simp [hP0]),
        (by rw [hIvCEq]; simp [hI0]),
        (by rw [← hC0Nm]; exact hFindCt 0 c0 (vCtors[0]'hvLt0) (by rw [hC0Eq]; rfl)
              (List.getElem?_eq_getElem hvLt0)),
        (by simp [cvBA, hNmLk]), (by simp [cvBA, hP0]),
        hFlds1 (vCtors[0]'hvLt0) (List.getElem_mem hvLt0)⟩

private theorem lpic_finish_ind_regime
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat hasEqRefl : Bool} {st : V2PiLpiSymTab} {lps lpsRec : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isRecB isKB largeE isKE : Bool} {okInd : List Nat → Prop}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2PiLpiLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hQBud0 : v2PiLpiQuotBudInv lkenv budSub env)
    (hLpsNd : lps.Nodup) (hLpsRecNd : lpsRec.Nodup)
    (hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true)
    (hOk1 : okInd (List.replicate lps.length 1))
    (hOk0 : lps = [] → okInd [])
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hCtNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup)
    (hCtAbs : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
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
      indices = [] ∧ resLvl = .succ .zero)
    (hRecUv : ({ uvars := lps.length, params := params
               , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
               , level := resLvl, largeElim := largeE, isK := isKE } : VInductDecl).recUvars =
      lpsRec.length)
    (hwfbE : InductWFB (fun k => k ≤ 8) budSub env
      { uvars := lps.length, params := params
      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
      , level := resLvl, largeElim := largeE, isK := isKE } okInd)
    (hstdE : RespectsStdHooks (.induct
      { uvars := lps.length, params := params
      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
      , level := resLvl, largeElim := largeE, isK := isKE }))
    (hIsNatOk : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      largeE = true ∧ isKE = false)
    (hIsEqOk : v2MiqIsCanonEqDecl (.inductDecl lps params.length [lkIt] false) = true →
      { uvars := lps.length, params := params
      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
      , level := resLvl, largeElim := largeE, isK := isKE } = canonEqDecl ∧
      okInd [1] ∧ okInd [0])
    (hIsBAOk : v2MiqIsCanonByteArrayDecl (.inductDecl lps params.length [lkIt] false) = true →
      largeE = true ∧ isKE = false) :
    let d : LkDecl := .inductDecl lps params.length [lkIt] false
    let st' : V2PiLpiSymTab := (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2)
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2PiLpiLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
      v2PiLpiSymTabInv st' budSub' env' lkenvC' ∧
      v2PiLpiQuotBudInv lkenv' budSub' env' := by
  intro d st'
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vdE : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := largeE, isK := isKE }
  let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vdE okInd
  let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vdE okInd
  let oc' := fun I np ni nf nrecs curIdx =>
    oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vdE) I np ni nf nrecs curIdx
  have hStep : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.induct vdE) budSub' bud'
      (vdE.addInduct env) := .induct hwfbE hstdE
  have hwf' : WFStd3CastB (fun k => k ≤ 8) budSub' bud' (vdE.addInduct env) oc' :=
    .decl hTr0.wf_cast hStep
  have hleE : env.LE (vdE.addInduct env) := VInductDecl.le_addInduct hwfbE.wf
  have hleT : (vdE.addIndTypes env).LE (vdE.addInduct env) :=
    lpic_addIndTypes_le_addInduct hwfbE.wf
  have hLkE := addInduct_const_lookup hwfbE.wf
  have hUses : EnvUsesOnlyDeclared env :=
    (wfStd3CastB_model_exists_cast Consistency.boundedHierarchy8 hTr0.wf_cast).2.1
  have hCtorsLen : lkIt.ctors.length = vCtors.length := by
    have h := congrArg List.length hCMap; simpa only [List.length_map] using h.symm
  have hIndNeRec : lkNameToVName lkIt.name ≠ (lkNameToVName lkIt.name).mkRec :=
    v2Lpi_vname_ne_mkRec _
  have hNoProj := v2Lpi_ind_noProj hIndD
  let recNm : LkName := vNameToLkName vIt.name.mkRec
  let ivC : LkInductiveVal :=
    { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩
    , numParams := params.length, numIndices := indices.length
    , all := [lkIt.name], ctors := lkIt.ctors.map LkConstructor.name
    , numNested := 0, isRec := isRecB, isUnsafe := false, isReflexive := false }
  let rvC : LkRecursorVal :=
    { toConstantVal :=
        ⟨recNm, lpsRec, v2All5ZeroHyp_vExprToLkExpr lpsRec (vdE.recTypeExpr 0 vIt)⟩
    , all := [lkIt.name], numParams := params.length, numMotives := 1
    , numMinors := lkIt.ctors.length, numIndices := indices.length, rules := [], k := isKE
    , isUnsafe := false }
  let ctorPairs := lpic_ctorPairs lps lkIt.name params.length 0 lkIt.ctors vCtors
  let newPairs : List (LkName × LkConstInfo) :=
    (lkIt.name, .inductInfo ivC) :: (recNm, .recInfo rvC) :: ctorPairs
  let lkenvC' : LkEnv :=
    { constants := newPairs ++ lkenvC.constants, quotInit := lkenvC.quotInit
    , trustLevel := lkenvC.trustLevel }
  have hCtorMapNm : ctorPairs.map Prod.fst = lkIt.ctors.map LkConstructor.name :=
    lpic_ctorPairs_map_fst lps lkIt.name params.length 0 lkIt.ctors vCtors hCtorsLen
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
        simpa only [recNm, vIt, lkNameToVName_vNameToLkName] using h1),
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.1 (congrArg lkNameToVName hEq)⟩,
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.2 (by
        have h1 := congrArg lkNameToVName hEq
        simpa only [recNm, vIt, lkNameToVName_vNameToLkName] using h1), hCtNdLk⟩
  have hNewAbs : ∀ p ∈ newPairs, lkenv.find? p.1 = none := by
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · exact hIndAbs
    · exact hRecAbs
    · obtain ⟨_, c, _, hc, _, rfl⟩ := lpic_ctorPairs_mem _ _ _ _ _ _ _ hpC
      exact (hCtAbs c (List.mem_of_getElem? hc)).1
  have hFindOld : ∀ nm, (∀ p ∈ newPairs, nm ≠ p.1) → lkenvC'.find? nm = lkenvC.find? nm :=
    fun _ h => lpic_foldl_find_old h
  have hFindMem : ∀ p ∈ newPairs, lkenvC'.find? p.1 = some p.2 :=
    fun _ hp => lpic_foldl_find_mem hNewNd hp
  have hPresOldC : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci := by
    intro nm ci hf
    have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => by
      subst hEq; rw [(hRel0.2.1 p.1).mp (hNewAbs p hp)] at hf; cases hf
    rw [hFindOld nm hAllNe]; exact hf
  have hRecWf : (vdE.recTypeExpr 0 vIt).WF lpsRec.length 0 := by
    have hCl := VInductDecl.closed_addInduct hTr0.wf_cast.closed hwfbE.wf
    have hConstWf := hCl.1 _ _ (hLkE.2.2 0 (by simp))
    exact hRecUv ▸ hConstWf
  have hTrC' : TrEnvCastB (fun k => k ≤ 8) budSub' bud' (vdE.addInduct env) oc' lkenvC' := by
    refine ⟨hwf', ?_, ?_, ?_⟩
    · intro nm ci hf
      by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn
        rw [hFindMem p hp] at hf; injection hf with hEq; subst hEq
        simp only [newPairs, List.mem_cons] at hp
        rcases hp with rfl | rfl | hpC
        · exact ⟨⟨vdE.uvars, vdE.indTypeExpr vIt⟩, by simpa [vdE, vIt] using hLkE.1 0 (by simp),
            hLpsNd, rfl,
            Env.QuotProofs.trExprS_mono_env hleT (fun _ _ h => h)
              (v2Lpi_trExprS_noProj hNoProj.1 hIndTr)⟩
        · have hEmpBv : ∀ i < VLCtx.empty.entries.length,
              VLCtx.empty.lookupBVar i = some (.bvar i) := fun _ hi => nomatch hi
          have hRecIn : (vdE.addInduct env).constants (lkNameToVName recNm) =
              some ⟨vdE.recUvars, vdE.recTypeExpr 0 vIt⟩ := by
            simp only [recNm, lkNameToVName_vNameToLkName]
            simpa [vdE, vIt] using hLkE.2.2 0 (by simp)
          exact ⟨⟨vdE.recUvars, vdE.recTypeExpr 0 vIt⟩, hRecIn, hLpsRecNd, hRecUv,
            v2Miq_vExprToLkExpr_tr hLpsRecNd hRecWf hEmpBv⟩
        · obtain ⟨ciIdx, c, vC, hc, hv, rfl⟩ := lpic_ctorPairs_mem _ _ _ _ _ _ _ hpC
          have hcLt : ciIdx < lkIt.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
          have hvLt : ciIdx < vCtors.length := (List.getElem?_eq_some_iff.mp hv).1
          have hcEq : lkIt.ctors[ciIdx]'hcLt = c := by
            rw [List.getElem?_eq_getElem hcLt] at hc; exact Option.some.inj hc
          have hvEq : vCtors[ciIdx]'hvLt = vC := by
            rw [List.getElem?_eq_getElem hvLt] at hv; exact Option.some.inj hv
          have hNmC : vC.name = lkNameToVName c.name := by
            have hg := congrArg (fun xs => xs[ciIdx]?) hCMap
            simp only [List.getElem?_map, hc, hv, Option.map_some] at hg
            exact Option.some.inj hg
          have hCIn : (vdE.addInduct env).constants (lkNameToVName c.name) =
              some ⟨vdE.uvars, vdE.ctorTypeExpr vIt vC⟩ := by
            rw [← hNmC]; have h0 := hLkE.2.1 0 (by simp) ciIdx hvLt
            simpa [vdE, vIt, hvEq] using h0
          have hTrC0 := hCtTr ciIdx hcLt hvLt; rw [hcEq, hvEq] at hTrC0
          exact ⟨⟨vdE.uvars, vdE.ctorTypeExpr vIt vC⟩, hCIn, hLpsNd, rfl,
            Env.QuotProofs.trExprS_mono_env hleT (fun _ _ h => h)
              (v2Lpi_trExprS_noProj (hNoProj.2 c (List.mem_of_getElem? hc)) hTrC0)⟩
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOld nm hAllNe] at hf
        obtain ⟨vc, hvc, hnd, huv, htrE⟩ := hTr0.consts_tr nm ci hf
        exact ⟨vc, hleE.1 _ _ hvc, hnd, huv, Env.QuotProofs.trExprS_mono_env hleE hPresOldC htrE⟩
    · intro hq'; have hq0 := hTr0.quot_tr hq'
      exact ⟨hleE.1 _ _ hq0.1, hleE.1 _ _ hq0.2.1, hleE.1 _ _ hq0.2.2.1, hleE.1 _ _ hq0.2.2.2.1,
        hleE.2 _ hq0.2.2.2.2.1, hleE.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv hfd hs
      unfold LkEnv.findDefn? at hfd
      cases hf : lkenvC'.find? nm with
      | none => simp [hf] at hfd
      | some ci =>
        rw [hf] at hfd; cases ci with
        | defnInfo dv0 =>
          simp only [Option.some.injEq] at hfd; subst dv0
          have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => by
            subst hEq; rw [hFindMem p hp] at hf
            simp only [newPairs, List.mem_cons] at hp
            rcases hp with rfl | rfl | hpC
            · cases hf
            · cases hf
            · obtain ⟨_, _, _, _, _, rfl⟩ := lpic_ctorPairs_mem _ _ _ _ _ _ _ hpC; cases hf
          rw [hFindOld nm hAllNe] at hf
          have hfd0 : lkenvC.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hf]
          obtain ⟨vc, val', hvc, htrV, hdf0⟩ := hTr0.defns_tr nm dv hfd0 hs
          exact ⟨vc, val', hleE.1 _ _ hvc,
            Env.QuotProofs.trExprS_mono_env hleE hPresOldC htrV, hleE.2 _ hdf0⟩
        | _ => simp at hfd
  have hNewInLkenv' : ∀ p ∈ newPairs, (lkenv'.find? p.1).isSome = true := by
    obtain ⟨_, _, _, ⟨iv', hiv'F, _⟩, hCt6, ⟨rv', hrv'F, _⟩⟩ := hS6
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · rw [hiv'F]; rfl
    · rw [hrv'F]; rfl
    · obtain ⟨ciIdx, c, vC, hc, hv, rfl⟩ := lpic_ctorPairs_mem _ _ _ _ _ _ _ hpC
      obtain ⟨_, cv', hcv'F, _⟩ := hCt6 ciIdx c vC hc hv; rw [hcv'F]; rfl
  have hFresh' : EnvFreshAligned lkenvC' (vdE.addInduct env) := by
    intro nm hNone
    have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => by
      subst hEq; rw [hFindMem p hp] at hNone; cases hNone
    rw [hFindOld nm hAllNe] at hNone
    have hNotDecl : lkNameToVName nm ∉ vdE.allDeclaredNames := by
      intro hm; unfold VInductDecl.allDeclaredNames at hm
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, vdE, vIt,
        List.mem_singleton] at hm
      rcases hm with (⟨_, rfl, hEq⟩ | ⟨_, rfl, vC, hvC, hEq⟩) | ⟨_, rfl, hEq⟩
      · exact hAllNe _ List.mem_cons_self (lkNameToVName_inj hEq.symm)
      · obtain ⟨ciIdx, hvLt, rfl⟩ := List.mem_iff_getElem.mp hvC
        have hcLt : ciIdx < lkIt.ctors.length := hCtorsLen.symm ▸ hvLt
        have hg := congrArg (fun xs => xs[ciIdx]?) hCMap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hvLt,
          List.getElem?_eq_getElem hcLt, Option.map_some] at hg
        have hEqLk : nm = (lkIt.ctors[ciIdx]'hcLt).name :=
          lkNameToVName_inj (hEq.symm.trans (Option.some.inj hg))
        exact hAllNe _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (lpic_ctorPairs_getElem lps lkIt.name params.length 0 lkIt.ctors vCtors ciIdx _ _
            (List.getElem?_eq_getElem hcLt) (List.getElem?_eq_getElem hvLt)))) hEqLk
      · exact hAllNe _ (List.mem_cons_of_mem _ List.mem_cons_self)
          (lkNameToVName_inj (by simpa [recNm, lkNameToVName_vNameToLkName] using hEq.symm))
    have hOld := hFresh0 nm hNone
    unfold VInductDecl.addInduct
    have hNoRec : (lkNameToVName nm ≠ vIt.name.mkRec) := fun h => hNotDecl (by
      unfold VInductDecl.allDeclaredNames; exact List.mem_append_right _ (by simp [vdE, h]))
    have hNoInd : (lkNameToVName nm ≠ vIt.name) := fun h => hNotDecl (by
      unfold VInductDecl.allDeclaredNames
      exact List.mem_append_left _ (List.mem_append_left _ (by simp [vdE, h])))
    have hNoCtor : ∀ c ∈ vIt.ctors, c.name ≠ lkNameToVName nm := fun c hc h => hNotDecl (by
      unfold VInductDecl.allDeclaredNames
      exact List.mem_append_left _ (List.mem_append_right _
        (by simp [vdE]; exact ⟨c, hc, h⟩)))
    have hFoldC : ∀ (cs : List VInductCtor) (e0 : Spec.VEnv),
        (∀ c ∈ cs, c.name ≠ lkNameToVName nm) → e0.constants (lkNameToVName nm) = none →
        (cs.foldl (fun acc c => acc.addConstRaw c.name ⟨lps.length, vdE.ctorTypeExpr vIt c⟩)
          e0).constants (lkNameToVName nm) = none := by
      intro cs; induction cs with
      | nil => intro _ _ h; exact h
      | cons c rest ih =>
        intro e0 hne h0; dsimp only [List.foldl]
        exact ih _ (fun r hr => hne r (List.mem_cons_of_mem _ hr))
          (by dsimp only [Spec.VEnv.addConstRaw]
              rw [ite_eq_right (hne c List.mem_cons_self).symm]; exact h0)
    have hAddDf : ∀ (e0 : Spec.VEnv) (ds : List VDefEq),
        (e0.addDefEqList ds).constants = e0.constants :=
      fun _ _ => rfl
    rw [hAddDf]
    simp only [VInductDecl.addIndTypes, VInductDecl.addCtors,
      VInductDecl.addRecs, VInductDecl.addRecs.go, vdE, List.foldl_cons, List.foldl_nil]
    dsimp only [Spec.VEnv.addConstRaw]
    rw [ite_eq_right hNoRec]
    exact hFoldC vIt.ctors (env.addConstRaw vIt.name ⟨lps.length, vdE.indTypeExpr vIt⟩) hNoCtor
      (by dsimp only [Spec.VEnv.addConstRaw]; rw [ite_eq_right hNoInd]; exact hOld)
  have hRel' : v2PiLpiLkEnvRel lkenv' lkenvC' := by
    obtain ⟨hQuotEq, hPresOld, hDomClosed, ⟨iv', hiv'F, _, _, hiv'Tr⟩, _, _⟩ := hS6
    refine ⟨hQuotEq.trans hRel0.1, fun nm => ?_, fun iv uEq hEqF hEqv => ?_⟩
    · by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn
        have hS := hNewInLkenv' p hp; rw [hFindMem p hp]
        cases h0 : lkenv'.find? p.1 with | none => rw [h0] at hS; cases hS | some _ => simp
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOld nm hAllNe]; constructor
        · intro hNone; refine (hRel0.2.1 nm).mp ?_
          cases hf : lkenv.find? nm with
          | none => rfl | some ci => rw [hPresOld nm ci hf] at hNone; cases hNone
        · intro hNoneC; have hNone0 := (hRel0.2.1 nm).mpr hNoneC
          cases hf : lkenv'.find? nm with
          | none => rfl
          | some ci =>
            rcases hDomClosed nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
            · rw [hNone0] at hold; cases hold
            · cases d0 with
              | succ _ => simp at hIt0
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
                rcases hnew with ⟨rfl, _, _⟩ | ⟨ciIdx, lkC, hlkC, rfl, _, _⟩ | ⟨rfl, _, _⟩
                · exact absurd rfl (hAllNe _ List.mem_cons_self)
                · have hvLt : ciIdx < vCtors.length :=
                    hCtorsLen ▸ (List.getElem?_eq_some_iff.mp hlkC).1
                  exact absurd rfl (hAllNe _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (lpic_ctorPairs_getElem lps lkIt.name params.length 0 lkIt.ctors vCtors ciIdx
                      lkC (vCtors[ciIdx]'hvLt) hlkC (List.getElem?_eq_getElem hvLt)))))
                · exact absurd rfl (hAllNe _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases hDomClosed (lkStrName1 "Eq") (.inductInfo iv) hEqF with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · obtain ⟨hChk0, hCt0⟩ := hRel0.2.2 iv uEq hold hEqv
        have ⟨hEqS, hRfS⟩ := lpic_quotCheck_implies_some hChk0 hCt0
        have hEqEq : lkenvC.find? (lkStrName1 "Eq") = lkenvC'.find? (lkStrName1 "Eq") := by
          cases hf : lkenvC.find? (lkStrName1 "Eq") with
          | none => exact absurd hf hEqS
          | some ci => exact (hPresOldC _ _ hf).symm
        have hRfEq : lkenvC.find? (lkStrName2 "Eq" "refl") =
            lkenvC'.find? (lkStrName2 "Eq" "refl") := by
          cases hf : lkenvC.find? (lkStrName2 "Eq" "refl") with
          | none => exact absurd hf hRfS
          | some ci => exact (hPresOldC _ _ hf).symm
        refine ⟨(lpic_quotCheck_congr hEqEq hCt0 hRfEq).symm.trans hChk0, fun iv0 h0 => ?_⟩
        rw [← hEqEq] at h0; exact hCt0 iv0 h0
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨hNmE, iv0, hInj⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩
          · injection hInj with hEq0; subst hEq0
            have hIvEq : iv = iv' := by
              rw [← hNmE] at hiv'F; rw [hiv'F] at hEqF; injection hEqF with h1
              exact (LkConstInfo.inductInfo.inj h1).symm
            subst hIvEq
            have hEqD := lpic_eq_of_expectedEqType hIndD hNmE.symm hIndTr hiv'Tr hEqv
            cases hlpsE : lps with | nil => rw [hlpsE] at hEqD; cases hEqD | cons u tl =>
            cases tl with | cons _ _ => rw [hlpsE] at hEqD; cases hEqD | nil =>
            cases hplE : params.length with
            | zero => rw [hlpsE, hplE] at hEqD; cases hEqD
            | succ n1 => cases n1 with | zero => rw [hlpsE, hplE] at hEqD; cases hEqD | succ n2 =>
              cases n2 with | succ _ => rw [hlpsE, hplE] at hEqD; cases hEqD | zero =>
                rw [hlpsE, hplE] at hEqD
                have hEqD' := hEqD; simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true] at hEqD'
                cases hcs : lkIt.ctors with
                | nil => rw [hcs] at hEqD'; simp at hEqD'
                | cons c0 ctl =>
                cases ctl with | cons _ _ => rw [hcs] at hEqD'; simp at hEqD' | nil =>
                rw [hcs] at hEqD'; dsimp only at hEqD'; simp only [Bool.and_eq_true] at hEqD'
                have hC0Nm := v2All5ZeroHypNameEq_eq hEqD'.2.1
                have hvLt0 : 0 < vCtors.length := by rw [← hCtorsLen, hcs]; simp
                let cvC0 : LkConstructorVal :=
                  { toConstantVal := ⟨c0.name, lps, c0.type⟩, induct := lkIt.name, cidx := 0
                  , numParams := params.length, numFields := (vCtors[0]'hvLt0).fields.length
                  , isUnsafe := false }
                have hIvFC : lkenvC'.find? (lkStrName1 "Eq") = some (.inductInfo ivC) := by
                  rw [hNmE]; exact hFindMem _ List.mem_cons_self
                have hCvFC : lkenvC'.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo cvC0) := by
                  rw [← hC0Nm]
                  exact hFindMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (lpic_ctorPairs_getElem lps lkIt.name params.length 0 lkIt.ctors vCtors 0
                      c0 (vCtors[0]'hvLt0) (by rw [hcs]; rfl) (List.getElem?_eq_getElem hvLt0))))
                have hIvCt : ivC.ctors = [lkStrName2 "Eq" "refl"] := by
                  simp [ivC, hcs, hC0Nm]
                refine ⟨v2Lpi_eq_quotCheck_true hEqD hIvFC ⟨by simp [ivC, hlpsE], hplE, hIvCt⟩
                  hCvFC (fun c1 h1 => by
                    rw [hcs, List.cons.injEq] at h1; rw [← h1.1]; simp [cvC0, hlpsE]),
                  fun iv0 h0 => by
                    rw [hIvFC] at h0; injection h0 with h1; injection h1 with h2
                    exact h2 ▸ hIvCt⟩
          · cases hc
          · cases hc
  have hNatUpd :
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' (vdE.addInduct env) lkenv' := by
    intro hOr; rcases Bool.or_eq_true_iff.mp hOr with hOld | hIsNat
    · obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hOld
      exact ⟨hleE.1 _ _ hC, v2Lpi_addInduct_pres_const_ok hwfbE.wf hC hB, iv, hS6.2.1 _ _ hIv⟩
    · obtain ⟨hIdx0, hRes1⟩ := hNatTy hIsNat
      have ⟨hL0, hP0, hNmN, _, _, _, _⟩ :=
        v2Lpi_nat_vdC_eq hIsNat ⟨hIdx0, hRes1⟩ hCMap hCtTr
      have hNmLk : lkIt.name = lkStrName1 "Nat" :=
        lkNameToVName_inj (by simpa [vIt, vNameNat, lkNameToVName_lkStrName1] using hNmN)
      have hC0 : (vdE.addInduct env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
        have h0 := hLkE.1 0 (by simp)
        simpa [vdE, vIt, hL0, hP0, hIdx0, hRes1, hNmN, VInductDecl.indTypeExpr, VExpr.foralls,
          List.length_nil, List.nil_append] using h0
      have hInInd : vdE.indNames.contains vNameNat = true := by
        rw [List.contains_iff_mem]; unfold VInductDecl.indNames
        simp only [vdE, List.map_cons, List.mem_cons]; left; exact hNmN.symm
      have hB0 : budSub'.okConst vNameNat [] := by
        dsimp only [budSub', addInductBudget]; rw [hInInd]; exact hOk0 hL0
      obtain ⟨iv, hivF, _⟩ := hS6.2.2.2.1
      exact ⟨hC0, hB0, iv, hNmLk ▸ hivF⟩
  have hQBud' : v2PiLpiQuotBudInv lkenv' budSub' (vdE.addInduct env) := by
    intro hq'
    have hq0 := hQBud0 (hS6.1.symm.trans hq')
    obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hq0
    have uL := hUses.2 _ dL; have uI := hUses.2 _ dI
    exact ⟨⟨hleE.1 _ _ hQ, hleE.1 _ _ hMk, hleE.1 _ _ hL, hleE.1 _ _ hI, hleE.2 _ dL, hleE.2 _ dI⟩,
      fun u hu => ⟨v2Lpi_addInduct_pres_const_ok hwfbE.wf hQ (o1 u hu).1,
        v2Lpi_addInduct_pres_const_ok hwfbE.wf hMk (o1 u hu).2.1,
        v2Lpi_addInduct_pres_const_ok hwfbE.wf hI (o1 u hu).2.2.1,
        v2Lpi_addInduct_pres_defeq_ok hwfbE.wf uI.1 uI.2.2 (o1 u hu).2.2.2⟩,
      fun u w hu hw => ⟨v2Lpi_addInduct_pres_const_ok hwfbE.wf hL (o2 u w hu hw).1,
        v2Lpi_addInduct_pres_defeq_ok hwfbE.wf uL.1 uL.2.2 (o2 u w hu hw).2⟩⟩
  have hSt' : v2PiLpiSymTabInv st' budSub' (vdE.addInduct env) lkenvC' :=
    lpic_finish_ind_st hUses hNat0 hSt0 hIndD hOk1 hOk0 hCMap hIndTr hCtTr
      hNatTy hwfbE hPresOldC rfl (hFindMem _ List.mem_cons_self)
      (fun i c vC hc hv => by
        have h := hFindMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (lpic_ctorPairs_getElem lps lkIt.name params.length 0 lkIt.ctors vCtors i c vC hc hv)))
        simpa only [Nat.zero_add] using h)
      hIsNatOk hIsEqOk hIsBAOk
  have ⟨hLkI, hVI⟩ := lpic_indDecl_contains_of_vEnv (env := env) (vd := vdE) (vIt := vIt)
    (lps := lps) (np := params.length) hFresh' rfl rfl rfl hCMap
  exact ⟨budSub', bud', oc', lkenvC', vdE.addInduct env, hwf', hTrC', hRel', hFresh', hleE,
    hLkI, hVI, hNatUpd, hSt', hQBud'⟩

/-! ## 3. Exported Unified `v2PiLpiSymTabInv`-Preserving Canonicalizers -/

public section

/-- **Inductive Step Canonicalizer with `v2PiLpiSymTabInv` (`v2PiLpi_indStep_canonicalize`):**
upgrades `Eq.{u}` to `okEq = ([1] ∨ [0])`, builds canonical `lkenvC'` with `ByteArray` `numFields`
and `Eq` `lkQuotCheckEqTypePure`, and populates `Nat.rec`/`Eq.rec`/`ByteArray.rec` + iota defeqs
in `v2PiLpiSymTabInv`. -/
theorem v2PiLpi_indStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat hasEqRefl : Bool} {st : V2PiLpiSymTab} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isRecB isImpredB isKB hasProjsB hasEtaB isNotZeroB : Bool}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2PiLpiLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hQBud0 : v2PiLpiQuotBudInv lkenv budSub env)
    (hLpsNd : lps.Nodup)
    (hIndD : v2PiLitIndDecl hasNat hasEqRefl st.2
      (.inductDecl lps params.length [lkIt] false) = true)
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
    let st' : V2PiLpiSymTab := (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2)
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2PiLpiLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
      v2PiLpiSymTabInv st' budSub' env' lkenvC' ∧
      v2PiLpiQuotBudInv lkenv' budSub' env' := by
  intro d st'
  have hS1C0 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      (v2Obs_okInd1 lps) :=
    ⟨hS1.1, hS1.2.1, (hRel0.2.1 _).mp hS1.2.2.1, (hRel0.2.1 _).mp hS1.2.2.2.1,
     hS1.2.2.2.2.1, hS1.2.2.2.2.2⟩
  have hS3C0 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false :=
    ⟨hS3.1, hS3.2.1, fun c hc => ⟨(hRel0.2.1 _).mp (hS3.2.2.1 c hc).1, (hS3.2.2.1 c hc).2⟩,
     hS3.2.2.2⟩
  have hLenC : vCtors.length = lkIt.ctors.length := by
    have h := congrArg List.length hS3.1; simpa only [List.length_map] using h
  have hRun : ∀ (okInd : List Nat → Prop),
      okInd (List.replicate lps.length 1) →
      (lps = [] → okInd []) →
      (v2MiqIsCanonEqDecl d = true →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := true, isK := true } = canonEqDecl ∧ okInd [1] ∧ okInd [0]) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl okInd →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl vCtors
        okInd isRecB isImpredB isKB hasProjsB false →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenvC' : LkEnv) (env' : Spec.VEnv),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
        v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d ∧
        v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
        v2PiLpiSymTabInv st' budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' := by
    intro okInd hOk1 hOk0 hEqCan hS1U hS3U
    obtain ⟨hOkNE, hResWf, hIndAbsC, hRecAbsC, hIndNoQ, hTele1⟩ := hS1U
    obtain ⟨hImpZ, hP0, hP1, hIsK2, hLE2, hNZ⟩ := hS2
    obtain ⟨hCMap, hCtNd, hCtAbsC, hCtNoQ, hKF, hRF, hIdxNO, hFU, hCtWFB, hEnvNR,
      hHEq, hHIff, hHNE, hHFal⟩ := hS3U
    obtain ⟨_, hReg⟩ := v2Ind_extract_wfbSem_and_regimes lps lkIt params indices resLvl vCtors
      isRecB isImpredB isKB hasProjsB hasEtaB false isNotZeroB okInd hTr0.wf_cast.closed hFresh0
      hOkNE hLpsNd hResWf hIndAbsC hRecAbsC hCMap hCtNd hCtAbsC hIndNoQ hCtNoQ hImpZ hP0
      (fun hp => by rw [hLenC]; exact hP1 hp)
      (fun hk => ⟨(hIsK2 hk).1, hLenC.trans (hIsK2 hk).2, hKF hk⟩)
      (fun hl => by rw [hLenC]; exact hLE2 hl) hNZ
      ⟨hRF, hIdxNO, hFU,
        fun us hlen hok => let ⟨hL, hP, hI⟩ := hTele1 us hlen hok; ⟨hL, hP, hI, hCtWFB us hlen hok⟩,
        hEnvNR⟩
      ⟨hHEq, hHIff, hHNE, hHFal⟩
    rcases hReg with ⟨hwfbA, hstdA⟩ | ⟨hLE, _⟩ | ⟨_, _, isKC, hIsKCIff, hwfbC, hstdC⟩
    · refine lpic_finish_ind_regime (isRecB := isRecB) (largeE := false) (isKE := isKB)
        (lpsRec := lps) hTr0 hRel0 hFresh0 hNat0 hSt0 hQBud0 hLpsNd hLpsNd hIndD hOk1 hOk0
        hS1.2.2.1 hS1.2.2.2.1 hCMap hCtNd hS3.2.2.1 hS6 hIndTr hCtTr hNatTy
        (by simp [VInductDecl.recUvars]) hwfbA hstdA ?_ ?_ ?_
      · intro hN; obtain ⟨_, hR1⟩ := hNatTy hN
        have hCan : ({ uvars := lps.length, params := params
                     , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
                     , level := resLvl, largeElim := false
                     , isK := isKB } : VInductDecl).CanLargeElim :=
          Or.inl (by intro _; simp [hR1, VLevel.eval])
        exact False.elim (Bool.false_ne_true (hwfbA.wf.largeElim_iff.mpr hCan))
      · intro hE; obtain ⟨hC, _, _⟩ := hEqCan hE
        have hCan : ({ uvars := lps.length, params := params
                     , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
                     , level := resLvl, largeElim := false
                     , isK := isKB } : VInductDecl).CanLargeElim := by
          have hT := congrArg VInductDecl.types hC
          have hCt : vCtors = [⟨vNameEqRefl, [], [], [.bvar 0]⟩] := by
            have h1 := congrArg (fun ts => (ts.headD ⟨.anonymous, [], []⟩).ctors) hT
            simpa [canonEqDecl] using h1
          right; dsimp only; rw [hCt]; exact fun _ hi => by cases hi
        exact False.elim (Bool.false_ne_true (hwfbA.wf.largeElim_iff.mpr hCan))
      · intro hB; obtain ⟨_, _, _, hR1, _⟩ := v2Lpi_ba_vdC_eq hB hCMap hIndTr hCtTr
        have hCan : ({ uvars := lps.length, params := params
                     , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
                     , level := resLvl, largeElim := false
                     , isK := isKB } : VInductDecl).CanLargeElim :=
          Or.inl (by intro _; simp [hR1, VLevel.eval])
        exact False.elim (Bool.false_ne_true (hwfbA.wf.largeElim_iff.mpr hCan))
    · exact False.elim (Bool.false_ne_true hLE)
    · obtain ⟨uFresh, huFresh⟩ := lpic_fresh_param_name lps
      have hLpsC : (uFresh :: lps).Nodup := List.nodup_cons.mpr ⟨huFresh, hLpsNd⟩
      refine lpic_finish_ind_regime (isRecB := isRecB) (largeE := true) (isKE := isKC)
        (lpsRec := uFresh :: lps) hTr0 hRel0 hFresh0 hNat0 hSt0 hQBud0 hLpsNd hLpsC hIndD hOk1 hOk0
        hS1.2.2.1 hS1.2.2.2.1 hCMap hCtNd hS3.2.2.1 hS6 hIndTr hCtTr hNatTy
        (by simp [VInductDecl.recUvars]) hwfbC hstdC ?_ ?_ ?_
      · intro hN; obtain ⟨_, hR1⟩ := hNatTy hN
        refine ⟨rfl, Bool.eq_false_iff.mpr fun hkt => ?_⟩
        have hZ := (hIsKCIff.mp hkt).1 (fun _ => 0)
        simp [hR1, VLevel.eval] at hZ
      · intro hE; obtain ⟨hC, hO1, hO0⟩ := hEqCan hE
        have hIsKT : ({ uvars := lps.length, params := params
                      , types := [⟨lkNameToVName lkIt.name, indices, vCtors⟩]
                      , level := resLvl, largeElim := false
                      , isK := isKB } : VInductDecl).IsKTarget := by
          have hLv : resLvl = .zero := by
            have h := congrArg VInductDecl.level hC; simpa [canonEqDecl] using h
          have hT := congrArg VInductDecl.types hC
          have hCt : vCtors = [⟨vNameEqRefl, [], [], [.bvar 0]⟩] := by
            have h := congrArg (fun ts => (ts.headD ⟨.anonymous, [], []⟩).ctors) hT
            simpa [canonEqDecl] using h
          exact ⟨fun _ => by simp [hLv, VLevel.eval], by dsimp only; rw [hCt]⟩
        have hKTrue : isKC = true := hIsKCIff.mpr hIsKT
        exact ⟨hKTrue ▸ hC, hO1, hO0⟩
      · intro hB; obtain ⟨_, _, _, hR1, _⟩ := v2Lpi_ba_vdC_eq hB hCMap hIndTr hCtTr
        refine ⟨rfl, Bool.eq_false_iff.mpr fun hkt => ?_⟩
        have hZ := (hIsKCIff.mp hkt).1 (fun _ => 0)
        simp [hR1, VLevel.eval] at hZ
  by_cases hEqD : v2MiqIsCanonEqDecl d = true
  · obtain ⟨hCanon, hS1E, hS3E⟩ := v2Lpi_eq_upgrade_s13 hFresh0 hEqD hS1C0 hS3C0
    have hLps1 : lps.length = 1 := by
      cases lps with
      | nil => cases hEqD
      | cons _ tl => cases tl with | nil => rfl | cons _ _ => cases hEqD
    exact hRun (fun us => us = [1] ∨ us = [0])
      (Or.inl (by simp [hLps1]))
      (fun h0 => by rw [h0] at hLps1; cases hLps1)
      (fun _ => ⟨hCanon, Or.inl rfl, Or.inr rfl⟩) hS1E hS3E
  · exact hRun (v2Obs_okInd1 lps) rfl (fun h0 => by simp [v2Obs_okInd1, h0])
      (fun h => absurd h hEqD) hS1C0 hS3C0

/-- **Quotient Step Canonicalizer with `v2PiLpiSymTabInv` (`v2PiLpi_quotStep_canonicalize`):**
handles BOTH fresh and idempotent `.quotDecl` acceptance, updating `hasQuot` and preserving
`v2PiLpiSymTabInv` and `v2PiLpiQuotBudInv`. -/
theorem v2PiLpi_quotStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat : Bool} {st : V2PiLpiSymTab}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2PiLpiLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hQBud0 : v2PiLpiQuotBudInv lkenv budSub env)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    let st' : V2PiLpiSymTab :=
      ((st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2 || st.1.2.1), st.2)
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2PiLpiLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' .quotDecl ∧
      VEnvContainsDecl env' .quotDecl ∧
      v2MiqNatInv hasNat budSub' env' lkenv' ∧
      v2PiLpiSymTabInv st' budSub' env' lkenvC' ∧
      v2PiLpiQuotBudInv lkenv' budSub' env' := by
  intro st'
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
      Spec.VEnv.le_refl _, hLkCont, hVCont, hNat0,
      ⟨hSt0.1, hSt0.2.1, hSt0.2.2.1, hSt0.2.2.2.1, fun _ => hQBud0 hqi⟩, hQBud0⟩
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
    have ⟨hchkC, hReflNameC⟩ : lkQuotCheckEqTypePure lkenvC = true ∧
        (∀ ivC, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo ivC) →
          ivC.ctors = [lkStrName2 "Eq" "refl"]) := by
      unfold lkQuotCheckEqTypePure at hchk
      cases hfE : lkenv.find? (lkStrName1 "Eq") with
      | none => simp [hfE] at hchk
      | some ciE =>
        rw [hfE] at hchk; cases ciE with
        | inductInfo iv =>
          cases hlps : iv.toConstantVal.levelParams with
          | nil => simp [hlps] at hchk
          | cons uEq tl =>
            cases tl with
            | cons _ _ => simp [hlps] at hchk
            | nil =>
              cases hcs : iv.ctors with
              | nil => simp [hlps, hcs] at hchk
              | cons r0 rtl =>
                cases rtl with
                | cons _ _ => simp [hlps, hcs] at hchk
                | nil =>
                  simp only [hlps, hcs] at hchk
                  split at hchk
                  · rename_i heqv; exact hRel0.2.2 iv uEq hfE heqv
                  · cases hchk
        | _ => simp at hchk
    let lkenvC' : LkEnv :=
      { constants :=
          (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
          (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
          (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
          (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenvC.constants
      , quotInit := true, trustLevel := lkenvC.trustLevel }
    have hqOkC : lkEnvAddQuotPure lkenvC = .ok lkenvC' := by
      unfold lkEnvAddQuotPure
      simp only [hqiC, Bool.false_eq_true, ↓reduceIte, hchkC, Bool.not_true, LkEnv.contains,
        hqFC, hmkFC, hliftFC, hindFC, Option.isSome_none, Bool.or_self]; rfl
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
      by_cases h1 : (lkStrName2 "Quot" "ind" == nm) = true; · simp [h1]
      simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (lkStrName2 "Quot" "lift" == nm) = true; · simp [h2]
      simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (lkStrName2 "Quot" "mk" == nm) = true; · simp [h3]
      simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (lkStrName1 "Quot" == nm) = true <;> simp [h4]
    have hPresC : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci := by
      intro nm ci hf; rw [hFindSplit lkenvC nm]
      have hne : ∀ s, lkenvC.find? s = none → (s == nm) = false := fun s hs =>
        beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hs] at hf; cases hf
      simp [hne _ hindFC, hne _ hliftFC, hne _ hmkFC, hne _ hqFC, hf]
    have hPresBudC : ∀ c ci us, env.constants c = some ci → budSub.okConst c us →
        (Env.DeclCicBridge.budQuot8 budSub).okConst c us := by
      intro c ci us hc hok
      have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun h => by
        rcases h with rfl | rfl | rfl
        · rw [hFrEnv.1] at hc; cases hc
        · rw [hFrEnv.2.1] at hc; cases hc
        · rw [hFrEnv.2.2.2] at hc; cases hc
      have h2 : c ≠ vNameQuotLift := fun h => by rw [h, hFrEnv.2.2.1] at hc; cases hc
      dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
    have hUses := (wfStd3CastB_model_exists_cast Consistency.boundedHierarchy8 hTr0.wf_cast).2.1
    have hPresBudD : ∀ df us, env.defeqs df → budSub.okDefEq df us →
        (Env.DeclCicBridge.budQuot8 budSub).okDefEq df us := by
      intro df us hdf hok
      have hLhs := (hUses.2 df hdf).1
      have hNeL : df ≠ vQuotLiftDefEq := fun hEq => by
        rw [hEq] at hLhs
        have hT : vQuotLiftDefEq.lhs.hasConst (fun n => (env.constants n).isNone) = true := by
          simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hFrEnv.2.2.1]
        rw [hT] at hLhs; cases hLhs
      have hNeI : df ≠ vQuotIndDefEq := fun hEq => by
        rw [hEq] at hLhs
        have hT : vQuotIndDefEq.lhs.hasConst (fun n => (env.constants n).isNone) = true := by
          simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hFrEnv.2.2.2]
        rw [hT] at hLhs; cases hLhs
      dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_right hNeL, ite_eq_right hNeI]; exact hok
    have hRel' : v2PiLpiLkEnvRel lkenv' lkenvC' := by
      subst hqOk
      refine ⟨rfl, fun nm => ?_, fun iv uEq hEqF hEqv => ?_⟩
      · rw [hFindSplit lkenv nm, hFindSplit lkenvC nm]
        split; · simp
        split; · simp
        split; · simp
        split; · simp
        exact hRel0.2.1 nm
      · rw [hFindSplit lkenv (lkStrName1 "Eq")] at hEqF
        have hEqOld : lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) := by
          have hb1 : (lkStrName2 "Quot" "ind" == lkStrName1 "Eq") = false :=
            beq_eq_false_iff_ne.mpr (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
          have hb2 : (lkStrName2 "Quot" "lift" == lkStrName1 "Eq") = false :=
            beq_eq_false_iff_ne.mpr (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
          have hb3 : (lkStrName2 "Quot" "mk" == lkStrName1 "Eq") = false :=
            beq_eq_false_iff_ne.mpr (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
          have hb4 : (lkStrName1 "Quot" == lkStrName1 "Eq") = false :=
            beq_eq_false_iff_ne.mpr (lpic_name_ne (by t_kernel_rfl) (by t_kernel_rfl))
          simpa [hb1, hb2, hb3, hb4] using hEqF
        obtain ⟨hChk0, hCt0⟩ := hRel0.2.2 iv uEq hEqOld hEqv
        have ⟨hEqS, hRfS⟩ := lpic_quotCheck_implies_some hChk0 hCt0
        have hEqEq : lkenvC.find? (lkStrName1 "Eq") = lkenvC'.find? (lkStrName1 "Eq") := by
          cases hf : lkenvC.find? (lkStrName1 "Eq") with
          | none => exact absurd hf hEqS | some ci => exact (hPresC _ _ hf).symm
        have hRfEq : lkenvC.find? (lkStrName2 "Eq" "refl") =
            lkenvC'.find? (lkStrName2 "Eq" "refl") := by
          cases hf : lkenvC.find? (lkStrName2 "Eq" "refl") with
          | none => exact absurd hf hRfS | some ci => exact (hPresC _ _ hf).symm
        refine ⟨(lpic_quotCheck_congr hEqEq hCt0 hRfEq).symm.trans hChk0, fun iv0 h0 => ?_⟩
        rw [← hEqEq] at h0; exact hCt0 iv0 h0
    have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
      vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOkC)
    have hFr' := envFreshAligned_addQuot hFresh0 hAddQ
    have hLkCont : LkEnvContainsDecl lkenvC' .quotDecl := vEnvContainsDecl_to_lkEnv hFr' hVCont
    have hNat' : v2MiqNatInv hasNat (Env.DeclCicBridge.budQuot8 budSub) env.addQuot lkenv' := by
      intro hN; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hN
      refine ⟨hle.1 _ _ hC, hPresBudC _ _ _ hC hB, iv, ?_⟩
      subst hqOk; rw [hFindSplit lkenv (lkStrName1 "Nat")]
      have hne : ∀ s, lkenv.find? s = none → (s == lkStrName1 "Nat") = false := fun s hs =>
        beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hs] at hIv; cases hIv
      simp [hne _ hindF, hne _ hliftF, hne _ hmkF, hne _ hqF, hIv]
    have hQPost : QuotInitialized env.addQuot ∧
        (∀ u, u ≤ 8 → (Env.DeclCicBridge.budQuot8 budSub).okConst vNameQuot [u] ∧
          (Env.DeclCicBridge.budQuot8 budSub).okConst vNameQuotMk [u] ∧
          (Env.DeclCicBridge.budQuot8 budSub).okConst vNameQuotInd [u] ∧
          (Env.DeclCicBridge.budQuot8 budSub).okDefEq vQuotIndDefEq [u]) ∧
        (∀ u w, u ≤ 8 → w ≤ 8 → (Env.DeclCicBridge.budQuot8 budSub).okConst vNameQuotLift [u, w] ∧
          (Env.DeclCicBridge.budQuot8 budSub).okDefEq vQuotLiftDefEq [u, w]) := by
      refine ⟨htr'.quot_tr (lkEnvAddQuotPure_quotInit_true hqOkC), fun u hu => ?_,
        fun u w hu hw => ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨u, rfl, hu⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_left (Or.inr (Or.inl rfl))]
          exact ⟨u, rfl, hu⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_left (Or.inr (Or.inr rfl))]
          exact ⟨u, rfl, hu⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]; rw [ite_eq_left rfl]; exact ⟨u, rfl, hu⟩
      · refine ⟨?_, ?_⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]
          rw [ite_eq_right (by intro h; rcases h with h | h | h <;>
                exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h),
              ite_eq_left rfl]
          exact ⟨u, w, rfl, hu, hw⟩
        · dsimp only [Env.DeclCicBridge.budQuot8]
          have hNeLI : vQuotLiftDefEq ≠ vQuotIndDefEq := fun h => by
            have hU := congrArg VDefEq.uvars h; cases hU
          rw [ite_eq_right hNeLI, ite_eq_left rfl]; exact ⟨u, w, rfl, hu, hw⟩
    have hSt' : v2PiLpiSymTabInv st' (Env.DeclCicBridge.budQuot8 budSub) env.addQuot lkenvC' := by
      refine ⟨fun e he => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => hQPost⟩
      · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hSt0.1 e he
        exact ⟨hle.1 _ _ hC, hPresBudC _ _ _ hC hOk1, fun h0 => hPresBudC _ _ _ hC (hOk0 h0),
          fun val hv => let ⟨hDf, hD1, hD0⟩ := hDef val hv;
            ⟨hle.2 _ hDf, hPresBudD _ _ hDf hD1, fun h0 => hPresBudD _ _ hDf (hD0 h0)⟩⟩
      · obtain ⟨hN, hZ, hS, hR, oN, oZ, oS, dZ, dS, oR⟩ := hSt0.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hZ, hle.1 _ _ hS, hle.1 _ _ hR,
          hPresBudC _ _ _ hN oN, hPresBudC _ _ _ hZ oZ, hPresBudC _ _ _ hS oS,
          hle.2 _ dZ, hle.2 _ dS, fun u hu => ⟨hPresBudC _ _ _ hR (oR u hu).1,
            hPresBudD _ _ dZ (oR u hu).2.1, hPresBudD _ _ dS (oR u hu).2.2⟩⟩
      · obtain ⟨hE, hRf, hR, oE1, oE0, oRf1, oRf0, dE, oR⟩ := hSt0.2.2.1 h
        exact ⟨hle.1 _ _ hE, hle.1 _ _ hRf, hle.1 _ _ hR,
          hPresBudC _ _ _ hE oE1, hPresBudC _ _ _ hE oE0,
          hPresBudC _ _ _ hRf oRf1, hPresBudC _ _ _ hRf oRf0, hle.2 _ dE,
          fun u hu => ⟨hPresBudC _ _ _ hR (oR u hu).1, hPresBudC _ _ _ hR (oR u hu).2.1,
            hPresBudD _ _ dE (oR u hu).2.2.1, hPresBudD _ _ dE (oR u hu).2.2.2⟩⟩
      · obtain ⟨hN, hBA, hMk, hR, oN, oBA, oMk, dBA, oR, iv, cv, hIv, hCt, hNp, hNi, hCv, hIn,
          hCp, hCf⟩ := hSt0.2.2.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hBA, hle.1 _ _ hMk, hle.1 _ _ hR,
          hPresBudC _ _ _ hN oN, hPresBudC _ _ _ hBA oBA, hPresBudC _ _ _ hMk oMk, hle.2 _ dBA,
          fun u hu => ⟨hPresBudC _ _ _ hR (oR u hu).1, hPresBudD _ _ dBA (oR u hu).2⟩,
          iv, cv, hPresC _ _ hIv, hCt, hNp, hNi, hPresC _ _ hCv, hIn, hCp, hCf⟩
    exact ⟨_, _, _, lkenvC', env.addQuot, htr'.wf_cast, htr', hRel', hFr', hle, hLkCont,
      hVCont, hNat', hSt', fun _ => hQPost⟩

/-- **Post-Inductive LPI `.defnDecl` / `.thmDecl` Step Canonicalizer
(`v2PiLpi_defThmStep_canonicalize`):**
extends ANY prior `(budSub, bud, env, oc, lkenv, lkenvC)` across ANY `.defnDecl dv` or
`.thmDecl tv` verified by `v2PiLpiCheckDecl st d = true` (supporting `.letE`, `.proj "ByteArray" 0`,
recursor iota, `Quot.lift`, `eta`, and `proofIrrel`), preserving ALL loop invariants including
`v2PiLpiSymTabInv (st.1, v2PiLpiDeclEntries st d ++ st.2) budSub' env' lkenvC'` and
`v2PiLpiQuotBudInv`. -/
theorem v2PiLpi_defThmStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat hasEqRefl : Bool} {st : V2PiLpiSymTab} {d : LkDecl} {ci : LkConstInfo}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2PiLpiLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hSt0 : v2PiLpiSymTabInv st budSub env lkenvC)
    (hQBud0 : v2PiLpiQuotBudInv lkenv budSub env)
    (hChk : v2PiLpiCheckDecl st d = true)
    (hCi : (∀ dv, d = .defnDecl dv → ci = .defnInfo dv) ∧
           (∀ tv, d = .thmDecl tv → ci = .thmInfo tv))
    (hHooks : (∀ dv ty' val', d = .defnDecl dv →
        RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val')) ∧
      (∀ tv ty' val', d = .thmDecl tv →
        RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val')))
    (hAdd : lkenv.addConst ci = some lkenv') :
    let st' : V2PiLpiSymTab := (st.1, v2PiLpiDeclEntries st d ++ st.2)
    ∃ (budSub' bud' : VBudget) (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' ∧
      v2PiLpiLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv hasNat budSub' env' lkenv' ∧
      v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
      v2PiLpiSymTabInv st' budSub' env' lkenvC' ∧
      v2PiLpiQuotBudInv lkenv' budSub' env' := by
  intro st'
  have hAddProps : lkenv.find? ci.name = none ∧
      lkenv' = { lkenv with constants := (ci.name, ci) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd
    by_cases hc : lkenv.contains ci.name
    · rw [ite_eq_left hc] at hAdd; cases hAdd
    · rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
      have hNone : lkenv.find? ci.name = none := by
        unfold LkEnv.contains at hc
        cases hf : lkenv.find? ci.name with | none => rfl | some _ => simp [hf] at hc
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
  have hPresC : ∀ nm c0, lkenvC.find? nm = some c0 → lkenvC'.find? nm = some c0 := by
    intro nm c0 hf; rw [hFindAdd lkenvC nm]
    have hne : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr fun hEq => by
      subst hEq; rw [hNoneC] at hf; cases hf
    simp [hne, hf]
  have hNotInd : ∀ iv, ci ≠ .inductInfo iv := by
    intro iv h; rcases v2PiLpiCheckDecl_sound hTr0.wf_cast.closed hSt0 hChk with
      ⟨dv, _, _, _, rfl, _⟩ | ⟨tv, _, _, _, rfl, _⟩
    · have h1 := hCi.1 dv rfl; rw [h1] at h; cases h
    · have h1 := hCi.2 tv rfl; rw [h1] at h; cases h
  have hRel' : v2PiLpiLkEnvRel lkenv' lkenvC' := by
    rw [hAddProps.2]
    refine ⟨hRel0.1, fun nm => ?_, fun iv uEq hEqF hEqv => ?_⟩
    · rw [hFindAdd lkenv nm, hFindAdd lkenvC nm]
      by_cases hc : (ci.name == nm) = true
      · simp [hc]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact hRel0.2.1 nm
    · rw [hFindAdd lkenv (lkStrName1 "Eq")] at hEqF
      by_cases hc : (ci.name == lkStrName1 "Eq") = true
      · rw [ite_eq_left hc] at hEqF; injection hEqF with h1; exact False.elim (hNotInd iv h1)
      · rw [ite_eq_right hc] at hEqF
        obtain ⟨hChk0, hCt0⟩ := hRel0.2.2 iv uEq hEqF hEqv
        have ⟨hEqS, hRfS⟩ := lpic_quotCheck_implies_some hChk0 hCt0
        have hEqEq : lkenvC.find? (lkStrName1 "Eq") = lkenvC'.find? (lkStrName1 "Eq") := by
          cases hf : lkenvC.find? (lkStrName1 "Eq") with
          | none => exact absurd hf hEqS | some c0 => exact (hPresC _ _ hf).symm
        have hRfEq : lkenvC.find? (lkStrName2 "Eq" "refl") =
            lkenvC'.find? (lkStrName2 "Eq" "refl") := by
          cases hf : lkenvC.find? (lkStrName2 "Eq" "refl") with
          | none => exact absurd hf hRfS | some c0 => exact (hPresC _ _ hf).symm
        refine ⟨(lpic_quotCheck_congr hEqEq hCt0 hRfEq).symm.trans hChk0, fun iv0 h0 => ?_⟩
        rw [← hEqEq] at h0; exact hCt0 iv0 h0
  have hFreshV : env.constants (lkNameToVName ci.name) = none := hFresh0 ci.name hNoneC
  have hSubLE := hTr0.wf_cast.sub_le
  have hUses := (wfStd3CastB_model_exists_cast Consistency.boundedHierarchy8 hTr0.wf_cast).2.1
  have hRep0 : ∀ uv : Nat, (fun i => (List.replicate uv 0).getD i 0) = v2PiVal0 := fun uv => by
    funext i; simp only [v2PiVal0, List.getD, List.getElem?_replicate]; split <;> rfl
  rcases v2PiLpiCheckDecl_sound hTr0.wf_cast.closed hSt0 hChk with
    ⟨dv, ty', val', ok0B, rfl, _, hNd, hEnt, hTrTy, hTrVal, hTyWf, hValWf, hTyU, hValU,
     hValB1, hValB0⟩ |
    ⟨tv, ty', val', ok0B, rfl, hNd, hEnt, hTrTy, _, hTyWf, hValWf, hTyU, hValU, hValB1, hValB0⟩
  · have hCiEq : ci = .defnInfo dv := hCi.1 dv rfl; subst hCiEq
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hFreshV
    let nm := lkNameToVName dv.toConstantVal.name
    let uv := dv.toConstantVal.levelParams.length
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
    have hPresC' : ∀ c c0 us, env.constants c = some c0 → budSub.okConst c us →
        budSub'.okConst c us := fun c c0 us hc hok => by
      have hne : c ≠ nm := fun h => by rw [h, hFreshV] at hc; cases hc
      dsimp only [budSub']; rw [ite_eq_right hne]; exact hok
    have hPresD' : ∀ df us, env.defeqs df → budSub.okDefEq df us →
        budSub'.okDefEq df us := fun df us hdf hok => by
      have hne : df ≠ dfNew := fun h => by
        have h1 := (hUses.2 df hdf).1; rw [h] at h1
        simp [dfNew, nm, VExpr.hasConst, hFreshV] at h1
      dsimp only [budSub']; rw [ite_eq_right hne]; exact hok
    have hLkC := lkEnvContainsDecl_defn_of_addConst hAddC
    have hVC := lkEnvContainsDecl_to_vEnv hTr' hLkC
    have hNat' : v2MiqNatInv hasNat budSub' env' lkenv' := by
      intro hT; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hT
      have hNeLk : (dv.toConstantVal.name == lkStrName1 "Nat") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => by
          have h : vNameNat = nm := by dsimp only [nm]; rw [hEq]; rfl
          rw [h, hFreshV] at hC; cases hC
      exact ⟨hle.1 _ _ hC, hPresC' _ _ _ hC hB, iv, by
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
    have hQBud' : v2PiLpiQuotBudInv lkenv' budSub' env' := by
      intro hq'; rw [hAddProps.2] at hq'
      obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hQBud0 hq'
      exact ⟨⟨hle.1 _ _ hQ, hle.1 _ _ hMk, hle.1 _ _ hL, hle.1 _ _ hI, hle.2 _ dL, hle.2 _ dI⟩,
        fun u hu => ⟨hPresC' _ _ _ hQ (o1 u hu).1, hPresC' _ _ _ hMk (o1 u hu).2.1,
          hPresC' _ _ _ hI (o1 u hu).2.2.1, hPresD' _ _ dI (o1 u hu).2.2.2⟩,
        fun u w hu hw => ⟨hPresC' _ _ _ hL (o2 u w hu hw).1, hPresD' _ _ dL (o2 u w hu hw).2⟩⟩
    have hSt' : v2PiLpiSymTabInv st' budSub' env' lkenvC' := by
      refine ⟨fun e he => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases List.mem_append.mp he with hNew | hOld
        · rw [hEnt, List.mem_singleton] at hNew; subst hNew
          refine ⟨by simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
                     rw [ite_eq_left rfl],
            by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
            fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩,
            fun val hEq => ?_⟩
          injection hEq with hEq; subst hEq
          exact ⟨Or.inr rfl,
            by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
            fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩⟩
        · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hSt0.1 e hOld
          exact ⟨hle.1 _ _ hC, hPresC' _ _ _ hC hOk1, fun h0 => hPresC' _ _ _ hC (hOk0 h0),
            fun val hv => let ⟨hDf, hD1, hD0⟩ := hDef val hv;
              ⟨hle.2 _ hDf, hPresD' _ _ hDf hD1, fun h0 => hPresD' _ _ hDf (hD0 h0)⟩⟩
      · obtain ⟨hN, hZ, hS, hR, oN, oZ, oS, dZ, dS, oR⟩ := hSt0.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hZ, hle.1 _ _ hS, hle.1 _ _ hR,
          hPresC' _ _ _ hN oN, hPresC' _ _ _ hZ oZ, hPresC' _ _ _ hS oS, hle.2 _ dZ, hle.2 _ dS,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, hPresD' _ _ dZ (oR u hu).2.1,
            hPresD' _ _ dS (oR u hu).2.2⟩⟩
      · obtain ⟨hE, hRf, hR, oE1, oE0, oRf1, oRf0, dE, oR⟩ := hSt0.2.2.1 h
        exact ⟨hle.1 _ _ hE, hle.1 _ _ hRf, hle.1 _ _ hR,
          hPresC' _ _ _ hE oE1, hPresC' _ _ _ hE oE0,
          hPresC' _ _ _ hRf oRf1, hPresC' _ _ _ hRf oRf0, hle.2 _ dE,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, hPresC' _ _ _ hR (oR u hu).2.1,
            hPresD' _ _ dE (oR u hu).2.2.1, hPresD' _ _ dE (oR u hu).2.2.2⟩⟩
      · obtain ⟨hN, hBA, hMk, hR, oN, oBA, oMk, dBA, oR, iv, cv, hIv, hCt, hNp, hNi, hCv, hIn,
          hCp, hCf⟩ := hSt0.2.2.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hBA, hle.1 _ _ hMk, hle.1 _ _ hR,
          hPresC' _ _ _ hN oN, hPresC' _ _ _ hBA oBA, hPresC' _ _ _ hMk oMk, hle.2 _ dBA,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, hPresD' _ _ dBA (oR u hu).2⟩,
          iv, cv, hPresC _ _ hIv, hCt, hNp, hNi, hPresC _ _ hCv, hIn, hCp, hCf⟩
      · obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hSt0.2.2.2.2 h
        exact ⟨⟨hle.1 _ _ hQ, hle.1 _ _ hMk, hle.1 _ _ hL, hle.1 _ _ hI, hle.2 _ dL, hle.2 _ dI⟩,
          fun u hu => ⟨hPresC' _ _ _ hQ (o1 u hu).1, hPresC' _ _ _ hMk (o1 u hu).2.1,
            hPresC' _ _ _ hI (o1 u hu).2.2.1, hPresD' _ _ dI (o1 u hu).2.2.2⟩,
          fun u w hu hw => ⟨hPresC' _ _ _ hL (o2 u w hu hw).1, hPresD' _ _ dL (o2 u w hu hw).2⟩⟩
    exact ⟨budSub', bud', lkenvC', env', hwf', hTr', hRel', hFresh', hle, hLkC, hVC,
      hNat', hNoRf', hSt', hQBud'⟩
  · have hCiEq : ci = .thmInfo tv := hCi.2 tv rfl; subst hCiEq
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hFreshV
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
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
    have hPresC' : ∀ c c0 us, env.constants c = some c0 → budSub.okConst c us →
        budSub'.okConst c us := fun c c0 us hc hok => by
      have hne : c ≠ nm := fun h => by rw [h, hFreshV] at hc; cases hc
      dsimp only [budSub']; rw [ite_eq_right hne]; exact hok
    have hLkC := lkEnvContainsDecl_thm_of_addConst hAddC
    have hVC := lkEnvContainsDecl_to_vEnv hTr' hLkC
    have hNat' : v2MiqNatInv hasNat budSub' env' lkenv' := by
      intro hT; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hT
      have hNeLk : (tv.toConstantVal.name == lkStrName1 "Nat") = false :=
        beq_eq_false_iff_ne.mpr fun hEq => by
          have h : vNameNat = nm := by dsimp only [nm]; rw [hEq]; rfl
          rw [h, hFreshV] at hC; cases hC
      exact ⟨hle.1 _ _ hC, hPresC' _ _ _ hC hB, iv, by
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
    have hQBud' : v2PiLpiQuotBudInv lkenv' budSub' env' := by
      intro hq'; rw [hAddProps.2] at hq'
      obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hQBud0 hq'
      exact ⟨⟨hle.1 _ _ hQ, hle.1 _ _ hMk, hle.1 _ _ hL, hle.1 _ _ hI, hle.2 _ dL, hle.2 _ dI⟩,
        fun u hu => ⟨hPresC' _ _ _ hQ (o1 u hu).1, hPresC' _ _ _ hMk (o1 u hu).2.1,
          hPresC' _ _ _ hI (o1 u hu).2.2.1, (o1 u hu).2.2.2⟩,
        fun u w hu hw => ⟨hPresC' _ _ _ hL (o2 u w hu hw).1, (o2 u w hu hw).2⟩⟩
    have hSt' : v2PiLpiSymTabInv st' budSub' env' lkenvC' := by
      refine ⟨fun e he => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases List.mem_append.mp he with hNew | hOld
        · rw [hEnt, List.mem_singleton] at hNew; subst hNew
          exact ⟨by simp only [env', Spec.VEnv.addConstRaw]; rw [ite_eq_left rfl],
            by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inl rfl,
            fun h0 => by dsimp only [budSub', ok10]; rw [ite_eq_left rfl]; exact Or.inr ⟨h0, rfl⟩,
            fun _ h => by cases h⟩
        · obtain ⟨hC, hOk1, hOk0, hDef⟩ := hSt0.1 e hOld
          exact ⟨hle.1 _ _ hC, hPresC' _ _ _ hC hOk1, fun h0 => hPresC' _ _ _ hC (hOk0 h0),
            fun val hv => let ⟨hDf, hD1, hD0⟩ := hDef val hv; ⟨hle.2 _ hDf, hD1, hD0⟩⟩
      · obtain ⟨hN, hZ, hS, hR, oN, oZ, oS, dZ, dS, oR⟩ := hSt0.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hZ, hle.1 _ _ hS, hle.1 _ _ hR,
          hPresC' _ _ _ hN oN, hPresC' _ _ _ hZ oZ, hPresC' _ _ _ hS oS, hle.2 _ dZ, hle.2 _ dS,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, (oR u hu).2.1, (oR u hu).2.2⟩⟩
      · obtain ⟨hE, hRf, hR, oE1, oE0, oRf1, oRf0, dE, oR⟩ := hSt0.2.2.1 h
        exact ⟨hle.1 _ _ hE, hle.1 _ _ hRf, hle.1 _ _ hR,
          hPresC' _ _ _ hE oE1, hPresC' _ _ _ hE oE0,
          hPresC' _ _ _ hRf oRf1, hPresC' _ _ _ hRf oRf0, hle.2 _ dE,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, hPresC' _ _ _ hR (oR u hu).2.1,
            (oR u hu).2.2.1, (oR u hu).2.2.2⟩⟩
      · obtain ⟨hN, hBA, hMk, hR, oN, oBA, oMk, dBA, oR, iv, cv, hIv, hCt, hNp, hNi, hCv, hIn,
          hCp, hCf⟩ := hSt0.2.2.2.1 h
        exact ⟨hle.1 _ _ hN, hle.1 _ _ hBA, hle.1 _ _ hMk, hle.1 _ _ hR,
          hPresC' _ _ _ hN oN, hPresC' _ _ _ hBA oBA, hPresC' _ _ _ hMk oMk, hle.2 _ dBA,
          fun u hu => ⟨hPresC' _ _ _ hR (oR u hu).1, (oR u hu).2⟩,
          iv, cv, hPresC _ _ hIv, hCt, hNp, hNi, hPresC _ _ hCv, hIn, hCp, hCf⟩
      · obtain ⟨⟨hQ, hMk, hL, hI, dL, dI⟩, o1, o2⟩ := hSt0.2.2.2.2 h
        exact ⟨⟨hle.1 _ _ hQ, hle.1 _ _ hMk, hle.1 _ _ hL, hle.1 _ _ hI, hle.2 _ dL, hle.2 _ dI⟩,
          fun u hu => ⟨hPresC' _ _ _ hQ (o1 u hu).1, hPresC' _ _ _ hMk (o1 u hu).2.1,
            hPresC' _ _ _ hI (o1 u hu).2.2.1, (o1 u hu).2.2.2⟩,
          fun u w hu hw => ⟨hPresC' _ _ _ hL (o2 u w hu hw).1, (o2 u w hu hw).2⟩⟩
    exact ⟨budSub', bud', lkenvC', env', hwf', hTr', hRel', hFresh', hle, hLkC, hVC,
      hNat', hNoRf', hSt', hQBud'⟩

end

#assert_std3 v2PiLpiQuotBudInv
#assert_std3 v2PiLpi_indStep_canonicalize
#assert_std3 v2PiLpi_quotStep_canonicalize
#assert_std3 v2PiLpi_defThmStep_canonicalize

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon
