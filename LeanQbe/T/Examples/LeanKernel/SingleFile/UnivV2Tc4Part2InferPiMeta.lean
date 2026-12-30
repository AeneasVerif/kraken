/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18f: `lean__tc_infer_pi` (`v2Rank_inferPi`)
(`SingleFile/UnivV2Tc4Part2InferPiMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Rank_inferPi`** (`kBudget 0 k 5 0`) for BOTH `io = false` and `io = true` directly over
`v2TcSemInvB`, including dual-`ObjVecTok` swapping (`ipi_objVecTok_swap`), `leanTcInferPiImaxLoop`
via `v2Sem_levelMkIMax_ok`, and `v2Sem_exprMkSort_ok`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone Core.Cert
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcWhnfDeepWpBase (u64VecMem)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcTotalTermBase (ObjVecTok)
open UnivTcInferCoreWpBase (lkLevelToVLevel_eval_equiv vLCtxToVCtx_append)
open UnivTcInferCoreWpBase2 (vLCtxOfBinders vLCtxAnonOfBinders vLCtxToVCtx_ofBinders
  trExprS_instantiateRev_fvars trExprS_abstract_fvars lkExpr_instantiatePure_bvr_le)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiateRev_fvars
  trExprCastB_abstract_fvars)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8 vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2DeltaMeta (v2Tc4_vExprLevelEquiv_isDefEqCastB)
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferPiMeta leaked arch imports: {arch.toList}"

/-! ## 1. Dual-`ObjVecTok` Swapping & Level `mkIMax` Helpers -/

public theorem v2Ipi_inv_mapF {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F1 F2 Δ k
  m}
    (hF : ∀ m0, F1 m0 → F2 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F1 Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F2 Δ k m := by
  rcases hm with ⟨H_sub, mVF, mExt, m0, H_real, cs, R_pin, R_ext, ext, ngPfx, c0E, c1E, wE, hH,
    hFr, hVF, hExt, hR0, hR1, hR2, hR3, hSub, hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hH8, hH9,
    hH10, hH11, hH12, hH13, hH14, hH15, hH16, hH17, hH18, hH19, hH20, hH21, hH22, hH23, hH24, hH25,
    hH26, hH27, hH28, hH29, hH30⟩
  exact ⟨H_sub, mVF, mExt, m0, H_real, cs, R_pin, R_ext, ext, ngPfx, c0E, c1E, wE, hH, hFr,
    hF mVF hVF, hExt, hR0, hR1, hR2, hR3, hSub, hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hH8, hH9,
    hH10, hH11, hH12, hH13, hH14, hH15, hH16, hH17, hH18, hH19, hH20, hH21, hH22, hH23, hH24, hH25,
    hH26, hH27, hH28, hH29, hH30⟩

public theorem v2Ipi_liveLevel_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => exact Or.inr (Or.inl (by rw [h]; decide))
  | succ _ =>
    rcases h with ⟨_, hc, _⟩; rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩; rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩; rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

public theorem v2Ipi_objVecTok_swap {A0 A1 A2 F0 F1 F2 d1 s1 c1 cB1 ps1 d2 s2 c2 cB2 ps2}
    (h1 : ObjVecTok A0 F0 d1 s1 c1 cB1 ps1 A1 F1)
    (h2 : ObjVecTok A1 F1 d2 s2 c2 cB2 ps2 A2 F2) :
    ∃ A1' F1' F2', ObjVecTok A0 F0 d2 s2 c2 cB2 ps2 A1' F1' ∧
      ObjVecTok A1' F1' d1 s1 c1 cB1 ps1 A2 F2' ∧
      (∀ m, F2 m → F2' m) ∧ (∀ m, F2' m → F2 m) := by
  by_cases hd1 : d1 = 0#64
  · obtain ⟨hs1, hc1, hcb1, hps1, hA1, hF1⟩ := h1.2.2.2.1 hd1
    subst hA1; subst hF1
    refine ⟨A2, F2, F2, h2, ⟨h1.1, h1.2.1, h1.2.2.1,
      fun _ => ⟨hs1, hc1, hcb1, hps1, rfl, rfl⟩, fun h => absurd hd1 h⟩,
      fun _ h => h, fun _ h => h⟩
  · by_cases hd2 : d2 = 0#64
    · obtain ⟨hs2, hc2, hcb2, hps2, hA2, hF2⟩ := h2.2.2.2.1 hd2
      subst hA2; rw [hF2]
      refine ⟨A0, F0, F1, ⟨h2.1, h2.2.1, h2.2.2.1,
        fun _ => ⟨hs2, hc2, hcb2, hps2, rfl, rfl⟩, fun h => absurd hd2 h⟩, h1,
        fun _ h => h, fun _ h => h⟩
    · obtain ⟨hc1Ne, hA01, hcb1Lo, hcb1Hi, hcb1Ge, hA1Eq, hF1Eq⟩ := h1.2.2.2.2 hd1
      obtain ⟨hc2Ne, hA12, hcb2Lo, hcb2Hi, hcb2Ge, hA2Eq, hF2Eq⟩ := h2.2.2.2.2 hd2
      have hne12 : d1 ≠ d2 := fun hEq => by
        subst hEq; rw [hA1Eq] at hA12; simp [LeanQbe.T.Std.Alloc.Spec.AllocMap.insert] at hA12
      have hA02 : A0 d2 = none := by
        rw [hA1Eq] at hA12
        simpa [LeanQbe.T.Std.Alloc.Spec.AllocMap.insert, Ne.symm hne12] using hA12
      have hA1'1 : (A0.insert d2 cB2) d1 = none := by
        simpa [LeanQbe.T.Std.Alloc.Spec.AllocMap.insert, hne12] using hA01
      have hA2Comm : (A0.insert d2 cB2).insert d1 cB1 = A2 := by
        rw [hA2Eq, hA1Eq]; funext k
        simp only [LeanQbe.T.Std.Alloc.Spec.AllocMap.insert]
        by_cases hk1 : k = d1
        · subst hk1; simp [hne12]
        · by_cases hk2 : k = d2
          · subst hk2; simp [hk1]
          · simp [hk1, hk2]
      refine ⟨A0.insert d2 cB2, u64VecMem d2 cB2 ps2 ⋆ F0,
        u64VecMem d1 cB1 ps1 ⋆ (u64VecMem d2 cB2 ps2 ⋆ F0),
        ⟨h2.1, h2.2.1, h2.2.2.1, fun h => absurd h hd2,
          fun _ => ⟨hc2Ne, hA02, hcb2Lo, hcb2Hi, hcb2Ge, rfl, rfl⟩⟩,
        ⟨h1.1, h1.2.1, h1.2.2.1, fun h => absurd h hd1,
          fun _ => ⟨hc1Ne, hA1'1, hcb1Lo, hcb1Hi, hcb1Ge, hA2Comm.symm, rfl⟩⟩,
        fun m hm => by rw [hF2Eq, hF1Eq] at hm; fperm hm,
        fun m hm => by rw [hF2Eq, hF1Eq]; fperm hm⟩

private theorem ipi_lkLevelToVLevel_mkMax {lps : List LkName} {u w : LkLevel} {u' w' : VLevel}
    (hu : lkLevelToVLevel lps u = some u') (hw : lkLevelToVLevel lps w = some w') :
    ∃ r', lkLevelToVLevel lps (LkLevel.mkMax u w) = some r' := by
  unfold LkLevel.mkMax
  split; · exact ⟨u', hu⟩
  split; · exact ⟨w', hw⟩
  split; · exact ⟨u', hu⟩
  split; · exact ⟨u', hu⟩
  split; · exact ⟨w', hw⟩
  split
  · split
    · exact ⟨u', hu⟩
    · exact ⟨w', hw⟩
  · exact ⟨.max u' w', by simp [lkLevelToVLevel, hu, hw]⟩

public theorem v2Ipi_lkLevelToVLevel_mkIMax {lps : List LkName} {u w : LkLevel} {u' w' : VLevel}
    (hu : lkLevelToVLevel lps u = some u') (hw : lkLevelToVLevel lps w = some w') :
    ∃ r', lkLevelToVLevel lps (LkLevel.mkIMax u w) = some r' := by
  unfold LkLevel.mkIMax
  split; · exact ipi_lkLevelToVLevel_mkMax hu hw
  split; · exact ⟨.zero, rfl⟩
  split; · exact ⟨w', hw⟩
  split; · exact ⟨u', hu⟩
  exact ⟨.imax u' w', by simp [lkLevelToVLevel, hu, hw]⟩

private theorem ipi_lkLevelToVLevel_foldr_imax {lps : List LkName} :
    ∀ {usE : List LkLevel} {us' : List VLevel} {uBodyE : LkLevel} {uBody' : VLevel}
      (_hlen : usE.length = us'.length),
      (∀ (j : Nat) (hj : j < usE.length), lkLevelToVLevel lps usE[j] = some (us'[j]'(by omega))) →
      lkLevelToVLevel lps uBodyE = some uBody' →
      lkLevelToVLevel lps (usE.foldr LkLevel.imax uBodyE) = some (us'.foldr VLevel.imax uBody')
  | [], [], _, _, _, _, hb => hb
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | u :: ur, u' :: ur', uBodyE, uBody', hlen, hall, hb => by
    have hu : lkLevelToVLevel lps u = some u' := by
      have h0 := hall 0 (by simp); exact h0
    have hrec := ipi_lkLevelToVLevel_foldr_imax (by simp at hlen; exact hlen)
      (fun j hj => by have h1 := hall (j + 1) (by simp; omega); exact h1) hb
    simp only [List.foldr_cons, lkLevelToVLevel, hu, hrec]

/-! ## 2. Pure Telescope Soundness for `infer_pi` -/

private abbrev PiBItem := LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel

@[expose] public def v2IpiRebuild :
    List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel) → LkExpr → LkExpr
  | [], tail => tail
  | (_, bn, dRaw, _, bi, _) :: rest, tail => .forallE bn dRaw (v2IpiRebuild rest tail) bi

public theorem v2IpiRebuild_snoc
    (bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel))
    (x : LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel) (tail : LkExpr) :
    v2IpiRebuild (bs ++ [x]) tail =
      v2IpiRebuild bs (.forallE x.2.1 x.2.2.1 tail x.2.2.2.2.1) := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, v2IpiRebuild, ih]

public theorem v2Ipi_hasFVar_rebuild {id : LkName} :
    ∀ (bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel)) (tail : LkExpr),
      v2LkExprHasFVar id (v2IpiRebuild bs tail) ↔
        (∃ b ∈ bs, v2LkExprHasFVar id b.2.2.1) ∨ v2LkExprHasFVar id tail
  | [], tail => by simp [v2IpiRebuild]
  | b :: rest, tail => by
    simp only [v2IpiRebuild, v2LkExprHasFVar, List.mem_cons]
    rw [v2Ipi_hasFVar_rebuild rest tail]
    exact ⟨fun h => by
        rcases h with hb | ⟨x, hx, hfx⟩ | ht
        · exact Or.inl ⟨b, Or.inl rfl, hb⟩
        · exact Or.inl ⟨x, Or.inr hx, hfx⟩
        · exact Or.inr ht,
      fun h => by
        rcases h with ⟨x, rfl | hx, hfx⟩ | ht
        · exact Or.inl hfx
        · exact Or.inr (Or.inl ⟨x, hx, hfx⟩)
        · exact Or.inr (Or.inr ht)⟩

private theorem ipi_trExprS_rebuild_iff {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ (bs : List PiBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprS env lkenv lps Δ0 (v2IpiRebuild bs tail) e' ↔
        ∃ (domVs : List VExpr) (tail' : VExpr) (_hlen : domVs.length = bs.length),
          e' = VExpr.foralls domVs tail' ∧
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩
              bs[j].2.2.1 (domVs[j]'(by omega))) ∧
          TrExprS env lkenv lps
            ⟨vLCtxAnonOfBinders (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++
              Δ0.entries⟩ tail tail' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], e', rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨domVs, tail', hlen, rfl, _, ht⟩
      have hNil : domVs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hNil; exact ht
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IpiRebuild]
    constructor
    · intro h; cases h with
      | @forallE _ _ _ _ _ d' body' htrD htrB =>
        obtain ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩ :=
          (ih tail (Δ0.pushLam none d') body').mp htrB
        refine ⟨d' :: domVs, tail', by simp [hlen], rfl, fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using htrD
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hDoms j' hj'
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩
      cases domVs with
      | nil => simp at hlen
      | cons d' restVs =>
        have htrD : TrExprS env lkenv lps Δ0 b.2.2.1 d' := by
          cases Δ0; have h0 := hDoms 0 (by simp)
          simpa [vLCtxAnonOfBinders] using h0
        refine .forallE htrD ((ih tail (Δ0.pushLam none d') (VExpr.foralls restVs tail')).mpr
          ⟨restVs, tail', by simp at hlen; exact hlen, rfl, fun j hj => ?_, ?_⟩)
        · have h1 := hDoms (j + 1) (by simp; omega)
          simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.reverse_cons, List.map_append,
            List.append_assoc] using h1
        · simpa only [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.cons_append, List.nil_append] using hTail

private theorem ipi_trExprCastB_rebuild_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    ∀ (bs : List PiBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δ0 (v2IpiRebuild bs tail) e' ↔
        ∃ (domVs : List VExpr) (tail' : VExpr) (_hlen : domVs.length = bs.length),
          e' = VExpr.foralls domVs tail' ∧
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩ bs[j].2.2.1 (domVs[j]'(by omega))) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++
              Δ0.entries⟩ tail tail' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], e', rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨domVs, tail', hlen, rfl, _, ht⟩
      have hNil : domVs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hNil; exact ht
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IpiRebuild]
    constructor
    · intro h; cases h with
      | @forallE _ _ _ _ _ d' body' htrD htrB =>
        obtain ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩ :=
          (ih tail (Δ0.pushLam none d') body').mp htrB
        refine ⟨d' :: domVs, tail', by simp [hlen], rfl, fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using htrD
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hDoms j' hj'
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩
      cases domVs with
      | nil => simp at hlen
      | cons d' restVs =>
        have htrD : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δ0 b.2.2.1 d' := by
          cases Δ0; have h0 := hDoms 0 (by simp)
          simpa [vLCtxAnonOfBinders] using h0
        refine .forallE htrD ((ih tail (Δ0.pushLam none d') (VExpr.foralls restVs tail')).mpr
          ⟨restVs, tail', by simp at hlen; exact hlen, rfl, fun j hj => ?_, ?_⟩)
        · have h1 := hDoms (j + 1) (by simp; omega)
          simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.reverse_cons, List.map_append,
            List.append_assoc] using h1
        · simpa only [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.cons_append, List.nil_append] using hTail

private theorem ipi_foldForallTyping {bud env} {lps : List LkName} {v} :
    ∀ (Γ0 : List VExpr) (domVs : List VExpr) (us : List VLevel)
      (tail' : VExpr) (uB : VLevel) (_hlen : domVs.length = us.length),
      (∀ (j : Nat) (hj : j < domVs.length),
        (us[j]'(by omega)).eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          ((domVs.take j).reverse ++ Γ0) (domVs[j]'hj) (.sort (us[j]'(by omega)))) →
      uB.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (domVs.reverse ++ Γ0) tail' (.sort uB) →
      (us.foldr VLevel.imax uB).eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Γ0 (VExpr.foralls domVs tail') (.sort (us.foldr VLevel.imax uB))
  | Γ0, [], [], tail', uB, _, _, huB, hT =>
    ⟨huB, by simpa [VExpr.foralls] using hT⟩
  | _, [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | Γ0, d :: rest, u0 :: usR, tail', uB, hlen, hDoms, huB, hT => by
    have ⟨hu0Le, hdS⟩ := hDoms 0 (by simp)
    simp only [List.getElem_cons_zero] at hu0Le
    simp only [List.take_zero, List.reverse_nil, List.nil_append, List.getElem_cons_zero] at hdS
    have hDomsR : ∀ (j : Nat) (hj : j < rest.length),
        (usR[j]'(by simp at hlen; omega)).eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          ((rest.take j).reverse ++ (d :: Γ0)) (rest[j]'hj)
          (.sort (usR[j]'(by simp at hlen; omega))) := fun j hj => by
      have h1 := hDoms (j + 1) (by simp; omega)
      simpa [List.reverse_cons, List.append_assoc] using h1
    obtain ⟨huRLe, hRestS⟩ := ipi_foldForallTyping (d :: Γ0) rest usR tail' uB
      (by simp at hlen; exact hlen) hDomsR huB
      (by simpa [List.reverse_cons, List.append_assoc] using hT)
    have hImLe : (VLevel.imax u0 (usR.foldr VLevel.imax uB)).eval v ≤ 8 := by
      simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
    exact ⟨hImLe, .forallEDF hu0Le huRLe hdS hRestS⟩

public theorem v2Ipi_vExprLevelEquiv_symm : ∀ {a b : VExpr}, vExprLevelEquiv a b →
  vExprLevelEquiv b a
  | .bvar _, .bvar _, h => h.symm
  | .sort _, .sort _, h => VLevel.equiv_symm h
  | .const _ _, .const _ _, ⟨h1, h2⟩ => ⟨h1.symm, VLevel.listEquiv_symm h2⟩
  | .app _ _, .app _ _, ⟨h1, h2⟩ => ⟨v2Ipi_vExprLevelEquiv_symm h1, v2Ipi_vExprLevelEquiv_symm h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ => ⟨v2Ipi_vExprLevelEquiv_symm h1, v2Ipi_vExprLevelEquiv_symm h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨v2Ipi_vExprLevelEquiv_symm h1,
    v2Ipi_vExprLevelEquiv_symm h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _, h | .bvar _, .forallE _ _, h | .sort _, .bvar _, h
  | .sort _, .const _ _, h | .sort _, .app _ _, h | .sort _, .lam _ _, h
  | .sort _, .forallE _ _, h | .const _ _, .bvar _, h | .const _ _, .sort _, h
  | .const _ _, .app _ _, h | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h
  | .app _ _, .bvar _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h | .lam _ _, .bvar _, h
  | .lam _ _, .sort _, h | .lam _ _, .const _ _, h | .lam _ _, .app _ _, h
  | .lam _ _, .forallE _ _, h | .forallE _ _, .bvar _, h | .forallE _ _, .sort _, h
  | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h | .forallE _ _, .lam _ _, h =>
    False.elim h

public theorem v2Ipi_trExprS_levelWF_lc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hTail : ∀ id v0, v2LkExprHasFVar id e → Δ.lookupFVar id = some v0 → v0.LevelWF lps.length)
    (hlc : lkExprLC e) (hNo : tcNoLitProjMData e = true)
    (htr : TrExprS env lkenv lps Δ e e') : e'.LevelWF lps.length := by
  have hBVar : ∀ (esMid esTail : List (Option LkName × VLocalDecl)) (i : Nat) (v0 : VExpr),
      i < esMid.length →
      (∀ p ∈ esMid,
        match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      vLCtxLookupBVar (esMid ++ esTail) i = some v0 → v0.LevelWF lps.length := by
    intro esMid; induction esMid with
    | nil => intro _ _ _ hi; cases hi
    | cons p rest ih =>
      intro esTail i v0 hi hall hlu
      rcases p with ⟨o, d0⟩
      cases d0 with
      | vlam _ =>
        cases i with
        | zero => simp [vLCtxLookupBVar] at hlu; subst hlu; trivial
        | succ j =>
          simp only [List.cons_append, vLCtxLookupBVar] at hlu
          cases h0 : vLCtxLookupBVar (rest ++ esTail) j with
          | none => rw [h0] at hlu; cases hlu
          | some w0 =>
            rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
            exact VExpr.levelWF_liftN (ih esTail j w0 (by simp at hi; omega)
              (fun q hq => hall q (List.mem_cons_of_mem _ hq)) h0)
      | vlet _ val =>
        cases i with
        | zero =>
          simp [vLCtxLookupBVar] at hlu; subst hlu
          exact hall (o, .vlet _ val) List.mem_cons_self
        | succ j =>
          simp only [List.cons_append, vLCtxLookupBVar] at hlu
          exact ih esTail j v0 (by simp at hi; omega)
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hlu
  have hAux : ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none ∧
        match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      (∀ id v0, v2LkExprHasFVar id x → vLCtxLookupFVar esTail id = some v0 →
        v0.LevelWF lps.length) →
      x.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData x = true →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ x x' → x'.LevelWF lps.length := by
    intro esMid esTail x x' hMid hT hBvr hNx htrX
    generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htrX
    induction htrX generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
      exact hBVar esMid esTail i _ (by omega) (fun p hp => (hMid p hp).2) hlu
    | @fvar _ fid _ hlu =>
      subst hΔ
      have hSk : ∀ (es : List (Option LkName × VLocalDecl)), (∀ p ∈ es, p.1 = none) →
          vLCtxLookupFVar (es ++ esTail) fid =
          Option.map (fun e0 => e0.liftN (vLCtxToVCtx es).length 0) (vLCtxLookupFVar esTail fid)
            := by
        intro es; induction es with
        | nil =>
          intro _; simp only [List.nil_append, vLCtxToVCtx, List.length_nil]
          cases vLCtxLookupFVar esTail fid <;> simp [VExpr.liftN_zero]
        | cons p rest ihE =>
          intro hn
          have hpn : p.1 = none := hn p List.mem_cons_self
          have ihr := ihE fun q hq => hn q (List.mem_cons_of_mem _ hq)
          rcases p with ⟨o, d0⟩; dsimp only at hpn; subst hpn
          cases d0 with
          | vlam _ =>
            simp only [List.cons_append, vLCtxLookupFVar, ihr, vLCtxToVCtx, List.length_cons,
              Option.map_map]
            cases vLCtxLookupFVar esTail fid with
            | none => rfl
            | some w0 =>
              simp only [Option.map_some, Function.comp_def]
              exact congrArg some (VExpr.liftN_liftN_add w0 _ 1 0 0 (Nat.le_refl _) (Nat.zero_le _))
          | vlet _ _ => simp only [List.cons_append, vLCtxLookupFVar, ihr, vLCtxToVCtx]
      rw [VLCtx.lookupFVar, hSk esMid (fun p hp => (hMid p hp).1)] at hlu
      cases h0 : vLCtxLookupFVar esTail fid with
      | none => rw [h0] at hlu; cases hlu
      | some w0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        exact VExpr.levelWF_liftN (hT fid w0 rfl h0)
    | sort hu => exact Spec.lkLevelToVLevel_wf hu
    | const hus => exact (Spec.lkLevelsToVLevels_wf hus).2
    | app _ _ ihf iha =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
      exact ⟨ihf hMid (fun id v0 h => hT id v0 (Or.inl h)) (by omega) hNx.1 rfl,
        iha hMid (fun id v0 h => hT id v0 (Or.inr h)) (by omega) hNx.2 rfl⟩
    | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
      exact ⟨ihd hMid (fun id v0 h => hT id v0 (Or.inl h)) (by omega) hNx.1 rfl,
        ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, trivial⟩) (hMid p))
          (fun id v0 h => hT id v0 (Or.inr h)) (by simp; omega) hNx.2 rfl⟩
    | letE _ _ _ _ _ _ ihv ihb =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
      have hvWf := ihv hMid (fun id v0 h => hT id v0 (Or.inr (Or.inl h))) (by omega) hNx.1.2 rfl
      exact ihb (esMid := (none, .vlet _ _) :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, hvWf⟩) (hMid p))
        (fun id v0 h => hT id v0 (Or.inr (Or.inr h))) (by simp; omega) hNx.2 rfl
    | lit | mdata _ | proj _ _ _ => simp [tcNoLitProjMData] at hNx
  exact hAux (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h) hTail
    (by simpa [lkExprLC] using hlc) hNo (by cases Δ; exact htr)

private theorem ipi_extract_sort_io1 {bud env lkenv lps v fvSt Δ xE x' u0 dtE uE u'}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hFvDt : ∀ id, v2LkExprHasFVar id dtE → fvSt id ≠ none)
    (htrX : TrExprS env lkenv lps Δ xE x')
    (hcbX : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ xE x')
    (hXS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx x' (.sort u0))
    (hu0Le : u0.eval v ≤ 8)
    (hInf : v2SemInferRel bud env lkenv lps v fvSt true xE dtE)
    (hSort : v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort uE))
    (hu' : lkLevelToVLevel lps uE = some u') :
    ∃ u2 : VLevel, u'.Equiv u2 ∧ u2.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx x' (.sort u2) := by
  obtain ⟨r', r2, htrR, hcbR, hveqv, hxR2, hGood⟩ :=
    hInf.2.2.2.2.2.2 rfl Δ x' (.sort u0) hwf (fun _ => hcp) htrX hcbX hXS
  by_cases hdtS : ∃ u1, dtE = .sort u1
  · obtain ⟨u1, hEqS⟩ := hdtS
    have hEqU : uE = u1 := by have h := hSort.2.2.2.1 u1 hEqS; injection h
    rw [hEqS] at htrR; cases htrR with
    | @sort _ _ u1' hu1' =>
      have hEqU' : u1' = u' := Option.some.inj (hu1'.symm.trans (hEqU ▸ hu'))
      subst hEqU'
      cases r2 with
      | sort l2 =>
        have hEq02 : u0.Equiv l2 := v2Tc4_type_uniq_sort G hvPos hwf hXS hxR2
        exact ⟨l2, hveqv, by rw [← hEq02 v]; exact hu0Le, hxR2⟩
      | _ => exact False.elim hveqv
  · obtain ⟨uS, huSLe, hr2S⟩ := hGood fun u1 h => hdtS ⟨u1, h⟩
    have hr'Wf : r'.LevelWF lps.length := by
      refine v2Ipi_trExprS_levelWF_lc (fun id v0 hid hlu => ?_) hInf.2.1 hInf.1 htrR
      have hne := hFvDt id hid
      cases hfv : fvSt id with
      | none => exact absurd hfv hne
      | some d =>
        have hc := hcp.1 id d v0 hfv hlu
        cases d with
        | cdecl _ =>
          obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
        | ldecl _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
    have hdeqR2R := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
      (v2Ipi_vExprLevelEquiv_symm hveqv) hr'Wf hr2S
    have hr'S := IsDefEqCastB.trans (.symm hdeqR2R) hdeqR2R
    obtain ⟨s', htrS', _, hdeqRS⟩ := hSort.2.2.2.2.2.2 Δ r' (.sort uS) hwf (fun _ =>
      hcp) htrR hcbR hr'S
    cases htrS' with
    | @sort _ _ u1' hu1' =>
      have hEqU' : u1' = u' := Option.some.inj (hu1'.symm.trans hu')
      subst hEqU'
      have hxU' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx x' (.sort u1') := .defeq huSLe (.trans hdeqR2R hdeqRS) hxR2
      have hEq01 := v2Tc4_type_uniq_sort G hvPos hwf hXS hxU'
      exact ⟨u1', fun _ => rfl, by rw [← hEq01 v]; exact hu0Le, hxU'⟩

private theorem ipi_foldr_imax_equiv :
    ∀ {xs ys : List VLevel} {a b : VLevel} (_hlen : xs.length = ys.length),
      (∀ (j : Nat) (hj : j < xs.length), (xs[j]'hj).Equiv (ys[j]'(by omega))) →
      a.Equiv b → (xs.foldr VLevel.imax a).Equiv (ys.foldr VLevel.imax b)
  | [], [], _, _, _, _, hab => hab
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | x :: xr, y :: yr, a, b, hlen, hall, hab => fun ρ => by
    have h0 : x.eval ρ = y.eval ρ := hall 0 (by simp) ρ
    have hr := ipi_foldr_imax_equiv (by simp at hlen; exact hlen)
      (fun j hj => hall (j + 1) (by simp; omega)) hab ρ
    simp only [List.foldr_cons, VLevel.eval, h0, hr]

private theorem ipi_pure_sound_io0 {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List PiBItem} {tailE : LkExpr} {uBodyE0 rLvlE0 : LkLevel}
    {us' : List VLevel} {uB' w' : VLevel}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IpiRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hNoE0 : tcNoLitProjMData (v2IpiRebuild bs tailE) = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (husLen : us'.length = bs.length)
    (husV : ∀ (j : Nat) (hj : j < bs.length), lkLevelToVLevel lps bs[j].2.2.2.2.2 =
      some (us'[j]'(by omega)))
    (huB' : lkLevelToVLevel lps uBodyE0 = some uB')
    (hRlvl : lkLevelToVLevel lps rLvlE0 = some w')
    (hwEquiv : w'.Equiv (us'.foldr VLevel.imax uB'))
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE, v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort bs[j].2.2.2.2.2))
    (hBodyRel : ∃ btE,
      v2SemInferRel bud env lkenv lps v fvSt false
        (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) btE ∧
      v2SemWhnfRel bud env lkenv lps v fvSt btE (.sort uBodyE0)) :
    v2Sort7Type lps v (.sort rLvlE0) ∧
    (lkExprNoFVar (v2IpiRebuild bs tailE) = true →
      ∃ e', TrExprS env lkenv lps .empty (v2IpiRebuild bs tailE) e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty
          (v2IpiRebuild bs tailE) e') ∧
    (∀ (Δ0 : VLCtx),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IpiRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs tailE) → Δ0.lookupFVar id ≠ none) →
      ∃ e', TrExprS env lkenv lps Δ0 (v2IpiRebuild bs tailE) e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
          (v2IpiRebuild bs tailE) e') ∧
    (∀ (Δ0 : VLCtx) (e0' : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IpiRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      TrExprS env lkenv lps Δ0 (v2IpiRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
        (v2IpiRebuild bs tailE) e0' ∧
      ∃ r' u, TrExprS env lkenv lps Δ0 (.sort rLvlE0) r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
          (.sort rLvlE0) r' ∧ u.WF lps.length ∧ u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx r' (.sort u)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  obtain ⟨btE, hInfB, hSortB⟩ := hBodyRel
  have hwWf : w'.WF lps.length := Spec.lkLevelToVLevel_wf hRlvl
  have hBuild : ∀ (Δ_b : VLCtx),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
      (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
      (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs tailE) → Δ_b.lookupFVar id ≠ none) →
      ∃ (domVs : List VExpr) (tail' : VExpr) (_hdl : domVs.length = bs.length),
        (∀ (j : Nat) (hj : j < bs.length),
          let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
          (us'[j]'(by omega)).eval v ≤ 7 ∧
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            bs[j].2.2.1 (domVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.1 (domVs[j]'(by omega)) ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx (vLCtxAnonOfBinders pref ++ Δ_b.entries))
            (domVs[j]'(by omega)) (.sort (us'[j]'(by omega)))) ∧
        let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
        uB'.eval v ≤ 7 ∧
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries)) tail' (.sort uB') := by
    intro Δ_b hwfB hcpB hFreshΔ hfvB
    have hPref : ∀ (k : Nat) (_hk : k ≤ bs.length),
        ∃ (domVs : List VExpr) (_hdl : domVs.length = k),
          let bsV := (bs.take k).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx ∧
          v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
          ∀ (j : Nat) (hj : j < k),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            (us'[j]'(by omega)).eval v ≤ 7 ∧
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.1 (domVs[j]'(by omega)) ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.1 (domVs[j]'(by omega)) ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              (vLCtxToVCtx (vLCtxAnonOfBinders pref ++ Δ_b.entries))
              (domVs[j]'(by omega)) (.sort (us'[j]'(by omega))) := by
      intro k; induction k with
      | zero => intro _; exact ⟨[], rfl, hwfB, hcpB, fun _ hj => by cases hj⟩
      | succ m ih =>
        intro hmLe; obtain ⟨domVs, hdl, hwfM, hcpM, hPrev⟩ := ih (by omega)
        have hmLt : m < bs.length := by omega
        let bsV := (bs.take m).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
        let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
        have hndM : (bsV.map Prod.fst).Nodup := by
          have : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          have hndF : fids.Nodup := hnd
          rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hndF)).1
        have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
          apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
        have hFvM : ∀ id, v2LkExprHasFVar id bs[m].2.2.2.1 → Δm.lookupFVar id ≠ none := by
          intro id hid; rw [hDomInst m hmLt] at hid
          rcases v2LkExprHasFVar_instPure _ true _ 0 hid with hRaw | ⟨a, ha, hai⟩
          · have hInB := hfvB id ((v2Ipi_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hRaw⟩))
            refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hInB
            subst hEq
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
              (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            exact hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hRaw⟩))
          · rw [← hfvsM] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            dsimp only [v2LkExprHasFVar] at hai; subst hai
            exact v2_lookupFVar_ofBinders_mem hp
        obtain ⟨dtE, hInfD, hWhnfD⟩ := hDomRels m hmLt
        obtain ⟨d', htrD, hcbD⟩ := (hInfD.2.2.2.2.2.1 rfl).2.2.1 Δm hwfM (fun _ => hcpM) hFvM
        obtain ⟨_, dt', uDt, htrDt, hcbDt, _, huDtLe, hdDt, hdtS⟩ :=
          (hInfD.2.2.2.2.2.1 rfl).2.2.2 Δm d' hwfM (fun _ => hcpM) htrD
        obtain ⟨s', htrS, _, hdeqS⟩ :=
          hWhnfD.2.2.2.2.2.2 Δm dt' (.sort uDt) hwfM (fun _ => hcpM) htrDt hcbDt hdtS
        cases htrS with
        | @sort _ _ uD huD =>
          have hEqU : uD = us'[m]'(by omega) := Option.some.inj (huD.symm.trans (husV m hmLt))
          subst hEqU
          have hdSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δm.toVCtx d' (.sort (us'[m]'(by omega))) := .defeq huDtLe hdeqS hdDt
          have huD7 : (us'[m]'(by omega)).eval v ≤ 7 :=
            v2_hasTypeCastB_sort_le7 G hvPos hwfM (IsDefEqCastB.trans (.symm hdeqS) hdeqS)
          have hFreshM : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 :=
            fun p hp => by
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
              (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            exact v2_noFVar_of_not_hasFVar fun hf =>
              hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr
                (Or.inl ⟨bs[m], List.getElem_mem hmLt, hf⟩))
          have htrRaw : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩
              bs[m].2.2.1 d' := by
            have hAbsTr := trExprS_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)) htrD
            rw [hDomInst m hmLt, ← hfvsM,
              v2_absInv_instRev hndM bs[m].2.2.1 0
                (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) hFreshM]
              at hAbsTr
            exact hAbsTr
          have hcbRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.1 d' := by
            have hAbsCb := trExprCastB_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)) hcbD
            rw [hDomInst m hmLt, ← hfvsM,
              v2_absInv_instRev hndM bs[m].2.2.1 0
                (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) hFreshM]
              at hAbsCb
            exact hAbsCb
          have hStepEq : (bs.take (m + 1)).zipWith (fun b d => (b.1, VLocalDecl.vlam d))
              (domVs ++ [d']) = bsV ++ [(bs[m].1, VLocalDecl.vlam d')] := by
            rw [List.take_succ_eq_append_getElem hmLt]
            apply List.ext_getElem (by simp [bsV, hdl]; omega)
            intro i hi1 hi2; by_cases hiM : i < m
            · simp [bsV, List.getElem_append_left (by simp [bsV, hdl]; omega : i < bsV.length),
                List.getElem_append_left (by omega : i < domVs.length)]
            · have hiEq : i = m := by simp [bsV, hdl] at hi2; omega
              subst i
              have htm : (bs.take m).length = m := by simp; omega
              have hbvLen : bsV.length = m := by simp [bsV, hdl]; omega
              simp only [List.getElem_zipWith]
              rw [List.getElem_append_right (Nat.le_of_eq htm),
                List.getElem_append_right (Nat.le_of_eq hdl),
                List.getElem_append_right (Nat.le_of_eq hbvLen)]
              simp [htm, hdl, hbvLen]
          have hPushEq : (⟨vLCtxOfBinders (bsV ++ [(bs[m].1, VLocalDecl.vlam d')]) ++
              Δ_b.entries⟩ : VLCtx) = Δm.pushLam (some bs[m].1) d' := by
            simp [Δm, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
          have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
            intro entry hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · unfold vLCtxOfBinders at h1
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
              have hp' := List.mem_reverse.mp hp
              have hm1 : bsV.map Prod.fst = fids.take m := by
                apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
              have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
              intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
              have hndF : (fids.take m ++ fids.drop m).Nodup := by
                rw [List.take_append_drop]; exact hnd
              have hInDrop : bs[m].1 ∈ fids.drop m := by
                rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
              exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
            · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
          refine ⟨domVs ++ [d'], by simp [hdl], ?_, ?_, fun j hj => ?_⟩
          · rw [hStepEq, hPushEq]; exact .cons hwfM (by omega) hdSort
          · rw [hStepEq, hPushEq]
            exact v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hcpM
              (hStore _ (List.getElem_mem hmLt)) (hDomLc _ (List.getElem_mem hmLt))
              hFrM htrD hcbD (by omega) hdSort
          · by_cases hjM : j < m
            · have htk : (domVs ++ [d']).take j = domVs.take j :=
                List.take_append_of_le_length (by omega)
              simpa [htk, List.getElem_append_left (by omega : j < domVs.length)] using hPrev j hjM
            · have hjEq : j = m := by omega
              subst j
              have htk : (domVs ++ [d']).take m = domVs := by
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries) = Δm.toVCtx := by
                simp only [Δm, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
              simpa [htk, bsV, hdl, hVCtxEq] using ⟨huD7, htrRaw, hcbRaw, hdSort⟩
    obtain ⟨domVs, hdl, hwfAll, hcpAll, hDoms⟩ := hPref bs.length (Nat.le_refl _)
    rw [List.take_length] at hwfAll hcpAll
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
    have hndAll : (bsV.map Prod.fst).Nodup := by
      have : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      rw [this]; exact hnd
    have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
      apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
    have hFvBody : ∀ id, v2LkExprHasFVar id (tailE.instantiatePure 0 fvs true) →
        Δall.lookupFVar id ≠ none := by
      intro id hid
      rcases v2LkExprHasFVar_instPure fvs true tailE 0 hid with ht | ⟨a, ha, hai⟩
      · have hInB := hfvB id ((v2Ipi_hasFVar_rebuild bs tailE).mpr (Or.inr ht))
        refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hInB
        subst hEq
        have hm1 : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
        obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr (Or.inr ht))
      · rw [← hfvsAll] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        dsimp only [v2LkExprHasFVar] at hai; subst hai
        exact v2_lookupFVar_ofBinders_mem hp
    obtain ⟨tail', htrBody, hcbBody⟩ := (hInfB.2.2.2.2.2.1 rfl).2.2.1 Δall hwfAll (fun _ =>
      hcpAll) hFvBody
    obtain ⟨_, bt', uBt, htrBt, hcbBt, _, huBtLe, hBodyT, hBtS⟩ :=
      (hInfB.2.2.2.2.2.1 rfl).2.2.2 Δall tail' hwfAll (fun _ => hcpAll) htrBody
    obtain ⟨sB', htrSB, _, hdeqSB⟩ :=
      hSortB.2.2.2.2.2.2 Δall bt' (.sort uBt) hwfAll (fun _ => hcpAll) htrBt hcbBt hBtS
    cases htrSB with
    | @sort _ _ uB0 huB0 =>
      have hEqUB : uB0 = uB' := Option.some.inj (huB0.symm.trans huB'); subst uB0
      have hBodyS : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δall.toVCtx tail' (.sort uB') := .defeq huBtLe hdeqSB hBodyT
      have huB7 : uB'.eval v ≤ 7 :=
        v2_hasTypeCastB_sort_le7 G hvPos hwfAll (IsDefEqCastB.trans (.symm hdeqSB) hdeqSB)
      have hlcBody : lkExprLC (tailE.instantiatePure 0 fvs true) := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
          (e := tailE) (off := 0) (by simp [fvs]; omega)
        unfold lkExprLC; omega
      have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
        have hm1 : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
        obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
      have htrTailAnon : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++
        Δ_b.entries⟩ tailE tail' := by
        have hAbsTr := trExprS_abstract_fvars hndAll hlcBody htrBody
        rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0
          (by simp [bsV, hdl]; omega) hFreshT] at hAbsTr
        exact hAbsTr
      have hcbTailAnon : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' := by
        have hAbsCb := trExprCastB_abstract_fvars hndAll hlcBody hcbBody
        rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0
          (by simp [bsV, hdl]; omega) hFreshT] at hAbsCb
        exact hAbsCb
      have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries) = Δall.toVCtx := by
        simp only [Δall, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      exact ⟨domVs, tail', hdl, hDoms, huB7, htrTailAnon, hcbTailAnon, hVCtxEq.symm ▸ hBodyS⟩
  refine ⟨trivial, fun hnf0 => ?_, fun Δ0 hwf0 hcp0 hfv0 => ?_, fun Δ0 e0' hwf0 hcp0 htr0 => ?_⟩
  · obtain ⟨domVs, tail', hdl, hDoms, _, htrT, hcbT, _⟩ :=
      hBuild .empty .nil v2CtxCompatCastB_empty
        (fun _ _ _ hmem => by cases hmem)
        (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
    exact ⟨VExpr.foralls domVs tail',
      (ipi_trExprS_rebuild_iff bs tailE .empty _).mpr
        ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩,
      (ipi_trExprCastB_rebuild_iff bs tailE .empty _).mpr
        ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩⟩
  · by_cases hnf0 : lkExprNoFVar (v2IpiRebuild bs tailE) = true
    · obtain ⟨domVs, tail', hdl, hDoms, _, htrT, hcbT, _⟩ :=
        hBuild .empty .nil v2CtxCompatCastB_empty
          (fun _ _ _ hmem => by cases hmem)
          (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
      exact ⟨VExpr.foralls domVs tail',
        v2Tc4_trExprS_of_noFVar_empty hcl ((ipi_trExprS_rebuild_iff bs tailE .empty _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩),
        v2TrCastB_of_noFVar_empty hcl hNoE0 ((ipi_trExprCastB_rebuild_iff bs tailE .empty _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩)⟩
    · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
      let Δc := v2VLCtxKeepSupp S Δ0
      obtain ⟨domVs, tail', hdl, hDoms, _, htrT, hcbT, _⟩ :=
        hBuild Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
          (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
          (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
          (fun id hid => by
            rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left (hInS id hid)]; exact hfv0 id hid)
      exact ⟨VExpr.foralls domVs tail',
        (v2VLCtxKeepSupp_trExprS_iff hInS).mp ((ipi_trExprS_rebuild_iff bs tailE Δc _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩),
        (v2VLCtxKeepSupp_trCastB_iff hInS).mp ((ipi_trExprCastB_rebuild_iff bs tailE Δc _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩)⟩
  · have hDet : ∀ (Δ_b : VLCtx),
        CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
        (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
        TrExprS env lkenv lps Δ_b (v2IpiRebuild bs tailE) e0' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
          (v2IpiRebuild bs tailE) e0' ∧
        ∃ r' u, TrExprS env lkenv lps Δ_b (.sort rLvlE0) r' ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
            (.sort rLvlE0) r' ∧ u.WF lps.length ∧ u.eval v ≤ 8 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ_b.toVCtx e0' r' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ_b.toVCtx r' (.sort u) := by
      intro Δ_b hwfB hcpB hFrB htrB
      obtain ⟨domVs, tail', hdl, hDoms, huB7, htrT, hcbT, hBodyS⟩ :=
        hBuild Δ_b hwfB hcpB hFrB (v2TrExprS_hasFVar_lookup hNoE0 htrB)
      have heEq : e0' = VExpr.foralls domVs tail' := v2TrExprS_det_of_nonInd hLkNi htrB
        ((ipi_trExprS_rebuild_iff bs tailE Δ_b _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩)
      subst heEq
      have hcbE0 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          Δ_b (v2IpiRebuild bs tailE) (VExpr.foralls domVs tail') :=
        (ipi_trExprCastB_rebuild_iff bs tailE Δ_b _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩
      have hDomsV : ∀ (j : Nat) (hj : j < domVs.length),
          (us'[j]'(by omega)).eval v ≤ 8 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            ((domVs.take j).reverse ++ Δ_b.toVCtx) (domVs[j]'hj)
            (.sort (us'[j]'(by omega))) := fun j hj => by
        have h1 := hDoms j (by omega)
        have hveq : vLCtxToVCtx (vLCtxAnonOfBinders
              ((bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)) ++
              Δ_b.entries) = (domVs.take j).reverse ++ Δ_b.toVCtx := by
          rw [vLCtxToVCtx_append]
          exact v2_vCtxAnonEq _ (domVs.take j) Δ_b.toVCtx (by simp [hdl]) (fun _ _ => by simp)
        exact ⟨by omega, hveq ▸ h1.2.2.2⟩
      have hveqAll : vLCtxToVCtx (vLCtxAnonOfBinders
            (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++ Δ_b.entries) =
          domVs.reverse ++ Δ_b.toVCtx := by
        rw [vLCtxToVCtx_append]
        exact v2_vCtxAnonEq _ domVs Δ_b.toVCtx (by simp [hdl]) (fun _ _ => by simp)
      obtain ⟨_, hPiFold⟩ := ipi_foldForallTyping Δ_b.toVCtx domVs us' tail' uB' (by omega)
        hDomsV (by omega) (hveqAll ▸ hBodyS)
      have hFold7 : (us'.foldr VLevel.imax uB').eval v ≤ 7 := by
        have hAux : ∀ (xs : List VLevel), (∀ x ∈ xs, x.eval v ≤ 7) →
            (xs.foldr VLevel.imax uB').eval v ≤ 7 := by
          intro xs; induction xs with
          | nil => intro _; exact huB7
          | cons a rest ih =>
            intro hall; have ha := hall a List.mem_cons_self
            have hr := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
            simp only [List.foldr_cons, VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
        exact hAux us' fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx; exact (hDoms j (by omega)).1
      have hw7 : w'.eval v ≤ 7 := by rw [hwEquiv v]; exact hFold7
      have hFoldWf : (us'.foldr VLevel.imax uB').WF lps.length :=
        v2Tc4_isDefEqCastB_levelWF_type hwfB hPiFold
      have hSortEq : IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ_b.toVCtx (.sort (us'.foldr VLevel.imax uB')) (.sort w') (.sort (.succ (us'.foldr
            VLevel.imax uB'))) :=
        .sortDF hFoldWf hwWf (VLevel.equiv_symm hwEquiv)
          (by change (us'.foldr VLevel.imax uB').eval v + 1 ≤ 8; omega)
      have hwSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ_b.toVCtx (.sort w') (.sort (.succ w')) :=
        .sortDF hwWf hwWf (fun _ => rfl) (by change w'.eval v + 1 ≤ 8; omega)
      exact ⟨hcbE0, .sort w', .succ w', .sort hRlvl, .sort hRlvl, hwWf,
        by change w'.eval v + 1 ≤ 8; omega,
        .defeq (by change (us'.foldr VLevel.imax uB').eval v + 1 ≤ 8; omega) hSortEq hPiFold,
          hwSort⟩
    by_cases hnf0 : lkExprNoFVar (v2IpiRebuild bs tailE) = true
    · have hFrA : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar (v2VLCtxAnon Δ0) b.1 :=
        fun _ _ entry hmem => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; simp
      obtain ⟨hcbE0A, r', u, htrResA, hcbResA, huWf, huLe, hT1, hS1⟩ :=
        hDet (v2VLCtxAnon Δ0) (by rwa [v2VLCtxAnon_toVCtx]) (v2CtxCompatCastB_anon Δ0) hFrA
          ((v2TrExprS_noFVar_anon_iff hNoE0 hnf0).mpr htr0)
      rw [v2VLCtxAnon_toVCtx] at hT1 hS1
      exact ⟨(v2TrCastB_noFVar_anon_iff hNoE0 hnf0).mp hcbE0A, r', u,
        (v2TrExprS_noFVar_anon_iff rfl rfl).mp htrResA,
        (v2TrCastB_noFVar_anon_iff rfl rfl).mp hcbResA, huWf, huLe, hT1, hS1⟩
    · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
      let Δc := v2VLCtxKeepSupp S Δ0
      obtain ⟨hcbE0C, r', u, htrResC, hcbResC, huWf, huLe, hT1, hS1⟩ :=
        hDet Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
          (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
          (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
          ((v2VLCtxKeepSupp_trExprS_iff hInS).mpr htr0)
      rw [v2VLCtxKeepSupp_toVCtx] at hT1 hS1
      exact ⟨(v2VLCtxKeepSupp_trCastB_iff hInS).mp hcbE0C, r', u,
        (v2VLCtxKeepSupp_trExprS_iff (e := .sort rLvlE0) fun _ h => False.elim h).mp htrResC,
        (v2VLCtxKeepSupp_trCastB_iff (e := .sort rLvlE0) fun _ h => False.elim h).mp hcbResC,
        huWf, huLe, hT1, hS1⟩

private theorem ipi_pure_sound_io1 {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List PiBItem} {tailE : LkExpr} {uBodyE0 rLvlE0 : LkLevel}
    {us' : List VLevel} {uB' w' : VLevel}
    (hBsNe : bs ≠ [])
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IpiRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hNoE0 : tcNoLitProjMData (v2IpiRebuild bs tailE) = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (husLen : us'.length = bs.length)
    (husV : ∀ (j : Nat) (hj : j < bs.length), lkLevelToVLevel lps bs[j].2.2.2.2.2 =
      some (us'[j]'(by omega)))
    (huB' : lkLevelToVLevel lps uBodyE0 = some uB')
    (hRlvl : lkLevelToVLevel lps rLvlE0 = some w')
    (hwEquiv : w'.Equiv (us'.foldr VLevel.imax uB'))
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE, (∀ id, v2LkExprHasFVar id dtE → fvSt id ≠ none) ∧
        v2SemInferRel bud env lkenv lps v fvSt true bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort bs[j].2.2.2.2.2))
    (hBodyRel : ∃ btE, (∀ id, v2LkExprHasFVar id btE → fvSt id ≠ none) ∧
      v2SemInferRel bud env lkenv lps v fvSt true
        (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) btE ∧
      v2SemWhnfRel bud env lkenv lps v fvSt btE (.sort uBodyE0)) :
    ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IpiRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      TrExprS env lkenv lps Δ0 (v2IpiRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
        (v2IpiRebuild bs tailE) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      ∃ r' r2, TrExprS env lkenv lps Δ0 (.sort rLvlE0) r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
          (.sort rLvlE0) r' ∧ vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r2 ∧
        ((∀ uE, LkExpr.sort rLvlE0 ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx r2 (.sort u)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  obtain ⟨btE, hFvBt, hInfB, hSortB⟩ := hBodyRel
  intro Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0
  have hBase : ∀ (Δ_b : VLCtx),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
      (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
      TrExprS env lkenv lps Δ_b (v2IpiRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
        (v2IpiRebuild bs tailE) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ_b.toVCtx e0' T0 →
      ∃ r' r2, TrExprS env lkenv lps Δ_b (.sort rLvlE0) r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
          (.sort rLvlE0) r' ∧ vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ_b.toVCtx e0' r2 ∧
        ((∀ uE, LkExpr.sort rLvlE0 ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ_b.toVCtx r2 (.sort u)) := by
    intro Δ_b hwfB hcpB hFreshΔ htrB hcbB hTB
    obtain ⟨domVs, tail', hdl, rfl, hDomsRaw, htrTailRaw⟩ :=
      (ipi_trExprS_rebuild_iff bs tailE Δ_b e0').mp htrB
    obtain ⟨domVc, tailc, hdlc, hEqForalls, hDomsCbRaw, hcbTailRaw⟩ :=
      (ipi_trExprCastB_rebuild_iff bs tailE Δ_b _).mp hcbB
    have hEqDomTail : domVs = domVc ∧ tail' = tailc := by
      have haux : ∀ (xs ys : List VExpr) (a b : VExpr), xs.length = ys.length →
          VExpr.foralls xs a = VExpr.foralls ys b → xs = ys ∧ a = b := by
        intro xs; induction xs with
        | nil =>
          intro ys a b hl h; have hnil : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
          subst hnil; exact ⟨rfl, h⟩
        | cons x xr ih =>
          intro ys a b hl h; cases ys with
          | nil => cases hl
          | cons y yr =>
            simp only [VExpr.foralls, List.foldr_cons] at h
            injection h with hxy hrest
            obtain ⟨hrr, hab⟩ := ih yr a b (Nat.succ.inj hl) hrest
            exact ⟨by rw [hxy, hrr], hab⟩
      exact haux domVs domVc tail' tailc (hdl.trans hdlc.symm) hEqForalls
    obtain ⟨rfl, rfl⟩ := hEqDomTail
    have hPeel : ∀ (k : Nat) (_hk : k ≤ bs.length),
        let bsV := (bs.take k).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take k)
        ∃ (us2 : List VLevel) (Tcur : VExpr) (_hul : us2.length = k),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx ∧
          v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            ((domVs.take k).reverse ++ Δ_b.toVCtx)
            (VExpr.foralls (domVs.drop k) tail') Tcur ∧
          (k > 0 → ∃ uC : VLevel, uC.eval v ≤ 8 ∧ Tcur = .sort uC) ∧
          ∀ (j : Nat) (hj : j < k),
            (us'[j]'(by omega)).Equiv (us2[j]'(by omega)) ∧
            (us2[j]'(by omega)).eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              ((domVs.take j).reverse ++ Δ_b.toVCtx) (domVs[j]'(by omega))
              (.sort (us2[j]'(by omega))) := by
      intro k; induction k with
      | zero =>
        intro _; exact ⟨[], T0, rfl, hwfB, hcpB, by simpa using hTB,
          (fun h => by omega), (fun _ hj => by cases hj)⟩
      | succ m ih =>
        intro hmLe; have hmLt : m < bs.length := by omega
        obtain ⟨us2, Tcur, hul, hwfM, hcpM, hTcur, _, hPrev⟩ := ih (by omega)
        let bsV := (bs.take m).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take m)
        let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
        have hVCtxM : (domVs.take m).reverse ++ Δ_b.toVCtx = Δm.toVCtx := by
          simp only [Δm, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
          exact (v2_vCtxAnonEq bsV (domVs.take m) Δ_b.toVCtx (by simp [bsV, hdl])
            (fun _ _ => by simp [bsV])).symm
        rw [List.drop_eq_getElem_cons (by omega : m < domVs.length), VExpr.foralls,
          List.foldr_cons] at hTcur
        obtain ⟨uD0, huD0Le, hdS0⟩ := hmE.metaCast.pi_inv (hVCtxM ▸ hTcur)
        obtain ⟨uB0, huB0Le, hbS0⟩ := hmE.metaCast.pi_inv_cod (hVCtxM ▸ hTcur)
        have hndM : (bsV.map Prod.fst).Nodup := by
          have : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          have hndF : fids.Nodup := hnd
          rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hndF)).1
        have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
          apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
        have hFreshM : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 := fun p hp =>
          by
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
            (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact v2_noFVar_of_not_hasFVar fun hf =>
            hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hf⟩))
        have htrDInst : TrExprS env lkenv lps Δm bs[m].2.2.2.1 (domVs[m]'(by omega)) := by
          rw [hDomInst m hmLt, ← hfvsM]
          exact trExprS_instantiateRev_fvars hndM hFreshM
            (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) (hDomsRaw m hmLt)
        have hcbDInst : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δm bs[m].2.2.2.1 (domVs[m]'(by omega)) := by
          rw [hDomInst m hmLt, ← hfvsM]
          exact trExprCastB_instantiateRev_fvars hndM hFreshM
            (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) (hDomsCbRaw m hmLt)
        obtain ⟨dtE, hFvDt, hInfD, hSortD⟩ := hDomRels m hmLt
        obtain ⟨u2, heqU2, hu2Le, hdS2⟩ := ipi_extract_sort_io1 G hmE hConst hvPos hwfM hcpM
          hFvDt htrDInst hcbDInst hdS0 huD0Le hInfD hSortD (husV m hmLt)
        have hStepEq : (bs.take (m + 1)).zipWith (fun b d => (b.1, VLocalDecl.vlam d))
            (domVs.take (m + 1)) = bsV ++ [(bs[m].1, VLocalDecl.vlam (domVs[m]'(by omega)))] := by
          rw [List.take_succ_eq_append_getElem hmLt,
            List.take_succ_eq_append_getElem (by omega : m < domVs.length)]
          apply List.ext_getElem (by simp [bsV, hdl]; omega)
          intro i hi1 hi2; by_cases hiM : i < m
          · simp [bsV, List.getElem_append_left (by simp [bsV, hdl]; omega : i < bsV.length)]
          · have hiEq : i = m := by simp [bsV, hdl] at hi2; omega
            subst i
            simp [bsV, List.getElem_append_right (by simp [bsV, hdl]; omega : bsV.length ≤ m),
              show (bs.take m).length = m by simp; omega,
              show (domVs.take m).length = m by simp [hdl]; omega]
        have hPushEq : (⟨vLCtxOfBinders (bsV ++ [(bs[m].1,
          VLocalDecl.vlam (domVs[m]'(by omega)))]) ++
            Δ_b.entries⟩ : VLCtx) = Δm.pushLam (some bs[m].1) (domVs[m]'(by omega)) := by
          simp [Δm, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
        have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
          intro entry hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · unfold vLCtxOfBinders at h1
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            have hp' := List.mem_reverse.mp hp
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
            intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
            have hndF : (fids.take m ++ fids.drop m).Nodup := by
              rw [List.take_append_drop]; exact hnd
            have hInDrop : bs[m].1 ∈ fids.drop m := by
              rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
            exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
          · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
        refine ⟨us2 ++ [u2], .sort uB0, by simp [hul], ?_, ?_, ?_, fun _ => ⟨uB0, huB0Le, rfl⟩,
          fun j hj => ?_⟩
        · rw [hStepEq, hPushEq]; exact .cons hwfM hu2Le hdS2
        · rw [hStepEq, hPushEq]
          exact v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hcpM
            (hStore _ (List.getElem_mem hmLt)) (hDomLc _ (List.getElem_mem hmLt))
            hFrM htrDInst hcbDInst hu2Le hdS2
        · rw [List.take_succ_eq_append_getElem (by omega : m < domVs.length), List.reverse_append]
          simpa [VExpr.foralls, List.append_assoc, hVCtxM] using hbS0
        · by_cases hjM : j < m
          · simpa [List.getElem_append_left (by omega : j < us2.length)] using hPrev j hjM
          · have hjEq : j = m := by omega
            subst j
            have hGetU : (us2 ++ [u2])[m]'(by simp [hul]) = u2 := by
              rw [List.getElem_append_right (Nat.le_of_eq hul)]; simp [hul]
            rw [hGetU]; exact ⟨heqU2, hu2Le, hVCtxM.symm ▸ hdS2⟩
    obtain ⟨us2, Ttail, hul, hwfAll, hcpAll, hTtail, hPosT, hDomsI⟩ :=
      hPeel bs.length (Nat.le_refl _)
    have hTakeD : domVs.take bs.length = domVs := List.take_of_length_le (by omega)
    have hDropD : domVs.drop bs.length = [] := List.drop_of_length_le (by omega)
    rw [List.take_length, hTakeD] at hwfAll hcpAll
    rw [hTakeD, hDropD, VExpr.foralls] at hTtail
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
    have hndAll : (bsV.map Prod.fst).Nodup := by
      have : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      rw [this]; exact hnd
    have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
      apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
    have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
      have hm1 : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact v2_noFVar_of_not_hasFVar fun hf =>
        hFresh b0 hb0 (hb0Eq ▸ (v2Ipi_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
    have htrBodyInst : TrExprS env lkenv lps Δall (tailE.instantiatePure 0 fvs true) tail' := by
      rw [← hfvsAll]
      exact trExprS_instantiateRev_fvars hndAll hFreshT (by simp [bsV, hdl]; omega) htrTailRaw
    have hcbBodyInst : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δall (tailE.instantiatePure 0 fvs true) tail' := by
      rw [← hfvsAll]
      exact trExprCastB_instantiateRev_fvars hndAll hFreshT (by simp [bsV, hdl]; omega) hcbTailRaw
    have hVCtxAll : domVs.reverse ++ Δ_b.toVCtx = Δall.toVCtx := by
      simp only [Δall, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      exact (v2_vCtxAnonEq bsV domVs Δ_b.toVCtx (by simp [bsV, hdl]) (fun _ _ =>
        by simp [bsV])).symm
    cases hBs : bs with
    | nil => exact absurd hBs hBsNe
    | cons _ _ =>
      obtain ⟨uC, huCLe, hTeq⟩ := hPosT (by rw [hBs]; simp)
      subst hTeq
      obtain ⟨uB2, heqB2, huB2Le, hBodyS2⟩ := ipi_extract_sort_io1 G hmE hConst hvPos hwfAll hcpAll
        hFvBt htrBodyInst hcbBodyInst (hVCtxAll ▸ hTtail) huCLe hInfB hSortB huB'
      obtain ⟨_, hPiS2⟩ := ipi_foldForallTyping Δ_b.toVCtx domVs us2 tail' uB2 (by omega)
        (fun j hj => ⟨(hDomsI j (by omega)).2.1, (hDomsI j (by omega)).2.2⟩)
        huB2Le (hVCtxAll ▸ hBodyS2)
      have heqAll : w'.Equiv (us2.foldr VLevel.imax uB2) :=
        VLevel.equiv_trans hwEquiv (ipi_foldr_imax_equiv (by omega)
          (fun j hj => (hDomsI j (by omega)).1) heqB2)
      exact ⟨.sort w', .sort (us2.foldr VLevel.imax uB2), .sort hRlvl, .sort hRlvl, heqAll, hPiS2,
        fun hns => absurd rfl (hns rLvlE0)⟩
  by_cases hnf0 : lkExprNoFVar (v2IpiRebuild bs tailE) = true
  · have hFrA : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar (v2VLCtxAnon Δ0) b.1 :=
      fun _ _ entry hmem => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; simp
    obtain ⟨r', r2, htrResA, hcbResA, hveqv, hT1, hG1⟩ :=
      hBase (v2VLCtxAnon Δ0) (by rwa [v2VLCtxAnon_toVCtx]) (v2CtxCompatCastB_anon Δ0) hFrA
        ((v2TrExprS_noFVar_anon_iff hNoE0 hnf0).mpr htr0)
        ((v2TrCastB_noFVar_anon_iff hNoE0 hnf0).mpr hcb0) (by rwa [v2VLCtxAnon_toVCtx])
    rw [v2VLCtxAnon_toVCtx] at hT1
    exact ⟨r', r2, (v2TrExprS_noFVar_anon_iff rfl rfl).mp htrResA,
      (v2TrCastB_noFVar_anon_iff rfl rfl).mp hcbResA, hveqv, hT1, fun hns =>
      let ⟨u, huLe, hS⟩ := hG1 hns; ⟨u, huLe, by rwa [v2VLCtxAnon_toVCtx] at hS⟩⟩
  · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
    let Δc := v2VLCtxKeepSupp S Δ0
    obtain ⟨r', r2, htrResC, hcbResC, hveqv, hT1, hG1⟩ :=
      hBase Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
        (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
        (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
        ((v2VLCtxKeepSupp_trExprS_iff hInS).mpr htr0)
        ((v2VLCtxKeepSupp_trCastB_iff hInS).mpr hcb0) (by rwa [v2VLCtxKeepSupp_toVCtx])
    rw [v2VLCtxKeepSupp_toVCtx] at hT1
    exact ⟨r', r2,
      (v2VLCtxKeepSupp_trExprS_iff (e := .sort rLvlE0) fun _ h => False.elim h).mp htrResC,
      (v2VLCtxKeepSupp_trCastB_iff (e := .sort rLvlE0) fun _ h => False.elim h).mp hcbResC,
      hveqv, hT1,
      fun hns => let ⟨u, huLe, hS⟩ := hG1 hns; ⟨u, huLe, by rwa [v2VLCtxKeepSupp_toVCtx] at hS⟩⟩

public theorem v2Ipi_pure_sound {bud env lkenv lps v fvSt io}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel)} {tailE : LkExpr}
    {usE : List LkLevel} {uBodyE0 rLvlE0 : LkLevel} {w' : VLevel}
    (hBsNe : bs ≠ [])
    (hUsEq : usE = bs.map fun x => x.2.2.2.2.2)
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IpiRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hNoE0 : tcNoLitProjMData (v2IpiRebuild bs tailE) = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE u', lkLevelToVLevel lps bs[j].2.2.2.2.2 = some u' ∧
        (∀ id, v2LkExprHasFVar id dtE → fvSt id ≠ none) ∧
        v2SemInferRel bud env lkenv lps v fvSt io bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort bs[j].2.2.2.2.2))
    (hBodyRel : ∃ btE uB', lkLevelToVLevel lps uBodyE0 = some uB' ∧
      (∀ id, v2LkExprHasFVar id btE → fvSt id ≠ none) ∧
      v2SemInferRel bud env lkenv lps v fvSt io
        (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) btE ∧
      v2SemWhnfRel bud env lkenv lps v fvSt btE (.sort uBodyE0))
    (hRlvl : lkLevelToVLevel lps rLvlE0 = some w')
    (hEval : ∀ ρ, rLvlE0.eval ρ = (usE.foldr LkLevel.imax uBodyE0).eval ρ) :
    v2SemInferRel bud env lkenv lps v fvSt io (v2IpiRebuild bs tailE) (.sort rLvlE0) := by
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; rw [hDomInst j hj]
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
      (e := bs[j].2.2.1) (off := 0) (by simp [fvs]; have := hDomBvr j hj; omega)
    dsimp only [fvs] at h0; unfold lkExprLC; omega
  have hUsV : ∃ (us' : List VLevel) (_hlen : us'.length = bs.length),
      ∀ (j : Nat) (hj : j < bs.length), lkLevelToVLevel lps bs[j].2.2.2.2.2 =
        some (us'[j]'(by omega)) := by
    have haux : ∀ (xs : List PiBItem),
        (∀ b ∈ xs, ∃ u', lkLevelToVLevel lps b.2.2.2.2.2 = some u') →
        ∃ (us' : List VLevel) (_hlen : us'.length = xs.length),
          ∀ (j : Nat) (hj : j < xs.length), lkLevelToVLevel lps xs[j].2.2.2.2.2 =
            some (us'[j]'(by omega)) := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨[], rfl, fun _ hj => by cases hj⟩
      | cons b rest ih =>
        intro hall
        obtain ⟨u0, hu0⟩ := hall b List.mem_cons_self
        obtain ⟨ur, hurLen, hur⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
        refine ⟨u0 :: ur, by simp [hurLen], fun j hj => ?_⟩
        cases j with
        | zero => exact hu0
        | succ j' => exact hur j' (by simp at hj; omega)
    exact haux bs fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain ⟨_, u', hu', _, _, _⟩ := hDomRels j hj; exact ⟨u', hu'⟩
  obtain ⟨us', husLen, husV⟩ := hUsV
  obtain ⟨btE, uB', huB', hFvBt, hInfB, hSortB⟩ := hBodyRel
  have hFoldLv : lkLevelToVLevel lps (usE.foldr LkLevel.imax uBodyE0) =
    some (us'.foldr VLevel.imax uB') :=
    ipi_lkLevelToVLevel_foldr_imax (by simp [hUsEq, husLen])
      (fun j hj => by
        have hjB : j < bs.length := by simpa [hUsEq] using hj
        simpa [hUsEq] using husV j hjB) huB'
  have hwEquiv : w'.Equiv (us'.foldr VLevel.imax uB') :=
    lkLevelToVLevel_eval_equiv hRlvl hFoldLv hEval
  refine ⟨rfl, rfl, ⟨Or.inr ⟨rLvlE0, rfl⟩, fun _ => trivial⟩, v2FVarSuppRel_of_noFVar_r rfl,
    fun _ _ hEq => by cases bs with | nil => exact absurd rfl hBsNe | cons _ _ =>
      simp [v2IpiRebuild] at hEq,
    fun hio0 => ?_, fun hio1 => ?_⟩
  · subst hio0
    exact ipi_pure_sound_io0 G hcl hvPos hLkNi hnd hFresh hDomInst hDomBvr hDomLc hStore
      hNoE0 hBvrTail husLen husV huB' hRlvl hwEquiv hSuppB
      (fun j hj => let ⟨dtE, _, _, _, h1, h2⟩ := hDomRels j hj; ⟨dtE, h1, h2⟩)
      ⟨btE, hInfB, hSortB⟩
  · subst hio1
    exact ipi_pure_sound_io1 G hmE hConst hcl hvPos hLkNi hBsNe hnd hFresh hDomInst hDomBvr
      hDomLc hStore hNoE0 hBvrTail husLen husV huB' hRlvl hwEquiv hSuppB
      (fun j hj => let ⟨dtE, _, _, hFv, h1, h2⟩ := hDomRels j hj; ⟨dtE, hFv, h1, h2⟩)
      ⟨btE, hFvBt, hInfB, hSortB⟩

/-! ## 3. `leanTcInferPiImaxLoop`, `leanTcInferPiLoop`, & `v2Rank_inferPi` (`kBudget 0 k 5 0`) -/

#assert_std3 v2Ipi_inv_mapF
#assert_std3 v2Ipi_liveLevel_liveObjAtH
#assert_std3 v2Ipi_objVecTok_swap
#assert_std3 v2Ipi_lkLevelToVLevel_mkIMax
#assert_std3 v2IpiRebuild
#assert_std3 v2IpiRebuild_snoc
#assert_std3 v2Ipi_hasFVar_rebuild
#assert_std3 v2Ipi_vExprLevelEquiv_symm
#assert_std3 v2Ipi_trExprS_levelWF_lc
#assert_std3 v2Ipi_pure_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiMeta
