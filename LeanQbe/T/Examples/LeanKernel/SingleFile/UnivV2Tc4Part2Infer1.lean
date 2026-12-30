/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18b: Core Infer/DefEq/EnsureSort/EnsurePi/IsProp Ranks
(`SingleFile/UnivV2Tc4Part2Infer1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves `15` rank-ladder theorems directly from `ih : v2SemCutAt ... Γext fl`:
1. `v2Rank_infer` (`rk = 1`) & `v2Rank_lkInfer` (`rk = 2`)
2. `v2Rank_check` (`rk = 1`) & `v2Rank_lkCheck` (`rk = 2`) — **Top-Level Entry 1 (`lk_tc_check`)!**
3. `v2SemDefEqRel_symm` & `v2SemDefEqRel_to_psetValid`
4. `v2Rank_isDefEq` (`rk = 1`) & `v2Rank_lkIsDefEq` (`rk = 2`) — **Top-Level Entry 4
(`lk_tc_is_def_eq`)!**
5. `v2Rank_ensureSortCore` (`rk = 3`), `v2Rank_ensurePiCore` (`rk = 3`),
   `v2Rank_lkEnsureSortCore` (`rk = 4`), `v2Rank_lkEnsurePiCore` (`rk = 4`),
   `v2Rank_ensureSort` (`rk = 4`), `v2Rank_lkEnsureSort` (`rk = 5`) — **Top-Level Entry 2
   (`lk_tc_ensure_sort`)!**
6. `v2Rank_isProp` (`rk = 5`) & `v2Rank_lkIsProp` (`rk = 6`) — **Top-Level Entry 3
(`lk_tc_is_prop`)!**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1 hiding v2Sem_inv_lctx_save
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2Whnf
open UnivV2Tc4Part2InferMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Infer1 leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem i1_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  intro q hq
  have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
  rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)

private theorem i1_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

private theorem msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun q hq => by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)

private theorem callStep_drop_add1 {cfg Δ fvSt1 fvSt2 dyn1 dyn2 R x H1 H2}
    (h : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 (rcAdd1 R x) H1 H2) :
    v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2 :=
  ⟨h.1, h.2.1, msStep_drop_add1 h.2.2.1, h.2.2.2⟩

private theorem callStep_of_heapExt {cfg Δ fvSt dyn R H1 H2} (h : LkHeapExt H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, msStep_of_heapExt h, rfl, rfl, rfl, rfl, rfl⟩

private theorem callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

public section

/-! ## 1. `lean__tc_infer`, `lk_tc_infer`, `lean__tc_check`, `lk_tc_check` -/

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_infer` (`io = true`). -/
theorem v2Rank_infer {ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' T) ∨
      ∃ uE u', eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ k' < k,
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k' m' ∧
        ∃ tyE, LiveExprIn H' r tyE ∧
          v2SemInferRel bud env cfg.lkenv lps v fvSt' true eE tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_infer" t3 tExpE
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
  have hCallee : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  exact cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hCallee
    (ih.1 hk hm hFv7 hCp he hRe hlc hNo (fun h => by cases h) (fun _ => ⟨hS7, hTy⟩) hQ)

/-- Rank 2 (`kBudget 0 k 2 0`): `lk_tc_infer` wrapper around `v2Rank_infer`. -/
theorem v2Rank_lkInfer {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' T) ∨
      ∃ uE u', eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' true eE tyE) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lk_tc_infer" t2 [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hCallee
    (v2Rank_infer ih hk hm hFv7 hCp hS7 he hRe hlc hNo hTy
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 0#64 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7'
      (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨_, _, _, tyE, htyL, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero htyL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨tyE, htyL, hRel⟩

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_check` (`io = false`, saving/restoring `tc->lparams`). -/
theorem v2Rank_check {ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e lp eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS6 : v2Sort6Bound lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hLvlB : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v eE)
    (hFvIn : ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' false eE tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_check" t4 tExpE
      (cfg.rt, cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
  obtain ⟨R1, hR1, hSet, hRest⟩ := v2Sem_inv_lparams hm hlp hRlp
  obtain ⟨R1', hR1', hR1'Upd⟩ := v2_cell64_roDisj hR1 (v2Sem_to_roDisj hm)
  refine ⟨dyn.lpP, R1', hR1', fun m1 hm1 => ?_⟩
  obtain ⟨hm1R, hD1⟩ := hR1'Upd _ m1 hm1
  have hm1' := hSet m1 hm1R hD1
  have hlpNe : lp ≠ 0#64 := by
    cases lps with
    | nil => rw [hlp]; decide
    | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; exact hc.1
  have hCallee : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hCallee
    (ih.1 hk hm1' hFv7 hCp he hRe hlc hNo (fun _ => ⟨hS6, hlpNe, hLvlB, hFvIn⟩) (fun h =>
      by cases h)
      fun ok r err fvSt' dyn' H' m2 hst hFv7' hm2 hok => ?_)
  dsimp only
  obtain ⟨R2, hR2, hUpd2⟩ := hRest fvSt' dyn' H' (if ok = true then rcAdd1 R r else R) k m2
    hst.2.2.1 hm2
  obtain ⟨R2', hR2', hR2'Upd⟩ := v2_cell64_roDisj hR2 (v2Sem_to_roDisj hm2)
  refine ⟨dyn'.lpP, R2', hR2', fun m3 hm3 => ?_⟩
  obtain ⟨hm3R, hD3⟩ := hR2'Upd _ m3 hm3
  exact hQ ok r err fvSt' { dyn' with lpP := dyn.lpP } H' m3
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, rfl,
     hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩ hFv7'
    (hUpd2 m3 hm3R hD3) (fun h => let ⟨_, _, _, tyE, htyL, hRel⟩ := hok h; ⟨tyE, htyL, hRel⟩)

/-- Rank 2 (`kBudget 0 k 2 0`): `lk_tc_check` wrapper around `v2Rank_check` (**Entry 1**)! -/
theorem v2Rank_lkCheck {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e lp eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS6 : v2Sort6Bound lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hLvlB : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v eE)
    (hFvIn : ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' false eE tyE) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lk_tc_check" t3 [i64]
      (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcCheckSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hCallee
    (v2Rank_check ih hk hm hFv7 hCp hS6 he hRe hlp hRlp hlc hNo hLvlB hFvIn
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 0#64 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7'
      (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨tyE, htyL, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero htyL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨tyE, htyL, hRel⟩

/-! ## 2. `v2SemDefEqRel` PSet Bridges, `lean__tc_is_def_eq`, & `lk_tc_is_def_eq` -/

/-- Symmetry of `v2SemDefEqRel` (2-line direct symmetry from the two-sided `At / As` clause!). -/
theorem v2SemDefEqRel_symm {bud env lkenv lps v fvSt tE sE}
    (h : v2SemDefEqRel bud env lkenv lps v fvSt tE sE) :
    v2SemDefEqRel bud env lkenv lps v fvSt sE tE := by
  refine ⟨fun u1 u2 v1 v2 hs ht hu1 hu2 => VLevel.equiv_symm (h.1 u2 u1 v2 v1 ht hs hu2 hu1),
    fun Δ s' t' hwf hcp htrS htrT hcbS hcbT As At hS hT => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 Δ t' s' hwf (fun hor => hcp hor.symm) htrT htrS hcbT hcbS At As hT hS
  exact ⟨.symm h2, .symm h1⟩

/-- Convert `v2SemDefEqRel` directly into `v2Sem_psetEntryValid` for `s0` (`.defEq`). -/
theorem v2SemDefEqRel_to_psetValid {bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt tE sE}
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hFrT : UnivV2TcTriadCloseInv.lkExprFVarsGenFresh pfx ngIdx tE)
    (hFrS : UnivV2TcTriadCloseInv.lkExprFVarsGenFresh pfx ngIdx sE)
    (hRel : v2SemDefEqRel bud env lkenv lps v fvSt tE sE) :
    v2Sem_psetEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt .defEq tE sE :=
  ⟨hFrT, hFrS, v2Tc4_noMData_of_noLitProjMData hNoT, v2Tc4_noMData_of_noLitProjMData hNoS,
   hRel.1,
   fun hnfT hnfS Δ a' b' hwf htrA htrB hcbA hcbB =>
     hRel.2 Δ a' b' hwf (fun hor => hor.elim (fun h => by rw [hnfT] at h; cases h)
       (fun h => by rw [hnfS] at h; cases h)) htrA htrB hcbA hcbB,
   fun _ => Or.inr fun Δ a' b' hwf hcp htrA htrB hcbA hcbB =>
     hRel.2 Δ a' b' hwf (fun _ => hcp) htrA htrB hcbA hcbB⟩

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_is_def_eq`
(calls `is_def_eq_core` + inserts into `s0`). -/
theorem v2Rank_isDefEq {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2DefEqSortOk lps v tE sE)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfg.R_env R H t)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hTy : v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqSpec]
  have hCallee : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hCallee
    (ih.2.2 hk hm hFv7 hCp hS7 ht hRt hs hRs hlcT hlcS hNoT hNoS hTy
      fun ok eq err fvSt' dyn' H1 m1 hst1 hFv7' hm1 hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    exact hQ false false err fvSt' dyn' H1 m1 hst1 hFv7' hm1 fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQ true false 0#32 fvSt' dyn' H1 m1 hst1 hFv7' hm1 fun _ h => by cases h
    · simp only [↓reduceIte]
      have hRel := hok rfl rfl
      have hRelSym := v2SemDefEqRel_symm hRel
      dsimp only [mTcStPool, cCall1]
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm1
      refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
      have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRt ht
      have hs1 : LiveExprIn H1 s sE := liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRs hs
      have hFrPair : ∀ {pfx ngIdx},
          UnivV2Tc4DischargeInv.v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt' →
          UnivV2TcTriadCloseInv.lkExprFVarsGenFresh pfx ngIdx tE ∧
          UnivV2TcTriadCloseInv.lkExprFVarsGenFresh pfx ngIdx sE := by
        intro pfx ngIdx hwfSt
        rcases hTy with ⟨t', s', _, _, _, _, htrT, htrS, _, _, _, _, _, _, _, _⟩ |
          ⟨t', s', _, _, htrT, htrS, _, _, _, _⟩ | ⟨u1, u2, _, _, rfl, rfl, _, _⟩
        · exact ⟨(v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm1) hNoT htrT).1,
            (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm1) hNoS htrS).1⟩
        · exact ⟨(v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm1) hNoT htrT).1,
            (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm1) hNoS htrS).1⟩
        · exact ⟨trivial, trivial⟩
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_pset_insert" t5 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_psetInsert_ok (slot := .defEq) hm1 extMono ht1 hs1
          (fun _ hwfSt => v2SemDefEqRel_to_psetValid hNoT hNoS (hFrPair hwfSt).1 (hFrPair hwfSt).2
            hRel)
          (fun _ hwfSt => v2SemDefEqRel_to_psetValid hNoS hNoT (hFrPair hwfSt).2 (hFrPair hwfSt).1
            hRelSym)
          fun ins H2 m2 hst2 hm2 hD2 => ?_)
      dsimp only; have hm2' := hm2 hD2
      have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst1
        (callStep_of_msStep hst2)
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm2' fun ec H3 m3 dyn3 hext3 hdy3 hm3
          =>
          hQ false false ec fvSt' dyn3 H3 m3
            ⟨hst02.1, hst02.2.1,
             msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst02.2.2.1
               (msStep_of_heapExt hext3),
             hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
             hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
             hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv7' hm3 fun h => by cases h
      · rw [ite_eq_right hi2]
        exact hQ true true 0#32 fvSt' dyn' H2 m2 hst02 hFv7' hm2' fun _ _ => hRel

/-- Rank 2 (`kBudget 0 k 2 0`): `lk_tc_is_def_eq` wrapper (**Entry 4**)! -/
theorem v2Rank_lkIsDefEq {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2DefEqSortOk lps v tE sE)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfg.R_env R H t)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hTy : v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ res fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (res = 1#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqSpec]
  refine v2_cWrapExpB hm ?_
  have hCallee : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hCallee
    (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm hFv7 hCp hS7 ht hRt hs hRs
      hlcT hlcS hNoT hNoS hTy fun ok eq err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 2#32 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7' hm2 fun h => absurd h (by decide)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases eq
    · exact hQ 0#32 fvSt' dyn' H' m' hst hFv7' hm' fun h => absurd h (by decide)
    · exact hQ 1#32 fvSt' dyn' H' m' hst hFv7' hm' fun _ => hok rfl rfl

/-! ## 3. `ensure_sort_core`, `ensure_pi_core`, `ensure_sort`, & `is_prop` Ranks -/

/-- Rank 3 (`kBudget 0 k 3 0`): `lean__tc_ensure_sort_core` (handles top-boundary `Sort 9` via
fast `tag = 3` path before calling `v2Rank_whnf`!). -/
theorem v2Rank_ensureSortCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s)
    (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hNonSortTy : (∀ uE, eE ≠ .sort uE) →
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' A_ty)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ uE, LiveExprIn H' r (.sort uE) ∧
        (∀ u0E, eE = .sort u0E → uE = u0E) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (cfg.rt, cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 3 0 = (kBudget 0 k 3 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec, cTag, cInc]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm he
      fun t h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hAll => ?_)
  dsimp only; intro _
  by_cases ht3 : t = 3#32
  · rw [ite_eq_left ht3]
    obtain ⟨uE, rfl⟩ := h3 ht3
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_inc_ok hm extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
    exact hQ true e 0#32 fvSt dyn H1 m1 (callStep_of_heapExt hext1) hFv7 (hm1 hD1) fun _ =>
      ⟨uE, liveExprIn_mono hext1.1 he, fun _ h => by cases h; rfl, v2SemWhnfRel_refl rfl rfl⟩
  · rw [ite_eq_right ht3]
    have hNotSort : ∀ uE, eE ≠ .sort uE := fun uE hEq => by
      subst hEq
      rcases hAll with hTag | ⟨_, _, _, _, _, hL⟩
      · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
        · obtain ⟨_, hc⟩ := h0 h; cases hc
        · exact ht3 h
        · obtain ⟨_, hc⟩ := h2 h; cases hc
        · obtain ⟨_, _, _, _, hc⟩ := h7 h; cases hc
        · obtain ⟨_, _, hc⟩ := h4 h; cases hc
        · obtain ⟨_, _, _, _, hc⟩ := h6 h; cases hc
        · obtain ⟨_, hc⟩ := h9 h; cases hc
        · obtain ⟨_, _, hc⟩ := h10 h; cases hc
        · obtain ⟨_, hc⟩ := h1 h; cases hc
        · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
        · obtain ⟨_, _, hc⟩ := h5 h; cases hc
      · cases hL
    obtain ⟨e', A_ty, htr, hcb, hT⟩ := hNonSortTy hNotSort
    have hWhnfMem : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hWhnfMem
      (v2Rank_whnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
        extFramed ih hk hm hFv7 hCp hS7 he hRe
        hlc hNo (Or.inl ⟨e', A_ty, htr, hcb, hT⟩) fun ok nw err fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok
          => ?_)
    dsimp only
    cases ok
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
      exact hQ false 0#64 err fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm1
      obtain ⟨nwE, hnwL, hnwRel⟩ := hok rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm1 hnwL fun tag2 _ _ _ h3' _ _ _ _
          _ _ _ _ _ => ?_)
      dsimp only; intro _
      by_cases ht3' : tag2 = 3#32
      · rw [ite_eq_left ht3']
        obtain ⟨uE, rfl⟩ := h3' ht3'
        exact hQ true nw 0#32 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun _ =>
          ⟨uE, hnwL, fun u0E hEq => absurd hEq (hNotSort u0E), hnwRel⟩
      · rw [ite_eq_right ht3']
        have hsLive1 : LkLiveObjAtH H1 s := by
          rcases hRs with rfl | hRs'
          · exact Or.inl rfl
          · exact UnivTcDefEqDeltaWpBase.lkLiveObjAtH_mono_on hst1.2.2.1 hRs' hsLive
        refine v2_mTcFail (extInv := extInv) hClean extMono hm1 (by decide) hsLive1 (Or.inl rfl)
          (Or.inl rfl)
          fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
          (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
        have hst13 := msStep_trans (v2Sem_to_noDangling hm1)
          (fun q hq => i1_live_full hm1 q
            (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
          (msStep_of_heapExt hext2) hst3
        exact hQ false 0#64 ec fvSt1 dyn2 H3 m3
          ⟨hst1.1, hst1.2.1,
           msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst1.2.2.1 hst13,
           hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
           hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
           hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩ hFv1 (hm3 hD3) fun h => by cases h

/-- Rank 3 (`kBudget 0 k 3 0`): `lean__tc_ensure_pi_core`. -/
theorem v2Rank_ensurePiCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE e' A_ty m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ nm dE bE bi, LiveExprIn H' r (.forallE nm dE bE bi) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.forallE nm dE bE bi)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (cfg.rt, cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 3 0 = (kBudget 0 k 3 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsurePiCoreSpec, cTag, cInc]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm he fun t _ _ _ _ _ _ _ h7 _ _ _ _ _
      => ?_)
  dsimp only; intro _
  by_cases ht7 : t = 7#32
  · rw [ite_eq_left ht7]
    obtain ⟨nm, dE, bE, bi, rfl⟩ := h7 ht7
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_inc_ok hm extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
    exact hQ true e 0#32 fvSt dyn H1 m1 (callStep_of_heapExt hext1) hFv7 (hm1 hD1) fun _ =>
      ⟨nm, dE, bE, bi, liveExprIn_mono hext1.1 he, v2SemWhnfRel_refl hNo hlc⟩
  · rw [ite_eq_right ht7]
    have hWhnfMem : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hWhnfMem
      (v2Rank_whnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
        extFramed ih hk hm hFv7 hCp (v2Sort7OrBareSort_of_sort7 hS7) he hRe
        hlc hNo (Or.inl ⟨e', A_ty, htr, hcb, hT⟩) fun ok nw err fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok
          => ?_)
    dsimp only
    cases ok
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
      exact hQ false 0#64 err fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm1
      obtain ⟨nwE, hnwL, hnwRel⟩ := hok rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm1 hnwL fun tag2 _ _ _ _ _ _ _ h7'
          _ _ _ _ _ => ?_)
      dsimp only; intro _
      by_cases ht7' : tag2 = 7#32
      · rw [ite_eq_left ht7']
        obtain ⟨nm, dE, bE, bi, rfl⟩ := h7' ht7'
        exact hQ true nw 0#32 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun _ => ⟨nm, dE, bE, bi, hnwL, hnwRel⟩
      · rw [ite_eq_right ht7']
        have hsLive1 : LkLiveObjAtH H1 s := by
          rcases hRs with rfl | hRs'
          · exact Or.inl rfl
          · exact UnivTcDefEqDeltaWpBase.lkLiveObjAtH_mono_on hst1.2.2.1 hRs' hsLive
        refine v2_mTcFail (extInv := extInv) hClean extMono hm1 (by decide) hsLive1 (Or.inl rfl)
          (Or.inl rfl)
          fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
          (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
        have hst13 := msStep_trans (v2Sem_to_noDangling hm1)
          (fun q hq => i1_live_full hm1 q
            (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
          (msStep_of_heapExt hext2) hst3
        exact hQ false 0#64 ec fvSt1 dyn2 H3 m3
          ⟨hst1.1, hst1.2.1,
           msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst1.2.2.1 hst13,
           hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
           hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
           hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩ hFv1 (hm3 hD3) fun h => by cases h

/-- Rank 4 (`kBudget 0 k 4 0`): `lk_tc_ensure_sort_core`. -/
theorem v2Rank_lkEnsureSortCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hNonSortTy : (∀ uE, eE ≠ .sort uE) →
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' A_ty)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.sort uE)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 4 0) "lk_tc_ensure_sort_core" t3 [i64]
      (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortCoreSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hCallee
    (v2Rank_ensureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm hFv7 hCp hS7 he hRe hsLive hRs hlc hNo hNonSortTy
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 0#64 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7'
      (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨uE, hrL, _, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero hrL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨uE, hrL, hRel⟩

/-- Rank 4 (`kBudget 0 k 4 0`): `lk_tc_ensure_pi_core`. -/
theorem v2Rank_lkEnsurePiCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE e' A_ty m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ nm dE bE bi, LiveExprIn H' r (.forallE nm dE bE bi) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.forallE nm dE bE bi)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 4 0) "lk_tc_ensure_pi_core" t3 [i64]
      (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsurePiCoreSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hCallee
    (v2Rank_ensurePiCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm hFv7 hCp hS7 he hRe hsLive hRs hlc hNo htr hcb hT
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 0#64 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7'
      (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨nm, dE, bE, bi, hrL, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero hrL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm') fun _ =>
      ⟨nm, dE, bE, bi, hrL, hRel⟩

/-- Rank 4 (`kBudget 0 k 4 0`): `lean__tc_ensure_sort`. -/
theorem v2Rank_ensureSort {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hNonSortTy : (∀ uE, eE ≠ .sort uE) →
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' A_ty)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ uE, LiveExprIn H' r (.sort uE) ∧
        (∀ u0E, eE = .sort u0E → uE = u0E) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (cfg.rt, cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
  have hCallee : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  exact cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hCallee
    (v2Rank_ensureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm hFv7 hCp hS7 he hRe hsLive hRs hlc hNo hNonSortTy hQ)

/-- Rank 5 (`kBudget 0 k 5 0`): `lk_tc_ensure_sort` (**Entry 2**)! -/
theorem v2Rank_lkEnsureSort {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e s eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsLive : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hNonSortTy : (∀ uE, eE ≠ .sort uE) →
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' A_ty)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE) ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE (.sort uE)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lk_tc_ensure_sort" t3 [i64]
      (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 4 0) (by simp [kBudget]) hCallee
    (v2Rank_ensureSort (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm hFv7 hCp hS7 he hRe hsLive hRs hlc hNo hNonSortTy
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 0#64 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7'
      (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨uE, hrL, _, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero hrL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨uE, hrL, hRel⟩

private theorem i1_lkLevelsToVLevels_wf {lps : List LkName} :
    ∀ {us : List LkLevel} {us' : List VLevel},
      lkLevelsToVLevels lps us = some us' → ∀ l ∈ us', l.WF lps.length
  | [], _, h => by simp [lkLevelsToVLevels] at h; subst h; intro _ hm; cases hm
  | u :: rest, _, h => by
    simp only [lkLevelsToVLevels] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      rw [hu] at h; cases hr : lkLevelsToVLevels lps rest with
      | none => rw [hr] at h; cases h
      | some rs' =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        intro l hl; rcases List.mem_cons.mp hl with rfl | htl
        · exact lkLevelToVLevel_wf hu
        · exact i1_lkLevelsToVLevels_wf hr l htl

private theorem i1_trExprS_levelWF {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ p ∈ esMid, p.1 = none ∧
        match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      (∀ id v0, vLCtxLookupFVar esTail id = some v0 → v0.LevelWF lps.length) →
      e.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData e = true →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ e e' → e'.LevelWF lps.length := by
  intro esMid esTail e e' hMid hFv hBvr hNo htr
  generalize hΔeq : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htr
  induction htr generalizing esMid with
  | @bvar _ i _ hlu =>
    subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
    have hlt : i < esMid.length := by omega
    have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
        (∀ p ∈ xs, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
        j < xs.length → vLCtxLookupBVar (xs ++ esTail) j = some r → r.LevelWF lps.length := by
      intro xs; induction xs with
      | nil => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | cons hd tl ih =>
        intro j r hxs hj h1
        have hhd := hxs hd List.mem_cons_self
        have htl := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
        rcases hd with ⟨_, d⟩; cases d with
        | vlam _ =>
          cases j with
          | zero =>
            simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h1
            subst h1; trivial
          | succ j' =>
            simp only [List.cons_append, vLCtxLookupBVar] at h1
            cases h2 : vLCtxLookupBVar (tl ++ esTail) j' with
            | none => rw [h2] at h1; cases h1
            | some r1 =>
              rw [h2] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
              exact VExpr.levelWF_liftN (ih j' r1 htl (Nat.lt_of_succ_lt_succ hj) h2)
        | vlet _ _ =>
          cases j with
          | zero =>
            simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h1
            subst h1; exact hhd
          | succ j' => exact ih j' r htl (Nat.lt_of_succ_lt_succ hj) h1
    exact go esMid i _ (fun p hp => (hMid p hp).2) hlt hlu
  | @fvar _ id _ hlu =>
    subst hΔeq
    rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid esTail
      (fun p hp => (hMid p hp).1)] at hlu
    cases h0 : vLCtxLookupFVar esTail id with
    | none => rw [h0] at hlu; cases hlu
    | some v0 =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      exact VExpr.levelWF_liftN (hFv id v0 h0)
  | sort hu => exact lkLevelToVLevel_wf hu
  | const hus => exact i1_lkLevelsToVLevels_wf hus
  | app _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ih1 hMid hBvr.1 hNo.1 hΔeq, ih2 hMid hBvr.2 hNo.2 hΔeq⟩
  | @lam _ _ _ _ _ d' _ _ _ ih1 ih2 | @forallE _ _ _ _ _ d' _ _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ih1 hMid hBvr.1 hNo.1 hΔeq,
      ih2 (esMid := (none, .vlam d') :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, trivial⟩) (hMid p))
        (by simp; omega) hNo.2 (by rw [← hΔeq]; rfl)⟩
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ _ _ _ _ ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hValWf := ih2 hMid hBvr.1.2 hNo.1.2 hΔeq
    exact ih3 (esMid := (none, .vlet ty' val') :: esMid)
      (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, hValWf⟩) (hMid p))
      (by simp; omega) hNo.2 (by rw [← hΔeq]; rfl)
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

private theorem i1_vExprLevelEquiv_symm :
    ∀ {e1 e2 : VExpr}, vExprLevelEquiv e1 e2 → vExprLevelEquiv e2 e1
  | .bvar _, .bvar _, h => h.symm
  | .sort _, .sort _, h => VLevel.equiv_symm h
  | .const _ _, .const _ _, ⟨hc, hl⟩ => ⟨hc.symm, VLevel.listEquiv_symm hl⟩
  | .app _ _, .app _ _, ⟨h1, h2⟩ => ⟨i1_vExprLevelEquiv_symm h1, i1_vExprLevelEquiv_symm h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ => ⟨i1_vExprLevelEquiv_symm h1, i1_vExprLevelEquiv_symm h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨i1_vExprLevelEquiv_symm h1, i1_vExprLevelEquiv_symm h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .forallE _ _, h | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h | .const _ _, .bvar _, h | .const _ _, .sort _,
    h
  | .const _ _, .app _ _, h | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h
  | .app _ _, .bvar _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h | .app _ _, .lam _ _, h
  | .app _ _, .forallE _ _, h | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _,
    h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h | .forallE _ _, .bvar _, h
  | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h
  | .forallE _ _, .lam _ _, h => False.elim h

/-- Rank 5 (`kBudget 0 k 5 0`): `lean__tc_is_prop` (`lk_tc_infer` + `ensure_sort` +
`lk_level_normalizes_to_zero`). -/
theorem v2Rank_isProp {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' w, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' (.sort w)) ∨
      ∃ u0 u0', eE = .sort u0 ∧ lkLevelToVLevel lps u0 = some u0')
    (hQ : ∀ ok isP err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → isP = true → ∃ e', TrExprS env cfg.lkenv lps Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' (.sort .zero)) →
      Q (ok, isP, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_is_prop" t3 tExpB
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec, cCall1]
  have hInfMem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
    (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm hFv7 hCp hS7 he hRe hlc hNo
      (hTy.imp (fun ⟨e', w, htr, hcb, hT⟩ => ⟨e', .sort w, htr, hcb, hT⟩) id)
      fun raw fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hraw => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
    (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
      hQ false false ec fvSt1 dyn2 H2 m2
        ⟨hst1.1, hst1.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst1.2.2.1 hst2,
         hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩ hFv1 hm2 fun h => by cases h)
    (fun hrawNe hm1Ok => ?_)
  obtain ⟨tyE, htyL, hInfRel⟩ := hraw hrawNe
  have ⟨hwfC, _⟩ := i1_wf_parts hm1Ok
  have hcp1 := v2CtxCompatCastB_of_callStep hst1 hCp
  have hNonSortTy : (∀ uE, tyE ≠ .sort uE) →
      ∃ r0' A_r, TrExprS env cfg.lkenv lps Δ tyE r0' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tyE r0' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx r0' A_r := fun hNotS => by
    rcases hTy with ⟨e', w, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
    · obtain ⟨r', r2, htrR, hcbR, hveqv, _, hGood⟩ :=
        hInfRel.2.2.2.2.2.2 rfl Δ e' (.sort w) hwfC (fun _ => hcp1) htr hcb hT
      have hr'Wf : r'.LevelWF lps.length := by
        refine i1_trExprS_levelWF (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h)
          (fun id v0 hlu => ?_) (by simpa [lkExprLC] using hInfRel.2.1) hInfRel.1
          (by cases Δ; exact htrR)
        have hne := v2Tc4_lookupFVar_in_store hm1Ok id (by rw [VLCtx.lookupFVar, hlu]; simp)
        cases hfv : fvSt1 id with
        | none => exact absurd hfv hne
        | some d =>
          have hc := hcp1.1 id d v0 hfv (by rw [VLCtx.lookupFVar, hlu])
          cases d with
          | cdecl _ =>
            obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
          | ldecl _ _ =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
      obtain ⟨u, _, hr2S⟩ := hGood hNotS
      have hdeqR2R := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
        (i1_vExprLevelEquiv_symm hveqv) hr'Wf hr2S
      exact ⟨r', .sort u, htrR, hcbR, .trans (.symm hdeqR2R) hdeqR2R⟩
    · exact absurd (hInfRel.2.2.2.2.1 rfl u0 hEqS) (hNotS (.succ u0))
  have hEsMem : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 4 0) (by simp [kBudget]) hEsMem
    (v2Rank_ensureSort (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm1Ok hFv1 hcp1 hInfRel.2.2.1.1
      htyL reach_add1_root (liveExprIn_liveObjAtH htyL) (Or.inr reach_add1_root)
      hInfRel.2.1 hInfRel.1 hNonSortTy fun okS s errS fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokS => ?_)
  dsimp only
  have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst1
    (callStep_drop_add1 hst2)
  cases okS
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm2
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
    exact hQ false false errS fvSt2 dyn2 H3 m3
      (v2SemCallStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst02 (callStep_of_msStep
        hst3))
      hFv2 (hm3 hD3) fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm2
    obtain ⟨uE, hsL, hsEqSort, hsRel⟩ := hokS rfl
    dsimp only [cGet, cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 hsL reach_add1_root
        (Or.inl ⟨rfl, uE, rfl⟩) fun u _ hS0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have huL := hS0 uE rfl rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_level_normalizes_to_zero" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_normZero_ok hm2 huL fun z m3 hm3 hz0 hD3 => ?_)
    dsimp only; have hm3' := hm3 hD3
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3' fun ec H4 m4 dyn4 hext4 hdy4 hm4
        => ?_
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hm5' := hm5 hD5
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
        (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
      have hst26 := msStep_trans (v2Sem_to_noDangling hm3')
        (fun q hq => i1_live_full hm3' q
          (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
        (msStep_of_heapExt hext4)
        (msStep_trans (v2Sem_to_noDangling hm4)
          (fun q hq => i1_live_full hm4 q
            (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
          (msStep_drop_add1 hst5) hst6)
      exact hQ false false ec fvSt2 dyn4 H6 m6
        ⟨hst02.1, hst02.2.1,
         msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst02.2.2.1 hst26,
         hdy4.1.trans hst02.2.2.2.1, hdy4.2.1.trans hst02.2.2.2.2.1,
         hdy4.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
         hdy4.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv2 (hm6 hD6) fun h => by cases h
    · rw [ite_eq_right hz2]
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
        (v2Sem_dec_ok (extInv := extInv) hm3' extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
        (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hst25 := msStep_trans (v2Sem_to_noDangling hm3')
        (fun q hq => i1_live_full hm3' q
          (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
        (msStep_drop_add1 hst4) hst5
      refine hQ true (decide (z ≠ 0#32)) 0#32 fvSt2 dyn2 H5 m5
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm) hst02
          (callStep_of_msStep hst25)) hFv2 (hm5 hD5) fun _ hZ => ?_
      have hzNe0 : z ≠ 0#32 := of_decide_eq_true hZ
      rcases hTy with ⟨e', w, htr, hcb, hT⟩ | ⟨u0, u0', hEqS, hu0'⟩
      · have hcp2 := v2CtxCompatCastB_of_callStep hst02 hCp
        obtain ⟨r', r2, htrR, hcbR, hveqv, heR2, hGood⟩ :=
          hInfRel.2.2.2.2.2.2 rfl Δ e' (.sort w) hwfC (fun _ => hcp1) htr hcb hT
        by_cases hTyS : ∃ u0, tyE = .sort u0
        · obtain ⟨u0, hEqTy⟩ := hTyS
          have huEq : uE = u0 := hsEqSort u0 hEqTy
          rw [hEqTy] at htrR; cases htrR with
          | @sort _ _ u' hu' =>
            have hZero : u'.IsZero := hz0 hz2 hzNe0 u' (huEq ▸ hu')
            cases r2 with
            | sort l1 =>
              have hEquiv1 : u'.Equiv l1 := hveqv
              have hL1Zero : l1.Equiv .zero := fun v0 => by
                simp only [VLevel.eval]; rw [← hEquiv1 v0]; exact hZero v0
              have hwfL1 : l1.WF lps.length :=
                v2Tc4_isDefEqCastB_levelWF_type hwfC heR2
              exact ⟨e', htr, .defeq
                (by change l1.eval v + 1 ≤ 8; have := hL1Zero v; simp [VLevel.eval] at this; omega)
                (.sortDF hwfL1 trivial hL1Zero
                  (by
                    change l1.eval v + 1 ≤ 8; have := hL1Zero v; simp [VLevel.eval] at this; omega))
                heR2⟩
            | _ => exact False.elim hveqv
        · have hNotS : ∀ u0, tyE ≠ .sort u0 := fun u0 h => hTyS ⟨u0, h⟩
          obtain ⟨uS, huLe, hr2S⟩ := hGood hNotS
          have hr'Wf : r'.LevelWF lps.length := by
            refine i1_trExprS_levelWF (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h)
              (fun id v0 hlu => ?_) (by simpa [lkExprLC] using hInfRel.2.1) hInfRel.1
              (by cases Δ; exact htrR)
            have hne := v2Tc4_lookupFVar_in_store hm1Ok id (by rw [VLCtx.lookupFVar, hlu]; simp)
            cases hfv : fvSt1 id with
            | none => exact absurd hfv hne
            | some d =>
              have hc := hcp1.1 id d v0 hfv (by rw [VLCtx.lookupFVar, hlu])
              cases d with
              | cdecl _ =>
                obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
                exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
              | ldecl _ _ =>
                obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
                exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
          have hdeqR2R := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
            (i1_vExprLevelEquiv_symm hveqv) hr'Wf hr2S
          have hr'S := IsDefEqCastB.trans (.symm hdeqR2R) hdeqR2R
          obtain ⟨s', htrS', _, hdeqRS⟩ :=
            hsRel.2.2.2.2.2.2 Δ r' (.sort uS) hwfC (fun _ => hcp2) htrR hcbR hr'S
          cases htrS' with
          | @sort _ _ u' hu' =>
            have hZero : u'.IsZero := hz0 hz2 hzNe0 u' hu'
            have hEquiv0 : u'.Equiv .zero := fun v0 => by simp [VLevel.eval]; exact hZero v0
            have hwfU : u'.WF lps.length := lkLevelToVLevel_wf hu'
            have hS0 : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx (.sort u') (.sort .zero) (.sort (.succ u')) :=
              .sortDF hwfU trivial hEquiv0
                (by change u'.eval v + 1 ≤ 8; have := hEquiv0 v; simp [VLevel.eval] at this; omega)
            have heU' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx e' (.sort u') :=
              .defeq huLe (.trans hdeqR2R hdeqRS) heR2
            exact ⟨e', htr, .defeq
              (by change u'.eval v + 1 ≤ 8; have := hEquiv0 v; simp [VLevel.eval] at this; omega)
              hS0 heU'⟩
      · exfalso
        have hTyEq : tyE = .sort (.succ u0) := hInfRel.2.2.2.2.1 rfl u0 hEqS
        have huEq : uE = .succ u0 := hsEqSort (.succ u0) hTyEq
        have hSucc : lkLevelToVLevel lps (.succ u0) = some (.succ u0') := by
          simp [lkLevelToVLevel, hu0']
        have hZero : (VLevel.succ u0').IsZero := hz0 hz2 hzNe0 (.succ u0') (huEq ▸ hSucc)
        have h0 := hZero v; simp [VLevel.eval] at h0

/-- Rank 6 (`kBudget 0 k 6 0`): `lk_tc_is_prop` (**Entry 3**)! -/
theorem v2Rank_lkIsProp {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' w, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' (.sort w)) ∨
      ∃ u0 u0', eE = .sort u0 ∧ lkLevelToVLevel lps u0 = some u0')
    (hQ : ∀ res fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (res = 1#32 → ∃ e', TrExprS env cfg.lkenv lps Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' (.sort .zero)) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 6 0) "lk_tc_is_prop" t2 [i32]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 6 0 = (kBudget 0 k 6 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsPropSpec]
  refine v2_cWrapExpB hm ?_
  have hCallee : lean__tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 5 0) (by simp [kBudget]) hCallee
    (v2Rank_isProp (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm hFv7 hCp hS7 he hRe hlc hNo hTy
      fun ok isP err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    exact hQ 2#32 fvSt' dyn2 H2 m2
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (i1_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7' hm2 fun h => absurd h (by decide)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases isP
    · exact hQ 0#32 fvSt' dyn' H' m' hst hFv7' hm' fun h => absurd h (by decide)
    · exact hQ 1#32 fvSt' dyn' H' m' hst hFv7' hm' fun _ => hok rfl rfl

end

#assert_std3 v2Rank_infer
#assert_std3 v2Rank_lkInfer
#assert_std3 v2Rank_check
#assert_std3 v2Rank_lkCheck
#assert_std3 v2SemDefEqRel_symm
#assert_std3 v2SemDefEqRel_to_psetValid
#assert_std3 v2Rank_isDefEq
#assert_std3 v2Rank_lkIsDefEq
#assert_std3 v2Rank_ensureSortCore
#assert_std3 v2Rank_ensurePiCore
#assert_std3 v2Rank_lkEnsureSortCore
#assert_std3 v2Rank_lkEnsurePiCore
#assert_std3 v2Rank_ensureSort
#assert_std3 v2Rank_lkEnsureSort
#assert_std3 v2Rank_isProp
#assert_std3 v2Rank_lkIsProp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
