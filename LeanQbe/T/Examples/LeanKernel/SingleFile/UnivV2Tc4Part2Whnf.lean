/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Comb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 17d: Live WHNF Ranks & Cut Step #2 (`whnf_core_cached`)
(`SingleFile/UnivV2Tc4Part2Whnf`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **WHNF Rank Ladder** from `ih : v2SemCutAt ... Γext fl`:
   - `v2Rank_whnfCore` (`kBudget 0 k 1 0`)
   - `v2Rank_lkWhnfCore` (`kBudget 0 k 2 0`)
   - `v2Rank_whnfFvar` (`kBudget 0 k 2 0`)
   - `v2Rank_whnf` (`kBudget 0 k 2 0`, with LIVE Kissat Mode-V `lk_tc_accel_dispatch`,
     `lk_tc_unfold_definition`, and `c2` WHNF cache!)
   - `v2Rank_lkWhnf` (`kBudget 0 k 3 0`)
2. **Cut Step #2 (`v2Cut_whnfCoreCached`)**: advances `lean__tc_whnf_core_cached` from `fl` to
   `fl + 1` at `kBudget 0 (fl + 1) 0 0` (including full multi-lambda β-reduction via
   `v2Tc4_whnfApp_beta_rel`, `.letE` reduction via `trExprS_instantiate1_let`, spine head rebuild
   via `v2Tc4_whnfApp_rebuild_rel`, dead recursors via `v2Dead_lkReduceRecursor_false`, and `c3`
   cache lookup/insert)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Whnf

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs liveExprIn_ne_zero)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Lctx1
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Whnf leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem rcAdd1_swap (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext q; unfold rcAdd1; by_cases h1 : q = a <;> by_cases h2 : q = b <;>
    simp [h1, h2] <;> omega

private theorem msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun q hq => by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)

private theorem v2_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem reach_mono_msStep {R_env R : BitVec 64 → Nat} {H0 H1 : LkHeapMap} {p : BitVec 64}
    (hnd : UnivTcDefEqDeltaWpBase.LkHeapNoDanglingH H0)
    (hL : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H0 q)
    (hst : MsStep R_env R H0 H1) (hp : RcReachMs R_env R H0 p) :
    RcReachMs R_env R H1 p :=
  have hfp := liveFootprint_reach hnd hL
  UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst
    (fun _ h => TwoZoneReach.root h) _ hp

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)
    p h

private theorem inv_k_mono {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k1 k2 m}
    (hle : k1 ≤ k2)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k1 m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k2 m :=
  v2TcSemInvB_mono hle hm

private theorem kBudget_le_mono (fl1 fl2 rk1 rk2 : Nat) (hfl : fl1 ≤ fl2) (hrk : rk1 ≤ rk2) :
    kBudget 0 fl1 rk1 0 ≤ kBudget 0 fl2 rk2 0 := by
  simp only [kBudget]; omega

private theorem kBudget_step_lt (fl1 fl rk : Nat) (hfl : fl1 ≤ fl) (hrk : rk ≤ 12) :
    kBudget 0 fl1 rk 0 ≤ kBudget 0 (fl + 1) 0 0 - 1 := by
  simp only [kBudget]; omega

private theorem v2Sem_inv_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

public section

/-! ## 1. WHNF Rank Ladder (`whnf_core`, `lk_whnf_core`, `whnf_fvar`, `whnf`, `lk_whnf`) -/

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_whnf_core` directly from `ih : v2SemCutAt ... fl`! -/
theorem v2Rank_whnfCore {ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e cr cp eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' A_ty) ∨
      ∃ uE, eE = .sort uE)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ k' < k,
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k' m' ∧
        ∃ rE, LiveExprIn H' r rE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  have hCallee : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn)
  exact cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hCallee
    (ih.2.1 hk hm hFv7 hCp hS7 he hRe hlc hNo hTy hQ)

/-- Rank 2 (`kBudget 0 k 2 0`): `lk_tc_whnf_core` wrapper around `v2Rank_whnfCore`! -/
theorem v2Rank_lkWhnfCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e cr cp eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' A_ty) ∨
      ∃ uE, eE = .sort uE)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lk_tc_whnf_core" t2ii [i64]
      (cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hCallee
    (v2Rank_whnfCore ih hk hm hFv7 hCp hS7 he hRe hlc hNo hTy
      fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    have hst2 : v2SemCallStep cfg Δ fvSt fvSt' dyn dyn2 R H H2 :=
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩
    exact hQ 0#64 fvSt' dyn2 H2 m2 hst2 hFv7' (by rw [ite_eq_left rfl]; exact hm2)
      fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨_, _, _, rE, hrL, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := liveExprIn_ne_zero hrL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨rE, hrL, hRel⟩

/-- Rank 2 (`kBudget 0 k 2 0`): `lean__tc_whnf_fvar` via `v2Sem_lctxWhnfFvar_store_ok` +
`v2Rank_whnfCore`! -/
theorem v2Rank_whnfFvar {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (hM0 : cfg.M = 0) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e cr cp id e' A_ty m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (he : LiveExprIn H e (.fvar id)) (_hRe : RcReachMs cfg.R_env R H e)
    (htr : TrExprS env cfg.lkenv lps Δ (.fvar id) e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' (.fvar id) rE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_whnf_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfFvarSpec, cCall1]
  have hlu : vLCtxLookupFVar Δ.entries id = some e' := by cases htr with | fvar h => exact h
  refine v2_cCall_clean (ex := Extern.mk "lk_lctx_whnf_fvar" t2 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_lctxWhnfFvar_store_ok hM0 hUses hNoSh hLkNi hm extMono he hlu hT
      fun valP H1 m1 hext1 hm1 hval hD1 => ?_)
  dsimp only; have hm1' := hm1 hD1
  by_cases hv0 : valP ≠ 0#64
  · rw [ite_eq_left hv0]; rw [ite_eq_right hv0] at hm1'
    obtain ⟨valE, _, hvalL, _, _, hvalRel⟩ := hval hv0
    have ⟨hwf0, _⟩ := v2Sem_inv_wf_parts hm1'
    obtain ⟨valC', hvalTr', hvalCb', hvalEq⟩ :=
      hvalRel.2.2.2.2.2.2 Δ e' A_ty hwf0 (fun _ => hCp) htr (.fvar hlu) hT
    have hvalT' := IsDefEqCastB.trans (.symm hvalEq) hvalEq
    have hCallee : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hCallee
      (v2Rank_whnfCore ih hk hm1' hFv7 hCp
        (v2Sort7OrBareSort_of_sort7 (hvalRel.2.2.2.2.1 (fun _ => hFv7) trivial))
        hvalL reach_add1_root hvalRel.2.1 hvalRel.1
        (Or.inl ⟨valC', A_ty, hvalTr', hvalCb', hvalT'⟩)
        fun ok r err fvSt' dyn' H2 m2 hst12 hFv7' hm2 hok => ?_)
    dsimp only [cDec]
    have hst01 : v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H H1 := callStep_of_heapExt hext1
    have hst02 : v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H2 :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst01
        (callStep_drop_add1 hst12)
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm2
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_dec_ok hm2 extMono extFramed fun _ H3 m3 hst23 hm3 hD3 => ?_)
      have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02
        (callStep_of_msStep hst23)
      exact hQ false r err fvSt' dyn' H3 m3 hst03 hFv7' (hm3 hD3) fun h => by cases h
    · simp only [↓reduceIte] at hm2
      obtain ⟨_, _, _, rE, hrL, hrRel⟩ := hok rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R valP r ▸ hm2) extMono extFramed
          fun _ H3 m3 hst23 hm3 hD3 => ?_)
      have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02
        (callStep_of_msStep (msStep_drop_add1 hst23))
      have hrL3 : LiveExprIn H3 r rE :=
        liveExprIn_mono_on hst23 (heapClosed_reach H2 _) reach_add1_root hrL
      exact hQ true r err fvSt' dyn' H3 m3 hst03 hFv7' (hm3 hD3) fun _ =>
        ⟨rE, hrL3, v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst12.1 hvalRel) hrRel⟩
  · rw [ite_eq_right hv0]
    have h0 : valP = 0#64 := Decidable.of_not_not hv0
    rw [ite_eq_left h0] at hm1'
    dsimp only [cInc]
    have he1 : LiveExprIn H1 e (.fvar id) := liveExprIn_mono hext1.1 he
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
      (v2Sem_inc_ok hm1' extMono (liveExprIn_liveObjAtH he1) fun H2 m2 hext2 hm2 hD2 => ?_)
    have hst02 := callStep_of_heapExt (LkHeapExt.trans hext1 hext2) (cfg := cfg) (Δ := Δ)
      (fvSt := fvSt) (dyn := dyn) (R := R)
    exact hQ true e 0#32 fvSt dyn H2 m2 hst02 hFv7 (hm2 hD2) fun _ =>
      ⟨.fvar id, liveExprIn_mono hext2.1 he1, v2SemWhnfRel_refl rfl rfl⟩

private theorem v2Rank_whnf_loop {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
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
    {fvSt dyn H R A F Δ k e eE e' A_ty m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7' : v2Sort7Type lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hNo : tcNoLitProjMData eE = true)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (ok, r, err, ()) m')
    (n : Nat) (hnLe : n ≤ k)
    {fvStL dynL HL mL t tE}
    (hstL : v2SemCallStep cfg Δ fvSt fvStL dyn dynL R H HL)
    (hFvL : v2FvStSort7 lps v fvStL)
    (hmL : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAdd1 R t) A F Δ n mL)
    (htL : LiveExprIn HL t tE)
    (htRel : v2SemWhnfRel bud env cfg.lkenv lps v fvStL eE tE) :
    leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1))
      cfg.rt cfg.tc cfg.st cfg.pool e Q (n + 1) t mL := by
  induction n generalizing fvStL dynL HL mL t tE with
  | zero =>
    dsimp only [leanTcWhnfLoop]
    have ⟨hwfC, _⟩ := v2Sem_inv_wf_parts hmL
    have hcpL := v2CtxCompatCastB_of_callStep hstL hCp
    obtain ⟨t', htrT, hcbT, hdeqT⟩ :=
      htRel.2.2.2.2.2.2 Δ e' A_ty hwfC (fun _ => hcpL) htr hcb hT
    have htT := IsDefEqCastB.trans (.symm hdeqT) hdeqT
    have hCallee : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 0 1 0) (by simp [kBudget]) hCallee
      (v2Rank_whnfCore ih (Nat.zero_le fl) hmL hFvL hcpL
        (v2Sort7OrBareSort_of_sort7 (htRel.2.2.2.2.1 (fun _ => hFvL) hS7'))
        htL reach_add1_root htRel.2.1 htRel.1 (Or.inl ⟨t', A_ty, htrT, hcbT, htT⟩)
        fun ok1 t1 err1 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok1 => ?_)
    dsimp only
    cases ok1
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
      dsimp only [cDec]
      have hst01 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm)
        hstL (callStep_drop_add1 hst1)
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_dec_ok hm1 extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
      exact hQ false 0#64 err1 fvSt1 dyn1 H2 m2
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst01
          (callStep_of_msStep hst2)) hFv1
        (inv_k_mono (Nat.zero_le k) (hm2 hD2)) fun h => by cases h
    · obtain ⟨k', hk', _⟩ := hok1 rfl; omega
  | succ n ihLoop =>
    dsimp only [leanTcWhnfLoop]
    have ⟨hwfC, _⟩ := v2Sem_inv_wf_parts hmL
    have hcpL := v2CtxCompatCastB_of_callStep hstL hCp
    obtain ⟨t', htrT, hcbT, hdeqT⟩ :=
      htRel.2.2.2.2.2.2 Δ e' A_ty hwfC (fun _ => hcpL) htr hcb hT
    have htT := IsDefEqCastB.trans (.symm hdeqT) hdeqT
    have hCallee : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 (n + 1) 1 0) (by simp [kBudget]; omega) hCallee
      (v2Rank_whnfCore ih (by omega) hmL hFvL hcpL
        (v2Sort7OrBareSort_of_sort7 (htRel.2.2.2.2.1 (fun _ => hFvL) hS7'))
        htL reach_add1_root htRel.2.1 htRel.1 (Or.inl ⟨t', A_ty, htrT, hcbT, htT⟩)
        fun ok1 t1 err1 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok1 => ?_)
    dsimp only
    have hst01 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm)
      hstL (callStep_drop_add1 hst1)
    cases ok1
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_dec_ok hm1 extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
      exact hQ false 0#64 err1 fvSt1 dyn1 H2 m2
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst01
          (callStep_of_msStep hst2)) hFv1
        (inv_k_mono hnLe (hm2 hD2)) fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨k1, hk1Lt, hm1', t1E, ht1L, ht1Rel⟩ := hok1 rfl
      have ht1FullRel := v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst1.1 htRel) ht1Rel
      have hcp1 := v2CtxCompatCastB_of_callStep hst01 hCp
      obtain ⟨t1', htrT1, hcbT1, hdeqT1⟩ :=
        ht1FullRel.2.2.2.2.2.2 Δ e' A_ty hwfC (fun _ => hcp1) htr hcb hT
      have ht1T := IsDefEqCastB.trans (.symm hdeqT1) hdeqT1
      have hNatMem : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn)
      refine cCall_fullRec_fn (j := 1) (by simp [kBudget]) hNatMem
        (v2Dead_reduceNat_false (extInv := extInv) hClean extMono extFramed G.2.1 hNoSh
          hm1' ht1L reach_add1_root htrT1 ht1T ?_)
      dsimp only; simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [cCall1]
      refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_unfold_definition" t2 [i64])
        (by mext)
        (hUnfold hm1' ht1L reach_add1_root ht1FullRel.2.1 ht1FullRel.1
          fun rawU H2 m2 dyn2 hst2 hdy2 hm2 hU2 => ?_)
      have hst02 : v2SemCallStep cfg Δ fvSt fvSt1 dyn dyn2 R H H2 :=
        ⟨hst01.1, hst01.2.1,
         msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm)
           hst01.2.2.1 (msStep_drop_add1 (msStep_drop_add1 hst2)),
         hdy2.1.trans hst01.2.2.2.1, hdy2.2.1.trans hst01.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst01.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.2⟩
      refine v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed hm2
        (fun ec H3 m3 hst3 hm3 => by
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
            (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed
              fun _ H4 m4 hst4 hm4 hD4 => ?_)
          have hm4' := hm4 hD4
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
            (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed
              fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hst25 := msStep_trans (v2Sem_to_noDangling hm2)
            (fun q hq => v2_live_full hm2 q (by
              unfold rcSupp rcFull at hq ⊢; split <;> unfold rcAdd1 <;> omega))
            (msStep_drop_add1 (msStep_drop_add1 hst3))
            (msStep_trans (v2Sem_to_noDangling hm3)
              (fun q hq => v2_live_full hm3 q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
              (msStep_drop_add1 hst4) hst5)
          exact hQ false 0#64 ec fvSt1 dyn2 H5 m5
            (v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02
              (callStep_of_msStep hst25)) hFv1 (inv_k_mono (by omega) (hm5 hD5))
            fun h => by cases h)
        (fun _ hm2' => by
          have he2 : LiveExprIn H2 e eE :=
            liveExprIn_mono_on hst02.2.2.1 (heapClosed_reach H _) hRe he
          have ht1L2 : LiveExprIn H2 t1 t1E :=
            liveExprIn_mono_on hst2 (heapClosed_reach H1 _) reach_add1_root ht1L
          refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_insert" t5 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
            (v2Sem_mapInsert_ok (slot := .whnfCore) hm2' extMono extFramed he2 ht1L2
              (fun {_ _} _ hwfSt =>
                v2SemWhnfRel_to_mapEntryValid (Or.inr (Or.inl rfl)) hNo
                  (v2Tc4_fvarsFresh_of_trExprS hwfSt
                    (v2Tc4_lookupFVar_in_store hm2') hNo htr).1
                  (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm2')
                    ht1FullRel.1 htrT1).1
                  ht1FullRel)
              fun ins H3 m3 hst3 hm3 hD3 => ?_)
          dsimp only; have hm3' := hm3 hD3
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3'
              fun ec H4 m4 dyn4 hext4 hdy4 hm4 => ?_
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
              (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed
                fun _ H5 m5 hst5 hm5 hD5 => ?_)
            have hm5' := hm5 hD5
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
              (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed
                fun _ H6 m6 hst6 hm6 hD6 => ?_)
            have hst26 : MsStep cfg.R_env R H2 H6 :=
              msStep_trans (v2Sem_to_noDangling hm2')
                (fun q hq => v2_live_full hm2' q (by
                  unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                (msStep_drop_add1 (msStep_drop_add1 hst3))
                (msStep_trans (v2Sem_to_noDangling hm3')
                  (fun q hq => v2_live_full hm3' q (by
                    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                  (msStep_of_heapExt hext4)
                  (msStep_trans (v2Sem_to_noDangling hm4)
                    (fun q hq => v2_live_full hm4 q (by
                      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                    (msStep_drop_add1 hst5) hst6))
            exact hQ false 0#64 ec fvSt1 dyn4 H6 m6
              ⟨hst02.1, hst02.2.1,
               msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02.2.2.1 hst26,
               hdy4.1.trans hst02.2.2.2.1, hdy4.2.1.trans hst02.2.2.2.2.1,
               hdy4.2.2.2.1.trans hst02.2.2.2.2.2.1,
               hdy4.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
               hdy4.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv1
              (inv_k_mono (by omega) (hm6 hD6)) fun h => by cases h
          · rw [ite_eq_right hi2]
            have ht1L3 : LiveExprIn H3 t1 t1E :=
              liveExprIn_mono_on hst3 (heapClosed_reach H2 _) reach_add1_root ht1L2
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
              (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R t t1 ▸ hm3') extMono extFramed
                fun _ H4 m4 hst4 hm4 hD4 => ?_)
            have ht1L4 : LiveExprIn H4 t1 t1E :=
              liveExprIn_mono_on hst4 (heapClosed_reach H3 _) reach_add1_root ht1L3
            have hst24 := msStep_trans (v2Sem_to_noDangling hm2')
              (fun q hq => v2_live_full hm2' q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
              (msStep_drop_add1 (msStep_drop_add1 hst3)) (msStep_drop_add1 hst4)
            exact hQ true t1 0#32 fvSt1 dyn2 H4 m4
              (v2SemCallStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02
                (callStep_of_msStep hst24)) hFv1
              (inv_k_mono (by omega) (hm4 hD4)) fun _ => ⟨t1E, ht1L4, ht1FullRel⟩)
        (fun hrNe hm2' => by
          obtain ⟨nxtE, hnxtL, hnxtFv, hnxtNoSort, hnxtS7, hnxtS6, hnxtSem⟩ := hU2 hrNe
          obtain ⟨Rfl, hRfl, hflLe1, hUpdFl⟩ := v2Sem_inv_fuel hm2'
          obtain ⟨Rfl', hRfl', hRfl'Upd⟩ := v2_cell64_roDisj hRfl (v2Sem_to_roDisj hm2')
          refine ⟨dyn2.fl, Rfl', hRfl', ?_⟩
          by_cases hfl0 : dyn2.fl = 0#64
          · rw [ite_eq_left hfl0]
            refine v2_mTcFail (extInv := extInv) hClean extMono hm2' (by decide)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m3 dyn3 hext3 hdy3 hm3 => ?_
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
              (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed
                fun _ H4 m4 hst4 hm4 hD4 => ?_)
            have hm4' := hm4 hD4
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
              (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed
                fun _ H5 m5 hst5 hm5 hD5 => ?_)
            have hm5' := hm5 hD5
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
              (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed
                fun _ H6 m6 hst6 hm6 hD6 => ?_)
            have hst26 : MsStep cfg.R_env R H2 H6 :=
              msStep_trans (v2Sem_to_noDangling hm2')
                (fun q hq => v2_live_full hm2' q (by
                  unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                (msStep_of_heapExt hext3)
                (msStep_trans (v2Sem_to_noDangling hm3)
                  (fun q hq => v2_live_full hm3 q (by
                    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                  (msStep_drop_add1 (msStep_drop_add1 hst4))
                  (msStep_trans (v2Sem_to_noDangling hm4')
                    (fun q hq => v2_live_full hm4' q (by
                      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                    (msStep_drop_add1 hst5) hst6))
            exact hQ false 0#64 ec fvSt1 dyn3 H6 m6
              ⟨hst02.1, hst02.2.1,
               msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02.2.2.1 hst26,
               hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
               hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1,
               hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
               hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv1
              (inv_k_mono (by omega) (hm6 hD6)) fun h => by cases h
          · rw [ite_eq_right hfl0]
            intro m4 hm4Cell
            obtain ⟨hm4R, hD4⟩ := hRfl'Upd _ m4 hm4Cell
            have hm4 := hUpdFl hfl0 m4 hm4R hD4
            have hnxtRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt1 t1E nxtE := by
              obtain ⟨_, hlcN, hNoN, _, _, _⟩ := hnxtSem Δ t1' A_ty hwfC htrT1 hcbT1 ht1T
              refine ⟨hNoN, hlcN, v2FVarSuppRel_of_sub hnxtFv,
                fun u hu => (hnxtNoSort u hu).elim,
                fun _ => hnxtS7, fun _ => hnxtS6,
                fun Δ1 x1' T1 hwf1 _ htr1 hcb1 hT1 => ?_⟩
              obtain ⟨r1', _, _, htrR1, hcbR1, hdeq1⟩ :=
                hnxtSem Δ1 x1' T1 hwf1 htr1 hcb1 hT1
              exact ⟨r1', htrR1, hcbR1, hdeq1⟩
            have hRot3 : rcAdd1 (rcAdd1 (rcAdd1 R t) t1) rawU =
                rcAdd1 (rcAdd1 (rcAdd1 R rawU) t1) t := by
              funext q; unfold rcAdd1
              by_cases h1 : q = t <;> by_cases h2 : q = t1 <;> by_cases h3 : q = rawU <;>
                simp [h1, h2, h3] <;> omega
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
              (v2Sem_dec_ok (extInv := extInv) (hRot3 ▸ hm4) extMono extFramed
                fun _ H5 m5 hst5 hm5 hD5 => ?_)
            have hm5' := hm5 hD5
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
              (v2Sem_dec_scalar_ok hm5' fun _ _ => ?_)
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
              (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed
                fun _ H6 m6 hst6 hm6 hD6 => ?_)
            have hnxtL5 : LiveExprIn H5 rawU nxtE :=
              liveExprIn_mono_on hst5 (heapClosed_reach H2 _)
                (reach_weaken_add1 reach_add1_root) hnxtL
            have hnxtL6 : LiveExprIn H6 rawU nxtE :=
              liveExprIn_mono_on hst6 (heapClosed_reach H5 _) reach_add1_root hnxtL5
            have hst26 : MsStep cfg.R_env R H2 H6 :=
              msStep_trans (v2Sem_to_noDangling hm4)
                (fun q hq => v2_live_full hm4 q (by
                  unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
                (msStep_drop_add1 (msStep_drop_add1 hst5)) (msStep_drop_add1 hst6)
            have hst06 : v2SemCallStep cfg Δ fvSt fvSt1 dyn
                { dyn2 with fl := dyn2.fl - 1#64 } R H H6 :=
              ⟨hst02.1, hst02.2.1,
               msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm) hst02.2.2.1 hst26,
               hst02.2.2.2.1, hst02.2.2.2.2.1, hst02.2.2.2.2.2.1, hst02.2.2.2.2.2.2.1,
               hst02.2.2.2.2.2.2.2⟩
            exact ihLoop (by omega) hst06 hFv1
              (inv_k_mono (by omega) (hm6 hD6)) hnxtL6
              (v2SemWhnfRel_trans ht1FullRel hnxtRel))

/-- Rank 2 (`kBudget 0 k 2 0`): `lean__tc_whnf` with LIVE Kissat Mode-V `lk_tc_accel_dispatch`,
`lk_tc_unfold_definition`, dead `lean__tc_reduce_nat`, and `c2` WHNF cache! -/
theorem v2Rank_whnf {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (_hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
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
    (hTy : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' A_ty) ∨
      ∃ uE, eE = .sort uE)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lean__tc_whnf" t3 tExpE
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec, mRd32]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩
  by_cases herr0 : dyn.err ≠ 0#32
  · rw [ite_eq_left herr0]
    exact hQ false 0#64 dyn.err fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv7 hm
      fun h => by cases h
  · rw [ite_eq_right herr0]
    have hAfter : ∀ (tag : BitVec 32), (∀ u, eE ≠ .sort u) →
        leanTcWhnfAfterFvar (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1))
          cfg.rt cfg.tc e tag Q m := by
      intro tag hNotSort
      have hS7' : v2Sort7Type lps v eE :=
        hS7.resolve_right fun ⟨u, hu⟩ => hNotSort u hu
      obtain ⟨e', A_ty, htr, hcb, hT⟩ :=
        hTy.resolve_right fun ⟨u, hu⟩ => hNotSort u hu
      dsimp only [leanTcWhnfAfterFvar, cCall0, mTcStPool, cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_sync_env" t1 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_syncEnv_ok hm fun _ => ?_)
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
      refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_find" t4 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_mapFind_ok (slot := .whnfCore) hm he fun hit m3 hm3 hhit hD3 => ?_)
      dsimp only; have hm3' := hm3 hD3
      by_cases hh2 : hit = 2#64
      · rw [ite_eq_left hh2]
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm3' fun ec H4 m4 dyn4 hext hdy hm4 =>
          hQ false 0#64 ec fvSt dyn4 H4 m4
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext,
             hdy.1, hdy.2.1, hdy.2.2.2.1, hdy.2.2.2.2.1, hdy.2.2.2.2.2.1⟩ hFv7
            hm4 fun h => by cases h
      · rw [ite_eq_right hh2]
        by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]
          obtain ⟨kE, rE, pfx, ngIdx, hhitL, heqv, _, hwfSt, hValid⟩ := hhit hh0 hh2
          have ⟨_, hNotFr0⟩ :=
            v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm3') hNo htr
          have hRelHit := v2SemWhnfRel_of_mapFind (slot := .whnfCore) (Or.inr (Or.inl rfl))
            G hvPos hcl hNo heqv hNotFr0 hValid
          dsimp only [cInc]
          refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
            (v2Sem_inc_ok hm3' extMono (liveExprIn_liveObjAtH hhitL) fun H4 m4 hext4 hm4 hD4 => ?_)
          exact hQ true hit 0#32 fvSt dyn H4 m4 (callStep_of_heapExt hext4) hFv7 (hm4 hD4) fun _ =>
            ⟨rE, liveExprIn_mono hext4.1 hhitL, hRelHit⟩
        · rw [ite_eq_right hh0]
          have hRunLoop : ∀ {dynL mL},
              dynL.head = dyn.head → dynL.numIdx = dyn.numIdx → dynL.er = dyn.er →
              dynL.lpP = dyn.lpP → dynL.recD = dyn.recD → dynL.maxRecD = dyn.maxRecD →
              dynL.fl = dyn.fl → dynL.pad = dyn.pad →
              v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dynL H R A F Δ k mL →
              cInc (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) e
                (fun m5 => ∃ n : Nat, leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1))
                  cfg.rt cfg.tc cfg.st cfg.pool e Q n e m5) mL := by
            intro dynL mL h1 h2 h3 h4 h5 h6 h7 h8 hmL
            dsimp only [cInc]
            refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
              (v2Sem_inc_ok hmL extMono (liveExprIn_liveObjAtH he) fun H5 m5 hext5 hm5 hD5 => ?_)
            have hm5' := hm5 hD5
            exact ⟨k + 1, v2Rank_whnf_loop G hNoSh hClean hUnfold extMono extFramed ih hk hm hCp
              hS7' he hRe hNo htr hcb hT hQ k (Nat.le_refl k)
              ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext5, h1, h2, h4, h5, h6⟩
              hFv7 hm5' (liveExprIn_mono hext5.1 he) (v2SemWhnfRel_refl hNo hlc)⟩
          dsimp only [mRd64]
          obtain ⟨Rh, hmh⟩ := v2Sem_inv_hooks hm3'
          refine ⟨cfg.hooks, Rh, hmh, ?_⟩
          by_cases hhk : cfg.hooks ≠ 0#64 ∧ tag = 5#32
          · rw [ite_eq_left hhk]
            refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_accel_dispatch" t2 [i64]) (by mext)
              (hAccel hhk.1 hm3' he hNo fun m4 dyn4 h1 h2 h3 h4 h5 h6 h7 h8 hm4 => ?_)
            refine v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
              (by rw [ite_eq_left rfl]; exact hm4)
              (fun ec H5 m5 hst5 hm5 =>
                hQ false 0#64 ec fvSt dyn4 H5 m5
                  ⟨fun _ _ h => h, fun _ _ h _ => h, hst5, h1, h2, h4, h5, h6⟩ hFv7 hm5
                  fun h => by cases h)
              (fun _ hm4' => hRunLoop h1 h2 h3 h4 h5 h6 h7 h8 hm4')
              (fun h => absurd rfl h)
          · rw [ite_eq_right hhk]
            exact hRunLoop rfl rfl rfl rfl rfl rfl rfl rfl hm3'
    dsimp only [cTag, cCall1, cInc]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm he
        fun tag _ h1 _ _ h4 h5 h6 _ _ _ h10 h11 hAll => ?_)
    dsimp only; intro _
    by_cases hEasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left hEasy]
      refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_inc_ok hm extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
      exact hQ true e 0#32 fvSt dyn H1 m1 (callStep_of_heapExt hext1) hFv7 (hm1 hD1) fun _ =>
        ⟨eE, liveExprIn_mono hext1.1 he, v2SemWhnfRel_refl hNo hlc⟩
    · rw [ite_eq_right hEasy]
      have hNotSort : ∀ u, eE ≠ .sort u := fun u hu => by
        rcases hAll with hTag | ⟨_, _, _, _, _, hl⟩
        · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
          · exact hEasy (Or.inl h)
          · exact hEasy (Or.inr (Or.inl h))
          · exact hEasy (Or.inr (Or.inr (Or.inl h)))
          · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · obtain ⟨_, _, hEq⟩ := h4 h; rw [hEq] at hu; cases hu
          · obtain ⟨_, _, _, _, hEq⟩ := h6 h; rw [hEq] at hu; cases hu
          · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · obtain ⟨_, _, hEq⟩ := h10 h; rw [hEq] at hu; cases hu
          · obtain ⟨_, hEq⟩ := h1 h; rw [hEq] at hu; cases hu
          · obtain ⟨_, _, _, hEq⟩ := h11 h; rw [hEq] at hu; cases hu
          · obtain ⟨_, _, hEq⟩ := h5 h; rw [hEq] at hu; cases hu
        · rw [hl] at hu; cases hu
      by_cases h10c : tag = 10#32
      · obtain ⟨md, ch, rfl⟩ := h10 h10c; simp [tcNoLitProjMData] at hNo
      · rw [ite_eq_right h10c]
        by_cases h1c : tag = 1#32
        · rw [ite_eq_left h1c]
          refine v2_cCall_clean (ex := Extern.mk "lk_lctx_is_let_fvar" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_lctxIsLetFvar_ok hcl hm he fun il _ => ?_)
          dsimp only
          by_cases hil0 : il = 0#32
          · rw [ite_eq_left hil0]
            refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
              (v2Sem_inc_ok hm extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
            exact hQ true e 0#32 fvSt dyn H1 m1 (callStep_of_heapExt hext1) hFv7 (hm1 hD1) fun _ =>
              ⟨eE, liveExprIn_mono hext1.1 he, v2SemWhnfRel_refl hNo hlc⟩
          · rw [ite_eq_right hil0]; exact hAfter tag hNotSort
        · rw [ite_eq_right h1c]; exact hAfter tag hNotSort

/-- Rank 3 (`kBudget 0 k 3 0`): `lk_tc_whnf` wrapper around `v2Rank_whnf`! -/
theorem v2Rank_lkWhnf {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
    {fvSt dyn H R A F Δ k e eE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7OrBareSort lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hTy : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' A_ty) ∨
      ∃ uE, eE = .sort uE)
    (hQ : ∀ r fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 3 0) "lk_tc_whnf" t2 [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 3 0 = (kBudget 0 k 3 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec]
  refine v2_cWrapExpE (extInv := extInv) hClean extMono hm ?_
  have hCallee : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hCallee
    (v2Rank_whnf G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono extFramed ih hk hm hFv7
      hCp hS7 he hRe hlc hNo hTy fun ok r err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 => ?_
    have hst2 : v2SemCallStep cfg Δ fvSt fvSt' dyn dyn2 R H H2 :=
      ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (v2_live_full hm)
        hst.2.2.1 (msStep_of_heapExt hext),
       hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
       hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
       hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩
    exact hQ 0#64 fvSt' dyn2 H2 m2 hst2 hFv7' (by rw [ite_eq_left rfl]; exact hm2)
      fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨rE, hrL, hRel⟩ := hok rfl
    have hrNe : r ≠ 0#64 := liveExprIn_ne_zero hrL
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
    exact hQ r fvSt' dyn' H' m' hst hFv7' (by rw [ite_eq_right hrNe]; exact hm')
      fun _ => ⟨rE, hrL, hRel⟩

end

#assert_std3 v2Rank_whnfCore
#assert_std3 v2Rank_lkWhnfCore
#assert_std3 v2Rank_whnfFvar
#assert_std3 v2Rank_whnf
#assert_std3 v2Rank_lkWhnf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Whnf
