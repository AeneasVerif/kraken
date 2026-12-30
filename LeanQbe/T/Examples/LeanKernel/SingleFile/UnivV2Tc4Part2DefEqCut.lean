/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDelta
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 20: Cut #3 (`is_def_eq_proof_irrel` & `is_def_eq_core`)
(`SingleFile/UnivV2Tc4Part2DefEqCut`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2Rank_isDefEqProofIrrel` (`rk = 7`): `lean__tc_is_def_eq_proof_irrel` (using universal-`Δ1`
   `dc_lkIsProp_univ` + `v2Sem_isProp_false_of_sort` + `v2SemDefEqRel_of_proofIrrel`).
2. `v2Cut_isDefEqCore` (`kBudget 0 k 0 0` for `k ≤ fl + 1`): Cut #3 capstone proving
   `lean__tc_is_def_eq_core` directly from `ih : v2SemCutAt ... fl`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqCut

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq TypeChecker.EngineWpDefEq2 TypeChecker.EngineWpDefEq3
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2Whnf
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2InferLamMeta (v2_hasTypeCastB_sort_le7)
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2DefEqLower
open UnivV2Tc4Part2DefEqMeta
open UnivV2Tc4Part2DefEqDead
open UnivV2Tc4Part2DefEqApp
open UnivV2Tc4Part2DefEqBind
open UnivV2Tc4Part2DefEqDelta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqCut leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_tag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_get : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_syncEnv :
    Extern.mk "lk_tc_sync_env" t1 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_hasFvar :
    Extern.mk "lk_expr_has_fvar" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_isBoolTrue :
    Extern.mk "lk_tc_is_bool_true" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_normZero :
    Extern.mk "lk_level_normalizes_to_zero" t2 [i32] ∈ lkTcFullRecMod.externs := by mext

private theorem dc_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem dc_msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => dc_supp_add1 hq)

private theorem dc_reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem dc_reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun _ hq => dc_supp_add1 hq) p h

private theorem dc_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem dc_wf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

private theorem dc_callStep_drop_add1 {cfg Δ fvSt1 fvSt2 dyn1 dyn2 R x H1 H2}
    (h : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 (rcAdd1 R x) H1 H2) :
    v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2 :=
  ⟨h.1, h.2.1, dc_msStep_drop_add1 h.2.2.1, h.2.2.2⟩

private theorem dc_callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem dc_dec1N_ok {ro Ψ Γext n cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m} {cont : Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ cnt : Nat, cont m → cDec1N (lkTcFullStepPrev Γext n) cfg.rt cnt cont m
  | 0, hQ => hQ
  | cnt + 1, hQ => by
    dsimp only [cDec1N, cDec]
    exact v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_dec_scalar_ok hm fun _ _ => dc_dec1N_ok hClean hm cnt hQ)

private theorem dc_inv_R_eq {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R1 R2 A F Δ k m} (hEq : R1 = R2)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R1 A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R2 A F Δ k m :=
  hEq ▸ hm

private theorem dc_isProp_univ {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
    (hTy : (∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' T) ∨
      ∃ u0 u0', eE = .sort u0 ∧ lkLevelToVLevel lps u0 = some u0')
    (hQ : ∀ ok isP err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → isP = true →
        (∀ u0, eE ≠ .sort u0) ∧
        ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
          (lkExprNoFVar eE = false → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' Δ1) →
          TrExprS env cfg.lkenv lps Δ1 eE e1' →
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            cfg.lkenv lps v Δ1 eE e1' →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ1.toVCtx e1' T1 →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ1.toVCtx e1' (.sort .zero)) →
      Q (ok, isP, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_is_prop" t3 tExpB
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec, cCall1]
  have hInfMem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
    (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm hFv7 hCp hS7 he hRe hlc hNo hTy
      fun raw fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok1 => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
    (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
      hQ false false ec fvSt1 dyn2 H2 m2
        ⟨hst1.1, hst1.2.1, msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst1.2.2.1 hst2,
         hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩
        hFv1 hm2 fun h => by cases h)
    fun hrawNe hm1Ok => ?_
  obtain ⟨tyE, htyL, hInfRel⟩ := hok1 hrawNe
  have hcp1 := v2CtxCompatCastB_of_callStep hst1 hCp
  have hwfC := dc_wf hm1Ok
  have hInTy1 : ∀ id, v2LkExprHasFVar id tyE → fvSt1 id ≠ none := fun id hid => by
    rcases hTy with ⟨e', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
    · obtain ⟨r', _, htrR, _, _, _, _⟩ :=
        hInfRel.2.2.2.2.2.2 rfl Δ e' T hwfC (fun _ => hcp1) htr hcb hT
      exact v2Tc4_lookupFVar_in_store hm1Ok id (v2TrExprS_hasFVar_lookup hInfRel.1 htrR id hid)
    · rw [hInfRel.2.2.2.2.1 rfl u0 hEqS] at hid; cases hid
  have hNonSortTy : (∀ u, tyE ≠ .sort u) →
      ∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tyE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tyE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' A_ty := by
    intro hNotS
    rcases hTy with ⟨e', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
    · obtain ⟨r', r2, htrR, hcbR, hveqv, _, hGood⟩ :=
        hInfRel.2.2.2.2.2.2 rfl Δ e' T hwfC (fun _ => hcp1) htr hcb hT
      obtain ⟨u, _, hr2S⟩ := hGood hNotS
      obtain ⟨_, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfRel.1 hInfRel.2.1 hInTy1
        (fun _ => hcp1) htrR hveqv hr2S
      exact ⟨r', .sort u, htrR, hcbR, hr'S⟩
    · exact absurd (hInfRel.2.2.2.2.1 rfl u0 hEqS) (hNotS (.succ u0))
  have hEsMem : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 4 0) (by simp [kBudget]) hEsMem
    (v2Rank_ensureSort (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
      extFramed ih hk hm1Ok hFv1 hcp1 hInfRel.2.2.1.1
      htyL dc_reach_add1_root (liveExprIn_liveObjAtH htyL) (Or.inr dc_reach_add1_root)
      hInfRel.2.1 hInfRel.1 hNonSortTy fun okS s errS fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokS => ?_)
  dsimp only
  have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst1
    (dc_callStep_drop_add1 hst2)
  cases okS
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm2
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 =>
        hQ false false errS fvSt2 dyn2 H3 m3
          (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02
            (dc_callStep_of_msStep hst3))
          hFv2 (hm3 hD3) fun h => by cases h)
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm2
    obtain ⟨uE, hsL, hsEqSort, hsRel⟩ := hokS rfl
    dsimp only [cGet, cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 hsL dc_reach_add1_root
        (Or.inl ⟨rfl, uE, rfl⟩) fun u _ hS0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have huL := hS0 uE rfl rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_level_normalizes_to_zero" t2 [i32])
      hClean mext_normZero (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_normZero_ok hm2 huL fun z m3 hm3 hz0 hD3 => ?_)
    dsimp only; have hm3' := hm3 hD3
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3'
        fun ec H4 m4 dyn4 hext4 hdy4 hm4 => ?_
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hm5' := hm5 hD5
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
        (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
      have hst26 := msStep_trans (v2Sem_to_noDangling hm3')
        (fun q hq => dc_live_full hm3' q (dc_supp_add1 (dc_supp_add1 hq)))
        (msStep_of_heapExt hext4)
        (msStep_trans (v2Sem_to_noDangling hm4)
          (fun q hq => dc_live_full hm4 q (dc_supp_add1 (dc_supp_add1 hq)))
          (dc_msStep_drop_add1 hst5) hst6)
      exact hQ false false ec fvSt2 dyn4 H6 m6
        ⟨hst02.1, hst02.2.1,
         msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02.2.2.1 hst26,
         hdy4.1.trans hst02.2.2.2.1, hdy4.2.1.trans hst02.2.2.2.2.1,
         hdy4.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
         hdy4.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv2 (hm6 hD6) fun h => by cases h
    · rw [ite_eq_right hz2]
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3')
        (v2Sem_dec_ok (extInv := extInv) hm3' extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4')
        (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hst25 := msStep_trans (v2Sem_to_noDangling hm3')
        (fun q hq => dc_live_full hm3' q (dc_supp_add1 (dc_supp_add1 hq)))
        (dc_msStep_drop_add1 hst4) hst5
      refine hQ true (decide (z ≠ 0#32)) 0#32 fvSt2 dyn2 H5 m5
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02
          (dc_callStep_of_msStep hst25)) hFv2 (hm5 hD5) fun _ hZ => ?_
      have hzNe0 : z ≠ 0#32 := of_decide_eq_true hZ
      have hInf2 := v2SemInferRel_mono_fvSt hst2.1 hInfRel
      have hInTy2 : ∀ id, v2LkExprHasFVar id tyE → fvSt2 id ≠ none := fun id hid => by
        have hne := hInTy1 id hid
        cases hfv : fvSt1 id with
        | none => exact absurd hfv hne
        | some d => rw [hst2.1 id d hfv]; simp
      have hNotSortE : ∀ u0, eE ≠ .sort u0 := fun u0 hEq => by
        have hTyEq : tyE = .sort (.succ u0) := hInfRel.2.2.2.2.1 rfl u0 hEq
        have huEq : uE = .succ u0 := hsEqSort (.succ u0) hTyEq
        have hU0Lv : ∃ u0', lkLevelToVLevel lps u0 = some u0' := by
          rcases hTy with ⟨_, _, htr, _, _⟩ | ⟨u1, u1', h1, h2⟩
          · rw [hEq] at htr; cases htr with | sort hu => exact ⟨_, hu⟩
          · rw [hEq] at h1; injection h1 with h1; subst h1; exact ⟨u1', h2⟩
        obtain ⟨u0', hu0'⟩ := hU0Lv
        have hZero := hz0 hz2 hzNe0 (.succ u0') (by rw [huEq]; simp [lkLevelToVLevel, hu0'])
        have h0 := hZero v; simp [VLevel.eval] at h0
      refine ⟨hNotSortE, fun Δ1 e1' T1 hwf1 hcpE1 htr1 hcb1 hT1 => ?_⟩
      have hcpTy1 : lkExprNoFVar tyE = false → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt2 Δ1 :=
        fun h => hcpE1 (by
          cases h0 : lkExprNoFVar eE with
          | false => rfl
          | true => rw [v2FVarSuppRel_noFVar hInf2.2.2.2.1 h0] at h; cases h)
      obtain ⟨r', r2, htrR, hcbR, hveqv, heR2, hGood⟩ :=
        hInf2.2.2.2.2.2.2 rfl Δ1 e1' T1 hwf1 hcpE1 htr1 hcb1 hT1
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
            have hwfL1 : l1.WF lps.length := v2Tc4_isDefEqCastB_levelWF_type hwf1 heR2
            have hL1Le : (VLevel.succ l1).eval v ≤ 8 := by
              have := hL1Zero v; simp [VLevel.eval] at this ⊢; omega
            exact .defeq hL1Le (.sortDF hwfL1 trivial hL1Zero hL1Le) heR2
          | _ => exact False.elim hveqv
      · have hNotS : ∀ u0, tyE ≠ .sort u0 := fun u0 h => hTyS ⟨u0, h⟩
        obtain ⟨uS, huLe, hr2S⟩ := hGood hNotS
        obtain ⟨hdeqR2R, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInf2.1 hInf2.2.1 hInTy2
          hcpTy1 htrR hveqv hr2S
        obtain ⟨s', htrS', _, hdeqRS⟩ :=
          hsRel.2.2.2.2.2.2 Δ1 r' (.sort uS) hwf1 hcpTy1 htrR hcbR hr'S
        cases htrS' with
        | @sort _ _ u' hu' =>
          have hZero : u'.IsZero := hz0 hz2 hzNe0 u' hu'
          have hEquiv0 : u'.Equiv .zero := fun v0 => by simp [VLevel.eval]; exact hZero v0
          have hwfU : u'.WF lps.length := lkLevelToVLevel_wf hu'
          have hu'Le : (VLevel.succ u').eval v ≤ 8 := by
            have := hEquiv0 v; simp [VLevel.eval] at this ⊢; omega
          have heU' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' (.sort u') :=
            .defeq huLe (.trans hdeqR2R hdeqRS) heR2
          exact .defeq hu'Le (.sortDF hwfU trivial hEquiv0 hu'Le) heU'

private theorem dc_lkIsProp_univ {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
    (hTy : (∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' T) ∨
      ∃ u0 u0', eE = .sort u0 ∧ lkLevelToVLevel lps u0 = some u0')
    (hQ : ∀ res fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (res = 1#32 →
        (∀ u0, eE ≠ .sort u0) ∧
        ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
          (lkExprNoFVar eE = false → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' Δ1) →
          TrExprS env cfg.lkenv lps Δ1 eE e1' →
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            cfg.lkenv lps v Δ1 eE e1' →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ1.toVCtx e1' T1 →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ1.toVCtx e1' (.sort .zero)) →
      Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 6 0) "lk_tc_is_prop" t2 [i32]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 6 0 = (kBudget 0 k 6 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsPropSpec]
  refine v2_cWrapExpB hm ?_
  have hCallee : lean__tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 5 0) (by simp [kBudget]) hCallee
    (dc_isProp_univ (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm hFv7 hCp hS7 he hRe hlc hNo hTy
      fun ok isP err fvSt' dyn' H' m' hst hFv7' hm' hok => ?_)
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    refine v2_mTcEnsureErr (extInv := extInv) hClean extMono hm' fun H2 m2 dyn2 hext hdy hm2 =>
      hQ 2#32 fvSt' dyn2 H2 m2
        ⟨hst.1, hst.2.1, msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm)
          hst.2.2.1 (msStep_of_heapExt hext),
         hdy.1.trans hst.2.2.2.1, hdy.2.1.trans hst.2.2.2.2.1,
         hdy.2.2.2.1.trans hst.2.2.2.2.2.1, hdy.2.2.2.2.1.trans hst.2.2.2.2.2.2.1,
         hdy.2.2.2.2.2.1.trans hst.2.2.2.2.2.2.2⟩ hFv7' hm2 fun h => absurd h (by decide)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases isP
    · exact hQ 0#32 fvSt' dyn' H' m' hst hFv7' hm' fun h => absurd h (by decide)
    · exact hQ 1#32 fvSt' dyn' H' m' hst hFv7' hm' fun _ => hok rfl rfl

section

variable {ro : RoState} {Ψ : CodeSpecEnv} {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg}
  {rawBase : AllocMap}
  {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
  {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
  {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
  (G : V2NonIndGEnvState boundedHierarchy8 bud env)
  (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
  (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
  (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed) (hUses : EnvUsesOnlyDeclared env)
  (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
  (hM0 : cfg.M = 0)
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

include G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono extFramed ih

private theorem dc_defEqCore_fallbacks
    {fvSt6 dyn6' H6' R A F Δ k k1 tN sN tNE sNE m6' Q}
    (hk1Lt : k1 < k) (hk1Le : k1 ≤ fl)
    (hm6' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6'
      H6' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m6')
    (hInv : v2FvStSort7 lps v fvSt6 ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt6 Δ ∧
      v2Sort7OrBareSort lps v tNE ∧ v2Sort7OrBareSort lps v sNE ∧
      LiveExprIn H6' tN tNE ∧ LiveExprIn H6' sN sNE ∧
      lkExprLC tNE ∧ lkExprLC sNE ∧
      tcNoLitProjMData tNE = true ∧ tcNoLitProjMData sNE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tNE sNE)
    (hCoreClean : ∀ {fvSt' dyn' H' m'} (ok eq : Bool) (err : Val i32),
      v2SemCallStep cfg Δ fvSt6 fvSt' dyn6' dyn' (rcAdd1 (rcAdd1 R tN) sN) H6' H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tNE sNE) →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
        cfg.rt cfg.tc tN sN Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
      cfg.rt cfg.tc tN sN Q m6' := by
  rcases hInv with ⟨hFv6, hCp6, hS7TN, hS7SN, htNL', hsNL', hlcT, hlcS, hNoT, hNoS, hPreN⟩
  have hRtN6' : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H6' tN :=
    dc_reach_weaken_add1 dc_reach_add1_root
  have hRsN6' : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H6' sN := dc_reach_add1_root
  have hWcMem : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hBudWc : kBudget 0 k1 2 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
  dsimp only [leanTcDefEqCoreFallbacks, cCall1]
  refine cCall_fullRec_fn hBudWc hWcMem
    (v2Rank_lkWhnfCore (extInv := extInv) hClean extMono ih hk1Le hm6' hFv6 hCp6 hS7TN
      htNL' hRtN6' hlcT hNoT (v2DefEqPre_to_whnfPre_l hPreN)
      fun tNNRaw fvSt7 dyn7 H7 m7 hst7 hFv7 hm7 hokW7 => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm7
    (fun ec H8 m8 dyn8 hst8 hdy8 hm8 =>
      hCoreClean false false ec
        ⟨hst7.1, hst7.2.1,
         msStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst7.2.2.1 hst8,
         hdy8.1.trans hst7.2.2.2.1, hdy8.2.1.trans hst7.2.2.2.2.1,
         hdy8.2.2.2.1.trans hst7.2.2.2.2.2.1, hdy8.2.2.2.2.1.trans hst7.2.2.2.2.2.2.1,
         hdy8.2.2.2.2.2.1.trans hst7.2.2.2.2.2.2.2⟩
        hFv7 hm8 fun h => by cases h)
    fun htNNNe hm7' => ?_
  obtain ⟨tNNE, htNNL, hRelW7⟩ := hokW7 htNNNe
  have hCp7 := v2CtxCompatCastB_of_callStep hst7 hCp6
  have hfp6 := liveFootprint_reach (v2Sem_to_noDangling hm6') (dc_live_full hm6')
  have hsNL7 : LiveExprIn H7 sN sNE :=
    liveExprIn_mono_on hst7.2.2.1 (heapClosed_reach H6' _) hRsN6' hsNL'
  have hRsN7 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R tN) sN) tNNRaw) H7 sN :=
    dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩
      hst7.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRsN6')
  refine cCall_fullRec_fn hBudWc hWcMem
    (v2Rank_lkWhnfCore (extInv := extInv) hClean extMono ih hk1Le hm7' hFv7 hCp7 hS7SN
      hsNL7 hRsN7 hlcS hNoS (v2DefEqPre_to_whnfPre_r hPreN)
      fun sNNRaw fvSt8 dyn8 H8 m8 hst8 hFv8 hm8 hokW8 => ?_)
  dsimp only
  have hst68 := v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst7
    (dc_callStep_drop_add1 hst8)
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm8
    (fun ec H9 m9 dyn9 hst9 hdy9 hm9 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm9)
        (v2Sem_dec_ok (extInv := extInv) hm9 extMono extFramed
          fun _ H10 m10 hst10 hm10 hD10 =>
          hCoreClean false false ec
            ⟨hst68.1, hst68.2.1,
             msStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst68.2.2.1
               (msStep_trans (v2Sem_to_noDangling hm8)
                 (fun q hq => dc_live_full hm8 q (by
                   by_cases h0 : sNNRaw = 0#64
                   · rw [ite_eq_left h0]; exact dc_supp_add1 hq
                   · rw [ite_eq_right h0]; exact dc_supp_add1 (dc_supp_add1 hq)))
                 (dc_msStep_drop_add1 hst9) hst10),
             hdy9.1.trans hst68.2.2.2.1, hdy9.2.1.trans hst68.2.2.2.2.1,
             hdy9.2.2.2.1.trans hst68.2.2.2.2.2.1, hdy9.2.2.2.2.1.trans hst68.2.2.2.2.2.2.1,
             hdy9.2.2.2.2.2.1.trans hst68.2.2.2.2.2.2.2⟩
            hFv8 (hm10 hD10) fun h => by cases h))
    fun hsNNNe hm8' => ?_
  obtain ⟨sNNE, hsNNL, hRelW8⟩ := hokW8 hsNNNe
  have hCp8 := v2CtxCompatCastB_of_callStep hst68 hCp6
  have hwf8 := dc_wf hm8'
  have hRelW78 := v2SemWhnfRel_mono_fvSt hst8.1 hRelW7
  by_cases hChg : tNNRaw ≠ tN ∨ sNNRaw ≠ sN
  · rw [ite_eq_left hChg]
    have hS7TNN : v2Sort7OrBareSort lps v tNNE := by
      rcases hS7TN with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (hRelW78.2.2.2.2.1 (fun _ => hFv8) h7)
      · rw [hRelW78.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hS7SNN : v2Sort7OrBareSort lps v sNNE := by
      rcases hS7SN with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (hRelW8.2.2.2.2.1 (fun _ => hFv8) h7)
      · rw [hRelW8.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hPreNN := v2DefEqPre_of_whnf_r hwf8 hCp8 hRelW8
      (v2DefEqPre_of_whnf_l hwf8 hCp8 hRelW78 hPreN)
    have hfp7 := liveFootprint_reach (v2Sem_to_noDangling hm7') (dc_live_full hm7')
    have htNNL8 : LiveExprIn H8 tNNRaw tNNE :=
      liveExprIn_mono_on hst8.2.2.1 (heapClosed_reach H7 _) dc_reach_add1_root htNNL
    have hRtNN8 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R tN) sN) tNNRaw) sNNRaw) H8 tNNRaw :=
      dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp7.2, hfp7.1⟩
        hst8.2.2.1 (fun _ h => TwoZoneReach.root h) _ dc_reach_add1_root)
    have hCoreMem : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mfn)
    have hBudC : kBudget 0 k1 0 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBudC hCoreMem
      (ih.2.2 hk1Le hm8' hFv8 hCp8 (Or.inl ⟨hS7TNN, hS7SNN⟩)
        htNNL8 hRtNN8 hsNNL dc_reach_add1_root hRelW78.2.1 hRelW8.2.1
        hRelW78.1 hRelW8.1 hPreNN
        fun okR eqR errR fvSt9 dyn9 H9 m9 hst9 hFv9 hm9 hokR => ?_)
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm9)
      (v2Sem_dec_ok (extInv := extInv) hm9 extMono extFramed
        fun _ H10 m10 hst10 hm10 hD10 => ?_)
    have hm10' := hm10 hD10
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm10')
      (v2Sem_dec_ok (extInv := extInv) hm10' extMono extFramed
        fun _ H11 m11 hst11 hm11 hD11 => ?_)
    have hst69 := v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst68
      (dc_callStep_drop_add1 (dc_callStep_drop_add1 hst9))
    have hst911 := msStep_trans (v2Sem_to_noDangling hm9)
      (fun q hq => dc_live_full hm9 q (dc_supp_add1 (dc_supp_add1 hq)))
      (dc_msStep_drop_add1 hst10) hst11
    refine hCoreClean okR eqR errR
      (v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst69
        (dc_callStep_of_msStep hst911)) hFv9 (hm11 hD11) fun h1 h2 => ?_
    exact v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst9.1 hRelW8)
      (v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst9.1 hRelW78) (hokR h1 h2))
  · rw [ite_eq_right hChg]; dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm8')
      (v2Sem_dec_ok (extInv := extInv) hm8' extMono extFramed fun _ H9 m9 hst9 hm9 hD9 => ?_)
    have hm9' := hm9 hD9
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm9')
      (v2Sem_dec_ok (extInv := extInv) hm9' extMono extFramed
        fun _ H10 m10 hst10 hm10 hD10 => ?_)
    have hm10' := hm10 hD10
    have hst610 := v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst68
      (dc_callStep_of_msStep (msStep_trans (v2Sem_to_noDangling hm8')
        (fun q hq => dc_live_full hm8' q (dc_supp_add1 (dc_supp_add1 hq)))
        (dc_msStep_drop_add1 hst9) hst10))
    have hLiveN : ∀ {H' fvSt' dyn' m'},
        v2SemCallStep cfg Δ fvSt6 fvSt' dyn6' dyn' (rcAdd1 (rcAdd1 R tN) sN) H6' H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m' →
        LiveExprIn H' tN tNE ∧ RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H' tN ∧
        LiveExprIn H' sN sNE ∧ RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H' sN :=
      fun hst' _ =>
        ⟨liveExprIn_mono_on hst'.2.2.1 (heapClosed_reach H6' _) hRtN6' htNL',
         UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩ hst'.2.2.1
           (fun _ h => TwoZoneReach.root h) _ hRtN6',
         liveExprIn_mono_on hst'.2.2.1 (heapClosed_reach H6' _) hRsN6' hsNL',
         UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩ hst'.2.2.1
           (fun _ h => TwoZoneReach.root h) _ hRsN6'⟩
    -- Fallback 1: `is_def_eq_app(tN, sN)` (`rk = 2`).
    obtain ⟨htN10, hRtN10, hsN10, hRsN10⟩ := hLiveN hst610 hm10'
    have hAppMem : lean__tc_is_def_eq_app ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mfn)
    have hBud2 : kBudget 0 k1 2 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBud2 hAppMem
      (v2Rank_isDefEqApp (extInv := extInv) G hmE hConst hLkNi hvPos hClean extMono extFramed
        ih hk1Le hm10' ⟨hFv8, hCp8, hS7TN, hS7SN, htN10, hRtN10, hsN10, hRsN10,
          hlcT, hlcS, hNoT, hNoS, hPreN⟩
        fun ok1 a1 err1 fvStA dynA HA mA hstA hFvA hmA hokA => ?_)
    dsimp only
    have hst6A :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst610 hstA
    cases ok1
    · simp only [↓reduceIte]
      exact hCoreClean false false err1 hst6A hFvA hmA fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases ha1 : a1 = true
    · rw [ite_eq_left ha1]
      exact hCoreClean true true 0#32 hst6A hFvA hmA fun _ _ => hokA rfl ha1
    rw [ite_eq_right ha1]
    -- Fallback 2: `try_eta_expansion_core(tN, sN)` (`rk = 11`).
    obtain ⟨htNA, hRtNA, hsNA, hRsNA⟩ := hLiveN hst6A hmA
    have hCpA := v2CtxCompatCastB_of_callStep hst6A hCp6
    have hEtaMem : lean__tc_try_eta_expansion_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mfn)
    have hBud11 : kBudget 0 k1 11 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBud11 hEtaMem
      (v2Rank_tryEtaExpansionCore (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh
        hClean hAccel hUnfold extMono extFramed ih hk1Le hmA
        ⟨hFvA, hCpA, hS7TN, hS7SN, htNA, hRtNA, hsNA, hRsNA,
         hlcT, hlcS, hNoT, hNoS, hPreN⟩
        fun ok2 e1 err2 fvStB dynB HB mB hstB hFvB hmB hokB => ?_)
    dsimp only
    have hst6B :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst6A hstB
    cases ok2
    · simp only [↓reduceIte]
      exact hCoreClean false false err2 hst6B hFvB hmB fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases he1 : e1 = true
    · rw [ite_eq_left he1]
      exact hCoreClean true true 0#32 hst6B hFvB hmB fun _ _ => hokB rfl he1
    rw [ite_eq_right he1]
    -- Fallback 3: `try_eta_expansion_core(sN, tN)` (`rk = 11`, symmetric!).
    obtain ⟨htNB, hRtNB, hsNB, hRsNB⟩ := hLiveN hst6B hmB
    have hCpB := v2CtxCompatCastB_of_callStep hst6B hCp6
    refine cCall_fullRec_fn hBud11 hEtaMem
      (v2Rank_tryEtaExpansionCore (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh
        hClean hAccel hUnfold extMono extFramed ih hk1Le hmB
        ⟨hFvB, hCpB, hS7SN, hS7TN, hsNB, hRsNB, htNB, hRtNB,
         hlcS, hlcT, hNoS, hNoT, v2DefEqPre_symm hPreN⟩
        fun ok3 e2 err3 fvStC dynC HC mC hstC hFvC hmC hokC => ?_)
    dsimp only
    have hst6C :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst6B hstC
    cases ok3
    · simp only [↓reduceIte]
      exact hCoreClean false false err3 hst6C hFvC hmC fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases he2 : e2 = true
    · rw [ite_eq_left he2]
      exact hCoreClean true true 0#32 hst6C hFvC hmC fun _ _ => v2SemDefEqRel_symm (hokC rfl he2)
    rw [ite_eq_right he2]
    -- Fallback 4 & 5: `try_eta_struct_core` (dead → `false`, `rk = 5`).
    obtain ⟨htNC, hRtNC, hsNC, hRsNC⟩ := hLiveN hst6C hmC
    have hEsMem : lean__tc_try_eta_struct_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mfn)
    have hBud5 : kBudget 0 k1 5 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBud5 hEsMem
      (v2Dead_tryEtaStructCore_false (extInv := extInv) hLkNi hClean extMono extFramed hmC
        hsNC hRsNC fun ok4 es1 err4 dynD HD mD hstD hmD hRes4 => ?_)
    dsimp only
    have hst6D :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst6C hstD
    cases ok4
    · simp only [↓reduceIte]
      exact hCoreClean false false err4 hst6D hFvC hmD fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte, hRes4 rfl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨htND, hRtND, hsND, hRsND⟩ := hLiveN hst6D hmD
    refine cCall_fullRec_fn hBud5 hEsMem
      (v2Dead_tryEtaStructCore_false (extInv := extInv) hLkNi hClean extMono extFramed hmD
        htND hRtND fun ok5 es2 err5 dynE HE mE hstE hm5E hRes5 => ?_)
    dsimp only
    have hst6E :=
      v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst6D hstE
    cases ok5
    · simp only [↓reduceIte]
      exact hCoreClean false false err5 hst6E hFvC hm5E fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte, hRes5 rfl, Bool.false_eq_true, ↓reduceIte]
    -- Fallback 6 & 7: `try_string_lit_expansion_core` (dead → `2#32`, `rk = 4`).
    obtain ⟨htNE, hRtNE, hsNE, hRsNE⟩ := hLiveN hst6E hm5E
    have hSlMem : lean__tc_try_string_lit_expansion_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hBud4 : kBudget 0 k1 4 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBud4 hSlMem
      (v2Dead_tryStrLitExp_undef (extInv := extInv) hClean extMono extFramed hm5E
        htNE hNoT ?_)
    simp only [Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false]
    refine cCall_fullRec_fn hBud4 hSlMem
      (v2Dead_tryStrLitExp_undef (extInv := extInv) hClean extMono extFramed hm5E
        hsNE hNoS ?_)
    simp only [Bool.true_eq_false, ↓reduceIte, not_true_eq_false]
    -- Fallback 8: `is_def_eq_unit_like` (dead → `false`, `rk = 8`).
    have hCpE := v2CtxCompatCastB_of_callStep hst6E hCp6
    have hUdeMem : lean__tc_is_def_eq_unit_like ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hBud8 : kBudget 0 k1 8 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBud8 hUdeMem
      (v2Dead_isDefEqUnitLike_false (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh
        hClean hAccel hUnfold extMono extFramed ih hk1Le hm5E
        ⟨hFvC, hCpE, hS7TN, htNE, hRtNE, hlcT, hNoT, hPreN⟩
        fun ok8 u8 err8 fvStF dynF HF mF hstF hFvF hmF hRes8 =>
          hCoreClean ok8 u8 err8
            (v2SemCallStep_trans (v2Sem_to_noDangling hm6') (dc_live_full hm6') hst6E hstF)
            hFvF hmF fun h1 h2 => by rw [hRes8 h1] at h2; cases h2)

private theorem dc_defEqCore_afterDelta
    {fvSt6 dyn6 H6 R A F Δ k k1 tN sN tNE sNE m6 Q}
    (hk1Lt : k1 < k) (hk1Le : k1 ≤ fl)
    (hm6 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6
      H6 (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m6)
    (hInv : v2FvStSort7 lps v fvSt6 ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt6 Δ ∧
      v2Sort7OrBareSort lps v tNE ∧ v2Sort7OrBareSort lps v sNE ∧
      LiveExprIn H6 tN tNE ∧ LiveExprIn H6 sN sNE ∧
      lkExprLC tNE ∧ lkExprLC sNE ∧
      tcNoLitProjMData tNE = true ∧ tcNoLitProjMData sNE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tNE sNE)
    (hCoreClean : ∀ {fvSt' dyn' H' m'} (ok eq : Bool) (err : Val i32),
      v2SemCallStep cfg Δ fvSt6 fvSt' dyn6 dyn' (rcAdd1 (rcAdd1 R tN) sN) H6 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tNE sNE) →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
        cfg.rt cfg.tc tN sN Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
      cfg.rt cfg.tc tN sN Q m6 := by
  rcases hInv with ⟨hFv6, hCp6, hS7TN, hS7SN, htNL, hsNL, hlcT, hlcS, hNoT, hNoS, hPreN⟩
  have hRtN6 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H6 tN :=
    dc_reach_weaken_add1 dc_reach_add1_root
  have hRsN6 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN) sN) H6 sN := dc_reach_add1_root
  have hFallbacks : ∀ {dyn6' H6' m6'},
      v2SemCallStep cfg Δ fvSt6 fvSt6 dyn6 dyn6' (rcAdd1 (rcAdd1 R tN) sN) H6 H6' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6'
        H6' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m6' →
      leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
        cfg.rt cfg.tc tN sN Q m6' := fun hst66' hm6' =>
    dc_defEqCore_fallbacks G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk1Lt hk1Le hm6'
      ⟨hFv6, hCp6, hS7TN, hS7SN,
       liveExprIn_mono_on hst66'.2.2.1 (heapClosed_reach H6 _) hRtN6 htNL,
       liveExprIn_mono_on hst66'.2.2.1 (heapClosed_reach H6 _) hRsN6 hsNL,
       hlcT, hlcS, hNoT, hNoS, hPreN⟩
      fun ok eq err hst' hFv' hm' hRes =>
        hCoreClean ok eq err
          (v2SemCallStep_trans (v2Sem_to_noDangling hm6) (dc_live_full hm6) hst66' hst')
          hFv' hm' hRes
  dsimp only [leanTcDefEqCoreAfterDelta, mTcStPool, cTag, cGet]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm6
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  have hChkProj : ∀ (onProj : Mem 64 → Prop),
      cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN (fun tt m7 =>
        if tt ≠ 11#32 then
          leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
            cfg.rt cfg.tc tN sN Q m7
        else onProj m7) m6 := by
    intro onProj
    dsimp only [cTag]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm6 htNL
        fun tt _ _ _ _ _ _ _ _ _ _ _ h11 _ => ?_)
    dsimp only; intro _
    have hne11 : tt ≠ 11#32 := fun h => by
      obtain ⟨_, _, _, hEq⟩ := h11 h
      rw [hEq] at hNoT; simp [tcNoLitProjMData] at hNoT
    rw [ite_eq_left hne11]; exact hFallbacks (v2SemCallStep_refl _ _ _ _ _ _) hm6
  have hChkFvar : ∀ (onProj : Mem 64 → Prop),
      cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN (fun tt m7 =>
        if tt ≠ 1#32 then
          cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN (fun tt2 m8 =>
            if tt2 ≠ 11#32 then
              leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                cfg.rt cfg.tc tN sN Q m8
            else onProj m8) m7
        else
          cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) sN (fun ts m8 =>
            if ts ≠ 1#32 then
              cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN (fun tt2 m9 =>
                if tt2 ≠ 11#32 then
                  leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                    cfg.rt cfg.tc tN sN Q m9
                else onProj m9) m8
            else
              cGet (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN 0#32 (fun tn =>
              cGet (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) sN 0#32 (fun sn =>
              mNameEq (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.pool tn sn fun eqN m9 =>
                if eqN = true then
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                    cfg.rt cfg.tc tN sN Q (true, true, 0#32, ()) m9
                else
                  cTag (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) tN (fun tt2 m10 =>
                    if tt2 ≠ 11#32 then
                      leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                        cfg.rt cfg.tc tN sN Q m10
                    else onProj m10) m9)) m8) m7) m6 := by
    intro onProj
    dsimp only [cTag]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm6 htNL
        fun tt _ h1t _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hne1t : tt ≠ 1#32
    · rw [ite_eq_left hne1t]; exact hChkProj onProj
    rw [ite_eq_right hne1t]; obtain ⟨id1, hEq1⟩ := h1t (Decidable.of_not_not hne1t)
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm6 hsNL
        fun ts _ h1s _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hne1s : ts ≠ 1#32
    · rw [ite_eq_left hne1s]; exact hChkProj onProj
    rw [ite_eq_right hne1s]; obtain ⟨id2, hEq2⟩ := h1s (Decidable.of_not_not hne1s)
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_ctorGet_fvar_ok (extInv := extInv) extMono extFramed hm6 (hEq1 ▸ htNL) hRtN6
        fun tn htn => ?_)
    dsimp only; intro _
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_ctorGet_fvar_ok (extInv := extInv) extMono extFramed hm6 (hEq2 ▸ hsNL) hRsN6
        fun sn hsn => ?_)
    dsimp only; intro _
    refine v2_mNameEq hClean hm6 htn hsn ?_
    by_cases hIdEq : id1 = id2
    · subst hIdEq; simp only [decide_true, ↓reduceIte]
      exact hCoreClean true true 0#32 (v2SemCallStep_refl _ _ _ _ _ _) hFv6 hm6 fun _ _ =>
        hEq1 ▸ hEq2 ▸ v2SemDefEqRel_refl hLkNi
    · simp only [hIdEq, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hChkProj onProj
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm6 htNL
      fun tt _ _ _ _ h4t _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne4t : tt ≠ 4#32
  · rw [ite_eq_left hne4t]; exact hChkFvar _
  rw [ite_eq_right hne4t]; obtain ⟨nm1, us1, hEqC1⟩ := h4t (Decidable.of_not_not hne4t)
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm6 hsNL
      fun ts _ _ _ _ h4s _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne4s : ts ≠ 4#32
  · rw [ite_eq_left hne4s]; exact hChkFvar _
  rw [ite_eq_right hne4s]; obtain ⟨nm2, us2, hEqC2⟩ := h4s (Decidable.of_not_not hne4s)
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 (hEqC1 ▸ htNL) hRtN6
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm1, us1, rfl⟩)))))
      fun tn _ _ _ _ _ hC1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 (hEqC2 ▸ hsNL) hRsN6
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm2, us2, rfl⟩)))))
      fun sn _ _ _ _ _ hC2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  refine v2_mNameEq hClean hm6 (hC1 nm1 us1 rfl rfl) (hC2 nm2 us2 rfl rfl) ?_
  by_cases hNmEq : nm1 = nm2
  · subst hNmEq; simp only [decide_true, Bool.true_eq_false, ↓reduceIte]
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 (hEqC1 ▸ htNL) hRtN6
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm1, us1, rfl⟩))))))
        fun tl _ _ _ _ _ _ hL1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 (hEqC2 ▸ hsNL) hRsN6
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm1, us2, rfl⟩))))))
        fun sl _ _ _ _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    refine v2_mTcLevelListEquiv (extInv := extInv) hClean extMono extFramed hm6
      (hL1 nm1 us1 rfl rfl) (hL2 nm1 us2 rfl rfl)
      (fun ec H7 m7 dyn7 hst7 hdy7 hm7 =>
        hCoreClean false false ec
          ⟨fun _ _ h => h, fun _ _ h _ => h, hst7,
           hdy7.1, hdy7.2.1, hdy7.2.2.2.1, hdy7.2.2.2.2.1, hdy7.2.2.2.2.2.1⟩
          hFv6 hm7 fun h => by cases h)
      fun leq dyn7 H7 m7 hst7 hdy7 hm7 hLeq => by
        have hst67 :
            v2SemCallStep cfg Δ fvSt6 fvSt6 dyn6 dyn7 (rcAdd1 (rcAdd1 R tN) sN) H6 H7 :=
          ⟨fun _ _ h => h, fun _ _ h _ => h, hst7,
           hdy7.1, hdy7.2.1, hdy7.2.2.2.1, hdy7.2.2.2.2.1, hdy7.2.2.2.2.2.1⟩
        cases leq
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFallbacks hst67 hm7
        · simp only [↓reduceIte]
          exact hCoreClean true true 0#32 hst67 hFv6 hm7 fun _ _ =>
            hEqC1 ▸ hEqC2 ▸ v2SemDefEqRel_of_const_equiv hmE G hConst (hLeq rfl)
  · simp only [hNmEq, decide_false, ↓reduceIte]; exact hChkFvar _

include hUses hM0

private theorem dc_defEqCore_doDelta
    {fvStD dynD HD R A F Δ k k1 tN0Raw sN0Raw tN0E sN0E mD Q}
    (hk1Lt : k1 < k) (hk1Le : k1 ≤ fl)
    (hmD : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStD dynD
      HD (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) A F Δ k1 mD)
    (hInv : v2FvStSort7 lps v fvStD ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvStD Δ ∧
      v2Sort7OrBareSort lps v tN0E ∧ v2Sort7OrBareSort lps v sN0E ∧
      LiveExprIn HD tN0Raw tN0E ∧ LiveExprIn HD sN0Raw sN0E ∧
      lkExprLC tN0E ∧ lkExprLC sN0E ∧
      tcNoLitProjMData tN0E = true ∧ tcNoLitProjMData sN0E = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tN0E sN0E)
    (hExitD : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ fvStD fvSt' dynD dyn' R HD H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tN0E sN0E) →
      scopedRecDepthExit cfg.tc (fun m'' => Q (ok, eq, err, ()) m'') m') :
    cCall (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) "lean__tc_lazy_delta_reduction"
      t4 tDeltaRes (cfg.rt, cfg.tc, tN0Raw, sN0Raw, ())
      (fun (tN, sN, dSt, dErr, ()) m6 =>
        cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt 4 (fun m7 =>
          if dErr ≠ 0#32 then
            leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
              cfg.rt cfg.tc tN sN Q (false, false, dErr, ()) m7
          else if dSt ≠ 2#32 then
            leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
              cfg.rt cfg.tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m7
          else
            leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
              cfg.rt cfg.tc tN sN Q m7) m6) mD := by
  rcases hInv with ⟨hFvD, hCpD, hS7T0, hS7S0, htN0LD, hsN0LD, hlcT0, hlcS0, hNoT0, hNoS0, hPre0⟩
  have hDeltaMem : lean__tc_lazy_delta_reduction ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mfn)
  have hBudD : kBudget 0 k1 6 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
  refine cCall_fullRec_fn hBudD hDeltaMem
    (v2Rank_lazyDeltaReduction (extInv := extInv) G hmE hConst hvPos hcl hUses hLkNi hNoSh hM0
      hClean hAccel hUnfold extMono extFramed ih hk1Le hmD
      ⟨hFvD, hCpD, hS7T0, hS7S0, htN0LD, hsN0LD, hlcT0, hlcS0, hNoT0, hNoS0, hPre0⟩
      fun tN sN dSt dErr fvSt6 dyn6 H6 m6 hst6 hFv6 hm6 hDeltaRes => ?_)
  dsimp only
  refine dc_dec1N_ok hClean hm6 4 ?_
  have hLiveD : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH HD q :=
    fun q hq => dc_live_full hmD q (dc_supp_add1 (dc_supp_add1 hq))
  have hCoreClean : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ fvSt6 fvSt' dyn6 dyn' (rcAdd1 (rcAdd1 R tN) sN) H6 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R tN) sN) A F Δ k1 m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tN0E sN0E) →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
        cfg.rt cfg.tc tN sN Q (ok, eq, err, ()) m' := by
    intro fvSt' dyn' H' m' ok eq err hst6' hFv' hm' hRes
    dsimp only [leanTcDefEqCoreClean]
    refine dc_dec1N_ok hClean hm' 2 ?_
    have hRswap : rcAdd1 (rcAdd1 R tN) sN = rcAdd1 (rcAdd1 R sN) tN := by
      funext p; unfold rcAdd1; omega
    have hm's := dc_inv_R_eq hRswap hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm's)
      (v2Sem_dec_ok (extInv := extInv) hm's extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
    have hm7' := hm7 hD7
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7')
      (v2Sem_dec_ok (extInv := extInv) hm7' extMono extFramed fun _ H8 m8 hst8 hm8 hD8 => ?_)
    have hm8' := hm8 hD8
    refine dc_dec1N_ok hClean hm8' 2 ?_
    have hstD' := v2SemCallStep_trans (v2Sem_to_noDangling hmD) hLiveD hst6
      (dc_callStep_drop_add1 (dc_callStep_drop_add1 hst6'))
    have hst'8 := msStep_trans (v2Sem_to_noDangling hm's)
      (fun q hq => dc_live_full hm's q (dc_supp_add1 (dc_supp_add1 hq)))
      (dc_msStep_drop_add1 hst7) hst8
    exact hExitD ok eq err
      (v2SemCallStep_trans (v2Sem_to_noDangling hmD) hLiveD hstD'
        (dc_callStep_of_msStep hst'8)) hFv' hm8' hRes
  by_cases hdErr : dErr ≠ 0#32
  · rw [ite_eq_left hdErr]
    exact hCoreClean false false dErr (v2SemCallStep_refl _ _ _ _ _ _) hFv6 hm6
      fun h => by cases h
  rw [ite_eq_right hdErr]
  have hdErr0 : dErr = 0#32 := Decidable.of_not_not hdErr
  obtain ⟨tNE, sNE, htNL, hsNL, hRelDT, hRelDS, hDSt1⟩ := hDeltaRes hdErr0
  by_cases hdSt2 : dSt ≠ 2#32
  · rw [ite_eq_left hdSt2]
    exact hCoreClean true (decide (dSt = 1#32)) 0#32 (v2SemCallStep_refl _ _ _ _ _ _) hFv6 hm6
      fun _ h1 => hDSt1 (of_decide_eq_true h1)
  rw [ite_eq_right hdSt2]
  have hCp6 := v2CtxCompatCastB_of_callStep hst6 hCpD
  have hwf6 := dc_wf hm6
  have hS7TN : v2Sort7OrBareSort lps v tNE := by
    rcases hS7T0 with h7 | ⟨u0, rfl⟩
    · exact v2Sort7OrBareSort_of_sort7 (hRelDT.2.2.2.2.1 (fun _ => hFv6) h7)
    · rw [hRelDT.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
  have hS7SN : v2Sort7OrBareSort lps v sNE := by
    rcases hS7S0 with h7 | ⟨u0, rfl⟩
    · exact v2Sort7OrBareSort_of_sort7 (hRelDS.2.2.2.2.1 (fun _ => hFv6) h7)
    · rw [hRelDS.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
  have hPreN := v2DefEqPre_of_whnf_r hwf6 hCp6 hRelDS
    (v2DefEqPre_of_whnf_l hwf6 hCp6 hRelDT hPre0)
  exact dc_defEqCore_afterDelta G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
    extMono extFramed ih hk1Lt hk1Le hm6
    ⟨hFv6, hCp6, hS7TN, hS7SN, htNL, hsNL, hRelDT.2.1, hRelDS.2.1, hRelDT.1, hRelDS.1, hPreN⟩
    fun ok eq err hst' hFv' hm' hRes =>
      hCoreClean ok eq err hst' hFv' hm' fun h1 h2 =>
        v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst'.1 hRelDS)
          (v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst'.1 hRelDT) (hRes h1 h2))

end

public section

/-! ## 1. Rank 7 (`lean__tc_is_def_eq_proof_irrel`) -/

theorem v2Rank_isDefEqProofIrrel {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
      LiveExprIn H s sE ∧ RcReachMs cfg.R_env R H s ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → r = 1#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, htL, hRt, hsL, hRs, hlcT, hlcS, hNoT, hNoS, hPre⟩
  have hFn : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 7 0 = (kBudget 0 k 7 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqProofIrrelSpec, cCall1]
  have hInfMem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
    (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm hFv hCp hS7T htL hRt hlcT hNoT
      (v2DefEqPre_to_inferPre_l hPre)
      fun rawT fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hokIT => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
    (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
      hQ false 0#32 ec fvSt1 dyn2 H2 m2
        ⟨hst1.1, hst1.2.1, msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst1.2.2.1 hst2,
         hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩
        hFv1 hm2 fun h => by cases h)
    fun hrawTNe hm1' => ?_
  obtain ⟨tTyE, htTyL, hInfT⟩ := hokIT hrawTNe
  have hCp1 := v2CtxCompatCastB_of_callStep hst1 hCp
  have hwf1 := dc_wf hm1'
  have hInTTy1 : ∀ id, v2LkExprHasFVar id tTyE → fvSt1 id ≠ none := fun id hid => by
    rcases v2DefEqPre_to_inferPre_l hPre with ⟨t', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
    · obtain ⟨r', _, htrR, _, _, _, _⟩ :=
        hInfT.2.2.2.2.2.2 rfl Δ t' T hwf1 (fun _ => hCp1) htr hcb hT
      exact v2Tc4_lookupFVar_in_store hm1' id (v2TrExprS_hasFVar_lookup hInfT.1 htrR id hid)
    · rw [hInfT.2.2.2.2.1 rfl u0 hEqS] at hid; cases hid
  have hTyTTy : (∃ e' T, TrExprS env cfg.lkenv lps Δ tTyE e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tTyE e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T) ∨
      ∃ u0 u0', tTyE = .sort u0 ∧ lkLevelToVLevel lps u0 = some u0' := by
    by_cases hS : ∃ u0, tTyE = .sort u0
    · obtain ⟨u0, hEqTy⟩ := hS
      rcases v2DefEqPre_to_inferPre_l hPre with ⟨t', T, htr, hcb, hT⟩ | ⟨u1, u1', hEqS, hu1'⟩
      · obtain ⟨r', _, htrR, _, _, _, _⟩ :=
          hInfT.2.2.2.2.2.2 rfl Δ t' T hwf1 (fun _ => hCp1) htr hcb hT
        rw [hEqTy] at htrR; cases htrR with | sort hu0' => exact Or.inr ⟨u0, _, hEqTy, hu0'⟩
      · have hEq1 := hInfT.2.2.2.2.1 rfl u1 hEqS
        rw [hEqTy] at hEq1; injection hEq1 with hU; subst hU
        exact Or.inr ⟨.succ u1, .succ u1', hEqTy, by simp [lkLevelToVLevel, hu1']⟩
    · have hNotS : ∀ u0, tTyE ≠ .sort u0 := fun u0 h => hS ⟨u0, h⟩
      rcases v2DefEqPre_to_inferPre_l hPre with ⟨t', T, htr, hcb, hT⟩ | ⟨u1, _, hEqS, _⟩
      · obtain ⟨r', r2, htrR, hcbR, hveqv, _, hGood⟩ :=
          hInfT.2.2.2.2.2.2 rfl Δ t' T hwf1 (fun _ => hCp1) htr hcb hT
        obtain ⟨u, _, hr2S⟩ := hGood hNotS
        obtain ⟨_, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfT.1 hInfT.2.1 hInTTy1
          (fun _ => hCp1) htrR hveqv hr2S
        exact Or.inl ⟨r', .sort u, htrR, hcbR, hr'S⟩
      · exact absurd (hInfT.2.2.2.2.1 rfl u1 hEqS) (hNotS (.succ u1))
  have hPropMem : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 6 0) (by simp [kBudget]) hPropMem
    (dc_lkIsProp_univ (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm1' hFv1 hCp1 hInfT.2.2.1.1 htTyL dc_reach_add1_root
      hInfT.2.1 hInfT.1 hTyTTy fun p fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokP => ?_)
  dsimp only
  have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst1
    (dc_callStep_drop_add1 hst2)
  by_cases hp2 : p = 2#32
  · rw [ite_eq_left hp2]
    refine v2_mTcErrCode (extInv := extInv) hClean extMono hm2 (by decide)
      fun ec H3 m3 dyn3 hext3 hdy3 hm3 => ?_
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
      (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
        hQ false 0#32 ec fvSt2 dyn3 H4 m4
          ⟨hst02.1, hst02.2.1,
           msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02.2.2.1
             (msStep_trans (v2Sem_to_noDangling hm2)
               (fun q hq => dc_live_full hm2 q (dc_supp_add1 hq))
               (msStep_of_heapExt hext3) hst4),
           hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
           hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
           hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩
          hFv2 (hm4 hD4) fun h => by cases h)
  rw [ite_eq_right hp2]
  by_cases hp1 : p ≠ 1#32
  · rw [ite_eq_left hp1]; dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 =>
        hQ true 2#32 0#32 fvSt2 dyn2 H3 m3
          (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02
            (dc_callStep_of_msStep hst3))
          hFv2 (hm3 hD3) fun _ h => absurd h (by decide))
  rw [ite_eq_right hp1]
  have hpEq1 : p = 1#32 := Decidable.of_not_not hp1
  obtain ⟨hTNotSort, hPropT⟩ := hokP hpEq1
  have hCp2 := v2CtxCompatCastB_of_callStep hst02 hCp
  have hwf2 := dc_wf hm2
  have hInfT2 := v2SemInferRel_mono_fvSt hst2.1 hInfT
  have hInTTy2 : ∀ id, v2LkExprHasFVar id tTyE → fvSt2 id ≠ none := fun id hid => by
    have hne := hInTTy1 id hid
    cases hfv : fvSt1 id with
    | none => exact absurd hfv hne
    | some d => rw [hst2.1 id d hfv]; simp
  -- Rule out Case 2 & Case 3 of `hPre`: `t` CANNOT be a type or a `.sort` if `tTy` is a Prop!
  have hCase1 : ∃ t' s' At As u1 u2,
      TrExprS env cfg.lkenv lps Δ tE t' ∧ TrExprS env cfg.lkenv lps Δ sE s' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tE t' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ sE s' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' At ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx s' As ∧
      u1.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx At (.sort u1) ∧
      u2.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx As (.sort u2) := by
    rcases hPre with h1 | ⟨t', _, u1, _, htrT, _, hcbT, _, hT, _⟩ | ⟨u1, _, _, _, hEq1, _, _, _⟩
    · exact h1
    · exfalso
      obtain ⟨r', r2, htrR, hcbR, hveqv, htR2, hGood⟩ :=
        hInfT2.2.2.2.2.2.2 rfl Δ t' (.sort u1) hwf2 (fun _ => hCp2) htrT hcbT hT
      obtain ⟨uR, huRLe, hr2S⟩ := hGood hTNotSort
      obtain ⟨hdeqR2, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfT2.1 hInfT2.2.1 hInTTy2
        (fun _ => hCp2) htrR hveqv hr2S
      have htR' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx t' r' :=
        .defeq huRLe hdeqR2 htR2
      have hr0 := hPropT Δ r' (.sort uR) hwf2 (fun _ => hCp2) htrR hcbR hr'S
      exact v2Sem_isProp_false_of_sort G hvPos hwf2 hT htR' hr0
    · exact absurd (hInfT.2.2.2.2.1 rfl u1 hEq1) (hTNotSort (.succ u1))
  obtain ⟨t', s', At, As, u1, u2, htrT, htrS, hcbT, hcbS, hT, hS, _, _, hu2, hAsS⟩ := hCase1
  have hsL2 : LiveExprIn H2 s sE := liveExprIn_mono_on hst02.2.2.1 (heapClosed_reach H _) hRs hsL
  have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm) (dc_live_full hm)
  have hRs2 : RcReachMs cfg.R_env (rcAdd1 R rawT) H2 s :=
    dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst02.2.2.1
      (fun _ h => TwoZoneReach.root h) _ hRs)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
    (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm2 hFv2 hCp2 hS7S hsL2 hRs2 hlcS hNoS
      (Or.inl ⟨s', As, htrS, hcbS, hS⟩)
      fun rawS fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokIS => ?_)
  dsimp only
  have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst02
    (dc_callStep_drop_add1 hst3)
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm3
    (fun ec H4 m4 dyn4 hst4 hdy4 hm4 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 =>
          hQ false 0#32 ec fvSt3 dyn4 H5 m5
            ⟨hst03.1, hst03.2.1,
             msStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst03.2.2.1
               (msStep_trans (v2Sem_to_noDangling hm3)
                 (fun q hq => dc_live_full hm3 q (by
                   by_cases h0 : rawS = 0#64
                   · rw [ite_eq_left h0]; exact dc_supp_add1 hq
                   · rw [ite_eq_right h0]; exact dc_supp_add1 (dc_supp_add1 hq)))
                 (dc_msStep_drop_add1 hst4) hst5),
             hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
             hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
             hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩
            hFv3 (hm5 hD5) fun h => by cases h))
    fun hrawSNe hm3' => ?_
  obtain ⟨sTyE, hsTyL, hInfS⟩ := hokIS hrawSNe
  have hCp3 := v2CtxCompatCastB_of_callStep hst03 hCp
  have hwf3 := dc_wf hm3'
  have hInfT3 := v2SemInferRel_mono_fvSt hst3.1 hInfT2
  have hInTTy3 : ∀ id, v2LkExprHasFVar id tTyE → fvSt3 id ≠ none := fun id hid => by
    have hne := hInTTy2 id hid
    cases hfv : fvSt2 id with
    | none => exact absurd hfv hne
    | some d => rw [hst3.1 id d hfv]; simp
  have hInSTy3 : ∀ id, v2LkExprHasFVar id sTyE → fvSt3 id ≠ none := fun id hid => by
    obtain ⟨r', _, htrR, _, _, _, _⟩ :=
      hInfS.2.2.2.2.2.2 rfl Δ s' As hwf3 (fun _ => hCp3) htrS hcbS hS
    exact v2Tc4_lookupFVar_in_store hm3' id (v2TrExprS_hasFVar_lookup hInfS.1 htrR id hid)
  have hPropT3 : ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
      (lkExprNoFVar tTyE = false → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δ1) →
      TrExprS env cfg.lkenv lps Δ1 tTyE e1' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ1 tTyE e1' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ1.toVCtx e1' T1 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ1.toVCtx e1' (.sort .zero) :=
    fun Δ1 e1' T1 hwfD hcpD =>
      hPropT Δ1 e1' T1 hwfD fun hnf => v2CtxCompatCastB_of_storeLe hst3.1 (hcpD hnf)
  -- Derive `rT' : Sort 0`, `rS' : Sort uS`, and `hSNotSort8` for `v2DefEqPre` + `proofIrrel`!
  obtain ⟨rT', rT2, htrRT, hcbRT, hveqT, _, hGoodT⟩ :=
    hInfT3.2.2.2.2.2.2 rfl Δ t' At hwf3 (fun _ => hCp3) htrT hcbT hT
  obtain ⟨uT, _, hrT2S⟩ := hGoodT hTNotSort
  obtain ⟨_, hrT'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfT3.1 hInfT3.2.1 hInTTy3
    (fun _ => hCp3) htrRT hveqT hrT2S
  have hrT0 := hPropT3 Δ rT' (.sort uT) hwf3 (fun _ => hCp3) htrRT hcbRT hrT'S
  obtain ⟨rS', rS2, htrRS, hcbRS, hveqS, hsRS2, hGoodS⟩ :=
    hInfS.2.2.2.2.2.2 rfl Δ s' As hwf3 (fun _ => hCp3) htrS hcbS hS
  have hSNotSort8 : ∀ u0 u0', sTyE = .sort u0 → lkLevelToVLevel lps u0 = some u0' →
      u0'.eval v ≤ 7 := by
    intro u0 u0' hEqS hu0'
    rw [hEqS] at htrRS; cases htrRS with
    | @sort _ _ u0'' hu0'' =>
      rw [hu0'] at hu0''; injection hu0'' with hEqU; subst hEqU
      cases rS2 with
      | sort u2' =>
        have hEqU' : u0'.Equiv u2' := hveqS
        have hdeqA := v2Tc4_type_uniq_castB G hvPos hwf3 hS hsRS2 hu2 hAsS
        have hS2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx (.sort u2') (.sort u2) := .trans (.symm hdeqA) hdeqA
        have h7 := v2_hasTypeCastB_sort_le7 G hvPos hwf3 hS2
        rw [hEqU' v]; exact h7
      | _ => exact False.elim hveqS
  have hrS'Sort : ∃ uS, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx rS' (.sort uS) := by
    by_cases hSs : ∃ u0, sTyE = .sort u0
    · obtain ⟨u0, hEqS⟩ := hSs
      rw [hEqS] at htrRS; cases htrRS with
      | @sort _ _ u0' hu0' =>
        have h7 := hSNotSort8 u0 u0' hEqS hu0'
        have hwfU0 := lkLevelToVLevel_wf hu0'
        exact ⟨.succ u0', .sortDF hwfU0 hwfU0 (VLevel.equiv_refl _)
          (by change u0'.eval v + 1 ≤ 8; omega)⟩
    · have hNotS : ∀ u0, sTyE ≠ .sort u0 := fun u0 h => hSs ⟨u0, h⟩
      obtain ⟨uS, _, hrS2S⟩ := hGoodS hNotS
      obtain ⟨_, hrS'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfS.1 hInfS.2.1 hInSTy3
        (fun _ => hCp3) htrRS hveqS hrS2S
      exact ⟨uS, hrS'S⟩
  obtain ⟨uS, hrS'S⟩ := hrS'Sort
  have hPreTy : v2DefEqPre bud env cfg.lkenv lps v Δ tTyE sTyE :=
    Or.inr (Or.inl ⟨rT', rS', .zero, uS, htrRT, htrRS, hcbRT, hcbRS, hrT0, hrS'S⟩)
  have hfp1 := liveFootprint_reach (v2Sem_to_noDangling hm1') (dc_live_full hm1')
  have hst13 : MsStep cfg.R_env (rcAdd1 R rawT) H1 H3 :=
    msStep_trans (v2Sem_to_noDangling hm1') (dc_live_full hm1') hst2.2.2.1 hst3.2.2.1
  have htTyL3 : LiveExprIn H3 rawT tTyE :=
    liveExprIn_mono_on hst13 (heapClosed_reach H1 _) dc_reach_add1_root htTyL
  have hRtTy3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R rawT) rawS) H3 rawT :=
    dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst13
      (fun _ h => TwoZoneReach.root h) _ dc_reach_add1_root)
  have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
    (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm3' hFv3 hCp3
      (Or.inl ⟨hInfT3.2.2.1.1, hInfS.2.2.1.1⟩)
      htTyL3 hRtTy3 hsTyL dc_reach_add1_root hInfT3.2.1 hInfS.2.1 hInfT3.1 hInfS.1 hPreTy
      fun okD eqD errD fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hokD => ?_)
  dsimp only
  have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst03
    (dc_callStep_drop_add1 (dc_callStep_drop_add1 hst4))
  have hDec2Ret : ∀ okRet rRet errRet,
      (okRet = true → rRet = 1#32 → v2SemDefEqRel bud env cfg.lkenv lps v fvSt4 tE sE) →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt rawS
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt rawT
          (fun m' => Q (okRet, rRet, errRet, ()) m')) m4 := by
    intro okRet rRet errRet hRes
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hm5' := hm5 hD5
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
      (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 =>
        hQ okRet rRet errRet fvSt4 dyn4 H6 m6
          (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dc_live_full hm) hst04
            (dc_callStep_of_msStep (msStep_trans (v2Sem_to_noDangling hm4)
              (fun q hq => dc_live_full hm4 q (dc_supp_add1 (dc_supp_add1 hq)))
              (dc_msStep_drop_add1 hst5) hst6)))
          hFv4 (hm6 hD6) hRes)
  cases okD
  · simp only [↓reduceIte]; exact hDec2Ret false 0#32 errD fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases eqD
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hDec2Ret true 0#32 0#32 fun _ h => absurd h (by decide)
    · simp only [↓reduceIte]
      refine hDec2Ret true 1#32 0#32 fun _ _ => ?_
      exact v2SemDefEqRel_of_proofIrrel hmE G hConst hvPos
        (fun id hid => by
          have hne := hInTTy3 id hid
          cases hfv : fvSt3 id with
          | none => exact absurd hfv hne
          | some d => rw [hst4.1 id d hfv]; simp)
        (fun id hid => by
          have hne := hInSTy3 id hid
          cases hfv : fvSt3 id with
          | none => exact absurd hfv hne
          | some d => rw [hst4.1 id d hfv]; simp)
        (v2SemInferRel_mono_fvSt hst4.1 hInfT3)
        (v2SemInferRel_mono_fvSt hst4.1 hInfS)
        hTNotSort hSNotSort8
        (fun Δ1 e1' T1 hwfD hcpD =>
          hPropT3 Δ1 e1' T1 hwfD fun hnf => v2CtxCompatCastB_of_storeLe hst4.1 (hcpD hnf))
        (hokD rfl rfl)

/-! ## 2. Cut #3 Capstone (`lean__tc_is_def_eq_core` at `k ≤ fl + 1`) -/

theorem v2Cut_isDefEqCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed) (hUses : EnvUsesOnlyDeclared env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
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
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl + 1)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hSort : v2DefEqSortOk lps v tE sE)
    (htL : LiveExprIn H t tE) (hRt : RcReachMs cfg.R_env R H t)
    (hsL : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hPre : v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 0 0 = (kBudget 0 k 0 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [lkTcDefEqExtStepEnv, leanTcIsDefEqCoreSpec, cCall0]
  refine v2_scopedRecDepthEnter (extInv := extInv) hClean extMono hm
    (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
      v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide)
        fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
          hQ false false ec fvSt dyn2 H2 m2
            ⟨fun _ _ h => h, fun _ _ h _ => h,
             msStep_of_heapExt (hext1.trans hext2),
             hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
             hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
             hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv hm2 fun h => by cases h)
    fun m1 _ hk1Lt hm1 => ?_
  let k1 := dyn.fl.toNat - 1
  have hk1Le : k1 ≤ fl := by omega
  have hRecEq : (dyn.recD + 1#64) - 1#64 = dyn.recD := by bv_omega
  have hExitRet : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ fvSt fvSt'
        { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 } dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      scopedRecDepthExit cfg.tc (fun m'' => Q (ok, eq, err, ()) m'') m' := by
    intro fvSt' dyn' H' m' ok eq err hst' hFv' hm' hRes
    refine v2_scopedRecDepthExit hm' fun m'' hm'' =>
      hQ ok eq err fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
        ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1, hst'.2.2.2.2.2.1,
         by dsimp only; rw [hst'.2.2.2.2.2.2.1, hRecEq], hst'.2.2.2.2.2.2.2⟩
        hFv' (v2TcSemInvB_mono (by omega) hm'') hRes
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_sync_env" t1 [])
    hClean mext_syncEnv (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_syncEnv_ok hm1 ?_)
  intro _
  have hQuickMem : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hBudQ : kBudget 0 k1 3 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
  refine cCall_fullRec_fn hBudQ hQuickMem
    (v2Rank_quickIsDefEq (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed
      ih hk1Le hm1 ⟨hFv, hCp, hSort, htL, hRt, hsL, hRs, hlcT, hlcS, hNoT, hNoS, hPre⟩
      fun okQ rQ errQ fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokQ hUndefQ => ?_)
  dsimp only
  cases okQ
  · simp only [↓reduceIte]; exact hExitRet false false errQ hst2 hFv2 hm2 fun h => by cases h
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hr2 : rQ ≠ 2#32
  · rw [ite_eq_left hr2]
    exact hExitRet true (decide (rQ = 1#32)) 0#32 hst2 hFv2 hm2 fun _ h1 =>
      hokQ rfl (of_decide_eq_true h1)
  rw [ite_eq_right hr2]
  have hrQ2 : rQ = 2#32 := Decidable.of_not_not hr2
  obtain ⟨hS7T, hS7S⟩ := hUndefQ rfl hrQ2
  have hCp2 := v2CtxCompatCastB_of_callStep hst2 hCp
  have htL2 : LiveExprIn H2 t tE := liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRt htL
  have hsL2 : LiveExprIn H2 s sE := liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRs hsL
  have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm1) (dc_live_full hm1)
  have hRt2 : RcReachMs cfg.R_env R H2 t :=
    UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst2.2.2.1
      (fun _ h => TwoZoneReach.root h) _ hRt
  have hRs2 : RcReachMs cfg.R_env R H2 s :=
    UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst2.2.2.1
      (fun _ h => TwoZoneReach.root h) _ hRs
  -- Main `leanTcDefEqCoreAfterBool` continuation (since `s` is never `Bool.true`!).
  have hAfterBool : leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
      cfg.rt cfg.tc t s Q m2 := by
    dsimp only [leanTcDefEqCoreAfterBool]
    have hPiMem : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hBudPi : kBudget 0 k1 7 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBudPi hPiMem
      (v2Rank_isDefEqProofIrrel (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hClean
        hAccel hUnfold extMono extFramed ih hk1Le hm2
        ⟨hFv2, hCp2, hS7T, hS7S, htL2, hRt2, hsL2, hRs2, hlcT, hlcS, hNoT, hNoS, hPre⟩
        fun okP piR errP fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokP => ?_)
    dsimp only
    have hst13 := v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst2 hst3
    cases okP
    · simp only [↓reduceIte]; exact hExitRet false false errP hst13 hFv3 hm3 fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hpi2 : piR ≠ 2#32
    · rw [ite_eq_left hpi2]
      exact hExitRet true (decide (piR = 1#32)) 0#32 hst13 hFv3 hm3 fun _ h1 =>
        hokP rfl (of_decide_eq_true h1)
    rw [ite_eq_right hpi2]; dsimp only [cCall1]
    have hCp3 := v2CtxCompatCastB_of_callStep hst13 hCp
    have htL3 : LiveExprIn H3 t tE := liveExprIn_mono_on hst13.2.2.1 (heapClosed_reach H _) hRt htL
    have hsL3 : LiveExprIn H3 s sE := liveExprIn_mono_on hst13.2.2.1 (heapClosed_reach H _) hRs hsL
    have hRt3 : RcReachMs cfg.R_env R H3 t :=
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst13.2.2.1
        (fun _ h => TwoZoneReach.root h) _ hRt
    have hRs3 : RcReachMs cfg.R_env R H3 s :=
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst13.2.2.1
        (fun _ h => TwoZoneReach.root h) _ hRs
    have hWcMem : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hBudWc : kBudget 0 k1 2 0 ≤ kBudget 0 k 0 0 - 1 := by simp [kBudget]; omega
    refine cCall_fullRec_fn hBudWc hWcMem
      (v2Rank_lkWhnfCore (extInv := extInv) hClean extMono ih hk1Le hm3 hFv3 hCp3 hS7T
        htL3 hRt3 hlcT hNoT (v2DefEqPre_to_whnfPre_l hPre)
        fun tN0Raw fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hokWt => ?_)
    dsimp only
    have hst14 := v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst13 hst4
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm4
      (fun ec H5 m5 dyn5 hst5 hdy5 hm5 =>
        hExitRet false false ec
          ⟨hst14.1, hst14.2.1,
           msStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst14.2.2.1 hst5,
           hdy5.1.trans hst14.2.2.2.1, hdy5.2.1.trans hst14.2.2.2.2.1,
           hdy5.2.2.2.1.trans hst14.2.2.2.2.2.1, hdy5.2.2.2.2.1.trans hst14.2.2.2.2.2.2.1,
           hdy5.2.2.2.2.2.1.trans hst14.2.2.2.2.2.2.2⟩
          hFv4 hm5 fun h => by cases h)
      fun htN0Ne hm4' => ?_
    obtain ⟨tN0E, htN0L, hRelWt⟩ := hokWt htN0Ne
    have hCp4 := v2CtxCompatCastB_of_callStep hst14 hCp
    have hsL4 : LiveExprIn H4 s sE := liveExprIn_mono_on hst14.2.2.1 (heapClosed_reach H _) hRs hsL
    have hRs4 : RcReachMs cfg.R_env (rcAdd1 R tN0Raw) H4 s :=
      dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst14.2.2.1
        (fun _ h => TwoZoneReach.root h) _ hRs)
    refine cCall_fullRec_fn hBudWc hWcMem
      (v2Rank_lkWhnfCore (extInv := extInv) hClean extMono ih hk1Le hm4' hFv4 hCp4 hS7S
        hsL4 hRs4 hlcS hNoS (v2DefEqPre_to_whnfPre_r hPre)
        fun sN0Raw fvSt5 dyn5 H5 m5 hst5 hFv5 hm5 hokWs => ?_)
    dsimp only
    have hst15 := v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst14
      (dc_callStep_drop_add1 hst5)
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm5
      (fun ec H6 m6 dyn6 hst6 hdy6 hm6 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
          (v2Sem_dec_ok (extInv := extInv) hm6 extMono extFramed fun _ H7 m7 hst7 hm7 hD7 =>
            hExitRet false false ec
              ⟨hst15.1, hst15.2.1,
               msStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst15.2.2.1
                 (msStep_trans (v2Sem_to_noDangling hm5)
                   (fun q hq => dc_live_full hm5 q (by
                     by_cases h0 : sN0Raw = 0#64
                     · rw [ite_eq_left h0]; exact dc_supp_add1 hq
                     · rw [ite_eq_right h0]; exact dc_supp_add1 (dc_supp_add1 hq)))
                   (dc_msStep_drop_add1 hst6) hst7),
               hdy6.1.trans hst15.2.2.2.1, hdy6.2.1.trans hst15.2.2.2.2.1,
               hdy6.2.2.2.1.trans hst15.2.2.2.2.2.1, hdy6.2.2.2.2.1.trans hst15.2.2.2.2.2.2.1,
               hdy6.2.2.2.2.2.1.trans hst15.2.2.2.2.2.2.2⟩
              hFv5 (hm7 hD7) fun h => by cases h))
      fun hsN0Ne hm5' => ?_
    obtain ⟨sN0E, hsN0L, hRelWs⟩ := hokWs hsN0Ne
    have hCp5 := v2CtxCompatCastB_of_callStep hst15 hCp
    have hwf5 := dc_wf hm5'
    have hRelWt5 := v2SemWhnfRel_mono_fvSt hst5.1 hRelWt
    have hS7T0 : v2Sort7OrBareSort lps v tN0E := by
      rcases hS7T with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (hRelWt5.2.2.2.2.1 (fun _ => hFv5) h7)
      · rw [hRelWt5.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hS7S0 : v2Sort7OrBareSort lps v sN0E := by
      rcases hS7S with h7 | ⟨u0, rfl⟩
      · exact v2Sort7OrBareSort_of_sort7 (hRelWs.2.2.2.2.1 (fun _ => hFv5) h7)
      · rw [hRelWs.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
    have hPre0 := v2DefEqPre_of_whnf_r hwf5 hCp5 hRelWs
      (v2DefEqPre_of_whnf_l hwf5 hCp5 hRelWt5 hPre)
    have hfp4 := liveFootprint_reach (v2Sem_to_noDangling hm4') (dc_live_full hm4')
    have htN0L5 : LiveExprIn H5 tN0Raw tN0E :=
      liveExprIn_mono_on hst5.2.2.1 (heapClosed_reach H4 _) dc_reach_add1_root htN0L
    have hRtN05 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) H5 tN0Raw :=
      dc_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp4.2, hfp4.1⟩ hst5.2.2.1
        (fun _ h => TwoZoneReach.root h) _ dc_reach_add1_root)
    -- `doDelta` continuation from `hm5'` (called either directly or after `quick_is_def_eq`).
    have hDoDelta : ∀ {fvStD dynD HD mD},
        v2SemCallStep cfg Δ fvSt5 fvStD dyn5 dynD (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) H5 HD →
        v2FvStSort7 lps v fvStD →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStD dynD
          HD (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) A F Δ k1 mD →
        cCall (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) "lean__tc_lazy_delta_reduction"
          t4 tDeltaRes (cfg.rt, cfg.tc, tN0Raw, sN0Raw, ())
          (fun (tN, sN, dSt, dErr, ()) m6 =>
            cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt 4 (fun m7 =>
              if dErr ≠ 0#32 then
                leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                  cfg.rt cfg.tc tN sN Q (false, false, dErr, ()) m7
              else if dSt ≠ 2#32 then
                leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                  cfg.rt cfg.tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m7
              else
                leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1))
                  cfg.rt cfg.tc tN sN Q m7) m6) mD := by
      intro fvStD dynD HD mD hst5D hFvD hmD
      have hst1D := v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst15
        (dc_callStep_drop_add1 (dc_callStep_drop_add1 hst5D))
      have hCpD := v2CtxCompatCastB_of_callStep hst1D hCp
      have htN0LD : LiveExprIn HD tN0Raw tN0E :=
        liveExprIn_mono_on hst5D.2.2.1 (heapClosed_reach H5 _) hRtN05 htN0L5
      have hsN0LD : LiveExprIn HD sN0Raw sN0E :=
        liveExprIn_mono_on hst5D.2.2.1 (heapClosed_reach H5 _) dc_reach_add1_root hsN0L
      exact dc_defEqCore_doDelta G hmE hConst hvPos hcl hUses hLkNi hNoSh hM0 hClean
        hAccel hUnfold extMono extFramed ih hk1Lt hk1Le hmD
        ⟨hFvD, hCpD, hS7T0, hS7S0, htN0LD, hsN0LD, hRelWt5.2.1, hRelWs.2.1,
         hRelWt5.1, hRelWs.1, hPre0⟩
        fun ok eq err hstD' hFv' hm' hRes =>
          hExitRet ok eq err
            (v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst1D hstD')
            hFv' hm' fun h1 h2 =>
              v2SemDefEqRel_of_whnf_r
                (v2SemWhnfRel_mono_fvSt (fun id d h => hstD'.1 id d (hst5D.1 id d h)) hRelWs)
                (v2SemDefEqRel_of_whnf_l
                  (v2SemWhnfRel_mono_fvSt (fun id d h => hstD'.1 id d (hst5D.1 id d h)) hRelWt5)
                  (hRes h1 h2))
    by_cases hChg0 : tN0Raw ≠ t ∨ sN0Raw ≠ s
    · rw [ite_eq_left hChg0]
      refine cCall_fullRec_fn hBudQ hQuickMem
        (v2Rank_quickIsDefEq (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed
          ih hk1Le hm5' ⟨hFv5, hCp5, Or.inl ⟨hS7T0, hS7S0⟩, htN0L5, hRtN05, hsN0L,
            dc_reach_add1_root, hRelWt5.2.1, hRelWs.2.1, hRelWt5.1, hRelWs.1, hPre0⟩
          fun okQ2 rQ2 errQ2 fvSt6 dyn6 H6 m6 hst6 hFv6 hm6 hokQ2 _ => ?_)
      dsimp only
      have hDec2Q : ∀ okR eqR errR,
          (okR = true → eqR = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt6 tE sE) →
          cDec (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt tN0Raw
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt sN0Raw
              (cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt 2
                (scopedRecDepthExit cfg.tc (fun m' => Q (okR, eqR, errR, ()) m')))) m6 := by
        intro okR eqR errR hRes
        have hRswap : rcAdd1 (rcAdd1 R tN0Raw) sN0Raw = rcAdd1 (rcAdd1 R sN0Raw) tN0Raw := by
          funext p; unfold rcAdd1; omega
        have hm6s := dc_inv_R_eq hRswap hm6
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6s)
          (v2Sem_dec_ok (extInv := extInv) hm6s extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
        have hm7' := hm7 hD7
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7')
          (v2Sem_dec_ok (extInv := extInv) hm7' extMono extFramed fun _ H8 m8 hst8 hm8 hD8 => ?_)
        have hm8' := hm8 hD8
        refine dc_dec1N_ok hClean hm8' 2 ?_
        have hst16 := v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst15
          (dc_callStep_drop_add1 (dc_callStep_drop_add1 hst6))
        have hst68 := msStep_trans (v2Sem_to_noDangling hm6s)
          (fun q hq => dc_live_full hm6s q (dc_supp_add1 (dc_supp_add1 hq)))
          (dc_msStep_drop_add1 hst7) hst8
        exact hExitRet okR eqR errR
          (v2SemCallStep_trans (v2Sem_to_noDangling hm1) (dc_live_full hm1) hst16
            (dc_callStep_of_msStep hst68)) hFv6 hm8' hRes
      cases okQ2
      · simp only [↓reduceIte]; exact hDec2Q false false errQ2 fun h => by cases h
      simp only [Bool.true_eq_false, ↓reduceIte]
      by_cases hq2 : rQ2 ≠ 2#32
      · rw [ite_eq_left hq2]
        exact hDec2Q true (decide (rQ2 = 1#32)) 0#32 fun _ h1 =>
          v2SemDefEqRel_of_whnf_r (v2SemWhnfRel_mono_fvSt hst6.1 hRelWs)
            (v2SemDefEqRel_of_whnf_l (v2SemWhnfRel_mono_fvSt hst6.1 hRelWt5)
              (hokQ2 rfl (of_decide_eq_true h1)))
      · rw [ite_eq_right hq2]; exact hDoDelta hst6 hFv6 hm6
    · rw [ite_eq_right hChg0]; exact hDoDelta (v2SemCallStep_refl _ _ _ _ _ _) hFv5 hm5'
  -- Bool-true shortcut check (`s` is NEVER `Bool.true` by `hNoSh` + `hUses` + `v2DefEqPre`!).
  have hChkBool : ∀ (onBool : Mem 64 → Prop),
      cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) "lk_tc_is_bool_true" t1 i32
      (s, ()) (fun bs m3 => if bs = 0#32 then leanTcDefEqCoreAfterBool
        (lkTcFullStepPrev Γext (kBudget 0 k 0 0 - 1)) cfg.rt cfg.tc t s Q m3
        else onBool m3) m2 := by
    intro onBool
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_bool_true" t1 [i32])
      hClean mext_isBoolTrue (by decide) (by decide) (v2Sem_to_roDisj hm2)
      (v2Sem_isBoolTrue_ok hm2 hsL2 fun bs hbs => ?_)
    dsimp only; intro _
    have hbs0 : bs = 0#32 := Decidable.byContradiction fun hne => by
      obtain ⟨us, hEqB⟩ := hbs hne
      exact (v2Sem_noKernelHook_of_defEqPre_r hmE hUses hNoSh (dc_wf hm2) hPre).1 us hEqB
    rw [ite_eq_left hbs0]; exact hAfterBool
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_fvar" t1 [i32])
    hClean mext_hasFvar (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_hasFvar_ok hm2 htL2 fun hfv _ => ?_)
  dsimp only; intro _
  by_cases hfvNe : hfv ≠ 0#32
  · rw [ite_eq_left hfvNe]; dsimp only [mRd32]
    obtain ⟨Re, hRe, _⟩ := v2Sem_inv_eager hm2
    refine ⟨dyn2.er, Re, hRe, ?_⟩
    by_cases her : dyn2.er ≠ 0#32
    · rw [ite_eq_left her]; exact hChkBool _
    · rw [ite_eq_right her]; exact hAfterBool
  · rw [ite_eq_right hfvNe]; exact hChkBool _

end

#assert_std3 v2Rank_isDefEqProofIrrel
#assert_std3 v2Cut_isDefEqCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqCut
