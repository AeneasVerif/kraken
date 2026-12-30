/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDead
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19d: `is_def_eq_args`, `is_def_eq_app`, &
`try_eta_expansion_core`
(`SingleFile/UnivV2Tc4Part2DefEqApp`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2Rank_isDefEqArgs` (`rk = 2`): `lean__tc_is_def_eq_args`
2. `v2Rank_isDefEqApp` (`rk = 2`): `lean__tc_is_def_eq_app`
3. `v2Rank_tryEtaExpansionCore` (`rk = 11`): `lean__tc_try_eta_expansion_core`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqApp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
  TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp BufTok bufA bufF heapReach_mono_root u64VecMem
  array64_frame_rd64)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs lkExprGetAppFn
  liveExprIn_ne_zero)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2Whnf
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2DefEqLower
open UnivV2Tc4Part2DefEqMeta
open UnivV2Tc4Part2DefEqDead
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqApp leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_tag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_get : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_inc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_u64VecFree : Extern.mk "lk_tc_u64_vec_free" t2 [] ∈ lkTcFullRecMod.externs
  := by mext
private theorem mext_getAppNumArgs :
    Extern.mk "lk_expr_get_app_num_args" t1 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_u64VecAlloc :
    Extern.mk "lk_tc_u64_vec_alloc" t3 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_u64VecFillFwd :
    Extern.mk "lk_tc_u64_vec_fill_fwd" t3 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_box : Extern.mk "lk_box" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkBVar : Extern.mk "lk_expr_mk_bvar" t2 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkApp : Extern.mk "lk_expr_mk_app" t3 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_binderInfo : Extern.mk "lk_expr_binder_info" t1 [i32] ∈ lkTcFullRecMod.externs
  := by mext
private theorem mext_mkLam :
    Extern.mk "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext

private theorem da_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem da_msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => da_supp_add1 hq)

private theorem da_reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem da_reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun _ hq => da_supp_add1 hq) p h

private theorem da_reach_of_heapLe {R : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
    (hle : LkHeapLe H0 H1) : ∀ {p}, HeapReach H0 R p → HeapReach H1 R p := by
  have hm : LkHeapMono H0 H1 := fun p o ho =>
    let ⟨o', h1, h2, h3, h4, _⟩ := hle p o trivial ho; ⟨o', h1, h3, h4, h2⟩
  intro p h; induction h with
  | root hr => exact TwoZoneReach.root hr
  | @step a b _ hab ih =>
    refine TwoZoneReach.step ih ?_
    rcases hab with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨tag, objs, sc, lkTwoZoneCtor_mono hm hc, hmem⟩
    · exact Or.inr ⟨elems, lkArrayPtrs_mono hm ha, hmem⟩

private theorem da_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem da_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem da_wf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

private theorem da_callStep_of_heapExt {cfg Δ fvSt dyn R H1 H2} (h : LkHeapExt H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, msStep_of_heapExt h, rfl, rfl, rfl, rfl, rfl⟩

private theorem da_callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem da_callStep_drop_add1 {cfg Δ fvSt1 fvSt2 dyn1 dyn2 R x H1 H2}
    (h : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 (rcAdd1 R x) H1 H2) :
    v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2 :=
  ⟨h.1, h.2.1, da_msStep_drop_add1 h.2.2.1, h.2.2.2⟩

private theorem da_bufF_rd64 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k data capB ptrs m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (hd0 : data ≠ 0#64) (i : Nat) (hi : i < ptrs.length) :
    ∃ R1, (cell64 (data + BitVec.ofNat 64 (8 * i)) (ptrs[i]'hi) ⋆ R1) m := by
  rcases hm with ⟨_, mVF, _, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  rw [bufF, ite_eq_right hd0] at hVF
  have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
  unfold u64VecMem at h1
  simpa [Nat.mul_comm] using array64_frame_rd64 (by fperm h1) i hi

private theorem da_bufF2_rd64_outer {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k d1 c1 p1 d2 c2 p2 m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA (bufA A d1 c1) d2 c2) (bufF d2 c2 p2 (bufF d1 c1 p1 F)) Δ k m)
    (hd1 : d1 ≠ 0#64) (i : Nat) (hi : i < p1.length) :
    ∃ R1, (cell64 (d1 + BitVec.ofNat 64 (8 * i)) (p1[i]'hi) ⋆ R1) m := by
  rcases hm with ⟨_, mVF, _, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
  by_cases hd2 : d2 = 0#64
  · rw [bufF, ite_eq_left hd2, bufF, ite_eq_right hd1] at h1
    unfold u64VecMem at h1; simpa [Nat.mul_comm] using array64_frame_rd64 (by fperm h1) i hi
  · rw [bufF, ite_eq_right hd2, bufF, ite_eq_right hd1] at h1
    unfold u64VecMem at h1; simpa [Nat.mul_comm] using array64_frame_rd64 (by fperm h1) i hi

private theorem da_listLive_get {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → ∀ (i : Nat) (h1 : i < es.length) (h2 : i < ps.length),
        LiveExprIn H (ps[i]'h2) (es[i]'h1)
  | [], [], _, _, h1, _ => by cases h1
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, _ :: _, ⟨h1, h2⟩, 0, _, _ => h1
  | _ :: _, _ :: _, ⟨_, h2⟩, i + 1, hi1, hi2 =>
      da_listLive_get h2 i (by simp at hi1; omega) (by simp at hi2; omega)

private def da_appDepth : LkExpr → Nat
  | .app f _ => da_appDepth f + 1
  | _ => 0

private theorem da_exprMkBVar0_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar 0)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.rt, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  apply UnivMpzBoundLeEnv.sfMpzBoundLe_lift_full (UnivTcZeroAlgBase.sfFullCompiledTcEnv_algExpr
    Ψ).hMkBVar
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub _ hSt hmTZ hRep => ?_
  have hsc : isTaggedScalar 1#64 = true := by decide
  have hn0 : LiveNatIn H_real 1#64 0 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  refine UnivMpzBoundLeCtors.lkAlgLe_expr_mk_bvar hSt hn0 hsc hmTZ fun r H' m' hPin _ hSt' hm' hres
    => ?_
  have hB0 : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H_real
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hBbase : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    UnivMpzBoundLeBase.lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hPin.1.to_on hSt'.2.2.2.2.1
  have hB' : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R q
               else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact UnivMpzBoundLeNats.lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 _ _ (hres hr0)).2
          (UnivMpzBoundLeNats.lkExprNatsBound_of_bvar_lt64 (by decide)))
  obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
  exact hQ r (UnivMpzBoundLeReach.lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 =>
    UnivMpzBoundLeReach.liveExprIn_mask_iff.mpr (UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub
      hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact UnivTcWhnfDeepWpBase.rcAdd1_self_pos _ r))
      (hres hr0))

private theorem da_collectAppArgs_app {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e f0 a0 m}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e (.app f0 a0)) (hRe : RcReachMs cfg.R_env R H e)
    (hOom : ∀ m1, v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz capB hd hdE ptrs argEs m1,
      argEs ≠ [] → (data = 0#64 → sz = 0#64 ∧ ptrs = [] ∧ argEs = []) →
      sz.toNat ≤ 0x01000000 → ptrs.length = sz.toNat → argEs.length = ptrs.length →
      LkExpr.app f0 a0 = lkMkAppSpine hdE argEs →
      BufTok A data capB ptrs →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H argEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H R (bufA A data capB) (bufF data capB ptrs F) Δ k m1 →
      cont data sz hd m1) :
    collectAppArgsSpec (lkTcFullStepPrev Γext n) cfg.rt e cont m := by
  dsimp only [collectAppArgsSpec, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_num_args" t1 [i64])
    hClean mext_getAppNumArgs (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppNumArgs_ok hm he fun sz hsz _ _ _ _ => ?_)
  dsimp only
  have hszPos : 0 < sz.toNat := by
    rw [hsz]; simp [Core.ProofsCoreAlgReplace.lkExprAppNumArgs]
  have hszNe0 : sz ≠ 0#64 := fun h => by subst h; simp at hszPos
  rw [ite_eq_right hszNe0]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_alloc" t3 [i64])
    hClean mext_u64VecAlloc (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_u64VecAlloc_fresh_ok hm hszNe0 fun raw m1 hres hD1 => ?_)
  dsimp only
  rcases hres with ⟨rfl, hm1⟩ | ⟨capB, old, hrawNe, holdLen, hszLe, htok, hm1⟩
  · rw [ite_eq_left rfl]; exact hOom m1 (hm1 hD1)
  · rw [ite_eq_right hrawNe]
    have hm1' := hm1 hD1
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" t3 [i64])
      hClean mext_u64VecFillFwd (by decide) (by decide) (v2Sem_to_roDisj hm1')
      (v2Sem_u64VecFillFwd_ok hm1' he hRe hrawNe holdLen hsz hszLe
        fun hd hdE ptrs argEs m2 hplen halen hsp hhd hRhd hlive hptrs hm2 hD2 => ?_)
    have hArgNe : argEs ≠ [] := fun h => by subst h; simp at halen; omega
    have htok' : BufTok A raw capB ptrs := fun hr => by
      have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hplen, ← holdLen], h4⟩
    exact hOk raw sz capB hd hdE ptrs argEs m2 hArgNe (fun h => absurd h hrawNe)
      hszLe hplen halen hsp htok' hhd hRhd hlive hptrs (hm2 hD2)

private theorem da_app_fn_case1 {bud env lkenv lps v fvSt Δ fE aE}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : UnivTcCicUnifiedWpBase.SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v fvSt Δ)
    (hIn : ∀ id, v2LkExprHasFVar id fE → fvSt id ≠ none)
    (hlc : lkExprLC (.app fE aE)) (hNo : tcNoLitProjMData (.app fE aE) = true)
    (hS7 : v2Sort7Type lps v (.app fE aE))
    (hPre : v2DefEqPre bud env lkenv lps v Δ (.app fE aE) (.app fE aE)) :
    ∃ fn' At u1,
      TrExprS env lkenv lps Δ fE fn' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fE fn' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx fn' At ∧
      u1.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx At (.sort u1) ∧
      lkExprLC fE ∧ tcNoLitProjMData fE = true ∧ v2Sort7Type lps v fE := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlc
  simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
  have hOf : ∀ {t' At}, TrExprS env lkenv lps Δ (.app fE aE) t' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.app fE aE) t' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' At →
      ∃ fn' AtF u1,
        TrExprS env lkenv lps Δ fE fn' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fE fn' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx fn' AtF ∧
        u1.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx AtF (.sort u1) ∧
        lkExprLC fE ∧ tcNoLitProjMData fE = true ∧ v2Sort7Type lps v fE := by
    intro t' At ht hcb hT
    cases ht with | app htrF _ =>
    cases hcb with | app hcbF _ =>
    obtain ⟨A1, B1, hf1, _⟩ := hmE.metaCast.app_inv hT
    obtain ⟨uA1, uB1, _, _, hIm1, _, _, hPi1S⟩ :=
      v2_sort7_hasTypeCastB_pi_wellSorted G hmE hConst hLkNi hvPos hwf hcp hIn
        hlc.1 hNo.1 hS7.1 htrF hf1
    exact ⟨_, .forallE A1 B1, .imax uA1 uB1, htrF, hcbF, hf1, hIm1, hPi1S, hlc.1, hNo.1, hS7.1⟩
  rcases hPre with ⟨_, _, _, _, _, _, ht, _, hcb, _, hT, _, _, _, _, _⟩ |
    ⟨_, _, _, _, ht, _, hcb, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
  · exact hOf ht hcb hT
  · exact hOf ht hcb hT
  · cases h1

private theorem da_appSpine_hd_case1 {bud env lkenv lps v fvSt Δ}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : UnivTcCicUnifiedWpBase.SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v fvSt Δ)
    {fnE : LkExpr} :
    ∀ {argEs : List LkExpr}, argEs ≠ [] →
      (∀ id, v2LkExprHasFVar id (lkMkAppSpine fnE argEs) → fvSt id ≠ none) →
      lkExprLC (lkMkAppSpine fnE argEs) → tcNoLitProjMData (lkMkAppSpine fnE argEs) = true →
      v2Sort7Type lps v (lkMkAppSpine fnE argEs) →
      v2DefEqPre bud env lkenv lps v Δ (lkMkAppSpine fnE argEs) (lkMkAppSpine fnE argEs) →
      ∃ fn' At u1,
        TrExprS env lkenv lps Δ fnE fn' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fnE fn' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx fn' At ∧
        u1.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx At (.sort u1) ∧
        lkExprLC fnE ∧ tcNoLitProjMData fnE = true ∧ v2Sort7Type lps v fnE := by
  intro argEs hne hIn hlc hNo hS7 hPre
  obtain ⟨pre, a, hargEq⟩ : ∃ pre a, argEs = pre ++ [a] := by
    rcases List.eq_nil_or_concat argEs with rfl | ⟨pre, a, h⟩
    · exact absurd rfl hne
    · exact ⟨pre, a, by simpa [List.concat_eq_append] using h⟩
  have hSp : lkMkAppSpine fnE argEs = .app (lkMkAppSpine fnE pre) a := by
    rw [hargEq]; simp [lkMkAppSpine, List.foldl_append]
  rw [hSp] at hIn hlc hNo hS7 hPre
  obtain ⟨fn', At, u1, htr, hcb, hT, hu1, hAtS, hlcP, hNoP, hS7P⟩ :=
    da_app_fn_case1 G hmE hConst hLkNi hvPos hwf hcp
      (fun id hid => hIn id (Or.inl hid)) hlc hNo hS7 hPre
  by_cases hpre0 : pre = []
  · subst hpre0
    refine ⟨fn', At, u1, ?_, ?_, hT, hu1, hAtS, ?_, ?_, ?_⟩
    · simpa [lkMkAppSpine] using htr
    · simpa [lkMkAppSpine] using hcb
    · simpa [lkMkAppSpine] using hlcP
    · simpa [lkMkAppSpine] using hNoP
    · simpa [lkMkAppSpine] using hS7P
  · exact da_appSpine_hd_case1 G hmE hConst hLkNi hvPos hwf hcp hpre0
      (fun id hid => hIn id (Or.inl hid)) hlcP hNoP hS7P
      (Or.inl ⟨fn', fn', At, At, u1, u1, htr, htr, hcb, hcb, hT, hT, hu1, hAtS, hu1, hAtS⟩)
termination_by argEs => argEs.length
decreasing_by rw [hargEq]; simp

public section

/-! ## 1. Rank 2 (`lean__tc_is_def_eq_args`) -/

theorem v2Rank_isDefEqArgs {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hvPos : ∀ i < lps.length, 1 ≤ v i)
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
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7Type lps v tE ∧ v2Sort7Type lps v sE ∧
      LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
      LiveExprIn H s sE ∧ RcReachMs cfg.R_env R H s ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE ∧
      v2SemDefEqRel bud env cfg.lkenv lps v fvSt (lkExprGetAppFn tE) (lkExprGetAppFn sE))
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lean__tc_is_def_eq_args" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_def_eq_args ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqArgsSpec]
  have hLoop : ∀ (n : Nat) {fvSt dyn H t s tE sE m}, da_appDepth tE ≤ n →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m →
      (v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
        v2Sort7Type lps v tE ∧ v2Sort7Type lps v sE ∧
        LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
        LiveExprIn H s sE ∧ RcReachMs cfg.R_env R H s ∧
        lkExprLC tE ∧ lkExprLC sE ∧
        tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
        v2DefEqPre bud env cfg.lkenv lps v Δ tE sE ∧
        v2SemDefEqRel bud env cfg.lkenv lps v fvSt (lkExprGetAppFn tE) (lkExprGetAppFn sE)) →
      (∀ ok eq err fvSt' dyn' H' m',
        v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
        (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc Q
        (n + 1) t s m := by
    intro n; induction n with
    | zero =>
      intro fvSt dyn H t s tE sE m hdep hm hI hQ0
      rcases hI with ⟨hFv, _, _, _, ht, _, hs, _, _, _, _, _, _, hHead⟩
      dsimp only [leanTcDefEqArgsLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
          fun tt _ _ _ _ _ h5 _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hne5t : tt ≠ 5#32 := fun h => by
        obtain ⟨_, _, hEq⟩ := h5 h; rw [hEq] at hdep; simp [da_appDepth] at hdep
      rw [ite_eq_right hne5t]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
          fun tt2 _ _ _ _ _ h5' _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hne5t2 : tt2 ≠ 5#32 := fun h => by
        obtain ⟨_, _, hEq⟩ := h5' h; rw [hEq] at hdep; simp [da_appDepth] at hdep
      rw [ite_eq_left hne5t2]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hs
          fun ts h0 h1 h2 h3 h4 h5s h6 h7 h8 h9 h10 h11 hAll => ?_)
      dsimp only; intro _
      refine hQ0 true (decide (ts ≠ 5#32)) 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
        fun _ hNe5 => ?_
      have htsNe : ts ≠ 5#32 := of_decide_eq_true hNe5
      have htNotApp : ∀ f a, tE ≠ .app f a := fun f a hEq => by
        rw [hEq] at hdep; simp [da_appDepth] at hdep
      have hsNotApp : ∀ f a, sE ≠ .app f a := fun f a hEq => by
        subst hEq
        rcases hAll with hTag | ⟨_, _, _, _, _, hL⟩
        · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
          · obtain ⟨_, hc⟩ := h0 h; cases hc
          · obtain ⟨_, hc⟩ := h3 h; cases hc
          · obtain ⟨_, hc⟩ := h2 h; cases hc
          · obtain ⟨_, _, _, _, hc⟩ := h7 h; cases hc
          · obtain ⟨_, _, hc⟩ := h4 h; cases hc
          · obtain ⟨_, _, _, _, hc⟩ := h6 h; cases hc
          · obtain ⟨_, hc⟩ := h9 h; cases hc
          · obtain ⟨_, _, hc⟩ := h10 h; cases hc
          · obtain ⟨_, hc⟩ := h1 h; cases hc
          · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
          · exact htsNe h
        · cases hL
      have hft : lkExprGetAppFn tE = tE := by
        cases tE with | app f a => exact absurd rfl (htNotApp f a) | _ => rfl
      have hfs : lkExprGetAppFn sE = sE := by
        cases sE with | app f a => exact absurd rfl (hsNotApp f a) | _ => rfl
      rwa [hft, hfs] at hHead
    | succ n ihN =>
      intro fvSt dyn H t s tE sE m hdep hm hI hQ0
      rcases hI with ⟨hFv, hCp, hS7T, hS7S, ht, hRt, hs, hRs, hlcT, hlcS, hNoT, hNoS, hPre, hHead⟩
      dsimp only [leanTcDefEqArgsLoop, cTag, cGet]
      have hExit :
          cTag (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) t (fun tt m2 =>
            if tt ≠ 5#32 then
              cTag (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) s
                (fun ts m3 => Q (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
            else Q (true, false, 0#32, ()) m2) m := by
        refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
          hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
            fun tt h0t h1t h2t h3t h4t h5t h6t h7t _ h9t h10t h11t hAllt => ?_)
        dsimp only; intro _
        by_cases hne5t : tt ≠ 5#32
        · rw [ite_eq_left hne5t]
          refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
            hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hs
              fun ts h0s h1s h2s h3s h4s h5s h6s h7s _ h9s h10s h11s hAlls => ?_)
          dsimp only; intro _
          refine hQ0 true (decide (ts ≠ 5#32)) 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _)
            hFv hm
            fun _ hNe5 => ?_
          have htsNe : ts ≠ 5#32 := of_decide_eq_true hNe5
          have htNA : ∀ f a, tE ≠ .app f a := fun f a hEq => by
            subst hEq
            rcases hAllt with hTag | ⟨_, _, _, _, _, hL⟩
            · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨_, hc⟩ := h0t h; cases hc
              · obtain ⟨_, hc⟩ := h3t h; cases hc
              · obtain ⟨_, hc⟩ := h2t h; cases hc
              · obtain ⟨_, _, _, _, hc⟩ := h7t h; cases hc
              · obtain ⟨_, _, hc⟩ := h4t h; cases hc
              · obtain ⟨_, _, _, _, hc⟩ := h6t h; cases hc
              · obtain ⟨_, hc⟩ := h9t h; cases hc
              · obtain ⟨_, _, hc⟩ := h10t h; cases hc
              · obtain ⟨_, hc⟩ := h1t h; cases hc
              · obtain ⟨_, _, _, hc⟩ := h11t h; cases hc
              · exact hne5t h
            · cases hL
          have hsNA : ∀ f a, sE ≠ .app f a := fun f a hEq => by
            subst hEq
            rcases hAlls with hTag | ⟨_, _, _, _, _, hL⟩
            · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨_, hc⟩ := h0s h; cases hc
              · obtain ⟨_, hc⟩ := h3s h; cases hc
              · obtain ⟨_, hc⟩ := h2s h; cases hc
              · obtain ⟨_, _, _, _, hc⟩ := h7s h; cases hc
              · obtain ⟨_, _, hc⟩ := h4s h; cases hc
              · obtain ⟨_, _, _, _, hc⟩ := h6s h; cases hc
              · obtain ⟨_, hc⟩ := h9s h; cases hc
              · obtain ⟨_, _, hc⟩ := h10s h; cases hc
              · obtain ⟨_, hc⟩ := h1s h; cases hc
              · obtain ⟨_, _, _, hc⟩ := h11s h; cases hc
              · exact htsNe h
            · cases hL
          have hft : lkExprGetAppFn tE = tE := by
            cases tE with | app f a => exact absurd rfl (htNA f a) | _ => rfl
          have hfs : lkExprGetAppFn sE = sE := by
            cases sE with | app f a => exact absurd rfl (hsNA f a) | _ => rfl
          rwa [hft, hfs] at hHead
        · rw [ite_eq_right hne5t]
          exact hQ0 true false 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
            fun _ h => by cases h
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
          fun tt _ _ _ _ _ h5t _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      by_cases ht5 : tt = 5#32
      · rw [ite_eq_left ht5]; obtain ⟨f1E, a1E, rfl⟩ := h5t ht5
        refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
          hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hs
            fun ts _ _ _ _ _ h5s _ _ _ _ _ _ _ => ?_)
        dsimp only; intro _
        by_cases hs5 : ts = 5#32
        · rw [ite_eq_left hs5]; obtain ⟨f2E, a2E, rfl⟩ := h5s hs5
          have hlcT' := hlcT; simp only [lkExprLC, LkExpr.structLooseBVarRange,
            Nat.max_eq_zero_iff] at hlcT'
          have hlcS' := hlcS; simp only [lkExprLC, LkExpr.structLooseBVarRange,
            Nat.max_eq_zero_iff] at hlcS'
          have hNoT' := hNoT; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoT'
          have hNoS' := hNoS; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoS'
          have hInF1 : ∀ id, v2LkExprHasFVar id f1E → fvSt id ≠ none := fun id hid => by
            rcases v2DefEqPre_to_whnfPre_l hPre with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
            · exact v2Tc4_lookupFVar_in_store hm id (v2TrExprS_hasFVar_lookup hNoT htr id (Or.inl
              hid))
            · cases hc
          have hInF2 : ∀ id, v2LkExprHasFVar id f2E → fvSt id ≠ none := fun id hid => by
            rcases v2DefEqPre_to_whnfPre_r hPre with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
            · exact v2Tc4_lookupFVar_in_store hm id (v2TrExprS_hasFVar_lookup hNoS htr id (Or.inl
              hid))
            · cases hc
          obtain ⟨hPreF, hPreA⟩ := v2DefEqPre_app_split G hmE hConst hLkNi hvPos (da_wf hm) hCp.1
            hInF1 hInF2 hlcT hlcS hNoT hNoS hS7T hS7S hPre
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm ht hRt
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f1E, a1E, rfl⟩))))
              fun ta hRta _ _ _ hA1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hs hRs
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f2E, a2E, rfl⟩))))
              fun sa hRsa _ _ _ hA2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
          refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
            (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm hFv hCp
              (Or.inl ⟨v2Sort7OrBareSort_of_sort7 (v2Sort6Bound_to_sort7Type hS7T.2),
                v2Sort7OrBareSort_of_sort7 (v2Sort6Bound_to_sort7Type hS7S.2)⟩)
              (hA1 f1E a1E rfl rfl) (hRta _ hRt) (hA2 f2E a2E rfl rfl) (hRsa _ hRs)
              hlcT'.2 hlcS'.2 hNoT'.2 hNoS'.2 hPreA
              fun okA eqA errA fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hokA => ?_)
          dsimp only
          cases okA
          · simp only [↓reduceIte]
            exact hQ0 false false errA fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun h => by cases h
          · simp only [Bool.true_eq_false, ↓reduceIte]
            cases eqA
            · simp only [↓reduceIte]
              exact hQ0 true false 0#32 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun _ h => by cases h
            · simp only [Bool.true_eq_false, ↓reduceIte]
              have hRelA := hokA rfl rfl
              have ht1 : LiveExprIn H1 t (.app f1E a1E) :=
                liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRt ht
              have hs1 : LiveExprIn H1 s (.app f2E a2E) :=
                liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRs hs
              have hfp := liveFootprint_reach (v2Sem_to_noDangling hm) (da_live_full hm)
              have hRt1 : RcReachMs cfg.R_env R H1 t :=
                UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst1.2.2.1
                  (fun _ h => TwoZoneReach.root h) _ hRt
              have hRs1 : RcReachMs cfg.R_env R H1 s :=
                UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst1.2.2.1
                  (fun _ h => TwoZoneReach.root h) _ hRs
              refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
                hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
                (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 ht1 hRt1
                  (Or.inr (Or.inr (Or.inl ⟨rfl, f1E, a1E, rfl⟩)))
                  fun tf hRtf _ _ hF1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
              dsimp only; intro _
              refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
                hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
                (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hs1 hRs1
                  (Or.inr (Or.inr (Or.inl ⟨rfl, f2E, a2E, rfl⟩)))
                  fun sf hRsf _ _ hF2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
              dsimp only; intro _
              refine ihN (by simp [da_appDepth] at hdep; omega) hm1
                ⟨hFv1, v2CtxCompatCastB_of_callStep hst1 hCp, hS7T.1, hS7S.1,
                 hF1 f1E a1E rfl rfl, hRtf _ hRt1, hF2 f2E a2E rfl rfl, hRsf _ hRs1,
                 hlcT'.1, hlcS'.1, hNoT'.1, hNoS'.1, hPreF,
                 v2SemDefEqRel_mono_fvSt hst1.1 hHead⟩
                fun ok2 eq2 err2 fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hok2 =>
                  hQ0 ok2 eq2 err2 fvSt2 dyn2 H2 m2
                    (v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst1 hst2)
                    hFv2 hm2 fun h1 h2 =>
                      v2SemDefEqRel_app_congr hmE (hok2 h1 h2) (v2SemDefEqRel_mono_fvSt hst2.1
                        hRelA)
        · rw [ite_eq_right hs5]; exact hExit
      · rw [ite_eq_right ht5]; exact hExit
  exact ⟨da_appDepth tE + 1, hLoop (da_appDepth tE) (Nat.le_refl _) hm hInv hQ⟩

/-! ## 2. Rank 2 (`lean__tc_is_def_eq_app`) -/

theorem v2Rank_isDefEqApp {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hvPos : ∀ i < lps.length, 1 ≤ v i)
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
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE ∧
      LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
      LiveExprIn H s sE ∧ RcReachMs cfg.R_env R H s ∧
      lkExprLC tE ∧ lkExprLC sE ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lean__tc_is_def_eq_app" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, ht, hRt, hs, hRs, hlcT, hlcS, hNoT, hNoS, hPre⟩
  have hFn : lean__tc_is_def_eq_app ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcIsDefEqAppSpec, cTag, cCall0]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
      fun tt _ _ _ _ _ h5t _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne5t : tt ≠ 5#32
  · rw [ite_eq_left hne5t]
    exact hQ true false 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv hm fun _ h =>
      by cases h
  rw [ite_eq_right hne5t]; obtain ⟨tf0, ta0, hEqTApp⟩ := h5t (Decidable.of_not_not hne5t)
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hs
      fun ts _ _ _ _ _ h5s _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne5s : ts ≠ 5#32
  · rw [ite_eq_left hne5s]
    exact hQ true false 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv hm fun _ h =>
      by cases h
  rw [ite_eq_right hne5s]; obtain ⟨sf0, sa0, hEqSApp⟩ := h5s (Decidable.of_not_not hne5s)
  have hS7T' : v2Sort7Type lps v tE := by
    rcases hS7T with h | ⟨_, hEq⟩; exact h; rw [hEqTApp] at hEq; cases hEq
  have hS7S' : v2Sort7Type lps v sE := by
    rcases hS7S with h | ⟨_, hEq⟩; exact h; rw [hEqSApp] at hEq; cases hEq
  refine da_collectAppArgs_app (extInv := extInv) hClean hm (hEqTApp ▸ ht) hRt
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm1
        fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm2) extFramed
          fun m3 hm3 hD3 => ?_)
      have hm3' := hm3 hD3
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm3')
        (v2Sem_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm3') extFramed
          fun m4 hm4 hD4 =>
            hQ false false ec fvSt dyn2 H2 m4
              ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext2,
               hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ hFv (hm4 hD4)
              fun h => by cases h))
    (fun tData tSz tCapB tFn tFnE tPtrs tArgEs m1 htArgNe hT0 hTSzLe hTPLen hTALen hTSp0 hTtok htFnL
      hRtFn htLive htPtrs hm1 => ?_)
  have hTSp : tE = lkMkAppSpine tFnE tArgEs := hEqTApp.trans hTSp0
  have htFnNe : tFn ≠ 0#64 := liveExprIn_ne_zero htFnL
  rw [ite_eq_right htFnNe]
  refine da_collectAppArgs_app (extInv := extInv) hClean hm1 (hEqSApp ▸ hs) hRs
    (fun m2 hm2 => by
      rw [ite_eq_left rfl]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm2
        fun ec H3 m3 dyn3 hext3 hdy3 hm3 => ?_
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm3) extFramed
          fun m4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm4')
        (v2Sem_u64VecFree_ok hTtok hm4' extFramed fun m5 hm5 hD5 =>
          hQ false false ec fvSt dyn3 H3 m5
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
             hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv (hm5 hD5)
            fun h => by cases h))
    (fun sData sSz sCapB sFn sFnE sPtrs sArgEs m2 hsArgNe hS0 hSSzLe hSPLen hSALen hSSp0 hStok hsFnL
      hRsFn hsLive hsPtrs hm2 => ?_)
  have hSSp : sE = lkMkAppSpine sFnE sArgEs := hEqSApp.trans hSSp0
  have hsFnNe : sFn ≠ 0#64 := liveExprIn_ne_zero hsFnL
  rw [ite_eq_right hsFnNe]
  have hFreeBoth : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R
        (bufA (bufA A tData tCapB) sData sCapB)
        (bufF sData sCapB sPtrs (bufF tData tCapB tPtrs F)) Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) "lk_tc_u64_vec_free" t2
        (cfg.rt, sData, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) "lk_tc_u64_vec_free" t2
          (cfg.rt, tData, ()) (fun m'' => Q (ok, eq, err, ()) m'')) m' := by
    intro fvSt' dyn' H' m' ok eq err hst' hFv' hm' hRes
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_u64VecFree_ok hStok hm' extFramed fun m3 hm3 hD3 => ?_)
    have hm3' := hm3 hD3
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm3')
      (v2Sem_u64VecFree_ok hTtok hm3' extFramed fun m4 hm4 hD4 =>
        hQ ok eq err fvSt' dyn' H' m4 hst' hFv' (hm4 hD4) hRes)
  have hInT : ∀ id, v2LkExprHasFVar id (lkMkAppSpine tFnE tArgEs) → fvSt id ≠ none := fun id hid =>
    by
    rw [← hTSp] at hid
    rcases v2DefEqPre_to_whnfPre_l hPre with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
    · exact v2Tc4_lookupFVar_in_store hm2 id (v2TrExprS_hasFVar_lookup hNoT htr id hid)
    · rw [hEqTApp] at hc; cases hc
  have hInS : ∀ id, v2LkExprHasFVar id (lkMkAppSpine sFnE sArgEs) → fvSt id ≠ none := fun id hid =>
    by
    rw [← hSSp] at hid
    rcases v2DefEqPre_to_whnfPre_r hPre with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
    · exact v2Tc4_lookupFVar_in_store hm2 id (v2TrExprS_hasFVar_lookup hNoS htr id hid)
    · rw [hEqSApp] at hc; cases hc
  have hHdT : ∃ fn' At u1,
      TrExprS env cfg.lkenv lps Δ tFnE fn' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tFnE fn' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx fn' At ∧
      u1.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx At (.sort u1) ∧
      lkExprLC tFnE ∧ tcNoLitProjMData tFnE = true ∧ v2Sort7Type lps v tFnE := by
    have hSelf : v2DefEqPre bud env cfg.lkenv lps v Δ tE tE := by
      rcases hPre with ⟨t', _, At, _, u1, _, ht0, _, hcbT, _, hT, _, hu1, hAtS, _, _⟩ |
        ⟨t', _, u1, _, ht0, _, hcbT, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
      · exact Or.inl ⟨t', t', At, At, u1, u1, ht0, ht0, hcbT, hcbT, hT, hT, hu1, hAtS, hu1, hAtS⟩
      · exact Or.inr (Or.inl ⟨t', t', u1, u1, ht0, ht0, hcbT, hcbT, hT, hT⟩)
      · rw [hEqTApp] at h1; cases h1
    exact da_appSpine_hd_case1 G hmE hConst hLkNi hvPos (da_wf hm2) hCp.1 htArgNe
      hInT (hTSp ▸ hlcT) (hTSp ▸ hNoT) (hTSp ▸ hS7T') (hTSp ▸ hSelf)
  have hHdS : ∃ fn' As u2,
      TrExprS env cfg.lkenv lps Δ sFnE fn' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ sFnE fn' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx fn' As ∧
      u2.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx As (.sort u2) ∧
      lkExprLC sFnE ∧ tcNoLitProjMData sFnE = true ∧ v2Sort7Type lps v sFnE := by
    have hSelf : v2DefEqPre bud env cfg.lkenv lps v Δ sE sE := by
      rcases hPre with ⟨_, s', _, As, _, u2, _, hs0, _, hcbS, _, hS, _, _, hu2, hAsS⟩ |
        ⟨_, s', _, u2, _, hs0, _, hcbS, _, hS⟩ | ⟨_, _, _, _, _, h2, _, _⟩
      · exact Or.inl ⟨s', s', As, As, u2, u2, hs0, hs0, hcbS, hcbS, hS, hS, hu2, hAsS, hu2, hAsS⟩
      · exact Or.inr (Or.inl ⟨s', s', u2, u2, hs0, hs0, hcbS, hcbS, hS, hS⟩)
      · rw [hEqSApp] at h2; cases h2
    exact da_appSpine_hd_case1 G hmE hConst hLkNi hvPos (da_wf hm2) hCp.1 hsArgNe
      hInS (hSSp ▸ hlcS) (hSSp ▸ hNoS) (hSSp ▸ hS7S') (hSSp ▸ hSelf)
  obtain ⟨tFn', AtF, u1F, htrTF, hcbTF, hTTF, hu1F, hAtFS, hlcTF, hNoTF, hS7TF⟩ := hHdT
  obtain ⟨sFn', AsF, u2F, htrSF, hcbSF, hTSF, hu2F, hAsFS, hlcSF, hNoSF, hS7SF⟩ := hHdS
  have hPreFn : v2DefEqPre bud env cfg.lkenv lps v Δ tFnE sFnE :=
    Or.inl ⟨tFn', sFn', AtF, AsF, u1F, u2F, htrTF, htrSF, hcbTF, hcbSF, hTTF, hTSF,
      hu1F, hAtFS, hu2F, hAsFS⟩
  have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
    (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm2 hFv hCp
      (Or.inl ⟨v2Sort7OrBareSort_of_sort7 hS7TF, v2Sort7OrBareSort_of_sort7 hS7SF⟩)
      htFnL hRtFn hsFnL hRsFn hlcTF hlcSF hNoTF hNoSF hPreFn
      fun okF feq errF fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokF => ?_)
  dsimp only
  cases okF
  · simp only [↓reduceIte]; exact hFreeBoth false false errF hst3 hFv3 hm3 fun h => by cases h
  simp only [Bool.true_eq_false, ↓reduceIte]
  cases feq
  · simp only [↓reduceIte]; exact hFreeBoth true false 0#32 hst3 hFv3 hm3 fun _ h => by cases h
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hSzNe : tSz ≠ sSz
  · rw [ite_eq_left hSzNe]; exact hFreeBoth true false 0#32 hst3 hFv3 hm3 fun _ h => by cases h
  rw [ite_eq_right hSzNe]
  have hSzEq : tSz = sSz := Decidable.of_not_not hSzNe
  have hSzNat : tSz.toNat = sSz.toNat := congrArg BitVec.toNat hSzEq
  have hLenEq : tArgEs.length = sArgEs.length := by omega
  have hRelF := hokF rfl rfl
  obtain ⟨_, _, _, _, _, _, _, hArgAll⟩ :=
    v2DefEqPre_appSpine G hmE hConst hLkNi hvPos (da_wf hm2) hCp.1 hLenEq
      hInT hInS (hTSp ▸ hlcT) (hSSp ▸ hlcS) (hTSp ▸ hNoT) (hSSp ▸ hNoS)
      (hTSp ▸ hS7T') (hSSp ▸ hS7S') (hTSp ▸ hSSp ▸ hPre)
  have hArgLoop : ∀ (rem : Nat) {fvStL dynL HL mL} (i : BitVec 64),
      tSz.toNat - i.toNat ≤ rem → i.toNat ≤ tSz.toNat →
      v2SemCallStep cfg Δ fvSt fvStL dyn dynL R H HL →
      v2FvStSort7 lps v fvStL →
      v2SemDefEqRel bud env cfg.lkenv lps v fvStL tFnE sFnE →
      (∀ (j : Nat) (h1 : j < tArgEs.length) (h2 : j < sArgEs.length), j < i.toNat →
        v2SemDefEqRel bud env cfg.lkenv lps v fvStL tArgEs[j] sArgEs[j]) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL HL R
        (bufA (bufA A tData tCapB) sData sCapB)
        (bufF sData sCapB sPtrs (bufF tData tCapB tPtrs F)) Δ k mL →
      leanTcDefEqAppLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
        tData tSz sData (fun res m' =>
          cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) "lk_tc_u64_vec_free" t2
            (cfg.rt, sData, ())
            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) "lk_tc_u64_vec_free" t2
              (cfg.rt, tData, ()) (fun m'' => Q res m'')) m') (rem + 1) i mL := by
    intro rem; induction rem with
    | zero =>
      intro fvStL dynL HL mL i hrem hiLe hstL hFvL hRelFL hPrev hmL
      dsimp only [leanTcDefEqAppLoop]
      have hiEq : i.toNat = tSz.toNat := by omega
      have hult : i.ult tSz = false := by simp [BitVec.ult, hiEq]
      rw [ite_eq_right (by simp [hult])]
      refine hFreeBoth true true 0#32 hstL hFvL hmL fun _ _ => ?_
      rw [hTSp, hSSp]
      exact v2SemDefEqRel_of_appSpine hmE hLenEq hRelFL fun j h1 h2 => hPrev j h1 h2 (by omega)
    | succ rem ihR =>
      intro fvStL dynL HL mL i hrem hiLe hstL hFvL hRelFL hPrev hmL
      dsimp only [leanTcDefEqAppLoop, mRd64]
      by_cases hilt : i.ult tSz = true
      · rw [ite_eq_left hilt]
        have hiLt : i.toNat < tSz.toNat := by simpa [BitVec.ult] using hilt
        have htNe0 : tData ≠ 0#64 := fun h => by have := (hT0 h).1; subst this; simp at hiLt
        have hsNe0 : sData ≠ 0#64 := fun h => by
          have := (hS0 h).1; subst this; rw [hSzEq] at hiLt; simp at hiLt
        have hmul : i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
        obtain ⟨Rt, hRtC⟩ := da_bufF2_rd64_outer hmL htNe0 i.toNat (by omega)
        obtain ⟨Rs, hRsC⟩ := da_bufF_rd64 hmL hsNe0 i.toNat (by omega)
        refine ⟨tPtrs[i.toNat]'(by omega), Rt, hmul.symm ▸ hRtC,
          sPtrs[i.toNat]'(by omega), Rs, hmul.symm ▸ hRsC, ?_⟩
        have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm2) (da_live_full hm2)
        obtain ⟨_, _, hRta0⟩ := htPtrs _ (List.getElem_mem (by omega : i.toNat < tPtrs.length))
        obtain ⟨_, _, hRsa0⟩ := hsPtrs _ (List.getElem_mem (by omega : i.toNat < sPtrs.length))
        have htaL : LiveExprIn HL (tPtrs[i.toNat]'(by omega)) (tArgEs[i.toNat]'(by omega)) :=
          liveExprIn_mono_on hstL.2.2.1 (heapClosed_reach H _) hRta0
            (da_listLive_get htLive i.toNat (by omega) (by omega))
        have hsaL : LiveExprIn HL (sPtrs[i.toNat]'(by omega)) (sArgEs[i.toNat]'(by omega)) :=
          liveExprIn_mono_on hstL.2.2.1 (heapClosed_reach H _) hRsa0
            (da_listLive_get hsLive i.toNat (by omega) (by omega))
        have hRtaL : RcReachMs cfg.R_env R HL (tPtrs[i.toNat]'(by omega)) :=
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hstL.2.2.1
            (fun _ h => TwoZoneReach.root h) _ hRta0
        have hRsaL : RcReachMs cfg.R_env R HL (sPtrs[i.toNat]'(by omega)) :=
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hstL.2.2.1
            (fun _ h => TwoZoneReach.root h) _ hRsa0
        obtain ⟨hPreI, hlcT_i, hlcS_i, hNoT_i, hNoS_i, hS6T_i, hS6S_i⟩ :=
          hArgAll i.toNat (by omega) (by omega)
        refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
          (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hmL hFvL
            (v2CtxCompatCastB_of_callStep hstL hCp)
            (Or.inl ⟨v2Sort7OrBareSort_of_sort7 (v2Sort6Bound_to_sort7Type hS6T_i),
              v2Sort7OrBareSort_of_sort7 (v2Sort6Bound_to_sort7Type hS6S_i)⟩)
            htaL hRtaL hsaL hRsaL hlcT_i hlcS_i hNoT_i hNoS_i hPreI
            fun okI eqI errI fvStN dynN HN mN hstI hFvN hmN hokI => ?_)
        dsimp only
        have hst0N := v2SemCallStep_trans (v2Sem_to_noDangling hm2) (da_live_full hm2) hstL hstI
        cases okI
        · simp only [↓reduceIte]; exact hFreeBoth false false errI hst0N hFvN hmN fun h =>
          by cases h
        simp only [Bool.true_eq_false, ↓reduceIte]
        cases eqI
        · simp only [↓reduceIte]; exact hFreeBoth true false 0#32 hst0N hFvN hmN fun _ h =>
          by cases h
        simp only [Bool.true_eq_false, ↓reduceIte]
        have hRelI := hokI rfl rfl
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          have : i.toNat + 1 < 2 ^ 64 := by omega
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt this]
        exact ihR (i + 1#64) (by omega) (by omega) hst0N hFvN
          (v2SemDefEqRel_mono_fvSt hstI.1 hRelFL)
          (fun j h1 h2 hj => by
            by_cases hjlt : j < i.toNat
            · exact v2SemDefEqRel_mono_fvSt hstI.1 (hPrev j h1 h2 hjlt)
            · have hjeq : j = i.toNat := by omega
              subst hjeq; exact hRelI) hmN
      · rw [ite_eq_right hilt]
        have hiEq : i.toNat = tSz.toNat := by simp [BitVec.ult] at hilt; omega
        refine hFreeBoth true true 0#32 hstL hFvL hmL fun _ _ => ?_
        rw [hTSp, hSSp]
        exact v2SemDefEqRel_of_appSpine hmE hLenEq hRelFL fun j h1 h2 => hPrev j h1 h2 (by omega)
  exact ⟨tSz.toNat + 1, hArgLoop tSz.toNat 0#64 (by simp) (by simp) hst3 hFv3 hRelF
    (fun _ _ _ hj => by simp at hj) hm3⟩

/-! ## 3. Rank 11 (`lean__tc_try_eta_expansion_core`) -/

theorem v2Rank_tryEtaExpansionCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
                False) cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
                False) lps.length v Δ1.toVCtx e1' r' T1) →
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
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 11 0) "lean__tc_try_eta_expansion_core" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7T, hS7S, ht, hRt, hs, hRs, hlcT, hlcS, hNoT, hNoS, hPre⟩
  have hFn : lean__tc_try_eta_expansion_core ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 11 0 = (kBudget 0 k 11 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcTryEtaExpansionCoreSpec,
    cTag, cCall1, cInc, cGet]
  have hFallback : leanTcTryEtaExpFallback (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1))
      cfg.rt cfg.tc t s Q m := by
    dsimp only [leanTcTryEtaExpFallback]
    have hEtaRecMem : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 10 0) (by simp [kBudget]) hEtaRecMem
      (v2Dead_etaExpandIotaReduceRec_false (extInv := extInv) hLkNi hClean extMono extFramed
        hm hs hRs fun ok hv r err dyn1 H1 m1 hst1 hm1 hres => ?_)
    dsimp only
    cases ok
    · simp only [↓reduceIte]
      exact hQ false false err fvSt dyn1 H1 m1 hst1 hFv hm1 fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte, (hres rfl).1, Bool.false_eq_true, ↓reduceIte]
      exact hQ true false 0#32 fvSt dyn1 H1 m1 hst1 hFv hm1 fun _ h => by cases h
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
      fun tt _ _ _ _ _ _ h6t _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases htt6 : tt = 6#32
  · rw [ite_eq_left htt6]; obtain ⟨bn1, bd1, body1, bi1, hEqTLam⟩ := h6t htt6
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hs
        fun ts _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hts6 : ts = 6#32
    · rw [ite_eq_left hts6]; exact hFallback
    rw [ite_eq_right hts6]
    have hInfMem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
      (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm hFv hCp hS7S hs hRs hlcS hNoS
        (v2DefEqPre_to_inferPre_r hPre)
        fun rawSt0 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hokI => ?_)
    dsimp only
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
      (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
        hQ false false ec fvSt1 dyn2 H2 m2
          ⟨hst1.1, hst1.2.1, msStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst1.2.2.1
            hst2,
           hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
           hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
           hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩
          hFv1 hm2 fun h => by cases h)
      fun hst0Ne hm1' => ?_
    obtain ⟨st0E, hst0L, hRelI⟩ := hokI hst0Ne
    have hCp1 := v2CtxCompatCastB_of_callStep hst1 hCp
    have hwf1 := da_wf hm1'
    have hTySt0 : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ st0E e' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ st0E e' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx e' A_ty) ∨
        ∃ uE, st0E = .sort uE := by
      by_cases hS : ∃ u0, st0E = .sort u0
      · exact Or.inr hS
      · have hNotS : ∀ u0, st0E ≠ .sort u0 := fun u0 h => hS ⟨u0, h⟩
        rcases v2DefEqPre_to_inferPre_r hPre with ⟨s', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
        · obtain ⟨r', r2, htrR, hcbR, hveqv, _, hGood⟩ :=
            hRelI.2.2.2.2.2.2 rfl Δ s' T hwf1 (fun _ => hCp1) htr hcb hT
          obtain ⟨u, _, hr2S⟩ := hGood hNotS
          have hInR : ∀ id, v2LkExprHasFVar id st0E → fvSt1 id ≠ none := fun id hid =>
            v2Tc4_lookupFVar_in_store hm1' id (v2TrExprS_hasFVar_lookup hRelI.1 htrR id hid)
          obtain ⟨_, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hRelI.1 hRelI.2.1 hInR
            (fun _ => hCp1) htrR hveqv hr2S
          exact Or.inl ⟨r', .sort u, htrR, hcbR, hr'S⟩
        · exact False.elim (hNotS (.succ u0) (hRelI.2.2.2.2.1 rfl u0 hEqS))
    have hWhnfMem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hWhnfMem
      (v2Rank_lkWhnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
        extMono extFramed ih hk hm1' hFv1 hCp1 hRelI.2.2.1.1 hst0L da_reach_add1_root
        hRelI.2.1 hRelI.1 hTySt0 fun rawSty fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokW => ?_)
    dsimp only
    have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst1
      (da_callStep_drop_add1 hst2)
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm2
      (fun ec H3 m3 dyn3 hst3 hdy3 hm3 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
          (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
            hQ false false ec fvSt2 dyn3 H4 m4
              ⟨hst02.1, hst02.2.1,
               msStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst02.2.2.1
                 (msStep_trans (v2Sem_to_noDangling hm2)
                   (fun q hq => da_live_full hm2 q (by
                     by_cases h0 : rawSty = 0#64
                     · rw [ite_eq_left h0]; exact da_supp_add1 hq
                     · rw [ite_eq_right h0]; exact da_supp_add1 (da_supp_add1 hq)))
                   (da_msStep_drop_add1 hst3) hst4),
               hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
               hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
               hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩
              hFv2 (hm4 hD4) fun h => by cases h))
      fun hstyNe hm2' => ?_
    obtain ⟨sTyE, hstyL, hRelW⟩ := hokW hstyNe
    have hDec2Ret : ∀ {fvSt' dyn' H' m'} ok eq err,
        v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 (rcAdd1 R rawSt0) rawSty) A F Δ k m' →
        (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
        cDec (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1)) cfg.rt rawSty
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1)) cfg.rt rawSt0
            (fun m'' => Q (ok, eq, err, ()) m'')) m' := by
      intro fvSt' dyn' H' m' ok eq err hst' hFv' hm' hRes
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4')
        (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 =>
          hQ ok eq err fvSt' dyn' H5 m5
            (v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst'
              (da_callStep_of_msStep (msStep_trans (v2Sem_to_noDangling hm')
                (fun q hq => da_live_full hm' q (da_supp_add1 (da_supp_add1 hq)))
                (da_msStep_drop_add1 hst4) hst5)))
            hFv' (hm5 hD5) hRes)
    have hDec1N2 : ∀ {fvSt' dyn' H' m'} ok eq err,
        v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 (rcAdd1 R rawSt0) rawSty) A F Δ k m' →
        (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt' tE sE) →
        cDec1N (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1)) cfg.rt 2
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1)) cfg.rt rawSty
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 11 0 - 1)) cfg.rt rawSt0
              (fun m'' => Q (ok, eq, err, ()) m''))) m' := by
      intro fvSt' dyn' H' m' ok eq err hst' hFv' hm' hRes
      dsimp only [cDec1N, cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_scalar_ok hm' fun _ _ => ?_)
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_scalar_ok hm' fun _ _ => hDec2Ret ok eq err hst' hFv' hm' hRes)
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm2' hstyL
        fun stTag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hne7 : stTag ≠ 7#32
    · rw [ite_eq_left hne7]
      exact hDec2Ret true false 0#32 hst02 hFv2 hm2' fun _ h => by cases h
    rw [ite_eq_right hne7]; obtain ⟨bn, bd, body, bi, rfl⟩ := h7 (Decidable.of_not_not hne7)
    refine v2_cCall_clean (ex := Extern.mk "lk_box" t1 t1)
      hClean mext_box (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_box_ok ?_)
    dsimp only; intro _
    have hbx1 : lkBox 0#64 = 1#64 := by decide
    rw [hbx1]
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_mk_bvar" t2 t1)
      hClean mext_mkBVar (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (da_exprMkBVar0_ok (extInv := extInv) hm2' extMono extFramed fun b0Raw H3 m3 hst3 hm3 hb0 hD3
        => ?_)
    dsimp only
    have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst02
      (da_callStep_of_msStep (da_msStep_drop_add1 (da_msStep_drop_add1 hst3)))
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm3 hD3)
      (fun ec H4 m4 dyn4 _ hext4 hdy4 hm4 =>
        hDec2Ret false false ec
          ⟨hst03.1, hst03.2.1, msStep_trans (v2Sem_to_noDangling hm) (da_live_full hm)
            hst03.2.2.1 (msStep_of_heapExt hext4),
           hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
           hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
           hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩ hFv2 hm4 fun h => by cases h)
      fun hb0Ne hm3' => ?_
    have hb0L := hb0 hb0Ne
    have hs3 : LiveExprIn H3 s sE := liveExprIn_mono_on hst03.2.2.1 (heapClosed_reach H _) hRs hs
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm3')
      (v2Sem_inc_ok hm3' extMono (liveExprIn_liveObjAtH hs3) fun H4 m4 hext4 hm4 hD4 => ?_)
    have hm4' := hm4 hD4
    have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst03
      (da_callStep_of_heapExt hext4)
    have hRswap4 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) b0Raw) s =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) s) b0Raw := by
      funext p; unfold rcAdd1; omega
    have hm4s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
        H4 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) s) b0Raw) A F Δ k m4 := hRswap4 ▸ hm4'
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_mk_app" t3 t1)
      hClean mext_mkApp (by decide) (by decide) (v2Sem_to_roDisj hm4s)
      (v2Sem_exprMkApp_ok (extInv := extInv) hm4s extMono extFramed
        (liveExprIn_mono hext4.1 hs3) (liveExprIn_mono hext4.1 hb0L)
        fun appRaw H5 m5 hst5 hm5 happ hD5 => ?_)
    dsimp only
    have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst04
      (da_callStep_of_msStep (da_msStep_drop_add1 (da_msStep_drop_add1 hst5)))
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm5 hD5)
      (fun ec H6 m6 dyn6 _ hext6 hdy6 hm6 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
          (v2Sem_dec_scalar_ok hm6 fun _ _ =>
            hDec2Ret false false ec
              ⟨hst05.1, hst05.2.1, msStep_trans (v2Sem_to_noDangling hm) (da_live_full hm)
                hst05.2.2.1 (msStep_of_heapExt hext6),
               hdy6.1.trans hst05.2.2.2.1, hdy6.2.1.trans hst05.2.2.2.2.1,
               hdy6.2.2.2.1.trans hst05.2.2.2.2.2.1, hdy6.2.2.2.2.1.trans hst05.2.2.2.2.2.2.1,
               hdy6.2.2.2.2.2.1.trans hst05.2.2.2.2.2.2.2⟩ hFv2 hm6 fun h => by cases h))
      fun happNe hm5' => ?_
    have happL := happ happNe
    have hst25 : MsStep cfg.R_env (rcAdd1 (rcAdd1 R rawSt0) rawSty) H2 H5 :=
      msStep_trans (v2Sem_to_noDangling hm2') (da_live_full hm2') hst3
        (msStep_trans (v2Sem_to_noDangling hm3') (fun q hq => da_live_full hm3' q (da_supp_add1 hq))
          (msStep_of_heapExt hext4) hst5)
    have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2') (da_live_full hm2')
    have hstyL5 : LiveExprIn H5 rawSty (.forallE bn bd body bi) :=
      liveExprIn_mono_on hst25 (heapClosed_reach H2 _) da_reach_add1_root hstyL
    have hRsty5 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) appRaw) H5 rawSty :=
      da_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩ hst25
        (fun _ h => TwoZoneReach.root h) _ da_reach_add1_root)
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm5')
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm5' hstyL5 hRsty5
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, bn, bd, body, bi, rfl⟩))))))))))
        fun bnP _ _ _ _ _ _ _ _ _ _ hP0 _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hbnL := hP0 bn bd body bi rfl rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm5')
      (v2Sem_inc_ok hm5' extMono (da_liveName_liveObj hbnL) fun H6 m6 hext6 hm6 hD6 => ?_)
    have hm6' := hm6 hD6
    have hstyL6 := liveExprIn_mono hext6.1 hstyL5
    have hRsty6 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) appRaw) bnP)
      H6 rawSty :=
      da_reach_weaken_add1 (da_reach_of_heapLe hext6.1 hRsty5)
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6' hstyL6 hRsty6
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, bn, bd, body, bi, rfl⟩)))))))))))
        fun bdP _ _ _ _ _ _ _ _ _ _ _ hP1 _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hbdL := hP1 bn bd body bi rfl rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_inc_ok hm6' extMono (liveExprIn_liveObjAtH hbdL) fun H7 m7 hext7 hm7 hD7 => ?_)
    have hm7' := hm7 hD7
    have hstyL7 := liveExprIn_mono hext7.1 hstyL6
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
      hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm7')
      (v2Sem_binderInfo_ok hm7' hstyL7 (Or.inr ⟨bn, bd, body, bi, rfl⟩) fun biW => ?_)
    dsimp only; intro _
    have hRswap7 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) appRaw) bnP) bdP =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) bnP) bdP) appRaw := by
      funext p; unfold rcAdd1; omega
    have hm7s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
        H7 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) bnP) bdP) appRaw) A F Δ k m7 :=
      hRswap7 ▸ hm7'
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1)
      hClean mext_mkLam (by decide) (by decide) (v2Sem_to_roDisj hm7s)
      (v2Sem_exprMkLam_ok (extInv := extInv) hm7s extMono extFramed
        (liveNameIn_mono hext7.1 (liveNameIn_mono hext6.1 hbnL))
        (liveExprIn_mono hext7.1 hbdL)
        (liveExprIn_mono hext7.1 (liveExprIn_mono hext6.1 happL))
        fun lamRaw H8 m8 hst8 hm8 hlam hD8 => ?_)
    dsimp only
    have hst58 : MsStep cfg.R_env R H5 H8 :=
      msStep_trans (v2Sem_to_noDangling hm5')
        (fun q hq => da_live_full hm5' q (da_supp_add1 (da_supp_add1 (da_supp_add1 hq))))
        (msStep_of_heapExt hext6)
        (msStep_trans (v2Sem_to_noDangling hm6')
          (fun q hq => da_live_full hm6' q (da_supp_add1 (da_supp_add1 (da_supp_add1 (da_supp_add1
            hq)))))
          (msStep_of_heapExt hext7) (da_msStep_drop_add1 (da_msStep_drop_add1 hst8)))
    have hst08 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst05
      (da_callStep_of_msStep hst58)
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm8 hD8)
      (fun ec H9 m9 dyn9 _ hext9 hdy9 hm9 =>
        hDec1N2 false false ec
          ⟨hst08.1, hst08.2.1, msStep_trans (v2Sem_to_noDangling hm) (da_live_full hm)
            hst08.2.2.1 (msStep_of_heapExt hext9),
           hdy9.1.trans hst08.2.2.2.1, hdy9.2.1.trans hst08.2.2.2.2.1,
           hdy9.2.2.2.1.trans hst08.2.2.2.2.2.1, hdy9.2.2.2.2.1.trans hst08.2.2.2.2.2.2.1,
           hdy9.2.2.2.2.2.1.trans hst08.2.2.2.2.2.2.2⟩ hFv2 hm9 fun h => by cases h)
      fun hlamNe hm8' => ?_
    obtain ⟨biVal, hlamL⟩ := hlam hlamNe
    have hCp2 := v2CtxCompatCastB_of_callStep hst02 hCp
    have hwf2 := da_wf hm8'
    have hRelI2 := v2SemInferRel_mono_fvSt hst2.1 hRelI
    have hInSTy2 : ∀ id, v2LkExprHasFVar id st0E → fvSt2 id ≠ none := fun id hid => by
      rcases v2DefEqPre_to_inferPre_r hPre with ⟨s', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
      · obtain ⟨r', _, htrR, _, _, _, _⟩ := hRelI.2.2.2.2.2.2 rfl Δ s' T hwf1 (fun _ =>
        hCp1) htr hcb hT
        have hne := v2Tc4_lookupFVar_in_store hm1' id (v2TrExprS_hasFVar_lookup hRelI.1 htrR id hid)
        cases hfv : fvSt1 id with
        | none => exact absurd hfv hne
        | some d => rw [hst2.1 id d hfv]; simp
      · rw [hRelI.2.2.2.2.1 rfl u0 hEqS] at hid; cases hid
    have hRelW_bi : v2SemWhnfRel bud env cfg.lkenv lps v fvSt2 st0E (.forallE bn bd body biVal)
      := by
      have hEqvBi : (LkExpr.forallE bn bd body bi).eqv (.forallE bn bd body biVal) = true := by
        simp [LkExpr.eqv, LkExpr.eqWith, Core.ProofsTwoZone.lkExpr_eqWith_refl]
      refine ⟨hRelW.1, hRelW.2.1, hRelW.2.2.1, (fun u h => by cases hRelW.2.2.2.1 u h),
        hRelW.2.2.2.2.1, hRelW.2.2.2.2.2.1, fun Δ1 e1' T1 hwfD hcpD htr1 hcb1 hT1 => ?_⟩
      obtain ⟨r', htrR, hcbR, hdeqR⟩ := hRelW.2.2.2.2.2.2 Δ1 e1' T1 hwfD hcpD htr1 hcb1 hT1
      exact ⟨r', UnivTcCicEnvWpBase.trExprS_of_eqv hEqvBi htrR,
        v2TrCastB_of_eqv hEqvBi hcbR, hdeqR⟩
    obtain ⟨hSortEta, hPreEta⟩ := v2DefEqPre_eta hmE G hConst hvPos hcl hEqTLam hwf2 hFv2 hCp2
      hNoS hlcS hS7T hS7S hInSTy2 hRelI2 hRelW_bi hPre
    have hlcEta : lkExprLC (.lam bn bd (.app sE (.bvar 0)) biVal) := by
      have hlcPi := hRelW.2.1; simp only [lkExprLC, LkExpr.structLooseBVarRange,
        Nat.max_eq_zero_iff] at hlcPi
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff]
      refine ⟨hlcPi.1, ?_⟩
      have hs0 : sE.structLooseBVarRange = 0 := hlcS
      simp [hs0]
    have hNoEta : tcNoLitProjMData (.lam bn bd (.app sE (.bvar 0)) biVal) = true := by
      have hNoPi := hRelW.1; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoPi
      simp [tcNoLitProjMData, hNoPi.1, hNoS]
    have ht8 : LiveExprIn H8 t tE := liveExprIn_mono_on hst08.2.2.1 (heapClosed_reach H _) hRt ht
    have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm) (da_live_full hm)
    have hRt8 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) lamRaw) H8 t :=
      da_reach_weaken_add1 (da_reach_weaken_add1 (da_reach_weaken_add1
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hst08.2.2.1
          (fun _ h => TwoZoneReach.root h) _ hRt)))
    have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
      (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm8' hFv2 hCp2 hSortEta
        ht8 hRt8 hlamL da_reach_add1_root hlcT hlcEta hNoT hNoEta hPreEta
        fun okE eqE errE fvSt9 dyn9 H9 m9 hst9 hFv9 hm9 hokE => ?_)
    have hst09 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst08
      (da_callStep_drop_add1 (da_callStep_drop_add1 (da_callStep_drop_add1 hst9)))
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm9)
      (v2Sem_dec_ok (extInv := extInv) hm9 extMono extFramed fun _ H10 m10 hst10 hm10 hD10 => ?_)
    have hm10' := hm10 hD10
    have hst010 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (da_live_full hm) hst09
      (da_callStep_of_msStep (da_msStep_drop_add1 (da_msStep_drop_add1 hst10)))
    refine hDec1N2 okE eqE errE hst010 hFv9 hm10' fun h1 h2 => ?_
    exact v2SemDefEqRel_of_eta hmE G hConst hcl hNoS hlcS
      (fun id hid => by
        have hne := hInSTy2 id hid
        cases hfv : fvSt2 id with
        | none => exact absurd hfv hne
        | some d => rw [hst9.1 id d hfv]; simp)
      (v2SemInferRel_mono_fvSt hst9.1 hRelI2)
      (v2SemWhnfRel_mono_fvSt hst9.1 hRelW_bi) (hokE h1 h2)
  · rw [ite_eq_right htt6]; exact hFallback

end

#assert_std3 v2Rank_isDefEqArgs
#assert_std3 v2Rank_isDefEqApp
#assert_std3 v2Rank_tryEtaExpansionCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqApp
