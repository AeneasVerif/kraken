/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqLower
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Whnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19c: Dead DefEq Branches under Non-Inductive `lkenv`
(`SingleFile/UnivV2Tc4Part2DefEqDead`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves all 7 dead DefEq ranks under `tcNoLitProjMData` + `v2TcLkEnvNonIndBound8` +
`v2TcEnvNoKernelHookShadow`:
1. `v2Dead_isDefEqOffset_undef` (`rk = 1`)
2. `v2Dead_tryUnfoldProjApp_false` (`rk = 3`)
3. `v2Dead_tryStrLitExp_undef` (`rk = 4`)
4. `v2Dead_tryEtaStructCore_false` (`rk = 5`)
5. `v2Dead_isUnitLike_false` (`rk = 7`)
6. `v2Dead_isDefEqUnitLike_false` (`rk = 8`)
7. `v2Dead_etaExpandIotaReduceRec_false` (`rk = 10`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDead

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq TypeChecker.EngineWpDefEq2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp bufA bufF heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkHeapNoDanglingH LkLiveObjAtH liveExprIn_liveObjAtH
  liveFootprint_reach)
open UnivV2Tc4Part2InferLamMeta (v2_noFVar_of_not_hasFVar)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs
  liveLctxChainMemSafe_len_le lkExprGetAppFn liveExprIn_ne_zero)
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
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2Whnf
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2DefEqLower
open UnivV2Tc4Part2DefEqMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqDead leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_tag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_get : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_inc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_getAppFn :
    Extern.mk "lk_expr_get_app_fn" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_isNatZero :
    Extern.mk "lk_tc_is_nat_zero" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_isNatSucc :
    Extern.mk "lk_tc_is_nat_succ" t2 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_u64VecFree :
    Extern.mk "lk_tc_u64_vec_free" t2 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cinfoIsRec :
    Extern.mk "lk_cinfo_is_rec" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cinfoIsCtor :
    Extern.mk "lk_cinfo_is_ctor" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_binderInfo :
    Extern.mk "lk_expr_binder_info" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cdeclFresh :
    Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1 ∈
      lkTcFullRecMod.externs := by mext
private theorem mext_inst1 :
    Extern.mk "lk_expr_instantiate1" t3 t1 ∈ lkTcFullRecMod.externs := by mext

private theorem dd_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem dd_msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => dd_supp_add1 hq)

private theorem dd_reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem dd_reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun _ hq => dd_supp_add1 hq) p h

private theorem dd_reach_of_heapLe {R : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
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

private theorem dd_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem dd_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem dd_inv_wf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    Δ.entries.length ≤ 2 ^ 64 := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hch, _, _, _, _, _, _, _, hwf, _⟩
  exact ⟨hwf, hlen ▸ liveLctxChainMemSafe_len_le hch⟩

private theorem dd_inv_R_eq {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R1 R2 A F Δ k m} (hEq : R1 = R2)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R1 A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R2 A F Δ k m :=
  hEq ▸ hm

private theorem dd_getAppFn_noLitProjMData : ∀ {eE : LkExpr},
    tcNoLitProjMData eE = true → tcNoLitProjMData (lkExprGetAppFn eE) = true
  | .app f _, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    exact dd_getAppFn_noLitProjMData (eE := f) h.1
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const _ _, h
  | .lam _ _ _ _, h | .forallE _ _ _ _, h | .letE _ _ _ _ _, h
  | .lit _, h | .mdata _ _, h | .proj _ _ _, h => h

private theorem dd_callStep_of_heapExt {cfg Δ fvSt dyn R H1 H2} (h : LkHeapExt H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, msStep_of_heapExt h, rfl, rfl, rfl, rfl, rfl⟩

private theorem dd_callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem dd_callStep_drop_add1 {cfg Δ fvSt1 fvSt2 dyn1 dyn2 R x H1 H2}
    (h : v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 (rcAdd1 R x) H1 H2) :
    v2SemCallStep cfg Δ fvSt1 fvSt2 dyn1 dyn2 R H1 H2 :=
  ⟨h.1, h.2.1, dd_msStep_drop_add1 h.2.2.1, h.2.2.2⟩

public section

/-! ## 1. Rank 1 (`lean__tc_is_def_eq_offset` → `undef`) -/

theorem v2Dead_isDefEqOffset_undef {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k t s tE sE m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE)
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hPre : v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok r err H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m' →
      (ok = true → r = 2#32) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqOffsetSpec, leanTcOffsetBody, cCall1]
  have hwf := (dd_inv_wf hm).1
  obtain ⟨_, hNoZT, hNoST⟩ := v2Sem_noKernelHook_of_defEqPre_l hmE hUses hNoSh hwf hPre
  obtain ⟨_, _, hNoSS⟩ := v2Sem_noKernelHook_of_defEqPre_r hmE hUses hNoSh hwf hPre
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_nat_zero" t1 [i32])
    hClean mext_isNatZero (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_isNatZero_ok hm ht hNoT fun zt hzt => ?_)
  dsimp only; intro _
  have hzt0 : zt = 0#32 := by
    by_cases hne : zt = 0#32
    · exact hne
    · obtain ⟨us, hEq⟩ := hzt hne; exact False.elim (hNoZT us hEq)
  rw [ite_eq_right (by simp [hzt0])]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_nat_succ" t2 t1)
    hClean mext_isNatSucc (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_isNatSucc_zero_of_noShadow hm ht hNoT hNoST ?_)
  dsimp only; intro _
  refine v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
    (by rw [ite_eq_left rfl]; exact hm)
    (fun ec H1 m1 hst1 hm1 => hQ false 0#32 ec H1 m1 hst1 hm1 fun h => by cases h)
    (fun _ hm1 => ?_) (fun h => absurd rfl h)
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_nat_succ" t2 t1)
    hClean mext_isNatSucc (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_isNatSucc_zero_of_noShadow hm1 hs hNoS hNoSS ?_)
  dsimp only; intro _
  exact v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
    (by rw [ite_eq_left rfl]; exact hm1)
    (fun ec H2 m2 hst2 hm2 => hQ false 0#32 ec H2 m2 hst2 hm2 fun h => by cases h)
    (fun _ hm2 => hQ true 2#32 0#32 H m (msStep_refl _ _ _) hm2 fun _ => rfl)
    (fun h => absurd rfl h)

/-! ## 2. Rank 3 (`lean__tc_try_unfold_proj_app` → `false`) -/

theorem v2Dead_tryUnfoldProjApp_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k e eE m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hNo : tcNoLitProjMData eE = true)
    (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    lkTcFullRecEnv Γext (kBudget 0 k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have _ := hNo
  have hFn : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 3 0 = (kBudget 0 k 3 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryUnfoldProjAppSpec, cCall1, cTag]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_fn" t1 t1)
    hClean mext_getAppFn (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppFn_ok hm he hRe fun f _ hfL => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hfL
      fun ft _ _ _ _ _ _ _ _ _ _ _ h11 _ => ?_)
  dsimp only; intro _
  have hne11 : ft ≠ 11#32 := fun h => by
    obtain ⟨_, _, _, hEq⟩ := h11 h
    have hnf := dd_getAppFn_noLitProjMData hNo
    rw [hEq] at hnf; simp [tcNoLitProjMData] at hnf
  rw [ite_eq_left hne11]; exact hQ

/-! ## 3. Rank 4 (`lean__tc_try_string_lit_expansion_core` → `undef`) -/

theorem v2Dead_tryStrLitExp_undef {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k t s tE m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ht : LiveExprIn H t tE) (hNoT : tcNoLitProjMData tE = true)
    (hQ : Q (true, 2#32, 0#32, ()) m) :
    lkTcFullRecEnv Γext (kBudget 0 k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_try_string_lit_expansion_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryStrLitExpSpec, cTag]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm ht
      fun tt _ _ _ _ _ _ _ _ _ h9 _ _ _ => ?_)
  dsimp only; intro _
  have hne9 : tt ≠ 9#32 := fun h => by
    obtain ⟨_, hEq⟩ := h9 h; rw [hEq] at hNoT; simp [tcNoLitProjMData] at hNoT
  rw [ite_eq_left hne9]; exact hQ

/-! ## 4. Rank 5 (`lean__tc_try_eta_struct_core` → `false`) -/

theorem v2Dead_tryEtaStructCore_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k t s sE m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hQ : ∀ ok eq err dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt dyn dyn' R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_try_eta_struct_core" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_try_eta_struct_core ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcTryEtaStructCoreSpec,
    cCall1, cTag, cGet, mRd64]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_fn" t1 t1)
    hClean mext_getAppFn (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppFn_ok hm hs hRs fun sf hRsf hsfL => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hsfL
      fun sft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne4 : sft ≠ 4#32
  · rw [ite_eq_left hne4]
    exact hQ true false 0#32 dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hm fun _ => rfl
  · rw [ite_eq_right hne4]
    have hsft4 : sft = 4#32 := Decidable.of_not_not hne4
    obtain ⟨nm, us, hsfEq⟩ := h4 hsft4
    have hsfC : LiveExprIn H sf (.const nm us) := hsfEq ▸ hsfL
    obtain ⟨⟨R1, h1⟩, _, _, _⟩ := v2Sem_inv_ptrs hm
    refine ⟨cfg.st, R1, h1, ?_⟩
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hsfC hRsf
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
        fun sfNm _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hnmL := hC0 nm us rfl rfl
    refine v2_mTcFindCinfo hClean hm hnmL fun sfInfo hci => ?_
    by_cases hci0 : sfInfo = 0#64
    · rw [ite_eq_left hci0]
      exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
        (liveExprIn_liveObjAtH hs) (Or.inl rfl) (dd_liveName_liveObj hnmL)
        fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
          hQ false false ec dyn1 H1 m1
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
             hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hm1
            fun h => by cases h
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, hfind⟩ := hci hci0
      refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_ctor" t1 [i32])
        hClean mext_cinfoIsCtor (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_cinfoIsCtor_zero_ok hLkNi hfind hm hciL ?_)
      intro _; dsimp only; rw [ite_eq_left rfl]
      exact hQ true false 0#32 dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hm fun _ => rfl

/-! ## 5. Rank 10 (`lean__tc_eta_expand_iota_reduce_recursor` → `false`) -/

theorem v2Dead_etaExpandIotaReduceRec_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k s sE m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hQ : ∀ ok hv r err dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt dyn dyn' R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      (ok = true → hv = false ∧ r = 0#64) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 10 0) "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
      (cfg.rt, cfg.tc, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_eta_expand_iota_reduce_recursor ∈
      TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 10 0 = (kBudget 0 k 10 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcEtaExpandIotaReduceRecSpec,
    mRd64, cCall0, cCall1, cTag, cGet]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, ?_⟩
  refine v2_collectAppArgs (extInv := extInv) hClean hm hs hRs
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm1
        fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm2) extFramed
          fun m3 hm3 hD3 =>
            hQ false false 0#64 ec dyn2 H2 m3
              ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext2,
               hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ (hm3 hD3)
              fun h => by cases h))
    (fun sData sSz capB sFn sFnE ptrs _ m1 _ _ _ _ _ htok hsFnL hRsFn _ _ hm1 => ?_)
  have hsFnNe : sFn ≠ 0#64 := liveExprIn_ne_zero hsFnL
  rw [ite_eq_right hsFnNe]
  have hFreeS : ∀ {dyn' H' m'} ok hv r err,
      v2SemCallStep cfg Δ fvSt fvSt dyn dyn' R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R
        (bufA A sData capB) (bufF sData capB ptrs F) Δ k m' →
      (ok = true → hv = false ∧ r = 0#64) →
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 10 0 - 1)) "lk_tc_u64_vec_free" t2
        (cfg.rt, sData, ()) (fun m'' => Q (ok, hv, r, err, ()) m'') m' := by
    intro dyn' H' m' ok hv r err hst' hm' hRes
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_u64VecFree_ok htok hm' extFramed fun m'' hm'' hD'' =>
        hQ ok hv r err dyn' H' m'' hst' (hm'' hD'') hRes)
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm1 hsFnL
      fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne4 : ft ≠ 4#32
  · rw [ite_eq_left hne4]
    exact hFreeS true false 0#64 0#32 (v2SemCallStep_refl _ _ _ _ _ _) hm1 fun _ => ⟨rfl, rfl⟩
  · rw [ite_eq_right hne4]
    have hft4 : ft = 4#32 := Decidable.of_not_not hne4
    obtain ⟨nm, us, hsFnEq⟩ := h4 hft4
    have hsFnC : LiveExprIn H sFn (.const nm us) := hsFnEq ▸ hsFnL
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hsFnC hRsFn
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
        fun fnNm _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hnmL := hC0 nm us rfl rfl
    refine v2_mTcFindCinfo hClean hm1 hnmL fun ci hci => ?_
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact v2_mTcFail (extInv := extInv) hClean extMono hm1 (by decide)
        (liveExprIn_liveObjAtH hs) (Or.inl rfl) (dd_liveName_liveObj hnmL)
        fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
          hFreeS false false 0#64 ec
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext2,
             hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ hm2
            fun h => by cases h
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, hfind⟩ := hci hci0
      refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_rec" t1 [i32])
        hClean mext_cinfoIsRec (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_cinfoIsRec_zero_ok hLkNi hfind hm1 hciL ?_)
      intro _; dsimp only; rw [ite_eq_left rfl]
      exact hFreeS true false 0#64 0#32 (v2SemCallStep_refl _ _ _ _ _ _) hm1 fun _ => ⟨rfl, rfl⟩

/-! ## 6. Rank 7 (`lean__tc_is_unit_like` → `false`) & Rank 8 (`is_def_eq_unit_like` → `false`) -/

private theorem dd_unitAfterPi_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext nStep}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 fvSt dyn0 dyn H0 H R A F Δ0 Δ k t ind indE m Q}
    (hCleanExit : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ0 k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m')
    (hBase : SfFVarStore.Le fvSt0 fvSt ∧
      (∀ id d, fvSt id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      LkHeapNoDanglingH H0 ∧
      (∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H ∧
      dyn.lpP = dyn0.lpP ∧ dyn.recD = dyn0.recD ∧ dyn.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt ∧
      (∀ {fvSt' dyn' H' R' Δ' k' m'},
        SfFVarStore.Le fvSt0 fvSt' →
        (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
        MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R' dyn0.head) A F Δ' k' m' →
        ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
            m''.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
              H' (rcAdd1 R' dyn'.head) A F Δ0 k' m''))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R dyn0.head) ind) A F Δ k m)
    (hind : LiveExprIn H ind indE) :
    leanTcUnitAfterPi (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc cfg.st cfg.pool t
      dyn0.head dyn0.numIdx ind Q m := by
  rcases hBase with ⟨hLe0, hDisj0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0, hFv, hSave⟩
  have hExitInd : ∀ {dyn' H' m'} ok eq err,
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (rcAdd1 (rcAdd1 R dyn0.head) ind) A F Δ k m' →
      (ok = true → eq = false) →
      cDec (lkTcFullStepPrev Γext nStep) cfg.rt ind
        (mScopedLctxExit (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc dyn0.head dyn0.numIdx
          (fun m'' => Q (ok, eq, err, ()) m'')) m' := by
    intro dyn' H' m' ok eq err hst' hlp' hrec' hmax' hm' hRes
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
    have hm2' := hm2 hD2
    have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
      msStep_trans hNd0 hLive0 hst' hst2
    have hst02Head : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H2 :=
      hst02.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢; split at hq <;> simp_all <;> omega)
    refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm2'
      (hSave hLe0 hDisj0 hst02Head hm2') fun H3 m3 hst3 hm3 => ?_
    have hst03 : MsStep cfg.R_env R H0 H3 :=
      msStep_trans hNd0 (fun q hq => hLive0 q (dd_supp_add1 hq)) (dd_msStep_drop_add1 hst02) hst3
    exact hCleanExit (dyn' := { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }) ok eq err
      ⟨hLe0, hDisj0, hst03, rfl, rfl, hlp', hrec', hmax'⟩ hFv hm3 hRes
  dsimp only [leanTcUnitAfterPi]
  refine v2_collectAppArgs (extInv := extInv) hClean hm hind dd_reach_add1_root
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm1
        fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
      dsimp only [leanTcUnitClean, cCall0]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm2) extFramed
          fun m3 hm3 hD3 =>
            hExitInd false false ec
              (msStep_trans hNd0 hLive0 hst0 (msStep_of_heapExt hext2))
              (hdy2.2.2.2.1.trans hlp0) (hdy2.2.2.2.2.1.trans hrec0) (hdy2.2.2.2.2.2.1.trans hmax0)
              (hm3 hD3) fun h => by cases h))
    (fun aData aSz capB hd hdE ptrs _ m1 _ _ _ _ _ htok hhdL hRhd _ _ hm1 => ?_)
  have hhdNe : hd ≠ 0#64 := liveExprIn_ne_zero hhdL
  rw [ite_eq_right hhdNe]
  have hCl : ∀ {dyn' H' m'} ok eq err,
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (rcAdd1 (rcAdd1 R dyn0.head) ind) (bufA A aData capB) (bufF aData capB ptrs F) Δ k m' →
      (ok = true → eq = false) →
      leanTcUnitClean (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc dyn0.head dyn0.numIdx ind aData Q
        (ok, eq, err, ()) m' := by
    intro dyn' H' m' ok eq err hst' hlp' hrec' hmax' hm' hRes
    dsimp only [leanTcUnitClean, cCall0]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean mext_u64VecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_u64VecFree_ok htok hm' extFramed fun m'' hm'' hD'' =>
        hExitInd ok eq err hst' hlp' hrec' hmax' (hm'' hD'') hRes)
  dsimp only [cTag, cGet]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm1 hhdL
      fun ht _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hne4 : ht ≠ 4#32
  · rw [ite_eq_left hne4]; exact hCl true false 0#32 hst0 hlp0 hrec0 hmax0 hm1 fun _ => rfl
  · rw [ite_eq_right hne4]
    have hht4 : ht = 4#32 := Decidable.of_not_not hne4
    obtain ⟨nm, us, hhdEq⟩ := h4 hht4
    have hhdC : LiveExprIn H hd (.const nm us) := hhdEq ▸ hhdL
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hhdC hRhd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
        fun iNm _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hnmL := hC0 nm us rfl rfl
    refine v2_mTcHasEta_false (extInv := extInv) hLkNi hClean extMono hm1 hnmL
      (dd_liveName_liveObj hnmL)
      (fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
        hCl false false ec
          (msStep_trans hNd0 hLive0 hst0 (msStep_of_heapExt hext2))
          (hdy2.2.2.2.1.trans hlp0) (hdy2.2.2.2.2.1.trans hrec0) (hdy2.2.2.2.2.2.1.trans hmax0)
          hm2 fun h => by cases h)
      (by simp only [↓reduceIte]; exact hCl true false 0#32 hst0 hlp0 hrec0 hmax0 hm1 fun _ => rfl)

private theorem dd_instPure_singleton_rev_eq (fid : LkName) :
    ∀ (e0 : LkExpr) (off : Nat),
      e0.instantiatePure off [.fvar fid] true = e0.instantiatePure off [.fvar fid] false
  | .bvar i, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton]
    split
    · rfl
    · split
      · have hi : i = off := by omega
        subst hi; simp [Nat.sub_self]
      · rfl
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [LkExpr.instantiatePure]
  | .app f a, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      dd_instPure_singleton_rev_eq fid f, dd_instPure_singleton_rev_eq fid a]
  | .lam _ d b _, off | .forallE _ d b _, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      dd_instPure_singleton_rev_eq fid d, dd_instPure_singleton_rev_eq fid b]
  | .letE _ t v b _, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      dd_instPure_singleton_rev_eq fid t, dd_instPure_singleton_rev_eq fid v,
      dd_instPure_singleton_rev_eq fid b]
  | .mdata _ e, off | .proj _ _ e, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      dd_instPure_singleton_rev_eq fid e]

private theorem dd_unitPiLoop_zero {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 fvSt dyn0 dyn H0 H R A F Δ0 Δ k t ind indE m Q}
    (hCleanExit : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ0 k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m')
    (hNd0 : LkHeapNoDanglingH H0)
    (hLive0 : ∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn0.head) A F Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
            H' (rcAdd1 R' dyn'.head) A F Δ0 k' m'')
    (hrem : 2 ^ 64 - Δ.entries.length ≤ 0)
    (hInv : SfFVarStore.Le fvSt0 fvSt ∧
      (∀ id d, fvSt id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H ∧
      dyn.lpP = dyn0.lpP ∧ dyn.recD = dyn0.recD ∧ dyn.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt ∧ LiveExprIn H ind indE ∧
      lkExprLC indE ∧ tcNoLitProjMData indE = true ∧
      ((∃ e' A_ty, TrExprS env cfg.lkenv lps Δ indE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            cfg.lkenv lps v Δ indE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx e' A_ty) ∨
        ∃ uE, indE = .sort uE))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R dyn0.head) ind) A F Δ k m) :
    leanTcUnitPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt cfg.tc cfg.st cfg.pool t
      dyn0.head dyn0.numIdx Q 1 ind m := by
  rcases hInv with ⟨hLe0, hDisj0, hst0, hlp0, hrec0, hmax0, hFv, hind, hlc, hNo, hTy⟩
  dsimp only [leanTcUnitPiLoop, cTag, cGet, cCall1]
  have hdGe : Δ.entries.length = 2 ^ 64 := by have := (dd_inv_wf hm).2; omega
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hind
      fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases ht7 : tag = 7#32
  · rw [ite_eq_left ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 ht7
    have hlcP := hlc
    simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcP
    have hNoP := hNo; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoP
    rcases hTy with ⟨e', A_ty, htr, hcb, hT⟩ | ⟨_, hEq⟩
    · cases htr with | @forallE _ _ _ _ _ D' B' htrD _ =>
      obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hT
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hind dd_reach_add1_root
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, bnE, bdE, bbE, biE, rfl⟩))))))))))
          fun bn hRbn _ _ _ _ _ _ _ _ _ hP0 _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hind dd_reach_add1_root
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, bnE, bdE, bbE, biE, rfl⟩)))))))))))
          fun bd hRbd _ _ _ _ _ _ _ _ _ _ hP1 _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
        hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_binderInfo_ok hm hind (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩) fun bi => ?_)
      dsimp only; intro _
      refine v2_cCall_clean
        (ex := Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1)
        hClean mext_cdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_lctxMkCdeclFresh_ok hcl hLkNi hm extMono extFramed
          (hP0 bnE bdE bbE biE rfl rfl) (hRbn _ dd_reach_add1_root)
          (hP1 bnE bdE bbE biE rfl rfl) (hRbd _ dd_reach_add1_root)
          hlcP.1 htrD huDLe hDS fun xRaw H1 m1 hst1 hres hD1 => ?_)
      dsimp only
      rcases hres with ⟨rfl, hm1⟩ | ⟨fid, dyn1, hxNe, _, _, _, _, _, _, _, _, _, hm1⟩
      · have hm1' := hm1 hD1
        refine v2_mAdoptExpr (extInv := extInv) hClean extMono
          (by rw [ite_eq_left rfl]; exact hm1')
          (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 => by
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2)
              (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed
                fun _ H3 m3 hst3 hm3 hD3 => ?_)
            have hm3' := hm3 hD3
            have hst03 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H3 :=
              msStep_trans hNd0 hLive0 hst0
                (msStep_trans (v2Sem_to_noDangling hm)
                  (fun q hq => dd_live_full hm q (dd_supp_add1 hq))
                  (dd_msStep_drop_add1 hst1)
                  (msStep_trans (v2Sem_to_noDangling hm1')
                    (fun q hq => dd_live_full hm1' q (dd_supp_add1 hq))
                    (msStep_of_heapExt hext2) hst3))
            have hst03H : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H3 :=
              hst03.anti (heapReach_mono_root fun q hq => by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢
                split at hq <;> simp_all <;> omega)
            refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm3'
              (hSave hLe0 hDisj0 hst03H hm3') fun H4 m4 hst4 hm4 =>
                hCleanExit (dyn' := { dyn2 with head := dyn0.head, numIdx := dyn0.numIdx })
                  false false ec
                  ⟨hLe0, hDisj0, msStep_trans hNd0 (fun q hq => hLive0 q (dd_supp_add1 hq))
                    (dd_msStep_drop_add1 hst03) hst4, rfl, rfl,
                   hdy2.2.2.2.1.trans hlp0, hdy2.2.2.2.2.1.trans hrec0,
                   hdy2.2.2.2.2.2.1.trans hmax0⟩
                  hFv hm4 fun h => by cases h)
          (fun h => absurd rfl h)
      · have hdLe := (dd_inv_wf (hm1 hD1)).2
        simp only [VLCtx.pushLam, List.length_cons] at hdLe; omega
    · cases hEq
  · rw [ite_eq_right ht7]
    exact dd_unitAfterPi_false (extInv := extInv) hLkNi hClean extMono extFramed hCleanExit
      ⟨hLe0, hDisj0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0, hFv, hSave⟩ hm hind

private theorem dd_unitPiLoop_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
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
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 dyn0 H0 R A F Δ0 k t Q} (hk : k ≤ fl)
    (hCleanExit : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ0 k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m')
    (hNd0 : LkHeapNoDanglingH H0)
    (hLive0 : ∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn0.head) A F Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
            H' (rcAdd1 R' dyn'.head) A F Δ0 k' m'') :
    ∀ (rem : Nat) {fvSt dyn H Δ ind indE m},
      2 ^ 64 - Δ.entries.length ≤ rem →
      (SfFVarStore.Le fvSt0 fvSt ∧
        (∀ id d, fvSt id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
        (∀ id, Δ0.lookupFVar id ≠ none → Δ.lookupFVar id ≠ none) ∧
        MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H ∧
        dyn.lpP = dyn0.lpP ∧ dyn.recD = dyn0.recD ∧ dyn.maxRecD = dyn0.maxRecD ∧
        v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
        v2Sort7OrBareSort lps v indE ∧ LiveExprIn H ind indE ∧
        lkExprLC indE ∧ tcNoLitProjMData indE = true ∧
        ((∃ e' A_ty, TrExprS env cfg.lkenv lps Δ indE e' ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ indE e' ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ.toVCtx e' A_ty) ∨
          ∃ uE, indE = .sort uE)) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 (rcAdd1 R dyn0.head) ind) A F Δ k m →
      leanTcUnitPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt cfg.tc cfg.st cfg.pool t
        dyn0.head dyn0.numIdx Q (rem + 1) ind m := by
  intro rem; induction rem with
  | zero =>
    intro fvSt dyn H Δ ind indE m hrem hInv hm
    rcases hInv with ⟨hLe0, hDisj0, _, hst0, hlp0, hrec0, hmax0, hFv, _, _, hind, hlc, hNo, hTy⟩
    exact dd_unitPiLoop_zero (extInv := extInv) hmE hcl hLkNi hClean extMono extFramed hCleanExit
      hNd0 hLive0 hSave hrem ⟨hLe0, hDisj0, hst0, hlp0, hrec0, hmax0, hFv, hind, hlc, hNo, hTy⟩ hm
  | succ rem ihRem =>
    intro fvSt dyn H Δ ind indE m hrem hInv hm
    rcases hInv with ⟨hLe0, hDisj0, hLook0, hst0, hlp0, hrec0, hmax0, hFv, hCp,
      hS7, hind, hlc, hNo, hTy⟩
    dsimp only [leanTcUnitPiLoop, cTag, cGet, cCall1]
    have hCl0 : ∀ {fvSt' dyn' H' m' Δ'} ec,
        SfFVarStore.Le fvSt0 fvSt' →
        (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
        MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 (rcAdd1 R dyn0.head) ind) A F Δ' k m' →
        cDec (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt ind
          (mScopedLctxExit (lkTcFullStepPrev Γext (kBudget 0 k 7 0 - 1)) cfg.rt cfg.tc
            dyn0.head dyn0.numIdx (fun m'' => Q (false, false, ec, ()) m'')) m' := by
      intro fvSt' dyn' H' m' Δ' ec hLe' hDisj' hst' hlp' hrec' hmax' hFv' hm'
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H2 m2 hst2 hm2 hD2 => ?_)
      have hm2' := hm2 hD2
      have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
        msStep_trans hNd0 hLive0 hst' hst2
      have hst02H : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H2 :=
        hst02.anti (heapReach_mono_root fun q hq => by
          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢; split at hq <;> simp_all <;> omega)
      refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm2'
        (hSave hLe' hDisj' hst02H hm2') fun H3 m3 hst3 hm3 =>
          hCleanExit (dyn' := { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }) false false ec
            ⟨hLe', hDisj', msStep_trans hNd0 (fun q hq => hLive0 q (dd_supp_add1 hq))
              (dd_msStep_drop_add1 hst02) hst3, rfl, rfl, hlp', hrec', hmax'⟩
            hFv' hm3 fun h => by cases h
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hind
        fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 ht7
      have hlcP := hlc
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcP
      have hNoP := hNo; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoP
      have hS7P : v2Sort7Type lps v (.forallE bnE bdE bbE biE) := by
        rcases hS7 with h | ⟨_, hc⟩; exact h; cases hc
      rcases hTy with ⟨e', A_ty, htr, hcb, hT⟩ | ⟨_, hEq⟩
      · cases htr with | @forallE _ _ _ _ _ D' B' htrD htrB =>
        cases hcb with | forallE hcbD hcbB =>
        obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hT
        obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hT
        refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
          hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hind dd_reach_add1_root
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, bnE, bdE, bbE, biE, rfl⟩))))))))))
            fun bn hRbn _ _ _ _ _ _ _ _ _ hP0 _ _ _ _ _ _ _ _ _ _ => ?_)
        dsimp only; intro _
        refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
          hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hind dd_reach_add1_root
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, bnE, bdE, bbE, biE, rfl⟩)))))))))))
            fun bd hRbd _ _ _ _ _ _ _ _ _ _ hP1 _ _ _ _ _ _ _ _ _ => ?_)
        dsimp only; intro _
        refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
          hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_binderInfo_ok hm hind (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩) fun bi => ?_)
        dsimp only; intro _
        refine v2_cCall_clean
          (ex := Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1)
          hClean mext_cdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_lctxMkCdeclFresh_ok hcl hLkNi hm extMono extFramed
            (hP0 bnE bdE bbE biE rfl rfl) (hRbn _ dd_reach_add1_root)
            (hP1 bnE bdE bbE biE rfl rfl) (hRbd _ dd_reach_add1_root)
            hlcP.1 htrD huDLe hDS fun xRaw H1 m1 hst1 hres hD1 => ?_)
        dsimp only
        have hst01 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H1 :=
          msStep_trans hNd0 hLive0 hst0 (dd_msStep_drop_add1 hst1)
        rcases hres with ⟨rfl, hm1⟩ | ⟨fid, dyn1, hxNe, hfvNone, hNotΔ, hxL,
            _, hlp1, hrec1, hmax1, _, _, hm1⟩
        · have hm1' := hm1 hD1
          exact v2_mAdoptExpr (extInv := extInv) hClean extMono
            (by rw [ite_eq_left rfl]; exact hm1')
            (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 =>
              hCl0 ec hLe0 hDisj0 (msStep_trans hNd0 hLive0 hst01 (msStep_of_heapExt hext2))
                (hdy2.2.2.2.1.trans hlp0) (hdy2.2.2.2.2.1.trans hrec0)
                (hdy2.2.2.2.2.2.1.trans hmax0) hFv hm2)
            (fun h => absurd rfl h)
        · have hm1' := hm1 hD1
          refine v2_mAdoptExpr (extInv := extInv) hClean extMono
            (by rw [ite_eq_right hxNe]; exact hm1')
            (fun _ _ _ _ h0 => absurd h0 hxNe) fun _ hm1'' => ?_
          let fvSt1 : SfFVarStore := fun id => if id = fid then some (.cdecl bdE) else fvSt id
          let Δ1 := Δ.pushLam (some fid) D'
          have hLe01 : SfFVarStore.Le fvSt0 fvSt1 := fun id d hd => by
            have h1 := hLe0 id d hd
            have hne : id ≠ fid := fun hEq => by subst hEq; rw [hfvNone] at h1; cases h1
            simp [fvSt1, hne, h1]
          have hDisj01 : ∀ id d, fvSt1 id = some d → Δ0.lookupFVar id ≠ none →
              fvSt0 id = some d := by
            intro id d hd hlu0
            have hne : id ≠ fid := fun hEq => by
              subst hEq
              cases h0 : vLCtxLookupFVar Δ.entries id with
              | none => exact hLook0 id hlu0 h0
              | some _ =>
                obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
                exact hNotΔ d0 hd0
            simp only [fvSt1, hne, ↓reduceIte] at hd; exact hDisj0 id d hd hlu0
          have hLook01 : ∀ id, Δ0.lookupFVar id ≠ none → Δ1.lookupFVar id ≠ none := by
            intro id hlu0
            have hlu := hLook0 id hlu0
            simp only [Δ1, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]
            by_cases hEq : (fid == id) = true
            · simp [hEq]
            · rw [ite_eq_right hEq]; cases h0 : vLCtxLookupFVar Δ.entries id with
              | none => exact absurd h0 hlu
              | some _ => simp
          have hFv1 : v2FvStSort7 lps v fvSt1 :=
            ⟨fun id tyE hd => by
              by_cases hEq : id = fid
              · subst hEq; simp only [fvSt1, ↓reduceIte, Option.some.injEq,
                  UnivTcCicEnvWpBase.SfFVarDecl.cdecl.injEq] at hd; subst hd
                exact hS7P.1
              · simp only [fvSt1, hEq, ↓reduceIte] at hd; exact hFv.1 id tyE hd,
             fun id tyE valE hd => by
              by_cases hEq : id = fid
              · subst hEq; simp only [fvSt1, ↓reduceIte] at hd; cases hd
              · simp only [fvSt1, hEq, ↓reduceIte] at hd; exact hFv.2 id tyE valE hd⟩
          have hFrFid : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ fid := fun entry hmE' h1 => by
            rcases entry with ⟨o, d⟩; dsimp only at h1; subst h1; exact hNotΔ d hmE'
          have hCp01 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ := by
            have hFrΔ : ∀ id, Δ.lookupFVar id ≠ none → id ≠ fid := fun id hlu hEq => by
              subst hEq
              cases h0 : vLCtxLookupFVar Δ.entries id with
              | none => exact hlu h0
              | some _ =>
                obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
                exact hNotΔ d0 hd0
            exact ⟨fun id d e' hd hlu => hCp.1 id d e' (by
                dsimp only [fvSt1] at hd
                rw [ite_eq_right (hFrΔ id (by rw [hlu]; simp))] at hd; exact hd) hlu,
              fun id d e' hd hlu => hCp.2 id d e' (by
                dsimp only [fvSt1] at hd
                rw [ite_eq_right (hFrΔ id (by rw [hlu]; simp))] at hd; exact hd) hlu⟩
          have hCp1 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ1 :=
            v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hCp01 (by simp [fvSt1]) hlcP.1 hFrFid
              htrD hcbD huDLe hDS
          have hind1 : LiveExprIn H1 ind (.forallE bnE bdE bbE biE) :=
            liveExprIn_mono_on hst1 (heapClosed_reach H _) dd_reach_add1_root hind
          have hRind1 : RcReachMs cfg.R_env
              (rcAdd1 (rcAdd1 (rcAdd1 R dyn0.head) ind) xRaw) H1 ind := by
            have hfp := liveFootprint_reach (v2Sem_to_noDangling hm) (dd_live_full hm)
            exact dd_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩
              hst1 (fun _ h => TwoZoneReach.root h) _ dd_reach_add1_root)
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1'')
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1'' hind1 hRind1
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨rfl, bnE, bdE, bbE, biE, rfl⟩))))))))))))
              fun bb _ _ _ _ _ _ _ _ _ _ _ _ hP2 _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          have hbbL := hP2 bnE bdE bbE biE rfl rfl
          refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate1" t3 t1)
            hClean mext_inst1 (by decide) (by decide) (v2Sem_to_roDisj hm1'')
            (v2Sem_inst1_ok hm1'' extMono extFramed hbbL hxL
              (v2Tc4_noMData_of_noLitProjMData hNoP.2) rfl
              fun nxt0Raw H2 m2 hst2 hm2 hnxt0 hD2 => ?_)
          dsimp only
          have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
            msStep_trans hNd0 hLive0 hst01 (dd_msStep_drop_add1 (dd_msStep_drop_add1 hst2))
          refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm2 hD2)
            (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 => by
              dsimp only [cDec]
              refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
                hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
                (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
                  hCl0 ec hLe01 hDisj01
                    (msStep_trans hNd0 hLive0 hst02
                      (msStep_trans (v2Sem_to_noDangling (hm2 hD2))
                        (fun q hq => dd_live_full (hm2 hD2) q (by
                          by_cases h0 : nxt0Raw = 0#64
                          · rw [ite_eq_left h0]; exact dd_supp_add1 (dd_supp_add1 hq)
                          · rw [ite_eq_right h0]
                            exact dd_supp_add1 (dd_supp_add1 (dd_supp_add1 hq))))
                        (msStep_of_heapExt hext3)
                        (dd_msStep_drop_add1 hst4)))
                    (hdy3.2.2.2.1.trans (hlp1.trans hlp0))
                    (hdy3.2.2.2.2.1.trans (hrec1.trans hrec0))
                    (hdy3.2.2.2.2.2.1.trans (hmax1.trans hmax0))
                    hFv1 (hm4 hD4)))
            fun hn0Ne hm2' => ?_
          have hnxt0L := hnxt0 hn0Ne
          let nxt0E := bbE.instantiatePure 0 [.fvar fid] false
          have hbbBvr : bbE.structLooseBVarRange ≤ 1 := by have := hlcP.2; omega
          have hlcN0 : lkExprLC nxt0E := by
            have h0 := UnivTcInferCoreWpBase2.lkExpr_instantiatePure_bvr_le
              (subst := [.fvar fid]) (rev := false)
              (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl)
              (e := bbE) (off := 0) (by simp; exact hbbBvr)
            unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
          have hNoN0 : tcNoLitProjMData nxt0E = true :=
            UnivV2Tc4Part2WhnfMeta.v2Tc4_noLitProjMData_instPure [.fvar fid] false
              (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl) bbE 0 hNoP.2
          have hS7N0 : v2Sort7Type lps v nxt0E :=
            v2Sort7Type_instPure [.fvar fid] false
              (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; trivial) 0 hS7P.2
          have hNoFVarB : ∀ p ∈ [(fid, VLocalDecl.vlam D')],
              UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bbE := by
            intro p hp; rw [List.mem_singleton.mp hp]
            exact v2_noFVar_of_not_hasFVar fun hf => by
              have hlu := UnivV2Tc4Part2BindCastB.v2TrExprS_hasFVar_lookup_any htrB fid hf
              simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
              cases h0 : vLCtxLookupFVar Δ.entries fid with
              | none => rw [h0] at hlu; exact hlu rfl
              | some _ =>
                obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
                exact hNotΔ d0 hd0
          have htrN0 : TrExprS env cfg.lkenv lps Δ1 nxt0E B' := by
            have h1 := UnivTcInferCoreWpBase2.trExprS_instantiateRev_fvars (bs := [(fid, .vlam D')])
              (by simp) hNoFVarB (by simp; exact hbbBvr)
              (by simpa [UnivTcInferCoreWpBase2.vLCtxAnonOfBinders, VLCtx.pushLam] using htrB)
            simpa [UnivTcInferCoreWpBase2.vLCtxOfBinders, Δ1, VLCtx.pushLam, nxt0E,
              dd_instPure_singleton_rev_eq] using h1
          have hcbN0 : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 nxt0E B' := by
            have h1 := UnivTcInferCastBWpBase.trExprCastB_instantiateRev_fvars
              (bs := [(fid, .vlam D')])
              (by simp) hNoFVarB (by simp; exact hbbBvr)
              (by simpa [UnivTcInferCoreWpBase2.vLCtxAnonOfBinders, VLCtx.pushLam] using hcbB)
            simpa [UnivTcInferCoreWpBase2.vLCtxOfBinders, Δ1, VLCtx.pushLam, nxt0E,
              dd_instPure_singleton_rev_eq] using h1
          have hWhnfMem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
          refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hWhnfMem
            (v2Rank_lkWhnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
              extMono extFramed ih hk hm2' hFv1 hCp1 (v2Sort7OrBareSort_of_sort7 hS7N0)
              hnxt0L dd_reach_add1_root hlcN0 hNoN0
              (Or.inl ⟨B', .sort uB, htrN0, hcbN0, hBS⟩)
              fun nxtRaw fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokW => ?_)
          dsimp only
          have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d hd => hst3.1 id d (hLe01 id d hd)
          have hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none →
              fvSt0 id = some d :=
            fun id d hd hlu0 => hDisj01 id d (hst3.2.1 id d hd (hLook01 id hlu0)) hlu0
          have hst03 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H3 :=
            msStep_trans hNd0 hLive0 hst02
              (dd_msStep_drop_add1 (dd_msStep_drop_add1 (dd_msStep_drop_add1 hst3.2.2.1)))
          have hlp3 : dyn3.lpP = dyn0.lpP := hst3.2.2.2.2.2.1.trans (hlp1.trans hlp0)
          have hrec3 : dyn3.recD = dyn0.recD := hst3.2.2.2.2.2.2.1.trans (hrec1.trans hrec0)
          have hmax3 : dyn3.maxRecD = dyn0.maxRecD := hst3.2.2.2.2.2.2.2.trans (hmax1.trans hmax0)
          refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm3
            (fun ec H4 m4 dyn4 hst4 hdy4 hm4 => by
              dsimp only [cDec]
              refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
                hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
                (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed
                  fun _ H5 m5 hst5 hm5 hD5 => ?_)
              have hm5' := hm5 hD5
              refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
                hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
                (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 =>
                  hCl0 ec hLe03 hDisj03
                    (msStep_trans hNd0 hLive0 hst03
                      (msStep_trans (v2Sem_to_noDangling hm3)
                        (fun q hq => dd_live_full hm3 q (by
                          by_cases h0 : nxtRaw = 0#64
                          · rw [ite_eq_left h0]
                            exact dd_supp_add1 (dd_supp_add1 (dd_supp_add1 hq))
                          · rw [ite_eq_right h0]
                            exact dd_supp_add1 (dd_supp_add1 (dd_supp_add1 (dd_supp_add1 hq)))))
                        (dd_msStep_drop_add1 (dd_msStep_drop_add1 (dd_msStep_drop_add1 hst4)))
                        (msStep_trans (v2Sem_to_noDangling hm4)
                          (fun q hq => dd_live_full hm4 q
                            (dd_supp_add1 (dd_supp_add1 (dd_supp_add1 hq))))
                          (dd_msStep_drop_add1 (dd_msStep_drop_add1 hst5))
                          (dd_msStep_drop_add1 hst6))))
                    (hdy4.2.2.2.1.trans hlp3) (hdy4.2.2.2.2.1.trans hrec3)
                    (hdy4.2.2.2.2.2.1.trans hmax3) hFv3 (hm6 hD6)))
            fun hnxtNe hm3' => ?_
          obtain ⟨nxtE, hnxtL, hnxtRel⟩ := hokW hnxtNe
          have hRswap :
              rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R dyn0.head) ind) xRaw) nxt0Raw) nxtRaw =
              rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R dyn0.head) nxtRaw) xRaw) nxt0Raw) ind := by
            funext p; unfold rcAdd1; omega
          have hm3s := dd_inv_R_eq hRswap hm3'
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3s)
            (v2Sem_dec_ok (extInv := extInv) hm3s extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
          have hm4' := hm4 hD4
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4')
            (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hm5' := hm5 hD5
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
            (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
          have hm6' := hm6 hD6
          have hst36 : MsStep cfg.R_env (rcAdd1 (rcAdd1 R dyn0.head) nxtRaw) H3 H6 :=
            msStep_trans (v2Sem_to_noDangling hm3s)
              (fun q hq => dd_live_full hm3s q (dd_supp_add1 (dd_supp_add1 (dd_supp_add1 hq))))
              (dd_msStep_drop_add1 (dd_msStep_drop_add1 hst4))
              (msStep_trans (v2Sem_to_noDangling hm4')
                (fun q hq => dd_live_full hm4' q (dd_supp_add1 (dd_supp_add1 hq)))
                (dd_msStep_drop_add1 hst5) hst6)
          have hst06 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H6 :=
            msStep_trans hNd0 hLive0 hst03 (dd_msStep_drop_add1 hst36)
          have hnxtL6 : LiveExprIn H6 nxtRaw nxtE :=
            liveExprIn_mono_on hst36 (heapClosed_reach H3 _) dd_reach_add1_root hnxtL
          have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCp1
          have hwf3 := (dd_inv_wf hm3').1
          obtain ⟨nxt', htrNxt, hcbNxt, hdeqNxt⟩ :=
            hnxtRel.2.2.2.2.2.2 Δ1 B' (.sort uB) hwf3 (fun _ => hCp3) htrN0 hcbN0 hBS
          exact ihRem (by simp only [Δ1, VLCtx.pushLam, List.length_cons]; omega)
            ⟨hLe03, hDisj03, hLook01, hst06, hlp3, hrec3, hmax3, hFv3, hCp3,
             v2Sort7OrBareSort_of_sort7 (hnxtRel.2.2.2.2.1 (fun _ => hFv3) hS7N0),
             hnxtL6, hnxtRel.2.1, hnxtRel.1,
             Or.inl ⟨nxt', .sort uB, htrNxt, hcbNxt, .trans (.symm hdeqNxt) hdeqNxt⟩⟩ hm6'
      · cases hEq
    · rw [ite_eq_right ht7]
      exact dd_unitAfterPi_false (extInv := extInv) hLkNi hClean extMono extFramed hCleanExit
        ⟨hLe0, hDisj0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0, hFv, hSave⟩ hm hind

theorem v2Dead_isUnitLike_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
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
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k t tE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
      lkExprLC tE ∧ tcNoLitProjMData tE = true ∧
      ((∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ.toVCtx e' A_ty) ∨
        ∃ uE, tE = .sort uE))
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (cfg.rt, cfg.tc, t, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7, ht, hRt, hlc, hNo, hTy⟩
  have hFn : lean__tc_is_unit_like ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 7 0 = (kBudget 0 k 7 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcIsUnitLikeSpec, mTcStPool]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  dsimp only [mScopedLctxEnter, cInc]
  obtain ⟨Rlc, hRlc, hhdLive, hSave⟩ := UnivV2Tc4Part2Bind.v2Sem_inv_lctx_save hm
  refine ⟨dyn.head, dyn.numIdx, Rlc, hRlc, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_inc_ok hm extMono hhdLive fun H1 m1 hext1 hm1 hD1 => ?_)
  have hm1 := hm1 hD1
  have ht1 : LiveExprIn H1 t tE := liveExprIn_mono hext1.1 ht
  have hRt1 : RcReachMs cfg.R_env (rcAdd1 R dyn.head) H1 t :=
    dd_reach_weaken_add1 (dd_reach_of_heapLe hext1.1 hRt)
  have hSave1 : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt fvSt' →
      (∀ id d, fvSt' id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H1 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn.head) A F Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn.head, numIdx := dyn.numIdx }
            H' (rcAdd1 R' dyn'.head) A F Δ k' m'' := by
    intro fvSt' dyn' H' R' Δ' k' m' hLe hDisj hstH' hm'
    have hLiveH : ∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head)) q →
        LkLiveObjAtH H q :=
      fun q hq => by
        by_cases hq0 : q = 0#64
        · exact Or.inl hq0
        rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
          _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _,
          _, hch, _, _, _, _, _⟩
        have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) q := by
          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq; dsimp only at hq ⊢
          split at hq
          · rename_i hEq; subst hEq
            have : 0 < UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx dyn.head := by
              unfold UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit
              simp; omega
            omega
          · omega
        rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
        rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)
    exact hSave hLe hDisj
      (msStep_trans (v2Sem_to_noDangling hm) hLiveH (msStep_of_heapExt hext1) hstH') hm'
  have hClean1 : ∀ {fvSt' dyn' H' m'} ok eq err,
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H1 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m' := fun ok eq err hst' hFv' hm' hRes =>
    hQ ok eq err _ _ _ _
      (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm)
        (dd_callStep_of_heapExt hext1) hst') hFv' hm' hRes
  have hWhnfMem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hWhnfMem
    (v2Rank_lkWhnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm1 hFv hCp hS7 ht1 hRt1 hlc hNo hTy
      fun rawInd fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokW => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm2
    (fun ec H3 m3 dyn3 hst3 hdy3 hm3 => by
      have hst13 : MsStep cfg.R_env (rcAdd1 R dyn.head) H1 H3 :=
        msStep_trans (v2Sem_to_noDangling hm1) (dd_live_full hm1) hst2.2.2.1 hst3
      have hst13H : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H1 H3 :=
        hst13.anti (heapReach_mono_root fun q hq => by
          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢; split at hq <;> simp_all <;> omega)
      refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm3
        (hSave1 hst2.1 hst2.2.1 hst13H hm3) fun H4 m4 hst4 hm4 =>
          hClean1 (dyn' := { dyn3 with head := dyn.head, numIdx := dyn.numIdx }) false false ec
            ⟨hst2.1, hst2.2.1, msStep_trans (v2Sem_to_noDangling hm1)
              (fun q hq => dd_live_full hm1 q (dd_supp_add1 hq)) (dd_msStep_drop_add1 hst13) hst4,
             rfl, rfl, hdy3.2.2.2.1.trans hst2.2.2.2.2.2.1,
             hdy3.2.2.2.2.1.trans hst2.2.2.2.2.2.2.1,
             hdy3.2.2.2.2.2.1.trans hst2.2.2.2.2.2.2.2⟩
            hFv2 hm4 fun h => by cases h)
    fun hindNe hm2' => ?_
  obtain ⟨indE, hindL, hindRel⟩ := hokW hindNe
  have hCp2 := v2CtxCompatCastB_of_callStep hst2 hCp
  have hwf2 := (dd_inv_wf hm2').1
  have hS7Ind : v2Sort7OrBareSort lps v indE := by
    rcases hS7 with h7 | ⟨u0, rfl⟩
    · exact v2Sort7OrBareSort_of_sort7 (hindRel.2.2.2.2.1 (fun _ => hFv2) h7)
    · rw [hindRel.2.2.2.1 u0 rfl]; exact Or.inr ⟨u0, rfl⟩
  have hTyInd : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ indE e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ indE e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx e' A_ty) ∨
      ∃ uE, indE = .sort uE := by
    rcases hTy with ⟨e', A_ty, htr, hcb, hT⟩ | ⟨u0, rfl⟩
    · obtain ⟨r', htrR, hcbR, hdeq⟩ := hindRel.2.2.2.2.2.2 Δ e' A_ty hwf2 (fun _ => hCp2) htr hcb hT
      exact Or.inl ⟨r', A_ty, htrR, hcbR, .trans (.symm hdeq) hdeq⟩
    · exact Or.inr ⟨u0, hindRel.2.2.2.1 u0 rfl⟩
  exact ⟨(2 ^ 64 - Δ.entries.length) + 1,
    dd_unitPiLoop_false G hmE hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono extFramed ih
      hk hClean1 (v2Sem_to_noDangling hm1) (dd_live_full hm1) hSave1
      (2 ^ 64 - Δ.entries.length) (Nat.le_refl _)
      ⟨hst2.1, hst2.2.1, fun _ h => h, hst2.2.2.1,
       hst2.2.2.2.2.2.1, hst2.2.2.2.2.2.2.1, hst2.2.2.2.2.2.2.2,
       hFv2, hCp2, hS7Ind, hindL, hindRel.2.1, hindRel.1, hTyInd⟩ hm2'⟩

theorem v2Dead_isDefEqUnitLike_false {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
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
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k t s tE sE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      v2Sort7OrBareSort lps v tE ∧ LiveExprIn H t tE ∧ RcReachMs cfg.R_env R H t ∧
      lkExprLC tE ∧ tcNoLitProjMData tE = true ∧ v2DefEqPre bud env cfg.lkenv lps v Δ tE sE)
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = false) → Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 8 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hS7T, ht, hRt, hlcT, hNoT, hPre⟩
  have hFn : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 8 0 = (kBudget 0 k 8 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqUnitLikeSpec, cCall1]
  have hInfMem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hInfMem
    (v2Rank_lkInfer (extInv := extInv) hClean extMono ih hk hm hFv hCp hS7T ht hRt hlcT hNoT
      (v2DefEqPre_to_inferPre_l hPre)
      fun rawTt0 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hokI => ?_)
  dsimp only
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm1
    (fun ec H2 m2 dyn2 hst2 hdy2 hm2 =>
      hQ false false ec fvSt1 dyn2 H2 m2
        ⟨hst1.1, hst1.2.1, msStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm) hst1.2.2.1 hst2,
         hdy2.1.trans hst1.2.2.2.1, hdy2.2.1.trans hst1.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst1.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst1.2.2.2.2.2.2.2⟩
        hFv1 hm2 fun h => by cases h)
    fun htt0Ne hm1' => ?_
  obtain ⟨tt0E, htt0L, hRelI⟩ := hokI htt0Ne
  have hCp1 := v2CtxCompatCastB_of_callStep hst1 hCp
  have hwf1 := (dd_inv_wf hm1').1
  have hTyTt0 : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tt0E e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tt0E e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx e' A_ty) ∨
      ∃ uE, tt0E = .sort uE := by
    by_cases hS : ∃ u0, tt0E = .sort u0
    · exact Or.inr hS
    · have hNotS : ∀ u0, tt0E ≠ .sort u0 := fun u0 h => hS ⟨u0, h⟩
      rcases v2DefEqPre_to_inferPre_l hPre with ⟨t', T, htr, hcb, hT⟩ | ⟨u0, _, hEqS, _⟩
      · obtain ⟨r', r2, htrR, hcbR, hveqv, _, hGood⟩ :=
          hRelI.2.2.2.2.2.2 rfl Δ t' T hwf1 (fun _ => hCp1) htr hcb hT
        obtain ⟨u, _, hr2S⟩ := hGood hNotS
        have hInR : ∀ id, v2LkExprHasFVar id tt0E → fvSt1 id ≠ none := fun id hid =>
          v2Tc4_lookupFVar_in_store hm1' id (v2TrExprS_hasFVar_lookup hRelI.1 htrR id hid)
        obtain ⟨_, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hRelI.1 hRelI.2.1 hInR
          (fun _ => hCp1) htrR hveqv hr2S
        exact Or.inl ⟨r', .sort u, htrR, hcbR, hr'S⟩
      · exact False.elim (hNotS (.succ u0) (hRelI.2.2.2.2.1 rfl u0 hEqS))
  have hWhnfMem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 3 0) (by simp [kBudget]) hWhnfMem
    (v2Rank_lkWhnf (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm1' hFv1 hCp1 hRelI.2.2.1.1 htt0L dd_reach_add1_root
      hRelI.2.1 hRelI.1 hTyTt0 fun rawTty fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hokW => ?_)
  dsimp only
  have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm) hst1
    (dd_callStep_drop_add1 hst2)
  refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm2
    (fun ec H3 m3 dyn3 hst3 hdy3 hm3 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
          hQ false false ec fvSt2 dyn3 H4 m4
            ⟨hst02.1, hst02.2.1,
             msStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm) hst02.2.2.1
               (msStep_trans (v2Sem_to_noDangling hm2)
                 (fun q hq => dd_live_full hm2 q (by
                   by_cases h0 : rawTty = 0#64
                   · rw [ite_eq_left h0]; exact dd_supp_add1 hq
                   · rw [ite_eq_right h0]; exact dd_supp_add1 (dd_supp_add1 hq)))
                 (dd_msStep_drop_add1 hst3) hst4),
             hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
             hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
             hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩
            hFv2 (hm4 hD4) fun h => by cases h))
    fun httyNe hm2' => ?_
  obtain ⟨tTyE, httyL, hRelW⟩ := hokW httyNe
  have hCp2 := v2CtxCompatCastB_of_callStep hst2 hCp1
  have hwf2 := (dd_inv_wf hm2').1
  have hS7Tty : v2Sort7OrBareSort lps v tTyE := by
    rcases hRelI.2.2.1.1 with h7 | ⟨u0, hEq⟩
    · exact v2Sort7OrBareSort_of_sort7 (hRelW.2.2.2.2.1 (fun _ => hFv2) h7)
    · rw [hRelW.2.2.2.1 u0 hEq]; exact Or.inr ⟨u0, rfl⟩
  have hTyTty : (∃ e' A_ty, TrExprS env cfg.lkenv lps Δ tTyE e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tTyE e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx e' A_ty) ∨
      ∃ uE, tTyE = .sort uE := by
    rcases hTyTt0 with ⟨e', A_ty, htr, hcb, hT⟩ | ⟨u0, hEq⟩
    · obtain ⟨r', htrR, hcbR, hdeq⟩ := hRelW.2.2.2.2.2.2 Δ e' A_ty hwf2 (fun _ => hCp2) htr hcb hT
      exact Or.inl ⟨r', A_ty, htrR, hcbR, .trans (.symm hdeq) hdeq⟩
    · exact Or.inr ⟨u0, hRelW.2.2.2.1 u0 hEq⟩
  have hUlMem : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 7 0) (by simp [kBudget]) hUlMem
    (v2Dead_isUnitLike_false (extInv := extInv) G hmE hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
      extMono extFramed ih hk hm2'
      ⟨hFv2, hCp2, hS7Tty, httyL, dd_reach_add1_root, hRelW.2.1, hRelW.1, hTyTty⟩
      fun okU ul errU fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokU => ?_)
  dsimp only
  have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm) hst02
    (dd_callStep_drop_add1 (dd_callStep_drop_add1 hst3))
  have hDec2Ret : ∀ ok eq err, (ok = true → eq = false) →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 8 0 - 1)) cfg.rt rawTty
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 8 0 - 1)) cfg.rt rawTt0
          (fun m' => Q (ok, eq, err, ()) m')) m3 := by
    intro ok eq err hRes
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
      (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
    have hm4' := hm4 hD4
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4')
      (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 =>
        hQ ok eq err fvSt3 dyn3 H5 m5
          (v2SemCallStep_trans (v2Sem_to_noDangling hm) (dd_live_full hm) hst03
            (dd_callStep_of_msStep (msStep_trans (v2Sem_to_noDangling hm3)
              (fun q hq => dd_live_full hm3 q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
              (dd_msStep_drop_add1 hst4) hst5)))
          hFv3 (hm5 hD5) hRes)
  cases okU
  · simp only [↓reduceIte]; exact hDec2Ret false false errU fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte, hokU rfl, ↓reduceIte]
    exact hDec2Ret true false 0#32 fun _ => rfl

end

#assert_std3 v2Dead_isDefEqOffset_undef
#assert_std3 v2Dead_tryUnfoldProjApp_false
#assert_std3 v2Dead_tryStrLitExp_undef
#assert_std3 v2Dead_tryEtaStructCore_false
#assert_std3 v2Dead_etaExpandIotaReduceRec_false
#assert_std3 v2Dead_isUnitLike_false
#assert_std3 v2Dead_isDefEqUnitLike_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqDead
