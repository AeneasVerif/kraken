/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Whnf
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
# V2 TC4 Entry Discharge Part 2 — Shard 17e: Cut Step #2 (`lean__tc_whnf_core_cached`)
(`SingleFile/UnivV2Tc4Part2WhnfCut`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Cut_whnfCoreCached`**: advances the 2nd conjunct of `v2SemCutAt`
(`lean__tc_whnf_core_cached`) from fuel bound `fl` to `fl + 1` at `kBudget 0 (fl + 1) 0 0`,
covering easy tags, non-let/let fvars, `.letE` instantiation, full multi-lambda β-reduction via
`leanTcWhnfBetaLoop` + `v2Tc4_whnfApp_beta_rel`, head rebuild via `v2Tc4_whnfApp_rebuild_rel`,
dead recursors via `v2Dead_lkReduceRecursor_false`, and `c3` cache lookup/insert!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfCut

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Recursor TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiate1_let)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp BufTok bufA bufF heapReach_mono_root
  trExprS_mkAppSpine_inv bv64_ult_iff bv64_add_toNat bv64_sub_toNat)
open UnivTcWhnfCastBWpBase (lkExprLC_mkAppSpine_inv hasTypeCastB_apps_head)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs liveExprIn_ne_zero)
open UnivTcInferCoreWpBase (trExprS_instantiate1_let)
open UnivTcInferCoreWpBase2 (lkExpr_instantiatePure_bvr_le)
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
open UnivV2Tc4Part2Whnf
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2WhnfCut leaked arch imports: {arch.toList}"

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

private theorem wc_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)
    p h

private theorem wc_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

private theorem wc_listLiveBvr_len {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → es.length = ps.length
  | [], [], _ => rfl
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (wc_listLiveBvr_len h)

private theorem wc_listLiveBvr_getElem {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)} (h : LkExprListLiveBvr H es ps)
      (i : Nat) (hi : i < ps.length), LiveExprIn H (ps[i]'hi) (es[i]'(wc_listLiveBvr_len h ▸ hi))
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _ => False.elim h
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, _ :: _, h, 0, _ => h.1
  | _ :: _, _ :: _, h, i + 1, hi => wc_listLiveBvr_getElem h.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem wc_listLiveBvr_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H0 H1) (hclS : UnivHeapDen.HeapClosed H0 S) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H0 es ps → (∀ p ∈ ps, S p) → LkExprListLiveBvr H1 es ps
  | [], [], _, _ => trivial
  | _ :: _, [], h, _ => False.elim h
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, p :: _, ⟨h1, h2⟩, hall =>
    ⟨liveExprIn_mono_on hle hclS (hall p List.mem_cons_self) h1,
     wc_listLiveBvr_mono_on hle hclS h2 fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩

private theorem wc_beta_loop_ok {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn Γext nStep
    H R A F Δ k sz fE m} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hszLt : sz.toNat < 2 ^ 61) :
    ∀ (rem : Nat) {curF mCnt : BitVec 64} {nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo},
      mCnt.toNat + rem = sz.toNat → 1 ≤ mCnt.toNat →
      LiveExprIn H curF (.lam nm domE bodyE bi) → RcReachMs cfg.R_env R H curF →
      tcNoLitProjMData bodyE = true → bodyE.structLooseBVarRange ≤ mCnt.toNat →
      (∀ id, v2LkExprHasFVar id bodyE → v2LkExprHasFVar id fE) →
      (v2Sort7Type lps v fE → v2Sort6Bound lps v bodyE) →
      (∀ (Δ0 : VLCtx) (f' : VExpr), TrExprS env cfg.lkenv lps Δ0 fE f' →
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 fE f' →
        ∃ (doms : List VExpr) (body' : VExpr),
          doms.length = mCnt.toNat ∧ f' = VExpr.lams doms body' ∧
          TrExprS env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ0) bodyE body' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            (doms.foldl (fun acc d => acc.pushLam none d) Δ0) bodyE body') →
      (∀ curF1 mCnt1 nm1 domE1 bodyE1 bi1,
        1 ≤ mCnt1.toNat → mCnt1.toNat ≤ sz.toNat →
        LiveExprIn H curF1 (.lam nm1 domE1 bodyE1 bi1) → RcReachMs cfg.R_env R H curF1 →
        tcNoLitProjMData bodyE1 = true → bodyE1.structLooseBVarRange ≤ mCnt1.toNat →
        (∀ id, v2LkExprHasFVar id bodyE1 → v2LkExprHasFVar id fE) →
        (v2Sort7Type lps v fE → v2Sort6Bound lps v bodyE1) →
        (∀ (Δ0 : VLCtx) (f' : VExpr), TrExprS env cfg.lkenv lps Δ0 fE f' →
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 fE f' →
          ∃ (doms : List VExpr) (body' : VExpr),
            doms.length = mCnt1.toNat ∧ f' = VExpr.lams doms body' ∧
            TrExprS env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ0)
              bodyE1 body' ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              (doms.foldl (fun acc d => acc.pushLam none d) Δ0) bodyE1 body') →
        cont curF1 mCnt1 m) →
      leanTcWhnfBetaLoop (lkTcFullStepPrev Γext nStep) sz cont (rem + 1) curF mCnt m
  | rem, curF, mCnt, nm, domE, bodyE, bi, hsum, hmGe, hcurL, hRcur, hNoB, hBvrB, hNfB, hS6B, hPeel,
      hExit => by
    dsimp only [leanTcWhnfBetaLoop, cGet, cTag]
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hcurL hRcur
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, nm, domE, bodyE, bi, rfl⟩)))))))))
        fun bodyP hRbod _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hbodL := hL2 nm domE bodyE bi rfl rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hbodL
        fun bt _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hcond : bt = 6#32 ∧ mCnt.ult sz = true
    · rw [ite_eq_left hcond]
      obtain ⟨nm2, domE2, bodyE2, bi2, rfl⟩ := h6 hcond.1
      have hlt : mCnt.toNat < sz.toNat := (bv64_ult_iff mCnt sz).mp hcond.2
      cases rem with
      | zero => omega
      | succ rem' =>
        refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hcurL hRcur
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, nm, domE, .lam nm2 domE2 bodyE2 bi2, bi, rfl⟩)))))))))
            fun bodyP2 hRbod2 _ _ _ _ _ _ _ _ hL2' _ _ _ _ _ _ _ _ _ _ _ => ?_)
        dsimp only; intro _
        have hbodL2 := hL2' nm domE (.lam nm2 domE2 bodyE2 bi2) bi rfl rfl
        have hm1Eq : (mCnt + 1#64).toNat = mCnt.toNat + 1 :=
          bv64_add_toNat mCnt 1#64 (by simp; omega)
        simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoB
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvrB
        refine wc_beta_loop_ok (extInv := extInv) hClean extMono extFramed hm hszLt rem'
          (by omega) (by omega) hbodL2 (hRbod2 R hRcur) hNoB.2 (by omega)
          (fun id hid => hNfB id (Or.inr hid))
          (fun h7 => (hS6B h7).2)
          (fun Δ0 f' htrF hcbF => by
            obtain ⟨doms, b1', hdl, hfEq, htrB1, hcbB1⟩ := hPeel Δ0 f' htrF hcbF
            cases htrB1 with
            | @lam _ _ _ _ _ dom2' body2' _ htrB2 =>
              cases hcbB1 with
              | lam _ hcbB2 =>
                refine ⟨doms ++ [dom2'], body2', by simp [hdl, hm1Eq],
                  hfEq.trans (VExpr.lams_append doms [dom2'] body2').symm, ?_, ?_⟩
                · simpa [List.foldl_append] using htrB2
                · simpa [List.foldl_append] using hcbB2) hExit
    · rw [ite_eq_right hcond]
      exact hExit curF mCnt nm domE bodyE bi hmGe (by omega) hcurL hRcur hNoB hBvrB hNfB hS6B hPeel

private theorem wc_app_same_cont {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl nStep
    fvSt fvSt2 dyn0 dyn2 H H2 R A F Δ k1 e cr cp cache eE e' A_ty data sz capB f0E f fE m0 m3
    m3' same} {revPtrs : List (BitVec 64)} {revEs : List LkExpr} {Q : Post tExpE}
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hQi0 : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    (hk1Le : k1 ≤ fl) (hnStep : kBudget 0 (k1 + 1) 0 0 - 1 ≤ nStep)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hm3 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0
      H R (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m3)
    (hm3' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
      H2 (rcAdd1 R f) (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m3')
    (hst2 : v2SemCallStep cfg Δ fvSt fvSt2 dyn0 dyn2 R H H2)
    (hFv7 : v2FvStSort7 lps v fvSt2) (hCp2 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt2 Δ)
    (hS7 : v2Sort7Type lps v eE)
    (hdataNe : data ≠ 0#64) (hszLe : sz.toNat ≤ 0x01000000) (hplen : revPtrs.length = sz.toNat)
    (hrlen : revEs.length = revPtrs.length) (hsp : eE = lkMkAppSpine f0E revEs.reverse)
    (htok : BufTok A data capB revPtrs)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hfL : LiveExprIn H2 f fE) (hfRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt2 f0E fE)
    (hNoRev : ∀ a ∈ revEs.reverse, tcNoLitProjMData a = true)
    (hlcRev' : ∀ a ∈ revEs, lkExprLC a)
    (hPtrs2 : ∀ (i : Nat) (hi : i < revPtrs.length),
      LiveExprIn H2 (revPtrs[i]'hi) (revEs[i]'(hrlen ▸ hi)) ∧
      RcReachMs cfg.R_env R H2 (revPtrs[i]'hi))
    (hFreeErr : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' R (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m' →
      cCall0 (lkTcFullStepPrev Γext nStep) "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
          (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m')
    (hExitOk : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
      scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m')
    (hCacheStore : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext nStep)
        cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache r Q m') :
    leanTcWhnfSameCont (lkTcFullStepPrev Γext nStep)
      cfg.rt cfg.tc cfg.st cfg.pool e data sz f cr cp cache Q same m3' := by
  dsimp only [leanTcWhnfSameCont]
  by_cases hs2 : same = 2#32
  · rw [ite_eq_left hs2]
    refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3'
      fun ec H4 m4 dyn4 hext4 hdy4 hm4 => ?_
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hst25 := msStep_trans (v2Sem_to_noDangling hm3')
      (fun q hq => wc_live_full hm3' q (by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
      (msStep_of_heapExt hext4) hst5
    exact hFreeErr ec
      ⟨hst2.1, hst2.2.1,
       msStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst2.2.2.1 hst25,
       hdy4.1.trans hst2.2.2.2.1, hdy4.2.1.trans hst2.2.2.2.2.1,
       hdy4.2.2.2.1.trans hst2.2.2.2.2.2.1,
       hdy4.2.2.2.2.1.trans hst2.2.2.2.2.2.2.1,
       hdy4.2.2.2.2.2.1.trans hst2.2.2.2.2.2.2.2⟩ hFv7 (hm5 hD5)
  · rw [ite_eq_right hs2]
    by_cases hs0 : same ≠ 0#32
    · rw [ite_eq_left hs0]
      have he2 : LiveExprIn H2 e eE :=
        liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRe he
      have hRe2 : RcReachMs cfg.R_env (rcAdd1 R f) H2 e := by
        have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm3) (wc_live_full hm3)
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
          ⟨hfp0.2, hfp0.1⟩ hst2.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRe)
      have hRrMem : lk_tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      dsimp only [cCall1]
      refine cCall_fullRec_fn (j := 3) (by simp only [kBudget] at hnStep; omega) hRrMem
        (v2Dead_lkReduceRecursor_false (extInv := extInv) hClean hQi0 extMono extFramed hLkNi hm3'
          he2 hRe2 ?_)
      dsimp only
      refine v2_mAdoptTcOptRes (extInv := extInv) hClean extMono extFramed
        (by rw [ite_eq_left rfl]; exact hm3')
        (fun ec H4 m4 hst4 hm4 => by
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
            (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hst25 := msStep_trans (v2Sem_to_noDangling hm3')
            (fun q hq => wc_live_full hm3' q (by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
            (msStep_drop_add1 hst4) hst5
          exact hFreeErr ec
            (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
              hst2 (callStep_of_msStep hst25)) hFv7 (hm5 hD5))
        (fun _ hm3N => by
          dsimp only [cInc, cDec, cCall0]
          refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3N)
            (v2Sem_inc_ok hm3N extMono (liveExprIn_liveObjAtH he2)
              fun H4 m4 hext4 hm4 hD4 => ?_)
          have hm4' := hm4 hD4
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
            (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R f e ▸ hm4') extMono extFramed
              fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hm5' := hm5 hD5
          refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
            (v2Sem_u64VecFree_ok htok hm5' extFramed fun m6 hm6 hD6 => ?_)
          have hm6' := hm6 hD6
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
            (v2Sem_dec_scalar_ok hm6' fun _ _ => ?_)
          have he5 : LiveExprIn H5 e eE :=
            liveExprIn_mono_on hst5 (heapClosed_reach H4 _) reach_add1_root
              (liveExprIn_mono hext4.1 he2)
          have hst25 := msStep_trans (v2Sem_to_noDangling hm3N)
            (fun q hq => wc_live_full hm3N q (by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
            (msStep_of_heapExt hext4) (msStep_drop_add1 hst5)
          exact hExitOk e eE
            (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
              hst2 (callStep_of_msStep hst25)) hFv7 hm6' he5
            (v2SemWhnfRel_refl hNo hlc))
        (fun h => absurd rfl h)
    · rw [ite_eq_right hs0]
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_apply_rev_args" t4 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
        (v2Sem_applyRevArgs_ok hm3' extMono extFramed (fun h => absurd h hdataNe)
          (by omega) hfL hrlen hPtrs2 (by omega)
          fun appRaw H4 m4' hst4 hm4' hAppL hD4 => ?_)
      dsimp only; have hm4'' := hm4' hD4
      have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
        hst2 (callStep_of_msStep hst4)
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm4''
        (fun ec H5 m5 dyn5 _ hext5 hdy5 hm5 => by
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
            (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
          exact hFreeErr ec
            ⟨hst04.1, hst04.2.1,
             msStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
               hst04.2.2.1 (msStep_of_heapExt hext5),
             hdy5.1.trans hst04.2.2.2.1, hdy5.2.1.trans hst04.2.2.2.2.1,
             hdy5.2.2.2.1.trans hst04.2.2.2.2.2.1,
             hdy5.2.2.2.2.1.trans hst04.2.2.2.2.2.2.1,
             hdy5.2.2.2.2.2.1.trans hst04.2.2.2.2.2.2.2⟩ hFv7 hm5)
        (fun haNe hm4Ok => ?_)
      have hAppL4 := hAppL haNe
      have hTakeAll : revEs.take sz.toNat = revEs := List.take_of_length_le (by omega)
      rw [hTakeAll] at hAppL4
      have hRebRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt2 eE
          (lkMkAppSpine fE revEs.reverse) := by
        rw [hsp]
        exact v2Tc4_whnfApp_rebuild_rel hmE hNoRev
          (fun a ha => hlcRev' a (List.mem_reverse.mp ha))
          (fun hnf => (v2Tc4_noFVar_mkAppSpine_iff f0E revEs.reverse).mp hnf |>.1)
          hfRel
      have ⟨hwfC, _⟩ := wc_wf_parts hm4Ok
      obtain ⟨app', htrApp, hcbApp, hdeqApp⟩ :=
        hRebRel.2.2.2.2.2.2 Δ _ A_ty hwfC (fun _ => hCp2) htr hcb hT
      have hAppT := IsDefEqCastB.trans (.symm hdeqApp) hdeqApp
      have hWccMem : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k1 0 0) (by simp only [kBudget] at hnStep ⊢; omega)
        hWccMem (ih.2.1 hk1Le hm4Ok hFv7 hCp2
          (v2Sort7OrBareSort_of_sort7 (hRebRel.2.2.2.2.1 (fun _ => hFv7) hS7))
          hAppL4 reach_add1_root hRebRel.2.1 hRebRel.1
          (Or.inl ⟨app', A_ty, htrApp, hcbApp, hAppT⟩) fun okA rA errA fvSt5 dyn5 H5 m5 hst5 hFv5
            hm5 hokA => ?_)
      dsimp only
      have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
        hst04 (callStep_drop_add1 hst5)
      cases okA
      · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm5
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
        have hm6' := hm6 hD6
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
          (v2Sem_dec_scalar_ok hm6' fun _ _ => ?_)
        exact hFreeErr errA
          (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst05
            (callStep_of_msStep hst6)) hFv5 hm6'
      · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm5
        obtain ⟨_, _, _, rAE, hrAL, hrARel⟩ := hokA rfl
        dsimp only [cDec, cCall0]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R appRaw rA ▸ hm5) extMono extFramed
            fun _ H6 m6 hst6 hm6 hD6 => ?_)
        have hm6' := hm6 hD6
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
          (v2Sem_dec_scalar_ok hm6' fun _ _ => ?_)
        refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
          (v2Sem_u64VecFree_ok htok hm6' extFramed fun m7 hm7 hD7 => ?_)
        have hrAL6 : LiveExprIn H6 rA rAE :=
          liveExprIn_mono_on hst6 (heapClosed_reach H5 _) reach_add1_root hrAL
        exact hCacheStore rA rAE
          (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst05
            (callStep_of_msStep (msStep_drop_add1 hst6))) hFv5
          (hm7 hD7) hrAL6
          (v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst5.1 hRebRel) hrARel)

private theorem wc_app_beta_cont {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl nStep
    fvSt fvSt2 dyn0 dyn2 H H2 R A F Δ k1 e cr cp cache eE e' A_ty data sz capB f0E f fE
    revPtrs revEs curF1 mCnt1 nm1 domE1 bodyE1 bi1 m0 m2'} {Q : Post tExpE}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed) (hM0 : cfg.M = 0)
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
    (hk1Le : k1 ≤ fl) (hnStep : kBudget 0 (k1 + 1) 0 0 - 1 ≤ nStep)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hm2' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt2 dyn2
      H2 (rcAdd1 R f) (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m2')
    (hst2 : v2SemCallStep cfg Δ fvSt fvSt2 dyn0 dyn2 R H H2)
    (hFv7 : v2FvStSort7 lps v fvSt2) (hCp2 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt2 Δ)
    (hS7 : v2Sort7Type lps v eE)
    (hdataNe : data ≠ 0#64) (hszLe : sz.toNat ≤ 0x01000000) (hplen : revPtrs.length = sz.toNat)
    (hrlen : revEs.length = revPtrs.length) (hsp : eE = lkMkAppSpine f0E revEs.reverse)
    (htok : BufTok A data capB revPtrs)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hfRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt2 f0E fE)
    (hNoRev' : ∀ a ∈ revEs, tcNoLitProjMData a = true) (hlcRev' : ∀ a ∈ revEs, lkExprLC a)
    (hPtrs2 : ∀ (i : Nat) (hi : i < revPtrs.length),
      LiveExprIn H2 (revPtrs[i]'hi) (revEs[i]'(hrlen ▸ hi)) ∧
      RcReachMs cfg.R_env R H2 (revPtrs[i]'hi))
    (hLiveBvr2 : LkExprListLiveBvr H2 revEs revPtrs)
    (hm1Ge : 1 ≤ mCnt1.toNat) (hm1Le : mCnt1.toNat ≤ sz.toNat)
    (hcur1L : LiveExprIn H2 curF1 (.lam nm1 domE1 bodyE1 bi1))
    (hRcur1 : RcReachMs cfg.R_env (rcAdd1 R f) H2 curF1)
    (hNoB1 : tcNoLitProjMData bodyE1 = true) (hBvrB1 : bodyE1.structLooseBVarRange ≤ mCnt1.toNat)
    (hNfB1 : ∀ id, v2LkExprHasFVar id bodyE1 → v2LkExprHasFVar id fE)
    (hS6B1 : v2Sort7Type lps v fE → v2Sort6Bound lps v bodyE1)
    (hPeel1 : ∀ (Δ0 : VLCtx) (f' : VExpr), TrExprS env cfg.lkenv lps Δ0 fE f' →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 fE f' →
      ∃ (doms : List VExpr) (body' : VExpr),
        doms.length = mCnt1.toNat ∧ f' = VExpr.lams doms body' ∧
        TrExprS env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ0) bodyE1 body' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          (doms.foldl (fun acc d => acc.pushLam none d) Δ0) bodyE1 body')
    (hFreeErr : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' R (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m' →
      cCall0 (lkTcFullStepPrev Γext nStep) "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
          (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m')
    (hCacheStore : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext nStep)
        cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache r Q m') :
    leanTcWhnfBetaCont (lkTcFullStepPrev Γext nStep)
      cfg.rt cfg.tc cfg.st cfg.pool e data sz f cr cp cache Q curF1 mCnt1 m2' := by
  dsimp only [leanTcWhnfBetaCont, cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2' hcur1L hRcur1
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, nm1, domE1, bodyE1, bi1, rfl⟩)))))))))
      fun bodyP _ _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hbodL := hL2 nm1 domE1 bodyE1 bi1 rfl rfl
  have hSubToNat : (sz - mCnt1).toNat = sz.toNat - mCnt1.toNat := bv64_sub_toNat sz mCnt1 hm1Le
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate" t4 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_inst_buf_ok hm2' extMono extFramed (fun h => absurd h hdataNe)
      (by omega) hM0 hbodL hLiveBvr2 (by omega)
      fun instRaw H3 m3' hst3 hm3' hInstL hD3 => ?_)
  dsimp only; have hm3'' := hm3' hD3
  have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
    hst2 (callStep_of_msStep (msStep_drop_add1 hst3))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm3''
    (fun ec H4 m4 dyn4 _ hext4 hdy4 hm4 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hst35 := msStep_trans (v2Sem_to_noDangling hm3'')
        (fun q hq => wc_live_full hm3'' q (by
          unfold rcSupp rcFull at hq ⊢; split <;> (unfold rcAdd1; repeat (split <;> omega))))
        (msStep_of_heapExt hext4) hst5
      exact hFreeErr ec
        ⟨hst03.1, hst03.2.1,
         msStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst03.2.2.1 hst35,
         hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
         hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1,
         hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
         hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩ hFv7 (hm5 hD5))
    (fun hiNe hm3Ok => ?_)
  have hInstL3 := hInstL hiNe
  have hPtrs3 : ∀ (i : Nat) (hi : i < revPtrs.length),
      LiveExprIn H3 (revPtrs[i]'hi) (revEs[i]'(hrlen ▸ hi)) ∧
      RcReachMs cfg.R_env (rcAdd1 R f) H3 (revPtrs[i]'hi) := fun i hi => by
    have hp2 := hPtrs2 i hi
    have hR2 : RcReachMs cfg.R_env (rcAdd1 R f) H2 (revPtrs[i]'hi) := reach_weaken_add1 hp2.2
    have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2') (wc_live_full hm2')
    exact ⟨liveExprIn_mono_on hst3 (heapClosed_reach H2 _) hR2 hp2.1,
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩
        hst3 (fun _ h => TwoZoneReach.root h) _ hR2⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_apply_rev_args" t4 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3Ok)
    (v2Sem_applyRevArgs_ok hm3Ok extMono extFramed (fun h => absurd h hdataNe)
      (by omega) hInstL3 hrlen hPtrs3 (by omega)
      fun appRaw H4 m4' hst4 hm4' hAppL hD4 => ?_)
  dsimp only; have hm4'' := hm4' hD4
  have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
    hst03 (callStep_of_msStep (msStep_drop_add1 hst4))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm4''
    (fun ec H5 m5 dyn5 _ hext5 hdy5 hm5 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
        (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
        (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
      have hst46 := msStep_trans (v2Sem_to_noDangling hm4'')
        (fun q hq => wc_live_full hm4'' q (by
          unfold rcSupp rcFull at hq ⊢; split <;> (unfold rcAdd1; repeat (split <;> omega))))
        (msStep_of_heapExt hext5) hst6
      exact hFreeErr ec
        ⟨hst04.1, hst04.2.1,
         msStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst04.2.2.1 hst46,
         hdy5.1.trans hst04.2.2.2.1, hdy5.2.1.trans hst04.2.2.2.2.1,
         hdy5.2.2.2.1.trans hst04.2.2.2.2.2.1,
         hdy5.2.2.2.2.1.trans hst04.2.2.2.2.2.2.1,
         hdy5.2.2.2.2.2.1.trans hst04.2.2.2.2.2.2.2⟩ hFv7 (hm6 hD6))
    (fun haNe hm4Ok => ?_)
  have hAppL4 := hAppL haNe
  rw [hSubToNat, ← hplen, ← hrlen] at hAppL4
  have hBetaRel :=
    hsp ▸ v2Tc4_whnfApp_beta_rel G hmE hcl hvPos hm1Ge (by omega)
      hNoRev' hlcRev' hfRel hPeel1 hNoB1 hBvrB1 hNfB1 hS6B1
  have ⟨hwfC, _⟩ := wc_wf_parts hm4Ok
  obtain ⟨app', htrApp, hcbApp, hdeqApp⟩ :=
    hBetaRel.2.2.2.2.2.2 Δ _ A_ty hwfC (fun _ => hCp2) htr hcb hT
  have hAppT := IsDefEqCastB.trans (.symm hdeqApp) hdeqApp
  have hWccMem : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k1 0 0) (by simp only [kBudget] at hnStep ⊢; omega)
    hWccMem (ih.2.1 hk1Le hm4Ok hFv7 hCp2
      (v2Sort7OrBareSort_of_sort7 (hBetaRel.2.2.2.2.1 (fun _ => hFv7) hS7))
      hAppL4 reach_add1_root hBetaRel.2.1 hBetaRel.1
      (Or.inl ⟨app', A_ty, htrApp, hcbApp, hAppT⟩) fun okB rB errB fvSt5 dyn5 H5 m5 hst5 hFv5 hm5
        hokB => ?_)
  dsimp only
  have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0)
    hst04 (callStep_drop_add1 (callStep_drop_add1 hst5))
  cases okB
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm5
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
    have hm6' := hm6 hD6
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_dec_scalar_ok hm6' fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_dec_ok (extInv := extInv) hm6' extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
    have hst57 := msStep_trans (v2Sem_to_noDangling hm5)
      (fun q hq => wc_live_full hm5 q (by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
      (msStep_drop_add1 hst6) hst7
    exact hFreeErr errB
      (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst05
        (callStep_of_msStep hst57)) hFv5 (hm7 hD7)
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm5
    obtain ⟨_, _, _, rBE, hrBL, hrBRel⟩ := hokB rfl
    dsimp only [cDec, cCall0]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap (rcAdd1 R f) appRaw rB ▸ hm5) extMono extFramed
        fun _ H6 m6 hst6 hm6 hD6 => ?_)
    have hm6' := hm6 hD6
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_dec_scalar_ok hm6' fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
      (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R f rB ▸ hm6') extMono extFramed
        fun _ H7 m7 hst7 hm7 hD7 => ?_)
    have hm7' := hm7 hD7
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm7')
      (v2Sem_u64VecFree_ok htok hm7' extFramed fun m8 hm8 hD8 => ?_)
    have hrBL6 : LiveExprIn H6 rB rBE :=
      liveExprIn_mono_on hst6 (heapClosed_reach H5 _) reach_add1_root hrBL
    have hrBL7 : LiveExprIn H7 rB rBE :=
      liveExprIn_mono_on hst7 (heapClosed_reach H6 _) reach_add1_root hrBL6
    have hst57 := msStep_trans (v2Sem_to_noDangling hm5)
      (fun q hq => wc_live_full hm5 q (by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
      (msStep_drop_add1 (msStep_drop_add1 hst6)) (msStep_drop_add1 hst7)
    exact hCacheStore rB rBE
      (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst05
        (callStep_of_msStep hst57)) hFv5 (hm8 hD8) hrBL7
      (v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst5.1 hBetaRel) hrBRel)

private theorem wc_disp_app {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl nStep
    fvSt dyn0 H R A F Δ k1 e cr cp cache eE e' A_ty m0 m2} {Q : Post tExpE}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hQi0 : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    (hk1Le : k1 ≤ fl) (hnStep : kBudget 0 (k1 + 1) 0 0 - 1 ≤ nStep)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hm2 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m2)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v eE)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hApp : ∃ fA aA, eE = .app fA aA)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hExitFail : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hExitOk : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
      scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m')
    (hCacheStore : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext nStep)
        cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache r Q m') :
    leanTcWhnfCoreApp (lkTcFullStepPrev Γext nStep)
      cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache Q m2 := by
  dsimp only [leanTcWhnfCoreApp]
  refine v2_whnfCollectAppRevArgs hClean hm2 he hRe hApp
    (fun m3 hm3 => by
      dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
      refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3
        fun ec H4 m4 dyn4 hext4 hdy4 hm4 => ?_
      dsimp only [cCall0, cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_u64VecFree_ok (A := A) (F := F) (data := 0#64) (capB := 0) (ptrs := [])
          (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm4)
          extFramed fun m5 hm5 hD5 => ?_)
      have hm5' := hm5 hD5
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
        (v2Sem_dec_scalar_ok hm5' fun _ _ => ?_)
      exact hExitFail ec
        ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext4,
         hdy4.1, hdy4.2.1, hdy4.2.2.2.1, hdy4.2.2.2.2.1, hdy4.2.2.2.2.2.1⟩ hFv7 hm5')
    (fun data sz capB f0 f0E revPtrs revEs m3 hdataNe hszNe hszLe hplen hrlen hsp
      htok hf0L hRf0 hliveBvr hptrsR hm3 => ?_)
  dsimp only [leanTcWhnfAppAfterVec]
  have hf0Ne : f0 ≠ 0#64 := liveExprIn_ne_zero hf0L
  rw [ite_eq_right hf0Ne]
  have hFreeErr : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' R (bufA A data capB) (bufF data capB revPtrs F) Δ k1 m' →
      cCall0 (lkTcFullStepPrev Γext nStep) "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
          (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m' := by
    intro fvSt' dyn' H' m' ec hst' hFv' hm'
    dsimp only [cCall0, cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_u64VecFree_ok htok hm' extFramed fun m4 hm4 hD4 => ?_)
    have hm4' := hm4 hD4
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
      (v2Sem_dec_scalar_ok hm4' fun _ _ => ?_)
    exact hExitFail ec hst' hFv' hm4'
  have ⟨hNoF0, hNoRev⟩ := (v2Tc4_noLitProjMData_mkAppSpine_iff f0E revEs.reverse).mp (hsp ▸ hNo)
  have ⟨hlcF0, hlcRev⟩ := lkExprLC_mkAppSpine_inv (hsp ▸ hlc)
  have hNoRev' : ∀ a ∈ revEs, tcNoLitProjMData a = true := fun a ha =>
    hNoRev a (List.mem_reverse.mpr ha)
  have hlcRev' : ∀ a ∈ revEs, lkExprLC a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr ha)
    exact hlcRev i hi
  obtain ⟨f0', argVs, hlenV, htrF0, _, rfl⟩ := trExprS_mkAppSpine_inv (hsp ▸ htr)
  obtain ⟨f0c, argVc, hlenVc, hcbF0, _, hEqApps⟩ := v2Tc4_trExprCastB_mkAppSpine_inv (hsp ▸ hcb)
  obtain ⟨rfl, rfl⟩ := v2Tc4_apps_inj_len (hlenV.trans hlenVc.symm) hEqApps
  obtain ⟨_, hf0T⟩ := hasTypeCastB_apps_head hmE hT
  have hWcMem : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hS7F0 : v2Sort7Type lps v f0E := ((v2Sort7Type_mkAppSpine_iff f0E revEs.reverse).mp (hsp ▸
    hS7)).1
  refine cCall_fullRec_fn (j := kBudget 0 k1 1 0) (by simp only [kBudget] at hnStep ⊢; omega)
    hWcMem (v2Rank_whnfCore ih hk1Le hm3 hFv7 hCp (v2Sort7OrBareSort_of_sort7 hS7F0)
      hf0L hRf0 hlcF0 hNoF0 (Or.inl ⟨f0', _, htrF0, hcbF0, hf0T⟩)
      fun okF f errF fvSt2 dyn2 H2 m2' hst2 hFv2 hm2' hokF => ?_)
  dsimp only
  cases okF
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm2'
    exact hFreeErr errF hst2 hFv2 hm2'
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm2'
    obtain ⟨_, _, _, fE, hfL, hfRel⟩ := hokF rfl
    have hPtrs2 : ∀ (i : Nat) (hi : i < revPtrs.length),
        LiveExprIn H2 (revPtrs[i]'hi) (revEs[i]'(hrlen ▸ hi)) ∧
        RcReachMs cfg.R_env R H2 (revPtrs[i]'hi) := fun i hi => by
      obtain ⟨aE0, haL0, hRa0⟩ := hptrsR (revPtrs[i]'hi) (List.getElem_mem hi)
      have haL0' := wc_listLiveBvr_getElem hliveBvr i hi
      have hEqA : aE0 = revEs[i]'(hrlen ▸ hi) := liveExprIn_func (v2Sem_to_heapWf hm3) haL0 haL0'
      subst hEqA
      have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm3) (wc_live_full hm3)
      exact ⟨liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRa0 haL0,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
          hst2.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRa0⟩
    have hLiveBvr2 : LkExprListLiveBvr H2 revEs revPtrs :=
      wc_listLiveBvr_mono_on hst2.2.2.1 (heapClosed_reach H _) hliveBvr fun p hp =>
        let ⟨_, _, hRp⟩ := hptrsR p hp; hRp
    dsimp only [cTag]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm2' hfL
        fun ft _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hft6 : ft = 6#32
    · rw [ite_eq_left hft6]
      obtain ⟨nm0, domE0, bE0, bi0, hfeEq⟩ := h6 hft6
      have hszPos : 1 ≤ sz.toNat := by
        have : sz.toNat ≠ 0 := fun hz => hszNe (BitVec.eq_of_toNat_eq hz); omega
      have hNoLam : tcNoLitProjMData (.lam nm0 domE0 bE0 bi0) = true := hfeEq ▸ hfRel.1
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoLam
      have hbvr0 : bE0.structLooseBVarRange ≤ (1#64 : BitVec 64).toNat := by
        have h0 : (LkExpr.lam nm0 domE0 bE0 bi0).structLooseBVarRange = 0 := hfeEq ▸ hfRel.2.1
        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; simp; omega
      refine ⟨sz.toNat, ?_⟩
      rw [show sz.toNat = (sz.toNat - 1) + 1 by omega]
      refine wc_beta_loop_ok (extInv := extInv) (fE := fE) hClean extMono extFramed hm2' (by omega)
        (sz.toNat - 1) (mCnt := 1#64) (by simp; omega) (by simp)
        (hfeEq ▸ hfL) reach_add1_root hNoLam.2 hbvr0
        (fun id hid => by rw [hfeEq]; exact Or.inr hid)
        (fun h7 => by rw [hfeEq] at h7; exact h7.2)
        (fun Δ0 f' htrF hcbF => by
          rw [hfeEq] at htrF hcbF; cases htrF with
          | lam _ htrB0 =>
            cases hcbF with
            | lam _ hcbB0 => exact ⟨[_], _, rfl, rfl, by simpa using htrB0, by simpa using hcbB0⟩)
        fun curF1 mCnt1 nm1 domE1 bodyE1 bi1 hm1Ge hm1Le hcur1L hRcur1 hNoB1 hBvrB1
          hNfB1 hS6B1 hPeel1 =>
        wc_app_beta_cont (extInv := extInv) G hmE hvPos hcl hM0 hClean extMono extFramed ih hk1Le
          hnStep hm0 hm2' hst2 hFv2 (v2CtxCompatCastB_of_callStep hst2 hCp) hS7 hdataNe hszLe hplen
          hrlen hsp htok htr hcb hT hfRel hNoRev' hlcRev' hPtrs2 hLiveBvr2 hm1Ge hm1Le hcur1L hRcur1
          hNoB1 hBvrB1 hNfB1 hS6B1 hPeel1 hFreeErr hCacheStore
    · rw [ite_eq_right hft6]
      by_cases hfeq : f = f0
      · rw [ite_eq_left hfeq]
        exact wc_app_same_cont (extInv := extInv) hmE hLkNi hClean hQi0 extMono extFramed ih hk1Le
          hnStep hm0 hm3 hm2' hst2 hFv2 (v2CtxCompatCastB_of_callStep hst2 hCp) hS7 hdataNe hszLe
          hplen hrlen hsp htok he hRe hlc hNo htr hcb hT hfL hfRel hNoRev hlcRev' hPtrs2 hFreeErr
          hExitOk hCacheStore
      · rw [ite_eq_right hfeq]
        have hf0L2 : LiveExprIn H2 f0 f0E :=
          liveExprIn_mono_on hst2.2.2.1 (heapClosed_reach H _) hRf0 hf0L
        dsimp only [cCall1]
        refine v2_cCall_clean (ex := Extern.mk "lk_expr_eqv" t4 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
          (v2Sem_exprEqv_ok hm2' hfL hf0L2 fun same m3' hm3' _ hD3 => ?_)
        exact wc_app_same_cont (extInv := extInv) hmE hLkNi hClean hQi0 extMono extFramed ih hk1Le
          hnStep hm0 hm3 (hm3' hD3) hst2 hFv2 (v2CtxCompatCastB_of_callStep hst2 hCp) hS7 hdataNe
          hszLe hplen hrlen hsp htok he hRe hlc hNo htr hcb hT hfL hfRel hNoRev hlcRev' hPtrs2
          hFreeErr hExitOk hCacheStore

private theorem wc_disp_let {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl nStep
    fvSt dyn0 H R A F Δ k1 e tag cr cp cache nm tyE valE bE nd e' A_ty m2} {Q : Post tExpE}
    (hcl : env.Closed)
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
    (hk1Le : k1 ≤ fl) (hnStep : kBudget 0 (k1 + 1) 0 0 - 1 ≤ nStep)
    (ht1 : tag ≠ 1#32) (ht11 : tag ≠ 11#32) (ht5 : tag ≠ 5#32)
    (hm2 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m2)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v (.letE nm tyE valE bE nd))
    (he : LiveExprIn H e (.letE nm tyE valE bE nd)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.letE nm tyE valE bE nd))
    (hNo : tcNoLitProjMData (.letE nm tyE valE bE nd) = true)
    (htr : TrExprS env cfg.lkenv lps Δ (.letE nm tyE valE bE nd) e')
    (hcb : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
      (.letE nm tyE valE bE nd) e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hExitFail : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hCacheStore : ∀ {fvSt' dyn' H' m'} r rE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r rE →
      v2SemWhnfRel bud env cfg.lkenv lps v fvSt' (.letE nm tyE valE bE nd) rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext nStep)
        cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache r Q m') :
    leanTcWhnfCoreDisp (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc cfg.st cfg.pool e tag
      cr cp cache Q m2 := by
  dsimp only [leanTcWhnfCoreDisp]
  rw [ite_eq_right ht1, ite_eq_right ht11, ite_eq_right ht5]
  dsimp only [cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 he hRe
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, nm, tyE, valE, bE, nd, rfl⟩))))))))))))))))
      fun lb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL3 _ _ _ _ => ?_)
  dsimp only; intro _
  have hlbL := hL3 nm tyE valE bE nd rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 he hRe
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, nm, tyE, valE, bE, nd, rfl⟩)))))))))))))))
      fun lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hlvL := hL2 nm tyE valE bE nd rfl rfl
  have hNoP := hNo; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoP
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate1" t3 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_inst1_ok hm2 extMono extFramed hlbL hlvL
      (v2Tc4_noMData_of_noLitProjMData hNoP.2)
      (v2Tc4_noMData_of_noLitProjMData hNoP.1.2)
      fun instRaw H3 m3' hst3 hm3' hInstL hD3 => ?_)
  dsimp only; have hm3'' := hm3' hD3
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm3''
    (fun ec H4 m4 dyn4 _ hext4 hdy4 hm4 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_scalar_ok hm4 fun _ _ => ?_)
      exact hExitFail ec
        ⟨fun _ _ h => h, fun _ _ h _ => h,
         msStep_trans (v2Sem_to_noDangling hm2) (wc_live_full hm2) hst3 (msStep_of_heapExt hext4),
         hdy4.1, hdy4.2.1, hdy4.2.2.2.1, hdy4.2.2.2.2.1, hdy4.2.2.2.2.2.1⟩ hFv7 hm4)
    (fun hiNe hm3Ok => ?_)
  have hInstL3 := hInstL hiNe
  have hLetRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt
      (.letE nm tyE valE bE nd) (bE.instantiatePure 0 [valE] false) := by
    have hlcP := hlc
    simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcP
    have hlcI : lkExprLC (bE.instantiatePure 0 [valE] false) := by
      have h0 := lkExpr_instantiatePure_bvr_le (subst := [valE]) (rev := false)
        (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hlcP.1.2)
        (e := bE) (off := 0) (by simp; omega)
      unfold lkExprLC; omega
    refine ⟨v2Tc4_noLitProjMData_instPure [valE] false
        (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hNoP.1.2) bE 0 hNoP.2,
      hlcI,
      fun S _ hIn id hid => by
        rcases v2LkExprHasFVar_instPure [valE] false bE 0 hid with hb | ⟨x, hx, hfx⟩
        · exact hIn id (Or.inr (Or.inr hb))
        · rcases List.mem_singleton.mp hx with rfl
          exact hIn id (Or.inr (Or.inl hfx)),
      (fun _ h => by cases h),
      fun _ h7 => v2Sort7Type_instPure [valE] false
        (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact h7.2.1) 0 h7.2.2,
      fun _ h6 => v2Sort6Bound_instPure [valE] false
        (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact h6.2.1) 0 h6.2.2,
      fun Δ0 e0' T0 _ _ htr0 hcb0 hT0 => by
        cases htr0 with
        | letE _ htrV _ _ htrB =>
          cases hcb0 with
          | letE _ hcbV _ _ _ hcbB =>
            exact ⟨e0', trExprS_instantiate1_let hcl htrB htrV,
              trExprCastB_instantiate1_let hcl (fun h => False.elim h) hcbB hcbV, hT0⟩⟩
  have htrI : TrExprS env cfg.lkenv lps Δ (bE.instantiatePure 0 [valE] false) e' := by
    cases htr with | letE _ htrV _ _ htrB => exact trExprS_instantiate1_let hcl htrB htrV
  have hcbI : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
      (bE.instantiatePure 0 [valE] false) e' := by
    cases hcb with
    | letE _ hcbV _ _ _ hcbB =>
      exact trExprCastB_instantiate1_let hcl (fun h => False.elim h) hcbB hcbV
  have hWccMem : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k1 0 0) (by simp only [kBudget] at hnStep ⊢; omega)
    hWccMem (ih.2.1 hk1Le hm3Ok hFv7 hCp
      (v2Sort7OrBareSort_of_sort7 (hLetRel.2.2.2.2.1 (fun _ => hFv7) hS7))
      hInstL3 reach_add1_root hLetRel.2.1 hLetRel.1
      (Or.inl ⟨e', A_ty, htrI, hcbI, hT⟩) fun okL rL errL fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hokL => ?_)
  dsimp only
  have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm2) (wc_live_full hm2)
    (callStep_of_msStep hst3) (callStep_drop_add1 hst4)
  cases okL
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm4
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hm5' := hm5 hD5
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
      (v2Sem_dec_scalar_ok hm5' fun _ _ => ?_)
    exact hExitFail errL
      (v2SemCallStep_trans (v2Sem_to_noDangling hm2) (wc_live_full hm2) hst04
        (callStep_of_msStep hst5)) hFv4 hm5'
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm4
    obtain ⟨_, _, _, rLE, hrLL, hrLRel⟩ := hokL rfl
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_scalar_ok hm4 fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_scalar_ok hm4 fun _ _ => ?_)
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R instRaw rL ▸ hm4) extMono extFramed
        fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hrLL5 : LiveExprIn H5 rL rLE :=
      liveExprIn_mono_on hst5 (heapClosed_reach H4 _) reach_add1_root hrLL
    exact hCacheStore rL rLE
      (v2SemCallStep_trans (v2Sem_to_noDangling hm2) (wc_live_full hm2) hst04
        (callStep_of_msStep (msStep_drop_add1 hst5))) hFv4
      (hm5 hD5) hrLL5
      (v2SemWhnfRel_trans (v2SemWhnfRel_mono_fvSt hst4.1 hLetRel) hrLRel)

public section

/-- **Cut Step #2 (`v2Cut_whnfCoreCached`)**: advances `lean__tc_whnf_core_cached` from fuel bound
`fl` to `fl + 1` at `kBudget 0 (fl + 1) 0 0`! -/
theorem v2Cut_whnfCoreCached {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (G : V2NonIndGEnvState Hsem bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hQi0 : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e cr cp cache eE m Q} (hk : k ≤ fl + 1)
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
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (cfg.rt, cfg.tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hkFl : k ≤ fl
  · exact ih.2.1 hkFl hm hFv7 hCp hS7 he hRe hlc hNo hTy hQ
  · have hkEq : k = fl + 1 := by omega
    subst hkEq
    have hFn : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
    have hB : kBudget 0 (fl + 1) 0 0 = (kBudget 0 (fl + 1) 0 0 - 1) + 1 := by simp [kBudget]
    rw [hB]; refine lkTcFullRecEnv_whnfRem_intro hFn ?_
    dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec]
    let nStep := kBudget 0 (fl + 1) 0 0 - 1
    refine v2_scopedRecDepthEnter (extInv := extInv) (n := nStep) hClean extMono hm
      (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
        v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide) fun ec H2 m2 dyn2 hext2 hdy2
          hm2 =>
          hQ false 0#64 ec fvSt dyn2 H2 m2
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt (LkHeapExt.trans hext1 hext2),
             hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
             hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
             hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv7 hm2 fun h => by cases h)
      (fun m0 hflPos hk1Lt hm0 => ?_)
    let dyn0 := { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }
    let k1 := dyn.fl.toNat - 1
    have hk1Le : k1 ≤ fl := by omega
    have hExitFail : ∀ {fvSt' dyn' H' m'} ec,
        v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
        scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' := by
      intro fvSt' dyn' H' m' ec hst' hFv' hm'
      refine v2_scopedRecDepthExit hm' fun m'' hm'' => ?_
      have hRec : dyn'.recD - 1#64 = dyn.recD := by
        rw [hst'.2.2.2.2.2.2.1]; dsimp only [dyn0]; bv_omega
      exact hQ false 0#64 ec fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
        ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1,
         hst'.2.2.2.2.2.1, hRec, hst'.2.2.2.2.2.2.2⟩ hFv'
        (v2TcSemInvB_mono (by omega) hm'') fun h => by cases h
    have hExitOk : ∀ {fvSt' dyn' H' m'} r rE,
        v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k1 m' →
        LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
        scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m' := by
      intro fvSt' dyn' H' m' r rE hst' hFv' hm' hrL hRel
      refine v2_scopedRecDepthExit hm' fun m'' hm'' => ?_
      have hRec : dyn'.recD - 1#64 = dyn.recD := by
        rw [hst'.2.2.2.2.2.2.1]; dsimp only [dyn0]; bv_omega
      exact hQ true r 0#32 fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
        ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1,
         hst'.2.2.2.2.2.1, hRec, hst'.2.2.2.2.2.2.2⟩ hFv'
        (v2TcSemInvB_mono (by omega) hm'') fun _ => ⟨k1, hk1Lt, hm'', rE, hrL, hRel⟩
    have hAfterEasy : ∀ (tag : BitVec 32), (∀ u, eE ≠ .sort u) →
        (tag = 1#32 → ∃ id, eE = .fvar id) →
        (tag = 5#32 → ∃ f a, eE = .app f a) →
        (tag = 11#32 → ∃ sn ix pe, eE = .proj sn ix pe) →
        (tag ≠ 1#32 → tag ≠ 11#32 → tag ≠ 5#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
        leanTcWhnfCoreAfterEasy (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc e tag cr cp cache Q m0
          := by
      intro tag hNotSort h1 h5 h11 hLet
      have hS7' : v2Sort7Type lps v eE :=
        hS7.resolve_right fun ⟨u, hu⟩ => hNotSort u hu
      obtain ⟨e', A_ty, htr, hcb, hT⟩ :=
        hTy.resolve_right fun ⟨u, hu⟩ => hNotSort u hu
      have hCacheStore : ∀ {fvSt' dyn' H' m'} r rE,
          v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
          v2FvStSort7 lps v fvSt' →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
            H' (rcAdd1 R r) A F Δ k1 m' →
          LiveExprIn H' r rE → v2SemWhnfRel bud env cfg.lkenv lps v fvSt' eE rE →
          leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc cfg.st cfg.pool e
            cr cp cache r Q m' := by
        intro fvSt' dyn' H' m' r rE hst' hFv' hm' hrL hRel
        dsimp only [leanTcWhnfCoreCacheStore]
        by_cases hcs : cache = true ∧ cr = false ∧ cp = false
        · rw [ite_eq_left hcs]
          have he' : LiveExprIn H' e eE := liveExprIn_mono_on hst'.2.2.1 (heapClosed_reach H _) hRe
            he
          have ⟨hwfC, _⟩ := wc_wf_parts hm'
          have hcp' := v2CtxCompatCastB_of_callStep hst' hCp
          obtain ⟨r', htrR', _, _⟩ := hRel.2.2.2.2.2.2 Δ e' A_ty hwfC (fun _ => hcp') htr hcb hT
          dsimp only [cCall1]
          refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_insert" t5 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
            (v2Sem_mapInsert_ok (slot := .whnf) hm' extMono extFramed he' hrL
              (fun {_ _} _ hwfSt =>
                v2SemWhnfRel_to_mapEntryValid (Or.inl rfl) hNo
                  (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm') hNo htr).1
                  (v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm') hRel.1 htrR').1
                    hRel)
              fun ins H2 m2 hst2 hm2 hD2 => ?_)
          dsimp only; have hm2' := hm2 hD2
          have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst'
            (callStep_of_msStep (msStep_drop_add1 hst2))
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            refine v2_mTcFailOom (extInv := extInv) hClean extMono hm2' fun ec H3 m3 dyn3 hext3 hdy3
              hm3 => ?_
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
              (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
            have hst24 := msStep_trans (v2Sem_to_noDangling hm2')
              (fun q hq => wc_live_full hm2' q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
              (msStep_of_heapExt hext3) hst4
            exact hExitFail ec
              ⟨hst02.1, hst02.2.1,
               msStep_trans (v2Sem_to_noDangling hm0) (wc_live_full hm0) hst02.2.2.1 hst24,
               hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
               hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
               hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv' (hm4 hD4)
          · rw [ite_eq_right hi2]
            have hrL2 : LiveExprIn H2 r rE :=
              liveExprIn_mono_on hst2 (heapClosed_reach H' _) reach_add1_root hrL
            exact hExitOk r rE hst02 hFv' hm2' hrL2 hRel
        · rw [ite_eq_right hcs]; exact hExitOk r rE hst' hFv' hm' hrL hRel
      have hDisp : ∀ {m2},
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m2 →
          leanTcWhnfCoreDisp (lkTcFullStepPrev Γext nStep) cfg.rt cfg.tc cfg.st cfg.pool e tag
            cr cp cache Q m2 := by
        intro m2 hm2
        by_cases ht1 : tag = 1#32
        · dsimp only [leanTcWhnfCoreDisp]; rw [ite_eq_left ht1]
          obtain ⟨id, rfl⟩ := h1 ht1
          have hCallee : lean__tc_whnf_fvar ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
          refine cCall_fullRec_fn (j := kBudget 0 k1 2 0)
            (by simp only [nStep, kBudget]; omega) hCallee
            (v2Rank_whnfFvar (extInv := extInv) hM0 G.2.1 hNoSh hLkNi hClean extMono extFramed ih
              hk1Le hm2 hFv7 hCp he hRe htr hT
              fun ok r err fvSt' dyn' H' m' hst' hFv' hm' hok => ?_)
          refine v2_scopedRecDepthExit hm' fun m'' hm'' => ?_
          have hRec : dyn'.recD - 1#64 = dyn.recD := by
            rw [hst'.2.2.2.2.2.2.1]; dsimp only [dyn0]; bv_omega
          exact hQ ok r err fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
            ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1,
             hst'.2.2.2.2.2.1, hRec, hst'.2.2.2.2.2.2.2⟩ hFv'
            (v2TcSemInvB_mono (by omega) hm'') fun hokT => by
              subst hokT; obtain ⟨rE, hrL, hRel⟩ := hok rfl
              exact ⟨k1, hk1Lt, hm'', rE, hrL, hRel⟩
        · by_cases ht11 : tag = 11#32
          · obtain ⟨sn, ix, pe, rfl⟩ := h11 ht11; simp [tcNoLitProjMData] at hNo
          · by_cases ht5 : tag = 5#32
            · dsimp only [leanTcWhnfCoreDisp]
              rw [ite_eq_right ht1, ite_eq_right ht11, ite_eq_left ht5]
              exact wc_disp_app (extInv := extInv) (nStep := nStep) G hmE hvPos hcl hLkNi hM0
                hClean hQi0 extMono extFramed ih hk1Le (by simp only [nStep, kBudget]; omega)
                hm0 hm2 hFv7 hCp hS7' he hRe hlc hNo (h5 ht5) htr hcb hT hExitFail hExitOk
                hCacheStore
            · obtain ⟨nm, tyE, valE, bE, nd, rfl⟩ := hLet ht1 ht11 ht5
              exact wc_disp_let (extInv := extInv) (nStep := nStep) hcl hClean extMono extFramed
                ih hk1Le (by simp only [nStep, kBudget]; omega) ht1 ht11 ht5 hm2 hFv7 hCp hS7' he
                hRe hlc hNo htr hcb hT hExitFail hCacheStore
      dsimp only [leanTcWhnfCoreAfterEasy, mTcStPool, cCall0, cCall1]
      obtain ⟨⟨R1, h1p⟩, _, ⟨R3, h3p⟩, _⟩ := v2Sem_inv_ptrs hm0
      refine ⟨cfg.st, R1, h1p, cfg.pool, R3, h3p, ?_⟩
      dsimp only
      by_cases hCa : cache = true
      · rw [ite_eq_left hCa]
        refine v2_cCall_clean (ex := Extern.mk "lk_tc_sync_env" t1 [])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
          (v2Sem_syncEnv_ok hm0 fun _ => ?_)
        refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_find" t4 [i64])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
          (v2Sem_mapFind_ok (slot := .whnf) hm0 he fun hit m2 hm2 hhit hD2 => ?_)
        dsimp only; have hm2' := hm2 hD2
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2]
          exact v2_mTcFailOom (extInv := extInv) hClean extMono hm2' fun ec H3 m3 dyn3 hext3 hdy3
            hm3 =>
            hExitFail ec
              ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
               hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv7 hm3
        · rw [ite_eq_right hh2]
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0]
            obtain ⟨kE, rE, pfx, ngIdx, hhitL, heqv, _, hwfSt, hValid⟩ := hhit hh0 hh2
            have ⟨_, hNotFr0⟩ :=
              v2Tc4_fvarsFresh_of_trExprS hwfSt (v2Tc4_lookupFVar_in_store hm2') hNo htr
            have hRelHit := v2SemWhnfRel_of_mapFind (slot := .whnf) (Or.inl rfl)
              G hvPos hcl hNo heqv hNotFr0 hValid
            dsimp only [cInc]
            refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
              (v2Sem_inc_ok hm2' extMono (liveExprIn_liveObjAtH hhitL) fun H3 m3 hext3 hm3 hD3 =>
                ?_)
            exact hExitOk hit rE (callStep_of_heapExt hext3) hFv7 (hm3 hD3)
              (liveExprIn_mono hext3.1 hhitL) hRelHit
          · rw [ite_eq_right hh0]; exact hDisp hm2'
      · rw [ite_eq_right hCa]; exact hDisp hm0
    dsimp only [cTag, cCall1, cInc]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm0 he
        fun tag _ h1 _ _ _ h5 _ _ _ _ h10 h11 hAll => ?_)
    dsimp only; intro _
    by_cases hEasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
        tag = 6#32 ∨ tag = 9#32
    · rw [ite_eq_left hEasy]
      refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
        (v2Sem_inc_ok hm0 extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
      exact hExitOk e eE (callStep_of_heapExt hext1) hFv7 (hm1 hD1)
        (liveExprIn_mono hext1.1 he) (v2SemWhnfRel_refl hNo hlc)
    · rw [ite_eq_right hEasy]
      by_cases h10c : tag = 10#32
      · obtain ⟨md, ch, rfl⟩ := h10 h10c; simp [tcNoLitProjMData] at hNo
      · rw [ite_eq_right h10c]
        have hLet : tag ≠ 1#32 → tag ≠ 11#32 → tag ≠ 5#32 →
            ∃ nm ty val b nd, eE = .letE nm ty val b nd := fun hn1 hn11 hn5 => by
          rcases hAll with hTag | hL
          · exfalso; rcases hTag with h | h | h | h | h | h | h | h | h | h | h
            · exact hEasy (Or.inl h)
            · exact hEasy (Or.inr (Or.inl h))
            · exact hEasy (Or.inr (Or.inr (Or.inl h)))
            · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact hEasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · exact h10c h
            · exact hn1 h
            · exact hn11 h
            · exact hn5 h
          · exact hL
        have hNotSort : ∀ u, eE ≠ .sort u := fun u hu => by
          by_cases ht1 : tag = 1#32
          · obtain ⟨_, hEq⟩ := h1 ht1; rw [hEq] at hu; cases hu
          · by_cases ht11 : tag = 11#32
            · obtain ⟨_, _, _, hEq⟩ := h11 ht11; rw [hEq] at hu; cases hu
            · by_cases ht5 : tag = 5#32
              · obtain ⟨_, _, hEq⟩ := h5 ht5; rw [hEq] at hu; cases hu
              · obtain ⟨_, _, _, _, _, hEq⟩ := hLet ht1 ht11 ht5; rw [hEq] at hu; cases hu
        by_cases h1c : tag = 1#32
        · rw [ite_eq_left h1c]
          refine v2_cCall_clean (ex := Extern.mk "lk_lctx_is_let_fvar" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
            (v2Sem_lctxIsLetFvar_ok hcl hm0 he fun il _ => ?_)
          dsimp only
          by_cases hil0 : il = 0#32
          · rw [ite_eq_left hil0]
            refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
              (v2Sem_inc_ok hm0 extMono (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 hD1 => ?_)
            exact hExitOk e eE (callStep_of_heapExt hext1) hFv7 (hm1 hD1)
              (liveExprIn_mono hext1.1 he) (v2SemWhnfRel_refl hNo hlc)
          · rw [ite_eq_right hil0]; exact hAfterEasy tag hNotSort h1 h5 h11 hLet
        · rw [ite_eq_right h1c]; exact hAfterEasy tag hNotSort h1 h5 h11 hLet

end

#assert_std3 v2Cut_whnfCoreCached

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfCut
