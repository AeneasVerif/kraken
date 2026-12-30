/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLeaf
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
# V2 TC4 Entry Discharge Part 2 — Shard 18d: `lean__tc_infer_app` (`v2Rank_inferApp`)
(`SingleFile/UnivV2Tc4Part2InferApp`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Rank_inferApp`** (`kBudget 0 k 5 0`) for both `io = false` (full dependent checking via
`ih.1`, `v2Rank_lkEnsurePiCore`, `v2Sem_isEagerReduce_false_ok`, `v2Rank_lkIsDefEq`,
`v2Sem_inst1_ok`) and `io = true` (`collectAppArgsSpec` + `leanTcInferAppLoop` spine traversal via
`v2Sem_instRev_buf_ok` and `v2Rank_lkEnsurePiCore`) directly over `v2TcSemInvB`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferApp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiate1_lam)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB sfCtxCompatCastB_of_storeLe)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp BufTok bufA bufF heapReach_mono_root
  trExprS_mkAppSpine_inv bv64_ult_iff bv64_add_toNat bv64_sub_toNat)
open UnivTcWhnfCastBWpBase (lkExprLC_mkAppSpine_inv hasTypeCastB_apps_head)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs liveExprIn_ne_zero)
open UnivTcInferCoreWpBase (trExprS_instantiate1_lam)
open UnivTcInferCoreWpBase2 (lkExpr_instantiatePure_nil lkExpr_instantiatePure_rev_snoc
  lkExpr_instantiatePure_bvr_le)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow
  vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_refl)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_piDomTransfer v2ni_pi_sort_disj
  v2ni_castB_to_env_isDefEq)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Preds
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferApp leaked arch imports: {arch.toList}"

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

private theorem callStep_drop_add1 {cfg Δ fvSt fvSt' dyn dyn' R x H H'}
    (h : v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' (rcAdd1 R x) H H') :
    v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' :=
  ⟨h.1, h.2.1, msStep_drop_add1 h.2.2.1, h.2.2.2⟩

private theorem callStep_of_msStep {cfg Δ fvSt dyn R H H'} (h : MsStep cfg.R_env R H H') :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H H' :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x y : BitVec 64}
    (h : RcReachMs R_env R H y) : RcReachMs R_env (rcAdd1 R x) H y :=
  heapReach_mono_root
    (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega) _ h

private theorem ia_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem ia_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcpC, _⟩
  exact ⟨hwfC, hcpC⟩

private theorem ia_vExprLevelEquiv_symm : ∀ {a b : VExpr}, vExprLevelEquiv a b → vExprLevelEquiv b a
  | .bvar _, .bvar _, h => h.symm
  | .sort _, .sort _, h => VLevel.equiv_symm h
  | .const _ _, .const _ _, ⟨h1, h2⟩ => ⟨h1.symm, VLevel.listEquiv_symm h2⟩
  | .app _ _, .app _ _, ⟨h1, h2⟩ => ⟨ia_vExprLevelEquiv_symm h1, ia_vExprLevelEquiv_symm h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ => ⟨ia_vExprLevelEquiv_symm h1, ia_vExprLevelEquiv_symm h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨ia_vExprLevelEquiv_symm h1, ia_vExprLevelEquiv_symm h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .forallE _ _, h | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h | .const _ _, .bvar _, h
  | .const _ _, .sort _, h | .const _ _, .app _ _, h | .const _ _, .lam _ _, h
  | .const _ _, .forallE _ _, h | .app _ _, .bvar _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h
  | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _, h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h | .forallE _ _, .bvar _, h
  | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h
  | .forallE _ _, .lam _ _, h => False.elim h

private theorem ia_vExprLevelEquiv_liftN (n k : Nat) :
    ∀ {a b : VExpr}, vExprLevelEquiv a b → vExprLevelEquiv (a.liftN n k) (b.liftN n k)
  | .bvar i, .bvar j, h => by subst h; simp only [VExpr.liftN]; split <;> exact rfl
  | .sort _, .sort _, h => h
  | .const _ _, .const _ _, h => h
  | .app _ _, .app _ _, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_liftN n k h1, ia_vExprLevelEquiv_liftN n k h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_liftN n k h1, ia_vExprLevelEquiv_liftN n (k + 1) h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_liftN n k h1, ia_vExprLevelEquiv_liftN n (k + 1) h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .forallE _ _, h | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h | .const _ _, .bvar _, h
  | .const _ _, .sort _, h | .const _ _, .app _ _, h | .const _ _, .lam _ _, h
  | .const _ _, .forallE _ _, h | .app _ _, .bvar _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h
  | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _, h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h | .forallE _ _, .bvar _, h
  | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h
  | .forallE _ _, .lam _ _, h => False.elim h

private theorem ia_vExprLevelEquiv_inst (e0 : VExpr) :
    ∀ {a b : VExpr} (k : Nat), vExprLevelEquiv a b →
      vExprLevelEquiv (a.inst e0 k) (b.inst e0 k)
  | .bvar i, .bvar j, k, h => by
    subst h; simp only [VExpr.inst]
    split
    · exact vExprLevelEquiv_refl _
    · split <;> exact vExprLevelEquiv_refl _
  | .sort _, .sort _, _, h => h
  | .const _ _, .const _ _, _, h => h
  | .app _ _, .app _ _, k, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_inst e0 k h1, ia_vExprLevelEquiv_inst e0 k h2⟩
  | .lam _ _, .lam _ _, k, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_inst e0 k h1, ia_vExprLevelEquiv_inst e0 (k + 1) h2⟩
  | .forallE _ _, .forallE _ _, k, ⟨h1, h2⟩ =>
    ⟨ia_vExprLevelEquiv_inst e0 k h1, ia_vExprLevelEquiv_inst e0 (k + 1) h2⟩
  | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h | .bvar _, .app _ _, _, h
  | .bvar _, .lam _ _, _, h | .bvar _, .forallE _ _, _, h | .sort _, .bvar _, _, h
  | .sort _, .const _ _, _, h | .sort _, .app _ _, _, h | .sort _, .lam _ _, _, h
  | .sort _, .forallE _ _, _, h | .const _ _, .bvar _, _, h | .const _ _, .sort _, _, h
  | .const _ _, .app _ _, _, h | .const _ _, .lam _ _, _, h | .const _ _, .forallE _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .sort _, _, h | .app _ _, .const _ _, _, h
  | .app _ _, .lam _ _, _, h | .app _ _, .forallE _ _, _, h | .lam _ _, .bvar _, _, h
  | .lam _ _, .sort _, _, h | .lam _ _, .const _ _, _, h | .lam _ _, .app _ _, _, h
  | .lam _ _, .forallE _ _, _, h | .forallE _ _, .bvar _, _, h | .forallE _ _, .sort _, _, h
  | .forallE _ _, .const _ _, _, h | .forallE _ _, .app _ _, _, h | .forallE _ _, .lam _ _, _, h =>
    False.elim h

private theorem ia_trExprS_levelWF {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {eE : LkExpr} {e' : VExpr},
      (∀ x ∈ esMid, x.1 = none ∧
        match x.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      (∀ id v0, v2LkExprHasFVar id eE → vLCtxLookupFVar esTail id = some v0 →
        v0.LevelWF lps.length) →
      eE.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData eE = true →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ eE e' → e'.LevelWF lps.length := by
  intro esMid esTail eE e' hMid hTail hBvr hNo htr
  generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ at htr
  induction htr generalizing esMid with
  | @bvar _ i _ hlu =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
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
  | @fvar Δ0 id v0 hlu =>
    subst hΔ
    rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid esTail
      (fun p hp => (hMid p hp).1)] at hlu
    cases h0 : vLCtxLookupFVar esTail id with
    | none => rw [h0] at hlu; cases hlu
    | some w =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      exact VExpr.levelWF_liftN (hTail id w rfl h0)
  | sort hu => exact Spec.lkLevelToVLevel_wf hu
  | const hus => exact (Spec.lkLevelsToVLevels_wf hus).2
  | app _ _ ihf iha =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ihf hMid (fun id v0 h => hTail id v0 (Or.inl h)) hBvr.1 hNo.1 rfl,
      iha hMid (fun id v0 h => hTail id v0 (Or.inr h)) hBvr.2 hNo.2 rfl⟩
  | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    refine ⟨ihd hMid (fun id v0 h => hTail id v0 (Or.inl h)) hBvr.1 hNo.1 rfl,
      ihb (esMid := (none, .vlam _) :: esMid)
        (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, trivial⟩) (hMid x))
        (fun id v0 h => hTail id v0 (Or.inr h))
        (by simp; omega) hNo.2 rfl⟩
  | letE _ _ _ _ _ _ ihv ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hvWf := ihv hMid (fun id v0 h => hTail id v0 (Or.inr (Or.inl h))) (by omega) hNo.1.2 rfl
    exact ihb (esMid := (none, .vlet _ _) :: esMid)
      (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hvWf⟩) (hMid x))
      (fun id v0 h => hTail id v0 (Or.inr (Or.inr h)))
      (by simp; omega) hNo.2 rfl
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

private theorem ia_hasFVar_of_trExprS {env lkenv lps Δ} :
    ∀ {eE : LkExpr} {e' : VExpr},
      tcNoLitProjMData eE = true → TrExprS env lkenv lps Δ eE e' →
      ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none := by
  intro eE e' hNo htr
  induction htr with
  | bvar _ | sort _ | const _ => intro _ h; cases h
  | fvar hl => intro _ h; subst h; rw [hl]; simp
  | app _ _ ihf iha =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    rintro id (h1 | h2); exact ihf hNo.1 id h1; exact iha hNo.2 id h2
  | @lam Δ0 _ _ _ _ _ d' _ _ ihd ihb | @forallE Δ0 _ _ _ _ _ d' _ _ ihd ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    rintro id (h1 | h2)
    · exact ihd hNo.1 id h1
    · have hne := ihb hNo.2 id h2
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hne
      cases h0 : vLCtxLookupFVar Δ0.entries id with
      | none => simp [h0] at hne | some _ => simp [VLCtx.lookupFVar, h0]
  | @letE Δ0 _ _ _ _ _ t' v' _ _ _ _ _ _ _ iht ihv ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    rintro id (h1 | h2 | h3)
    · exact iht hNo.1.1 id h1
    · exact ihv hNo.1.2 id h2
    · have hne := ihb hNo.2 id h3
      simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hne
      exact hne
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

private theorem ia_trExprS_levelWF_of_compat {bud env lkenv lps v fvSt Δ eE e'}
    (hNo : tcNoLitProjMData eE = true) (hlc : lkExprLC eE)
    (hcp : lkExprNoFVar eE = false →
      SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    (hFvIn : ∀ id, v2LkExprHasFVar id eE → fvSt id ≠ none)
    (htr : TrExprS env lkenv lps Δ eE e') : e'.LevelWF lps.length := by
  refine ia_trExprS_levelWF (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h)
    (fun id v0 hHas hlu => ?_) (by simpa [lkExprLC] using hlc) hNo (by cases Δ; exact htr)
  have hnf : lkExprNoFVar eE = false := by
    cases h0 : lkExprNoFVar eE with
    | false => rfl
    | true => exact absurd hHas (v2LkExprHasFVar_noFVar_false h0)
  have hne := hFvIn id hHas
  cases hfv : fvSt id with
  | none => exact absurd hfv hne
  | some d =>
    have hc := hcp hnf id d v0 hfv (by rw [VLCtx.lookupFVar, hlu])
    cases d with
    | cdecl _ =>
      obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
      exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
    | ldecl _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
      exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1

private theorem ia_hasFVar_instPure (ss : List LkExpr) (rev : Bool) :
    ∀ {e : LkExpr} (off : Nat) {id : LkName},
      v2LkExprHasFVar id (e.instantiatePure off ss rev) →
      v2LkExprHasFVar id e ∨ ∃ s ∈ ss, v2LkExprHasFVar id s := fun {e} off {_} h =>
  v2LkExprHasFVar_instPure ss rev e off h

private theorem ia_drop_take_snoc (xs : List LkExpr) {i j : Nat}
    (hji : j ≤ i) (hi : i < xs.length) :
    (xs.drop j).take (i + 1 - j) = (xs.drop j).take (i - j) ++ [xs[i]'hi] := by
  have h1 : i + 1 - j = (i - j) + 1 := by omega
  rw [h1, List.take_add_one]
  have hlt : i - j < (xs.drop j).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]
  have hAdd : j + (i - j) = i := by omega
  simp only [hAdd]

private theorem ia_take_snoc (xs : List LkExpr) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem ia_listLiveBvr_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H0 H1) (hclS : HeapClosed H0 S) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H0 es ps → (∀ p ∈ ps, S p) → LkExprListLiveBvr H1 es ps
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | _ :: _, p :: _, ⟨h1, h2⟩, hall =>
    ⟨liveExprIn_mono_on hle hclS (hall p List.mem_cons_self) h1,
     ia_listLiveBvr_mono_on hle hclS h2 fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩

private theorem ia_ioFalse_relApp {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt4 : SfFVarStore}
    {fE aE ft0E domE bodyE aTyE : LkExpr} {nm : LkName} {bi : LkBinderInfo}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hlcA : aE.structLooseBVarRange = 0) (hNoA : tcNoLitProjMData aE = true)
    (hS6A : v2Sort6Bound lps v aE)
    (hNoB : tcNoLitProjMData bodyE = true) (hlcB : bodyE.structLooseBVarRange - 1 = 0)
    (hS7B : v2Sort7Type lps v bodyE)
    (hRelF4 : v2SemInferRel bud env lkenv lps v fvSt4 false fE ft0E)
    (hPiRel4 : v2SemWhnfRel bud env lkenv lps v fvSt4 ft0E (.forallE nm domE bodyE bi))
    (hRelA4 : v2SemInferRel bud env lkenv lps v fvSt4 false aE aTyE)
    (hDeqRel : v2SemDefEqRel bud env lkenv lps v fvSt4 aTyE domE) :
    v2SemInferRel bud env lkenv lps v fvSt4 false
      (.app fE aE) (bodyE.instantiatePure 0 [aE] false) := by
  have hlcRes : lkExprLC (bodyE.instantiatePure 0 [aE] false) := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := [aE]) (rev := false)
      (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hlcA)
      (e := bodyE) (off := 0) (by simp; omega)
    unfold lkExprLC; omega
  have hS7Res : v2Sort7Type lps v (bodyE.instantiatePure 0 [aE] false) :=
    v2Sort7Type_instPure [aE] false
      (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hS6A) 0 hS7B
  refine ⟨v2Tc4_noLitProjMData_instPure [aE] false
      (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hNoA) bodyE 0 hNoB,
    hlcRes,
    ⟨v2Sort7OrBareSort_of_sort7 hS7Res, fun _ => hS7Res⟩,
    fun S hclS hIn id hid => by
      rcases v2LkExprHasFVar_instPure [aE] false bodyE 0 hid with hb | ⟨x, hx, hfx⟩
      · exact (v2FVarSuppRel_trans hRelF4.2.2.2.1 hPiRel4.2.2.1) S hclS
          (fun j hj => hIn j (Or.inl hj)) id (Or.inr hb)
      · rcases List.mem_singleton.mp hx with rfl
        exact hIn id (Or.inr hfx),
    (fun h => by cases h),
    fun _ => ⟨hS7Res, fun hnf => by
        simp only [lkExprNoFVar, Bool.and_eq_true] at hnf
        obtain ⟨f0', hf0', hcbF0'⟩ := (hRelF4.2.2.2.2.2.1 rfl).2.1 hnf.1
        obtain ⟨a0', ha0', hcbA0'⟩ := (hRelA4.2.2.2.2.2.1 rfl).2.1 hnf.2
        exact ⟨.app f0' a0', .app hf0' ha0', .app hcbF0' hcbA0'⟩,
      fun Δ0 hwf0 hcp0 hfv0 => by
        have hcpF0 : lkExprNoFVar fE = false →
            v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 :=
          fun hf => hcp0 (by simp [lkExprNoFVar, hf])
        have hcpA0 : lkExprNoFVar aE = false →
            v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 :=
          fun ha => hcp0 (by simp [lkExprNoFVar, ha])
        obtain ⟨f0', hf0', hcbF0'⟩ := (hRelF4.2.2.2.2.2.1 rfl).2.2.1 Δ0 hwf0 hcpF0
          (fun id hid => hfv0 id (Or.inl hid))
        obtain ⟨a0', ha0', hcbA0'⟩ := (hRelA4.2.2.2.2.2.1 rfl).2.2.1 Δ0 hwf0 hcpA0
          (fun id hid => hfv0 id (Or.inr hid))
        exact ⟨.app f0' a0', .app hf0' ha0', .app hcbF0' hcbA0'⟩,
      fun Δ0 e0' hwf0 hcp0 htr0 => by
        cases htr0 with
        | app htrF0 htrA0 =>
          have hcpF0 : lkExprNoFVar fE = false →
              v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 :=
            fun hf => hcp0 (by simp [lkExprNoFVar, hf])
          have hcpA0 : lkExprNoFVar aE = false →
              v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 :=
            fun ha => hcp0 (by simp [lkExprNoFVar, ha])
          obtain ⟨hcbF0, ft0', u0', htrFt0', hcbFt0', _, hu0Le', hfT0, hft0S'⟩ :=
            (hRelF4.2.2.2.2.2.1 rfl).2.2.2 Δ0 _ hwf0 hcpF0 htrF0
          have hcpFt0 : lkExprNoFVar ft0E = false →
              v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 := fun h => hcpF0 (by
            cases hf : lkExprNoFVar fE with
            | false => rfl
            | true => rw [v2FVarSuppRel_noFVar hRelF4.2.2.2.1 hf] at h; cases h)
          obtain ⟨pi0', htrPi0', hcbPi0', hdeqPi0⟩ :=
            hPiRel4.2.2.2.2.2.2 Δ0 ft0' (.sort u0') hwf0 hcpFt0 htrFt0' hcbFt0' hft0S'
          have hPiS0 := IsDefEqCastB.trans (.symm hdeqPi0) hdeqPi0
          have hfPi0 := IsDefEqCastB.defeq hu0Le' hdeqPi0 hfT0
          cases htrPi0' with
          | @forallE _ _ _ _ _ d0' b0' htrD0 htrB0 =>
            cases hcbPi0' with
            | forallE hcbD0 hcbB0 =>
              obtain ⟨uD0, huD0Le, hD0S⟩ := hmE.metaCast.pi_inv hPiS0
              obtain ⟨uB0, huB0Le, hB0S⟩ := hmE.metaCast.pi_inv_cod hPiS0
              obtain ⟨hcbA0, aTy0', uA0, htrATy0, hcbATy0, _, _, haT0, haTy0S⟩ :=
                (hRelA4.2.2.2.2.2.1 rfl).2.2.2 Δ0 _ hwf0 hcpA0 htrA0
              have hcpAD : (lkExprNoFVar aTyE = false ∨ lkExprNoFVar domE = false) →
                  v2CtxCompatCastB bud env lkenv lps v fvSt4 Δ0 := fun hor =>
                hor.elim
                  (fun h => hcpA0 (by
                    cases ha : lkExprNoFVar aE with
                    | false => rfl
                    | true => rw [v2FVarSuppRel_noFVar hRelA4.2.2.2.1 ha] at h; cases h))
                  (fun h => hcpFt0 (by
                    cases hft : lkExprNoFVar ft0E with
                    | false => rfl
                    | true =>
                      have h1 := v2FVarSuppRel_noFVar hPiRel4.2.2.1 hft
                      simp only [lkExprNoFVar, Bool.and_eq_true] at h1
                      rw [h1.1] at h; cases h))
              have hdeqAD := (hDeqRel.2 Δ0 aTy0' d0' hwf0 hcpAD
                htrATy0 htrD0 hcbATy0 hcbD0 (.sort uA0) (.sort uD0) haTy0S hD0S).2
              have haD0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ0.toVCtx _ d0' := .defeq huD0Le hdeqAD haT0
              have hBeta0 := IsDefEqCastB.beta huD0Le hD0S hB0S haD0
              have hBS := IsDefEqCastB.trans (.symm hBeta0) hBeta0
              simp only [VExpr.inst] at hBS
              exact ⟨.app hcbF0 hcbA0, b0'.inst _ 0, uB0,
                trExprS_instantiate1_lam hcl htrB0 htrA0
                  (v2ni_castB_to_env_isDefEq boundedHierarchy8 G hvPos hwf0 haD0),
                trExprCastB_instantiate1_lam hcl (fun h => False.elim h) hcbB0 hcbA0 haD0,
                v2Tc4_isDefEqCastB_levelWF_type hwf0 hBS, huB0Le,
                .appDF hfPi0 haD0, hBS⟩⟩,
    fun h => by cases h⟩

private theorem ia_ioFalse {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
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
    {fvSt dyn H R A F Δ k e fE aE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS6 : v2Sort6Bound lps v (.app fE aE))
    (he : LiveExprIn H e (.app fE aE)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.app fE aE)) (hNo : tcNoLitProjMData (.app fE aE) = true)
    (hLpNe : dyn.lpP ≠ 0#64)
    (hLvlB : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.app fE aE))
    (hFvIn : ∀ id, v2LkExprHasFVar id (.app fE aE) → Δ.lookupFVar id ≠ none)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' false (.app fE aE) tyE) →
      Q (ok, r, err, ()) m') :
    leanTcInferAppSpec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
      (cfg.rt, cfg.tc, e, false, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferAppSpec, ↓reduceIte, cGet]
  have hlcP := hlc; simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcP
  have hNoP := hNo; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoP
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm he hRe
      (Or.inr (Or.inr (Or.inl ⟨rfl, fE, aE, rfl⟩)))
      fun fn hRfn _ _ hA0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hfnL := hA0 fE aE rfl rfl
  have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hInfMem
    (ih.1 hk hm hFv7 hCp hfnL (hRfn R hRe) hlcP.1 hNoP.1
      (fun _ => ⟨hS6.1, hLpNe, hLvlB.1, fun id hid => hFvIn id (Or.inl hid)⟩) (fun h => by cases h)
      fun ok0 ft0 err0 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 hok0 => ?_)
  dsimp only
  cases ok0
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
    exact hQ false 0#64 err0 fvSt1 dyn1 H1 m1 hst1 hFv1 hm1 fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm1
    obtain ⟨_, _, _, ft0E, hft0L, hRelF⟩ := hok0 rfl
    have ⟨hwfC, _⟩ := ia_wf_parts hm1
    have hcp1 := v2CtxCompatCastB_of_callStep hst1 hCp
    obtain ⟨f', htrF, _⟩ := hRelF.2.2.2.2.2.1 rfl |>.2.2.1 Δ hwfC (fun _ => hcp1)
      (fun id hid => hFvIn id (Or.inl hid))
    obtain ⟨_, ft0', u0, htrFt0, hcbFt0, _, _, hfFt0, hft0S⟩ :=
      hRelF.2.2.2.2.2.1 rfl |>.2.2.2 Δ f' hwfC (fun _ => hcp1) htrF
    have he1 : LiveExprIn H1 e (.app fE aE) :=
      liveExprIn_mono_on hst1.2.2.1 (heapClosed_reach H _) hRe he
    have hRe1 : RcReachMs cfg.R_env (rcAdd1 R ft0) H1 e := by
      have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm) (ia_live_full hm)
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
        hst1.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRe)
    dsimp only [inferEnsurePiCall, cCall1]
    have hEpMem : lk_tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 4 0) (by simp [kBudget]) hEpMem
      (v2Rank_lkEnsurePiCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
        extMono extFramed ih hk hm1 hFv1 hcp1 (hRelF.2.2.2.2.2.1 rfl).1 hft0L reach_add1_root
        (liveExprIn_liveObjAtH he1) (Or.inr hRe1) hRelF.2.1 hRelF.1 htrFt0 hcbFt0 hft0S
        fun rawPi fvSt2 dyn2 H2 m2 hst2 hFv2 hm2 hpi => ?_)
    dsimp only
    have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst1
      (callStep_drop_add1 hst2)
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm2
      (fun ec H3 m3 dyn3 hst3 hdy3 hm3 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
          (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
        have hst24 := msStep_trans (v2Sem_to_noDangling hm2)
          (fun q hq => ia_live_full hm2 q (by
            unfold rcSupp rcFull at hq ⊢; split <;> unfold rcAdd1 <;> omega))
          (msStep_drop_add1 hst3) hst4
        exact hQ false 0#64 ec fvSt2 dyn3 H4 m4
          ⟨hst02.1, hst02.2.1,
           msStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst02.2.2.1 hst24,
           hdy3.1.trans hst02.2.2.2.1, hdy3.2.1.trans hst02.2.2.2.2.1,
           hdy3.2.2.2.1.trans hst02.2.2.2.2.2.1, hdy3.2.2.2.2.1.trans hst02.2.2.2.2.2.2.1,
           hdy3.2.2.2.2.2.1.trans hst02.2.2.2.2.2.2.2⟩ hFv2 (hm4 hD4) fun h => by cases h)
      (fun hpiNe hm2Ok => ?_)
    obtain ⟨nm, domE, bodyE, bi, hpiL, hPiRel⟩ := hpi hpiNe
    have he2 : LiveExprIn H2 e (.app fE aE) :=
      liveExprIn_mono_on hst02.2.2.1 (heapClosed_reach H _) hRe he
    have hRe2 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R ft0) rawPi) H2 e := by
      have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm) (ia_live_full hm)
      exact reach_weaken_add1 (reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
        ⟨hfp0.2, hfp0.1⟩ hst02.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRe))
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2Ok)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2Ok he2 hRe2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fE, aE, rfl⟩))))
        fun arg hRarg _ _ _ hA1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hargL := hA1 fE aE rfl rfl
    have hcp2 := v2CtxCompatCastB_of_callStep hst02 hCp
    refine cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hInfMem
      (ih.1 hk hm2Ok hFv2 hcp2 hargL (hRarg _ hRe2) hlcP.2 hNoP.2
        (fun _ => ⟨hS6.2, hst02.2.2.2.2.2.1 ▸ hLpNe, hLvlB.2, fun id hid => hFvIn id (Or.inr hid)⟩)
        (fun h => by cases h) fun okA aType errA fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokA => ?_)
    dsimp only
    have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst02
      (callStep_drop_add1 (callStep_drop_add1 hst3))
    cases okA
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm3
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
        (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hst35 := msStep_trans (v2Sem_to_noDangling hm3)
        (fun q hq => ia_live_full hm3 q (by
          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
        (msStep_drop_add1 hst4) hst5
      exact hQ false 0#64 errA fvSt3 dyn3 H5 m5
        (v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst03
          (callStep_of_msStep hst35)) hFv3 (hm5 hD5) fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm3
      obtain ⟨_, _, _, aTyE, haTyL, hRelA⟩ := hokA rfl
      have hpiL3 : LiveExprIn H3 rawPi (.forallE nm domE bodyE bi) :=
        liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2 _) reach_add1_root hpiL
      have hRpi3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) rawPi) aType) H3 rawPi := by
        have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2Ok) (ia_live_full hm2Ok)
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩
          hst3.2.2.1 (fun _ h => TwoZoneReach.root h) _ reach_add1_root)
      have hargL3 : LiveExprIn H3 arg aE :=
        liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2 _) (hRarg _ hRe2) hargL
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm3 hpiL3 hRpi3
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, nm, domE, bodyE, bi, rfl⟩)))))))))))
          fun dType hRdType _ _ _ _ _ _ _ _ _ _ hF1 _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hdTypeL := hF1 nm domE bodyE bi rfl rfl
      have hcp3 := v2CtxCompatCastB_of_callStep hst03 hCp
      obtain ⟨a', htrA, _⟩ := hRelA.2.2.2.2.2.1 rfl |>.2.2.1 Δ hwfC (fun _ => hcp3)
        (fun id hid => hFvIn id (Or.inr hid))
      obtain ⟨_, aTy', uA, htrATy, hcbATy, _, huALe, haATy, haTyS⟩ :=
        hRelA.2.2.2.2.2.1 rfl |>.2.2.2 Δ a' hwfC (fun _ => hcp3) htrA
      have hNoHkA := v2Tc4_noHook_appFn hmE hUses hNoSh hwfC htrA haATy
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_is_eager_reduce" t1 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_isEagerReduce_false_ok hm3 hargL3 hNoHkA ?_)
      dsimp only; intro _; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      have hS7Pi : v2Sort7Type lps v (.forallE nm domE bodyE bi) :=
        hPiRel.2.2.2.2.1 (fun _ => hFv2) (hRelF.2.2.2.2.2.1 rfl).1
      have hNoPi := hPiRel.1; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoPi
      have hlcPi := hPiRel.2.1
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcPi
      obtain ⟨pi', htrPi, hcbPi, hdeqPi⟩ :=
        hPiRel.2.2.2.2.2.2 Δ ft0' (.sort u0) hwfC (fun _ => hcp2) htrFt0 hcbFt0 hft0S
      have hPiS := IsDefEqCastB.trans (.symm hdeqPi) hdeqPi
      have ⟨dom', body', htrDom, htrBody, hcbDom, hcbBody, uD, huDLe, hDomS⟩ :
          ∃ dom' body', TrExprS env cfg.lkenv lps Δ domE dom' ∧
            TrExprS env cfg.lkenv lps (Δ.pushLam none dom') bodyE body' ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              cfg.lkenv lps v Δ domE dom' ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              (Δ.pushLam none dom') bodyE body' ∧
            ∃ uD, uD.eval v ≤ 8 ∧
              HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx dom' (.sort uD) := by
        cases htrPi with
        | @forallE _ _ _ _ _ dom' body' htrDom htrBody =>
          cases hcbPi with
          | forallE hcbDom hcbBody =>
            obtain ⟨uD, huDLe, hDomS⟩ := hmE.metaCast.pi_inv hPiS
            exact ⟨dom', body', htrDom, htrBody, hcbDom, hcbBody, uD, huDLe, hDomS⟩
      have hDec3Fail : ∀ {fvSt' dyn' H' m'} ec,
            v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
            v2FvStSort7 lps v fvSt' →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
              H' (rcAdd1 (rcAdd1 (rcAdd1 R ft0) rawPi) aType) A F Δ k m' →
            cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt aType
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawPi
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ft0
                  (fun m'' => Q (false, 0#64, ec, ()) m''))) m' := by
          intro fvSt' dyn' H' m' ec hst' hFv' hm'
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
            (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
          have hm4' := hm4 hD4
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
            (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hm5' := hm5 hD5
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
            (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
          have hst46 := msStep_trans (v2Sem_to_noDangling hm')
            (fun q hq => ia_live_full hm' q (by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
            (msStep_drop_add1 (msStep_drop_add1 hst4))
            (msStep_trans (v2Sem_to_noDangling hm4')
              (fun q hq => ia_live_full hm4' q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
              (msStep_drop_add1 hst5) hst6)
          exact hQ false 0#64 ec fvSt' dyn' H6 m6
            (v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst'
              (callStep_of_msStep hst46)) hFv' (hm6 hD6) fun h => by cases h
      dsimp only [inferIsDefEqCall, cCall1]
      have hDeMem : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k 2 0) ?_ hDeMem
        (v2Rank_lkIsDefEq (extInv := extInv) hClean extMono ih hk hm3 hFv3 hcp3
          (Or.inl ⟨hRelA.2.2.1.1, v2Sort7OrBareSort_of_sort7 hS7Pi.1⟩)
          haTyL reach_add1_root hdTypeL (hRdType _ hRpi3) hRelA.2.1 hlcPi.1 hRelA.1 hNoPi.1
          (Or.inr (Or.inl ⟨aTy', dom', uA, uD, htrATy, htrDom, hcbATy, hcbDom, haTyS, hDomS⟩))
          fun rDe fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hDe => ?_)
      · simp [kBudget]
      dsimp only
      have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst03
        (callStep_drop_add1 (callStep_drop_add1 (callStep_drop_add1 hst4)))
      by_cases hr2 : rDe = 2#32
      · rw [ite_eq_left hr2]
        refine v2_mTcErrCode (extInv := extInv) hClean extMono hm4 (by decide)
          fun ec H5 m5 dyn5 hext5 hdy5 hm5 =>
            hDec3Fail ec
              ⟨hst04.1, hst04.2.1,
               msStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst04.2.2.1
                 (msStep_of_heapExt hext5),
               hdy5.1.trans hst04.2.2.2.1, hdy5.2.1.trans hst04.2.2.2.2.1,
               hdy5.2.2.2.1.trans hst04.2.2.2.2.2.1, hdy5.2.2.2.2.1.trans hst04.2.2.2.2.2.2.1,
               hdy5.2.2.2.2.2.1.trans hst04.2.2.2.2.2.2.2⟩ hFv4 hm5
      · rw [ite_eq_right hr2]
        by_cases hr1 : rDe = 1#32
        · simp only [hr1, decide_true, Bool.true_eq_false, ↓reduceIte]
          have hDeqRel := hDe hr1
          have hpiL4 : LiveExprIn H4 rawPi (.forallE nm domE bodyE bi) :=
            liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) hRpi3 hpiL3
          have hRpi4 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) rawPi) aType)
              H4 rawPi := by
            have hfp3 := liveFootprint_reach (v2Sem_to_noDangling hm3) (ia_live_full hm3)
            exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp3.2, hfp3.1⟩
              hst4.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRpi3
          have hRarg3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) rawPi) aType)
              H3 arg := by
            have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2Ok) (ia_live_full hm2Ok)
            exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩
              hst3.2.2.1 (fun _ h => TwoZoneReach.root h) _ (hRarg _ hRe2))
          have hargL4 : LiveExprIn H4 arg aE :=
            liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) hRarg3 hargL3
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm4 hpiL4 hRpi4
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨rfl, nm, domE, bodyE, bi, rfl⟩))))))))))))
              fun fb _ _ _ _ _ _ _ _ _ _ _ _ hF2 _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          have hfbL := hF2 nm domE bodyE bi rfl rfl
          refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate1" t3 [i64])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
            (v2Sem_inst1_ok hm4 extMono extFramed hfbL hargL4
              (v2Tc4_noMData_of_noLitProjMData hNoPi.2)
              (v2Tc4_noMData_of_noLitProjMData hNoP.2)
              fun resRaw H5 m5 hst5 hm5 hResL hD5 => ?_)
          dsimp only; have hm5' := hm5 hD5
          have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst04
            (callStep_of_msStep (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst5))))
          refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm5'
            (fun ec H6 m6 dyn6 _ hext6 hdy6 hm6 =>
              hDec3Fail ec
                ⟨hst05.1, hst05.2.1,
                 msStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst05.2.2.1
                   (msStep_of_heapExt hext6),
                 hdy6.1.trans hst05.2.2.2.1, hdy6.2.1.trans hst05.2.2.2.2.1,
                 hdy6.2.2.2.1.trans hst05.2.2.2.2.2.1, hdy6.2.2.2.2.1.trans hst05.2.2.2.2.2.2.1,
                 hdy6.2.2.2.2.2.1.trans hst05.2.2.2.2.2.2.2⟩ hFv4 hm6)
            (fun hrNe hm5Ok => ?_)
          have hResL5 := hResL hrNe
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5Ok)
            (v2Sem_dec_ok (extInv := extInv)
              (rcAdd1_swap (rcAdd1 (rcAdd1 R ft0) rawPi) aType resRaw ▸ hm5Ok)
              extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
          have hm6' := hm6 hD6
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6')
            (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap (rcAdd1 R ft0) rawPi resRaw ▸ hm6')
              extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
          have hm7' := hm7 hD7
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm7')
            (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R ft0 resRaw ▸ hm7')
              extMono extFramed fun _ H8 m8 hst8 hm8 hD8 => ?_)
          have hResL6 := liveExprIn_mono_on hst6 (heapClosed_reach H5 _) reach_add1_root hResL5
          have hResL7 := liveExprIn_mono_on hst7 (heapClosed_reach H6 _) reach_add1_root hResL6
          have hResL8 := liveExprIn_mono_on hst8 (heapClosed_reach H7 _) reach_add1_root hResL7
          have hst58 := msStep_trans (v2Sem_to_noDangling hm5Ok)
            (fun q hq => ia_live_full hm5Ok q (by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
            (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6)))
            (msStep_trans (v2Sem_to_noDangling hm6')
              (fun q hq => ia_live_full hm6' q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
              (msStep_drop_add1 (msStep_drop_add1 hst7)) (msStep_drop_add1 hst8))
          have hRelF4 := v2SemInferRel_mono_fvSt
            (fun id d h => hst4.1 id d (hst3.1 id d (hst2.1 id d h))) hRelF
          have hPiRel4 := v2SemWhnfRel_mono_fvSt
            (fun id d h => hst4.1 id d (hst3.1 id d h)) hPiRel
          have hRelA4 := v2SemInferRel_mono_fvSt hst4.1 hRelA
          have hRelApp := ia_ioFalse_relApp G hmE hvPos hcl hlcP.2 hNoP.2 hS6.2
            hNoPi.2 hlcPi.2 hS7Pi.2 hRelF4 hPiRel4 hRelA4 hDeqRel
          exact hQ true resRaw 0#32 fvSt4 dyn4 H8 m8
            (v2SemCallStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst05
              (callStep_of_msStep hst58)) hFv4 (hm8 hD8) fun _ => ⟨_, hResL8, hRelApp⟩
        · simp only [hr1, decide_false, ↓reduceIte]
          have he4 : LiveExprIn H4 e (.app fE aE) :=
            liveExprIn_mono_on hst04.2.2.1 (heapClosed_reach H _) hRe he
          have haTyL4 : LiveExprIn H4 aType aTyE :=
            liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) reach_add1_root haTyL
          refine v2_mTcFail (extInv := extInv) hClean extMono hm4 (by decide)
            (liveExprIn_liveObjAtH he4) (liveExprIn_liveObjAtH haTyL4) (Or.inl rfl)
            fun ec H5 m5 dyn5 hext5 hdy5 hm5 =>
              hDec3Fail ec
                ⟨hst04.1, hst04.2.1,
                 msStep_trans (v2Sem_to_noDangling hm) (ia_live_full hm) hst04.2.2.1
                   (msStep_of_heapExt hext5),
                 hdy5.1.trans hst04.2.2.2.1, hdy5.2.1.trans hst04.2.2.2.2.1,
                 hdy5.2.2.2.1.trans hst04.2.2.2.2.2.1, hdy5.2.2.2.2.1.trans hst04.2.2.2.2.2.2.1,
                 hdy5.2.2.2.2.2.1.trans hst04.2.2.2.2.2.2.2⟩ hFv4 hm5

private theorem ia_ioTrue_base {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext
    fvSt dyn H R A F Δ k e fE aE data nargs capB hdE ptrs argEs m0 Q}
    (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m0)
    (hd0 : data = 0#64 → nargs = 0#64 ∧ ptrs = [] ∧ argEs = [])
    (hnLe : nargs.toNat ≤ 0x01000000) (hplen : ptrs.length = nargs.toNat)
    (halen : argEs.length = ptrs.length) (hsp : .app fE aE = lkMkAppSpine hdE argEs)
    (htok : BufTok A data capB ptrs)
    (hNoArgs : ∀ a ∈ argEs, tcNoLitProjMData a = true)
    (hlcArgs : ∀ a ∈ argEs, lkExprLC a)
    (hS6Args : ∀ a ∈ argEs, v2Sort6Bound lps v a)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' true (.app fE aE) tyE) →
      Q (ok, r, err, ()) m')
    {i j fType : BitVec 64} {curE : LkExpr} {fvStL dynL HL mL}
    (hsum : i.toNat + 0 = nargs.toNat) (hji : j.toNat ≤ i.toNat)
    (hstL : v2SemCallStep cfg Δ fvSt fvStL dyn dynL R H HL)
    (hFvL : v2FvStSort7 lps v fvStL)
    (hmL : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAdd1 R fType) (bufA A data capB) (bufF data capB ptrs F) Δ k mL)
    (hftL : LiveExprIn HL fType curE) (hBvrL : LkExprListLiveBvr HL argEs ptrs)
    (hNoC : tcNoLitProjMData curE = true)
    (hRangeC : curE.structLooseBVarRange ≤ i.toNat - j.toNat)
    (hS7C : v2Sort7OrBareSort lps v curE)
    (hS6C : v2Sort6Bound lps v (lkMkAppSpine hdE (argEs.take i.toNat)) →
      v2Sort7Type lps v curE)
    (hNfC : v2FVarSuppRel fvStL (lkMkAppSpine hdE (argEs.take i.toNat)) curE)
    (hSemC : ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvStL Δ0) →
      TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
        (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      let sl := (argEs.drop j.toNat).take (i.toNat - j.toNat)
      ∃ r' r2, TrExprS env cfg.lkenv lps Δ0 (curE.instantiatePure 0 sl true) r' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
          (curE.instantiatePure 0 sl true) r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r2 ∧
        ((∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx r2 (.sort u))) :
    leanTcInferAppLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
      cfg.rt cfg.tc e data nargs Q 1 i j fType mL := by
  dsimp only [leanTcInferAppLoop]
  have hiEq : i = nargs := BitVec.eq_of_toNat_eq (by omega)
  rw [hiEq, show nargs.ult nargs = false from
    Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl _ ((bv64_ult_iff nargs nargs).mp h)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsubEq : (nargs - j).toNat = nargs.toNat - j.toNat := bv64_sub_toNat nargs j (by omega)
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
    (v2Sem_instRev_buf_ok hmL extMono extFramed (fun h => (hd0 h).2.1) (by omega) hM0 hftL hBvrL
      (by omega) fun resRaw H1 m1 hst1 hm1 hResL hD1 => ?_)
  dsimp only; have hm1' := hm1 hD1
  have hst01 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hstL
    (callStep_of_msStep (msStep_drop_add1 hst1))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm1'
    (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 => by
      dsimp only [cDec, cCall0]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
      have hm3' := hm3 hD3
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
        (v2Sem_u64VecFree_ok htok hm3' extFramed fun m4 hm4 hD4 => ?_)
      have hst13 := msStep_trans (v2Sem_to_noDangling hm1')
        (fun q hq => ia_live_full hm1' q (by
          unfold rcSupp rcFull at hq ⊢; split <;> (unfold rcAdd1; repeat (split <;> omega))))
        (msStep_of_heapExt hext2) hst3
      exact hQ false 0#64 ec fvStL dyn2 H3 m4
        ⟨hst01.1, hst01.2.1,
         msStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst01.2.2.1 hst13,
         hdy2.1.trans hst01.2.2.2.1, hdy2.2.1.trans hst01.2.2.2.2.1,
         hdy2.2.2.2.1.trans hst01.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.1,
         hdy2.2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.2⟩ hFvL (hm4 hD4) fun h => by cases h)
    (fun hrNe hm1Ok => ?_)
  have hResL1 := hResL hrNe
  dsimp only [cDec, cCall0]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1Ok)
    (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R fType resRaw ▸ hm1Ok) extMono extFramed
      fun _ H2 m2 hst2 hm2 hD2 => ?_)
  have hm2' := hm2 hD2
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_u64VecFree_ok htok hm2' extFramed fun m3 hm3 hD3 => ?_)
  have hResL2 := liveExprIn_mono_on hst2 (heapClosed_reach H1 _) reach_add1_root hResL1
  rw [hsubEq] at hResL2
  let sl := (argEs.drop j.toNat).take (nargs.toNat - j.toNat)
  have hSlMem : ∀ a ∈ sl, a ∈ argEs := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  have hSlLen : sl.length = nargs.toNat - j.toNat := by simp [sl]; omega
  have hTakeAll : argEs.take i.toNat = argEs := List.take_of_length_le (by omega)
  have hS7Fin : v2Sort7OrBareSort lps v (curE.instantiatePure 0 sl true) := by
    rcases hS7C with h7 | ⟨u, rfl⟩
    · exact Or.inl (v2Sort7Type_instPure sl true (fun a ha => hS6Args a (hSlMem a ha)) 0 h7)
    · exact Or.inr ⟨u, by unfold LkExpr.instantiatePure; split <;> rfl⟩
  have hS6Fin : v2Sort6Bound lps v (.app fE aE) →
      v2Sort7Type lps v (curE.instantiatePure 0 sl true) := fun h6 =>
    v2Sort7Type_instPure sl true (fun a ha => hS6Args a (hSlMem a ha)) 0
      (hS6C (by rwa [hTakeAll, ← hsp]))
  have hRelFinal : v2SemInferRel bud env cfg.lkenv lps v fvStL true
      (.app fE aE) (curE.instantiatePure 0 sl true) := by
    refine ⟨v2Tc4_noLitProjMData_instPure sl true
        (fun a ha => hNoArgs a (hSlMem a ha)) curE 0 hNoC,
      (by have h0 := lkExpr_instantiatePure_bvr_le (subst := sl) (rev := true)
            (fun a ha => hlcArgs a (hSlMem a ha)) (e := curE) (off := 0) (by omega)
          unfold lkExprLC; omega),
      ⟨hS7Fin, hS6Fin⟩,
      (fun S hclS hIn id hid => by
        rcases v2LkExprHasFVar_instPure sl true curE 0 hid with hc | ⟨a, ha, hai⟩
        · exact hNfC S hclS (by rwa [hTakeAll, ← hsp]) id hc
        · exact hIn id (hsp ▸ (v2LkExprHasFVar_mkAppSpine_iff hdE argEs).mpr
            (Or.inr ⟨a, hSlMem a ha, hai⟩))),
      (fun _ _ h => by cases h), (fun h => by cases h),
      fun _ Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0 => ?_⟩
    have hRes := hSemC Δ0 e0' T0 hwf0 (by rwa [hTakeAll, ← hsp]) (by rwa [hTakeAll, ← hsp])
      (by rwa [hTakeAll, ← hsp]) hT0
    rwa [hiEq] at hRes
  exact hQ true resRaw 0#32 fvStL dynL H2 m3
    (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst01
      (callStep_of_msStep (msStep_drop_add1 hst2))) hFvL (hm3 hD3) fun _ => ⟨_, hResL2, hRelFinal⟩

private theorem ia_ioTrue_stepSem {ro cfg rawBase extInv bud env lps v pfx0 ng0
    fvSt fvSt1 dyn H R A F Δ k fE aE hdE argEs m0 nm dE bE bi} {i jNext : BitVec 64}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m0)
    (hsp : .app fE aE = lkMkAppSpine hdE argEs)
    (hNoArgs : ∀ a ∈ argEs, tcNoLitProjMData a = true)
    (hlcArgs : ∀ a ∈ argEs, lkExprLC a)
    (hAppTy : ∃ e' T, TrExprS env cfg.lkenv lps Δ (.app fE aE) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
        (.app fE aE) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hiLtA : i.toNat < argEs.length) (hi1ToNat : (i + 1#64).toNat = i.toNat + 1)
    (hjN : jNext.toNat ≤ i.toNat) (hle01 : SfFVarStore.Le fvSt fvSt1)
    (hNoD : tcNoLitProjMData dE = true)
    (hRngD : dE.structLooseBVarRange ≤ i.toNat - jNext.toNat)
    (hNfPi : v2FVarSuppRel fvSt1 (lkMkAppSpine hdE (argEs.take i.toNat)) (.forallE nm dE bE bi))
    (hFvPi : ∀ id, v2LkExprHasFVar id (.forallE nm dE bE bi) → fvSt1 id ≠ none)
    (hSemPi : ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ0) →
      TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
        (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      let slN := (argEs.drop jNext.toNat).take (i.toNat - jNext.toNat)
      ∃ A1 B1 A2 B2 uPi,
        TrExprS env cfg.lkenv lps Δ0
          ((LkExpr.forallE nm dE bE bi).instantiatePure 0 slN true) (.forallE A1 B1) ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
          ((LkExpr.forallE nm dE bE bi).instantiatePure 0 slN true) (.forallE A1 B1) ∧
        vExprLevelEquiv A1 A2 ∧ vExprLevelEquiv B1 B2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' (.forallE A2 B2) ∧
        uPi.eval v ≤ 8 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx (.forallE A2 B2) (.sort uPi)) :
    ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (lkMkAppSpine hdE (argEs.take (i + 1#64).toNat)) = false →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ0) →
      TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take (i + 1#64).toNat)) e0' →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
        (lkMkAppSpine hdE (argEs.take (i + 1#64).toNat)) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      let sl := (argEs.drop jNext.toNat).take ((i + 1#64).toNat - jNext.toNat)
      ∃ r' r2, TrExprS env cfg.lkenv lps Δ0 (bE.instantiatePure 0 sl true) r' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
          (bE.instantiatePure 0 sl true) r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r2 ∧
        ((∀ uE, bE.instantiatePure 0 sl true ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx r2 (.sort u)) := by
  intro Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0
  rw [hi1ToNat, ia_take_snoc argEs hiLtA, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at htr0 hcb0
  simp only [lkMkAppSpine] at htr0 hcb0
  cases htr0 with
  | @app _ _ _ p' a' htrP htrA =>
    cases hcb0 with
    | app hcbP hcbA =>
      obtain ⟨A0, B0, hpT0, haT0⟩ := hmE.metaCast.app_inv hT0
      have hcpP : lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
          v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ0 := fun hnfP => hcp0 (by
        rw [hi1ToNat, ia_take_snoc argEs hiLtA, UnivTcWhnfDeepWpBase.lkMkAppSpine_append]
        change lkExprNoFVar (.app (lkMkAppSpine hdE (argEs.take i.toNat)) _) = false
        simp [lkExprNoFVar, hnfP])
      obtain ⟨A1, B1, A2, B2, uPi, htrPi, hcbPi, hEqA, hEqB, hpPi2, _, hPi2S⟩ :=
        hSemPi Δ0 p' (.forallE A0 B0) hwf0 hcpP htrP hcbP hpT0
      have haA2 := v2ni_piDomTransfer boundedHierarchy8 G hvPos hwf0 hpT0 hpPi2 haT0
      obtain ⟨uA, huALe, hA2S⟩ := hmE.metaCast.pi_inv hPi2S
      obtain ⟨uB, huBLe, hB2S⟩ := hmE.metaCast.pi_inv_cod hPi2S
      have hBeta2 := IsDefEqCastB.beta huALe hA2S hB2S haA2
      have hB2InstS := IsDefEqCastB.trans (.symm hBeta2) hBeta2
      simp only [VExpr.inst] at hB2InstS
      have hInstEq :
          bE.instantiatePure 0 ((argEs.drop jNext.toNat).take ((i + 1#64).toNat - jNext.toNat))
            true =
          (bE.instantiatePure 1 ((argEs.drop jNext.toNat).take (i.toNat - jNext.toNat))
            true).instantiatePure 0 [argEs[i.toNat]'hiLtA] false := by
        rw [hi1ToNat, ia_drop_take_snoc argEs (by omega) hiLtA,
          lkExpr_instantiatePure_rev_snoc]
      let slN := (argEs.drop jNext.toNat).take (i.toNat - jNext.toNat)
      have hInstPi : (LkExpr.forallE nm dE bE bi).instantiatePure 0 slN true =
          .forallE nm (dE.instantiatePure 0 slN true) (bE.instantiatePure 1 slN true) bi := by
        cases slN <;> simp [LkExpr.instantiatePure, lkExpr_instantiatePure_nil]
      rw [hInstPi] at htrPi hcbPi
      cases htrPi with
      | @forallE _ _ _ _ _ _ _ htrD1 htrB1 =>
        cases hcbPi with
        | forallE hcbD1 hcbB1 =>
          have hSlNSubTake : ∀ a ∈ slN, a ∈ argEs.take i.toNat := fun a ha => by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
            refine List.mem_iff_getElem.mpr
              ⟨jNext.toNat + idx, by simp [slN] at hidx ⊢; omega, ?_⟩
            simp [slN]
          have hSlNMem : ∀ a ∈ slN, a ∈ argEs := fun a ha =>
            List.mem_of_mem_take (hSlNSubTake a ha)
          have hNoD1 : tcNoLitProjMData (dE.instantiatePure 0 slN true) = true :=
            v2Tc4_noLitProjMData_instPure slN true
              (fun a ha => hNoArgs a (hSlNMem a ha)) dE 0 hNoD
          have hlcD1 : lkExprLC (dE.instantiatePure 0 slN true) := by
            have h0 := lkExpr_instantiatePure_bvr_le (subst := slN) (rev := true)
              (fun a ha => hlcArgs a (hSlNMem a ha)) (e := dE) (off := 0)
              (by simp [slN]; omega)
            unfold lkExprLC; omega
          have hcpD1 : lkExprNoFVar (dE.instantiatePure 0 slN true) = false →
              SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v fvSt1 Δ0 := fun hnfD => (hcpP (by
            cases hp : lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) with
            | false => rfl
            | true =>
              have hSuppD : v2FVarSuppRel fvSt1 (lkMkAppSpine hdE (argEs.take i.toNat))
                  (dE.instantiatePure 0 slN true) := fun S hclS hIn id hid => by
                rcases v2LkExprHasFVar_instPure slN true dE 0 hid with hd | ⟨a, ha, hai⟩
                · exact hNfPi S hclS hIn id (Or.inl hd)
                · exact hIn id ((v2LkExprHasFVar_mkAppSpine_iff hdE (argEs.take i.toNat)).mpr
                    (Or.inr ⟨a, hSlNSubTake a ha, hai⟩))
              rw [v2FVarSuppRel_noFVar hSuppD hp] at hnfD; cases hnfD)).1
          have hFvD1 : ∀ id, v2LkExprHasFVar id (dE.instantiatePure 0 slN true) →
              fvSt1 id ≠ none := by
            intro id hid
            rcases ia_hasFVar_instPure slN true 0 hid with hd | ⟨a, ha, haFv⟩
            · exact hFvPi id (Or.inl hd)
            · obtain ⟨_, _, htrFull0, _, _⟩ := hAppTy
              obtain ⟨_, _, _, _, hA0, _⟩ := trExprS_mkAppSpine_inv (hsp ▸ htrFull0)
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hSlNMem a ha)
              have h0 := v2Tc4_lookupFVar_in_store hm0 id
                (ia_hasFVar_of_trExprS (hNoArgs _ (hSlNMem _ ha)) (hA0 idx hidx) id haFv)
              cases hst0 : fvSt id with
              | none => exact absurd hst0 h0
              | some d => rw [hle01 id d hst0]; simp
          have hA1Wf : A1.LevelWF lps.length :=
            ia_trExprS_levelWF_of_compat hNoD1 hlcD1 hcpD1 hFvD1 htrD1
          have hdeqA21 := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
            (ia_vExprLevelEquiv_symm hEqA) hA1Wf hA2S
          have haA1C : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ0.toVCtx a' A1 := .defeq huALe hdeqA21 haA2
          have haA1 : env.HasType lps.length Δ0.toVCtx a' A1 :=
            v2ni_castB_to_env_isDefEq boundedHierarchy8 G hvPos hwf0 haA1C
          refine ⟨B1.inst a' 0, B2.inst a' 0,
            hInstEq ▸ trExprS_instantiate1_lam hcl htrB1 htrA haA1,
            hInstEq ▸ trExprCastB_instantiate1_lam hcl (fun h => False.elim h) hcbB1 hcbA haA1C,
            ia_vExprLevelEquiv_inst a' 0 hEqB, .appDF hpPi2 haA2,
            fun _ => ⟨uB, huBLe, hB2InstS⟩⟩

private theorem ia_ioTrue_ensurePi_prep {ro cfg rawBase extInv bud env lps v pfx0 ng0
    fvStL dynL H2 R2 A2 F2 Δ k m2 fE aE hdE argEs curE} {i j : BitVec 64}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hm2' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      H2 R2 A2 F2 Δ k m2)
    (hcp2 : v2CtxCompatCastB bud env cfg.lkenv lps v fvStL Δ)
    (hsp : .app fE aE = lkMkAppSpine hdE argEs)
    (hS6Args : ∀ a ∈ argEs, v2Sort6Bound lps v a)
    (hAppTy : ∃ e' T, TrExprS env cfg.lkenv lps Δ (.app fE aE) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
        (.app fE aE) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hiLtA : i.toNat < argEs.length)
    (hNoInst : tcNoLitProjMData
      (curE.instantiatePure 0 ((argEs.drop j.toNat).take (i.toNat - j.toNat)) true) = true)
    (hlcInst : lkExprLC
      (curE.instantiatePure 0 ((argEs.drop j.toNat).take (i.toNat - j.toNat)) true))
    (hS7C : v2Sort7OrBareSort lps v curE)
    (hSemC : ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvStL Δ0) →
      TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
        (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      let sl := (argEs.drop j.toNat).take (i.toNat - j.toNat)
      ∃ r' r2, TrExprS env cfg.lkenv lps Δ0 (curE.instantiatePure 0 sl true) r' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
          (curE.instantiatePure 0 sl true) r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r2 ∧
        ((∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx r2 (.sort u))) :
    let sl := (argEs.drop j.toNat).take (i.toNat - j.toNat)
    ∃ p0' r' uI,
      TrExprS env cfg.lkenv lps Δ (lkMkAppSpine hdE (argEs.take i.toNat)) p0' ∧
      (∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE) ∧
      v2Sort7Type lps v (curE.instantiatePure 0 sl true) ∧
      TrExprS env cfg.lkenv lps Δ (curE.instantiatePure 0 sl true) r' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        Δ (curE.instantiatePure 0 sl true) r' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx r' (.sort uI) := by
  intro sl
  have hSlMem : ∀ a ∈ sl, a ∈ argEs := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  have ⟨hwfC, _⟩ := ia_wf_parts hm2'
  obtain ⟨eFull', TFull, htrFull, hcbFull, hTFull⟩ := hAppTy
  have hSplitApp : lkMkAppSpine (lkMkAppSpine hdE (argEs.take (i.toNat + 1)))
      (argEs.drop (i.toNat + 1)) = .app fE aE := by
    rw [← UnivTcWhnfDeepWpBase.lkMkAppSpine_append, List.take_append_drop, ← hsp]
  rw [← hSplitApp] at htrFull hcbFull
  obtain ⟨p1', argVs1, hlen1, htrP1, _, rfl⟩ := trExprS_mkAppSpine_inv htrFull
  obtain ⟨p1c, argVc1, hlenc1, hcbP1, _, hEq1⟩ := v2Tc4_trExprCastB_mkAppSpine_inv hcbFull
  obtain ⟨rfl, rfl⟩ := v2Tc4_apps_inj_len (hlen1.trans hlenc1.symm) hEq1
  obtain ⟨_, hp1T⟩ := hasTypeCastB_apps_head hmE hTFull
  rw [ia_take_snoc argEs hiLtA, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at htrP1 hcbP1
  simp only [lkMkAppSpine] at htrP1 hcbP1
  cases htrP1 with
  | @app _ _ _ p0' a0' htrP0 _ =>
    cases hcbP1 with
    | app hcbP0 _ =>
      obtain ⟨A0, B0, hp0T, _⟩ := hmE.metaCast.app_inv hp1T
      obtain ⟨r', r2, htrR, hcbR, hveqv, hp0R2, hGood⟩ :=
        hSemC Δ p0' (.forallE A0 B0) hwfC (fun _ => hcp2) htrP0 hcbP0 hp0T
      have hNotSortInst : ∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE := fun uE hEq => by
        rw [hEq] at htrR; cases htrR with
        | sort _ =>
          cases r2 with
          | sort w0 => exact v2ni_pi_sort_disj boundedHierarchy8 G hvPos hwfC hp0T hp0R2
          | _ => exact False.elim hveqv
      have hS7Inst : v2Sort7Type lps v (curE.instantiatePure 0 sl true) :=
        v2Sort7Type_instPure sl true (fun a ha => hS6Args a (hSlMem a ha)) 0
          (hS7C.resolve_right fun ⟨u, hu⟩ =>
            hNotSortInst u (by rw [hu]; unfold LkExpr.instantiatePure; split <;> rfl))
      obtain ⟨uI, _, hr2S⟩ := hGood hNotSortInst
      have hr'Wf : r'.LevelWF lps.length := by
        refine ia_trExprS_levelWF (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h)
          (fun id v0 _ hlu => ?_) (by simpa [lkExprLC] using hlcInst) hNoInst
          (by cases Δ; exact htrR)
        have hne := v2Tc4_lookupFVar_in_store hm2' id (by rw [VLCtx.lookupFVar, hlu]; simp)
        cases hfv : fvStL id with
        | none => exact absurd hfv hne
        | some d =>
          have hc := hcp2.1 id d v0 hfv (by rw [VLCtx.lookupFVar, hlu])
          cases d with
          | cdecl _ =>
            obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
          | ldecl _ _ =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
      have hdeqR2R := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
        (ia_vExprLevelEquiv_symm hveqv) hr'Wf hr2S
      exact ⟨p0', r', uI, htrP0, hNotSortInst, hS7Inst, htrR, hcbR,
        IsDefEqCastB.trans (.symm hdeqR2R) hdeqR2R⟩

private theorem ia_ioTrue_loop {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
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
    {fvSt dyn H R A F Δ k e fE aE data nargs capB hdE ptrs argEs m0 Q} (hk : k ≤ fl)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m0)
    (hCp0 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hd0 : data = 0#64 → nargs = 0#64 ∧ ptrs = [] ∧ argEs = [])
    (hnLe : nargs.toNat ≤ 0x01000000) (hplen : ptrs.length = nargs.toNat)
    (halen : argEs.length = ptrs.length) (hsp : .app fE aE = lkMkAppSpine hdE argEs)
    (htok : BufTok A data capB ptrs)
    (he0 : LiveExprIn H e (.app fE aE)) (hRe0 : RcReachMs cfg.R_env R H e)
    (hptrs0 : ∀ p ∈ ptrs, ∃ a0E, LiveExprIn H p a0E ∧ RcReachMs cfg.R_env R H p)
    (hNoArgs : ∀ a ∈ argEs, tcNoLitProjMData a = true)
    (hlcArgs : ∀ a ∈ argEs, lkExprLC a)
    (hS6Args : ∀ a ∈ argEs, v2Sort6Bound lps v a)
    (hAppTy : ∃ e' T, TrExprS env cfg.lkenv lps Δ (.app fE aE) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
        (.app fE aE) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' true (.app fE aE) tyE) →
      Q (ok, r, err, ()) m') :
    ∀ (rem : Nat) {i j fType : BitVec 64} {curE : LkExpr} {fvStL dynL HL mL},
      i.toNat + rem = nargs.toNat → j.toNat ≤ i.toNat →
      v2SemCallStep cfg Δ fvSt fvStL dyn dynL R H HL →
      v2FvStSort7 lps v fvStL →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
        HL (rcAdd1 R fType) (bufA A data capB) (bufF data capB ptrs F) Δ k mL →
      LiveExprIn HL fType curE →
      LkExprListLiveBvr HL argEs ptrs →
      tcNoLitProjMData curE = true →
      curE.structLooseBVarRange ≤ i.toNat - j.toNat →
      v2Sort7OrBareSort lps v curE →
      (v2Sort6Bound lps v (lkMkAppSpine hdE (argEs.take i.toNat)) → v2Sort7Type lps v curE) →
      v2FVarSuppRel fvStL (lkMkAppSpine hdE (argEs.take i.toNat)) curE →
      (∀ id, v2LkExprHasFVar id curE → fvStL id ≠ none) →
      (∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
        CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
        (lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
          v2CtxCompatCastB bud env cfg.lkenv lps v fvStL Δ0) →
        TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
          (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' T0 →
        let sl := (argEs.drop j.toNat).take (i.toNat - j.toNat)
        ∃ r' r2, TrExprS env cfg.lkenv lps Δ0 (curE.instantiatePure 0 sl true) r' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
            (curE.instantiatePure 0 sl true) r' ∧
          vExprLevelEquiv r' r2 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e0' r2 ∧
          ((∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE) →
            ∃ u : VLevel, u.eval v ≤ 8 ∧
              HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ0.toVCtx r2 (.sort u))) →
      leanTcInferAppLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
        cfg.rt cfg.tc e data nargs Q (rem + 1) i j fType mL := by
  intro rem; induction rem with
  | zero =>
    intro i j fType curE fvStL dynL HL mL hsum hji hstL hFvL hmL hftL hBvrL hNoC hRangeC
      hS7C hS6C hNfC _ hSemC
    exact ia_ioTrue_base (extInv := extInv) hM0 hClean extMono extFramed hm0 hd0 hnLe hplen halen
      hsp htok hNoArgs hlcArgs hS6Args hQ hsum hji hstL hFvL hmL hftL hBvrL hNoC hRangeC
      hS7C hS6C hNfC hSemC
  | succ rem ihRem =>
    intro i j fType curE fvStL dynL HL mL hsum hji hstL hFvL hmL hftL hBvrL hNoC hRangeC
      hS7C hS6C hNfC hFvC hSemC
    dsimp only [leanTcInferAppLoop]
    have hiLt : i.toNat < nargs.toNat := by omega
    rw [show i.ult nargs = true from (bv64_ult_iff i nargs).mpr hiLt]; simp only [↓reduceIte]
    have hiLtA : i.toNat < argEs.length := by omega
    have hi1ToNat : (i + 1#64).toNat = i.toNat + 1 := bv64_add_toNat i 1#64 (by simp; omega)
    let sl := (argEs.drop j.toNat).take (i.toNat - j.toNat)
    have hSlMem : ∀ a ∈ sl, a ∈ argEs := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
    have hSlLen : sl.length = i.toNat - j.toNat := by simp [sl]; omega
    have hStepBody : ∀ {nm dE bE bi fvSt1 dyn1 H1 m1} (piPtr : BitVec 64) (jNext : BitVec 64),
        jNext.toNat ≤ i.toNat →
        v2SemCallStep cfg Δ fvSt fvSt1 dyn dyn1 R H H1 →
        v2FvStSort7 lps v fvSt1 →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
          H1 (rcAdd1 R piPtr) (bufA A data capB) (bufF data capB ptrs F) Δ k m1 →
        LiveExprIn H1 piPtr (.forallE nm dE bE bi) →
        LkExprListLiveBvr H1 argEs ptrs →
        tcNoLitProjMData (.forallE nm dE bE bi) = true →
        (LkExpr.forallE nm dE bE bi).structLooseBVarRange ≤ i.toNat - jNext.toNat →
        v2Sort7Type lps v (.forallE nm dE bE bi) →
        v2FVarSuppRel fvSt1 (lkMkAppSpine hdE (argEs.take i.toNat)) (.forallE nm dE bE bi) →
        (∀ id, v2LkExprHasFVar id (.forallE nm dE bE bi) → fvSt1 id ≠ none) →
        (∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
          (lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
            v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ0) →
          TrExprS env cfg.lkenv lps Δ0 (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
            (lkMkAppSpine hdE (argEs.take i.toNat)) e0' →
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e0' T0 →
          let slN := (argEs.drop jNext.toNat).take (i.toNat - jNext.toNat)
          ∃ A1 B1 A2 B2 uPi,
            TrExprS env cfg.lkenv lps Δ0
              ((LkExpr.forallE nm dE bE bi).instantiatePure 0 slN true) (.forallE A1 B1) ∧
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
              ((LkExpr.forallE nm dE bE bi).instantiatePure 0 slN true) (.forallE A1 B1) ∧
            vExprLevelEquiv A1 A2 ∧ vExprLevelEquiv B1 B2 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx e0' (.forallE A2 B2) ∧
            uPi.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx (.forallE A2 B2) (.sort uPi)) →
        cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) piPtr 2#32 (fun b =>
          cInc (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) b
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt piPtr
              (leanTcInferAppLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                cfg.rt cfg.tc e data nargs Q (rem + 1) (i + 1#64) jNext b))) m1 := by
      intro nm dE bE bi fvSt1 dyn1 H1 m1 piPtr jNext hjN hst1 hFv1 hm1 hpiL hBvr1 hNoPi hRngPi
        hS7Pi hNfPi hFvPi hSemPi
      dsimp only [cGet, cInc, cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 hpiL reach_add1_root
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, nm, dE, bE, bi, rfl⟩))))))))))))
          fun bP _ _ _ _ _ _ _ _ _ _ _ _ hF2 _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hbL := hF2 nm dE bE bi rfl rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_inc_ok hm1 extMono (liveExprIn_liveObjAtH hbL) fun H2 m2 hext2 hm2 hD2 => ?_)
      have hm2' := hm2 hD2
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R piPtr bP ▸ hm2') extMono extFramed
          fun _ H3 m3 hst3 hm3 hD3 => ?_)
      have hst13 : MsStep cfg.R_env R H1 H3 :=
        msStep_trans (v2Sem_to_noDangling hm1)
          (fun q hq => ia_live_full hm1 q (by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
          (msStep_of_heapExt hext2) (msStep_drop_add1 hst3)
      have hbL3 : LiveExprIn H3 bP bE :=
        liveExprIn_mono_on hst3 (heapClosed_reach H2 _) reach_add1_root
          (liveExprIn_mono hext2.1 hbL)
      have hBvr3 : LkExprListLiveBvr H3 argEs ptrs := by
        have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm0) (ia_live_full hm0)
        have hst03 := msStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst1.2.2.1 hst13
        exact ia_listLiveBvr_mono_on hst13 (heapClosed_reach H1 _) hBvr1 fun p hp => by
          obtain ⟨_, _, hRp0⟩ := hptrs0 p hp
          exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
            hst1.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRp0
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoPi
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hRngPi
      exact ihRem (by omega) (by rw [hi1ToNat]; omega)
        (v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst1
          (callStep_of_msStep hst13)) hFv1 (hm3 hD3) hbL3 hBvr3 hNoPi.2 (by rw [hi1ToNat]; omega)
        (v2Sort7OrBareSort_of_sort7 hS7Pi.2) (fun _ => hS7Pi.2)
        (fun S hclS hIn id hid => by
          refine hNfPi S hclS (fun j hj => hIn j ?_) id (Or.inr hid)
          rw [hi1ToNat, ia_take_snoc argEs hiLtA, UnivTcWhnfDeepWpBase.lkMkAppSpine_append]
          exact (v2LkExprHasFVar_mkAppSpine_iff _ _).mpr (Or.inl hj))
        (fun id hid => hFvPi id (Or.inr hid))
        (ia_ioTrue_stepSem G hmE hConst hvPos hcl hm0 hsp hNoArgs hlcArgs hAppTy
          hiLtA hi1ToNat hjN hst1.1 hNoPi.1 hRngPi.1 hNfPi hFvPi hSemPi)
    dsimp only [cTag]
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL hftL
        fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨nm, dE, bE, bi, rfl⟩ := h7 ht7
      refine hStepBody fType j (by omega) hstL hFvL hmL hftL hBvrL hNoC hRangeC
        (hS7C.resolve_right fun ⟨_, hEq⟩ => by cases hEq) hNfC hFvC
        fun Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0 => ?_
      obtain ⟨r', r2, htrR, hcbR, hveqv, heR2, hGood⟩ := hSemC Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0
      have hInstF : (LkExpr.forallE nm dE bE bi).instantiatePure 0 sl true =
          .forallE nm (dE.instantiatePure 0 sl true) (bE.instantiatePure 1 sl true) bi := by
        cases sl <;> simp [LkExpr.instantiatePure, lkExpr_instantiatePure_nil]
      rw [hInstF] at htrR hcbR
      cases htrR with
      | @forallE _ _ _ _ _ A1 B1 htrD htrB =>
        cases hcbR with
        | forallE hcbD hcbB =>
          cases r2 with
          | forallE A2 B2 =>
            obtain ⟨uPi, huPiLe, hPi2S⟩ := hGood (fun uE h => by rw [hInstF] at h; cases h)
            exact ⟨A1, B1, A2, B2, uPi, hInstF.symm ▸ .forallE htrD htrB,
              hInstF.symm ▸ .forallE hcbD hcbB, hveqv.1, hveqv.2, heR2, huPiLe, hPi2S⟩
          | _ => exact False.elim hveqv
    · rw [ite_eq_right ht7]
      have hsubEq : (i - j).toNat = i.toNat - j.toNat := bv64_sub_toNat i j hji
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_instRev_buf_ok hmL extMono extFramed (fun h => (hd0 h).2.1) (by omega) hM0 hftL hBvrL
          (by omega) fun instRaw H1 m1 hst1 hm1 hInstL hD1 => ?_)
      dsimp only; have hm1' := hm1 hD1
      have hst01 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hstL
        (callStep_of_msStep (msStep_drop_add1 hst1))
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm1'
        (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 => by
          dsimp only [cDec, cCall0]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
            (v2Sem_dec_ok (extInv := extInv) hm2 extMono extFramed fun _ H3 m3 hst3 hm3 hD3 => ?_)
          have hm3' := hm3 hD3
          refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3')
            (v2Sem_u64VecFree_ok htok hm3' extFramed fun m4 hm4 hD4 => ?_)
          have hst13 := msStep_trans (v2Sem_to_noDangling hm1')
            (fun q hq => ia_live_full hm1' q (by
              unfold rcSupp rcFull at hq ⊢; split <;> (unfold rcAdd1; repeat (split <;> omega))))
            (msStep_of_heapExt hext2) hst3
          exact hQ false 0#64 ec fvStL dyn2 H3 m4
            ⟨hst01.1, hst01.2.1,
             msStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst01.2.2.1 hst13,
             hdy2.1.trans hst01.2.2.2.1, hdy2.2.1.trans hst01.2.2.2.2.1,
             hdy2.2.2.2.1.trans hst01.2.2.2.2.2.1, hdy2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.1,
             hdy2.2.2.2.2.2.1.trans hst01.2.2.2.2.2.2.2⟩ hFvL (hm4 hD4) fun h => by cases h)
        (fun hiNe hm1Ok => ?_)
      have hInstL1 := hInstL hiNe
      rw [hsubEq] at hInstL1
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1Ok)
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R fType instRaw ▸ hm1Ok) extMono extFramed
          fun _ H2 m2 hst2 hm2 hD2 => ?_)
      have hm2' := hm2 hD2
      have hst02 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst01
        (callStep_of_msStep (msStep_drop_add1 hst2))
      have hInstL2 : LiveExprIn H2 instRaw (curE.instantiatePure 0 sl true) :=
        liveExprIn_mono_on hst2 (heapClosed_reach H1 _) reach_add1_root hInstL1
      have hNoInst : tcNoLitProjMData (curE.instantiatePure 0 sl true) = true :=
        v2Tc4_noLitProjMData_instPure sl true (fun a ha => hNoArgs a (hSlMem a ha)) curE 0 hNoC
      have hlcInst : lkExprLC (curE.instantiatePure 0 sl true) := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := sl) (rev := true)
          (fun a ha => hlcArgs a (hSlMem a ha)) (e := curE) (off := 0) (by omega)
        unfold lkExprLC; omega
      have ⟨hwfC, _⟩ := ia_wf_parts hm2'
      have hcp2 := v2CtxCompatCastB_of_callStep hst02 hCp0
      obtain ⟨p0', r', uI, htrP0, hNotSortInst, hS7Inst, htrR, hcbR, hr'S⟩ :=
        ia_ioTrue_ensurePi_prep G hmE hConst hvPos hm2' hcp2 hsp hS6Args hAppTy hiLtA
          hNoInst hlcInst hS7C hSemC
      have he2 : LiveExprIn H2 e (.app fE aE) :=
        liveExprIn_mono_on hst02.2.2.1 (heapClosed_reach H _) hRe0 he0
      have hRe2 : RcReachMs cfg.R_env (rcAdd1 R instRaw) H2 e := by
        have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm0) (ia_live_full hm0)
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
          hst02.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRe0)
      dsimp only [inferEnsurePiCall, cCall1]
      have hEpMem : lk_tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k 4 0) (by simp [kBudget]) hEpMem
        (v2Rank_lkEnsurePiCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
          extMono extFramed ih hk hm2' hFvL hcp2 hS7Inst hInstL2 reach_add1_root
          (liveExprIn_liveObjAtH he2) (Or.inr hRe2) hlcInst hNoInst htrR hcbR hr'S
          fun rawPi fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hpi => ?_)
      dsimp only
      have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst02
        (callStep_drop_add1 hst3)
      refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm3
        (fun ec H4 m4 dyn4 hst4 hdy4 hm4 => by
          dsimp only [cDec, cCall0]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
            (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hm5' := hm5 hD5
          refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5')
            (v2Sem_u64VecFree_ok htok hm5' extFramed fun m6 hm6 hD6 => ?_)
          have hst35 := msStep_trans (v2Sem_to_noDangling hm3)
            (fun q hq => ia_live_full hm3 q (by
              unfold rcSupp rcFull at hq ⊢; split <;> unfold rcAdd1 <;> omega))
            (msStep_drop_add1 hst4) hst5
          exact hQ false 0#64 ec fvSt3 dyn4 H5 m6
            ⟨hst03.1, hst03.2.1,
             msStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst03.2.2.1 hst35,
             hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
             hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
             hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩ hFv3 (hm6 hD6) fun h => by cases h)
        (fun hpiNe hm3Ok => ?_)
      obtain ⟨nm, dE, bE, bi, hpiL3, hPiRel⟩ := hpi hpiNe
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3Ok)
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R instRaw rawPi ▸ hm3Ok) extMono extFramed
          fun _ H4 m4 hst4 hm4 hD4 => ?_)
      have hm4' := hm4 hD4
      have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ia_live_full hm0) hst03
        (callStep_of_msStep (msStep_drop_add1 hst4))
      have hpiL4 : LiveExprIn H4 rawPi (.forallE nm dE bE bi) :=
        liveExprIn_mono_on hst4 (heapClosed_reach H3 _) reach_add1_root hpiL3
      have hBvr4 : LkExprListLiveBvr H4 argEs ptrs := by
        have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm0) (ia_live_full hm0)
        have hstL4 := msStep_trans (v2Sem_to_noDangling hmL)
          (fun q hq => ia_live_full hmL q (by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
          (msStep_drop_add1 hst1)
          (msStep_trans (v2Sem_to_noDangling hm1Ok)
            (fun q hq => ia_live_full hm1Ok q (by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; repeat (split <;> omega)))
            (msStep_drop_add1 hst2)
            (msStep_trans (v2Sem_to_noDangling hm2')
              (fun q hq => ia_live_full hm2' q (by
                unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
              (msStep_drop_add1 hst3.2.2.1) (msStep_drop_add1 hst4)))
        exact ia_listLiveBvr_mono_on hstL4 (heapClosed_reach HL _) hBvrL fun p hp => by
          obtain ⟨_, _, hRp0⟩ := hptrs0 p hp
          exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
            hstL.2.2.1 (fun _ h => TwoZoneReach.root h) _ hRp0
      have hSlSubTake : ∀ a ∈ sl, a ∈ argEs.take i.toNat := fun a ha => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [sl, List.getElem_take, List.getElem_drop]
        rw [List.mem_iff_getElem]
        refine ⟨j.toNat + idx, by simp [sl] at hidx ⊢; omega, ?_⟩
        simp
      have hSuppInst : v2FVarSuppRel fvStL (lkMkAppSpine hdE (argEs.take i.toNat))
          (curE.instantiatePure 0 sl true) := fun S hclS hIn id hid => by
        rcases v2LkExprHasFVar_instPure sl true curE 0 hid with hc | ⟨a, ha, hai⟩
        · exact hNfC S hclS hIn id hc
        · exact hIn id ((v2LkExprHasFVar_mkAppSpine_iff hdE (argEs.take i.toNat)).mpr
            (Or.inr ⟨a, hSlSubTake a ha, hai⟩))
      have hNfPi : v2FVarSuppRel fvSt3 (lkMkAppSpine hdE (argEs.take i.toNat))
          (.forallE nm dE bE bi) :=
        v2FVarSuppRel_trans (v2FVarSuppRel_mono_fvSt hst3.1 hSuppInst) hPiRel.2.2.1
      have hFvInst : ∀ id, v2LkExprHasFVar id (curE.instantiatePure 0 sl true) →
          fvStL id ≠ none := by
        intro id hid
        rcases ia_hasFVar_instPure sl true 0 hid with hC | ⟨a, ha, haFv⟩
        · exact hFvC id hC
        · have hInT : a ∈ argEs.take i.toNat := hSlSubTake a ha
          obtain ⟨_, _, _, _, hA, _⟩ := trExprS_mkAppSpine_inv htrP0
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hInT
          exact v2Tc4_lookupFVar_in_store hm2' id
            (ia_hasFVar_of_trExprS (hNoArgs _ (hSlMem _ ha))
              (hA idx (by simp at hidx ⊢; omega)) id haFv)
      have hFvPi : ∀ id, v2LkExprHasFVar id (.forallE nm dE bE bi) → fvSt3 id ≠ none := by
        intro id hid
        have hcp3 := v2CtxCompatCastB_of_callStep hst03 hCp0
        obtain ⟨pi', htrPi', _, _⟩ :=
          hPiRel.2.2.2.2.2.2 Δ r' (.sort uI) hwfC (fun _ => hcp3) htrR hcbR hr'S
        exact v2Tc4_lookupFVar_in_store hm3Ok id (ia_hasFVar_of_trExprS hPiRel.1 htrPi' id hid)
      refine hStepBody rawPi i (by omega) hst04 hFv3 hm4' hpiL4 hBvr4 hPiRel.1
        (by rw [Nat.sub_self]; exact Nat.le_of_eq hPiRel.2.1)
        (hPiRel.2.2.2.2.1 (fun _ => hFv3) hS7Inst) hNfPi hFvPi
        fun Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0 => ?_
      have hcpL : lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) = false →
          v2CtxCompatCastB bud env cfg.lkenv lps v fvStL Δ0 := fun hnf =>
        v2CtxCompatCastB_of_storeLe hst3.1 (hcp0 hnf)
      obtain ⟨r0', r20, htrR0, hcbR0, hveqv0, heR20, hGood0⟩ :=
        hSemC Δ0 e0' T0 hwf0 hcpL htr0 hcb0 hT0
      have hNotS0 : ∀ uE, curE.instantiatePure 0 sl true ≠ .sort uE := hNotSortInst
      obtain ⟨u0, hu0Le, hr20S⟩ := hGood0 hNotS0
      have hcpInst : lkExprNoFVar (curE.instantiatePure 0 sl true) = false →
          v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δ0 := fun hnfI => hcp0 (by
        cases hp : lkExprNoFVar (lkMkAppSpine hdE (argEs.take i.toNat)) with
        | false => rfl | true => rw [v2FVarSuppRel_noFVar hSuppInst hp] at hnfI; cases hnfI)
      have hr0Wf : r0'.LevelWF lps.length :=
        ia_trExprS_levelWF_of_compat hNoInst hlcInst
          (fun hnfI => sfCtxCompatCastB_of_storeLe hst3.1 (hcpInst hnfI).1) hFvInst htrR0
      have hdeq0 := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
        (ia_vExprLevelEquiv_symm hveqv0) hr0Wf hr20S
      have hr0S := IsDefEqCastB.trans (.symm hdeq0) hdeq0
      obtain ⟨pi0', htrPi0, hcbPi0, hdeqPi0⟩ :=
        hPiRel.2.2.2.2.2.2 Δ0 r0' (.sort u0) hwf0 hcpInst htrR0 hcbR0 hr0S
      have hPiS0 := IsDefEqCastB.trans (.symm hdeqPi0) hdeqPi0
      have hePi0 := IsDefEqCastB.defeq hu0Le (.trans hdeq0 hdeqPi0) heR20
      dsimp only; rw [Nat.sub_self, List.take_zero, lkExpr_instantiatePure_nil]
      cases htrPi0 with
      | @forallE _ _ _ _ _ A1 B1 htrD htrB =>
        cases hcbPi0 with
        | forallE hcbD hcbB =>
          exact ⟨A1, B1, A1, B1, u0, .forallE htrD htrB, .forallE hcbD hcbB,
            vExprLevelEquiv_refl _, vExprLevelEquiv_refl _, hePi0, hu0Le, hPiS0⟩

public section

/-- Rank 5 (`kBudget 0 k 5 0`): `lean__tc_infer_app` directly over `v2TcSemInvB` (both `io = false`
and `io = true`)! -/
theorem v2Rank_inferApp {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hM0 : cfg.M = 0) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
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
    {fvSt dyn H R A F Δ k e io fE aE m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v (.app fE aE))
    (he : LiveExprIn H e (.app fE aE)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.app fE aE)) (hNo : tcNoLitProjMData (.app fE aE) = true)
    (hIo0 : io = false → v2Sort6Bound lps v (.app fE aE) ∧ dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.app fE aE) ∧
      ∀ id, v2LkExprHasFVar id (.app fE aE) → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → ∃ e' T, TrExprS env cfg.lkenv lps Δ (.app fE aE) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ
        (.app fE aE) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.app fE aE) tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_infer_app" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_inferRem_intro hFn ?_
  change leanTcInferAppSpec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
    (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False)
  cases io
  · obtain ⟨hS6, hLpNe, hLvlB, hFvIn⟩ := hIo0 rfl
    exact ia_ioFalse G hmE hUses hNoSh hLkNi hvPos hcl hClean hAccel hUnfold extMono extFramed ih
      hk hm hFv7 hCp hS6 he hRe hlc hNo hLpNe hLvlB hFvIn hQ
  · dsimp only [leanTcInferAppSpec]; rw [ite_eq_right (by decide : ¬ true = false)]
    refine v2_collectAppArgs hClean hm he hRe
      (fun m1 hm1 => by
        rw [ite_eq_left rfl]
        refine v2_mTcFailOom (extInv := extInv) hClean extMono hm1
          fun ec H2 m2 dyn2 hext2 hdy2 hm2 => ?_
        dsimp only [cCall0]
        refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
          (v2Sem_u64VecFree_ok (A := A) (F := F) (data := 0#64) (capB := 0) (ptrs := [])
            (fun h => absurd rfl h) (by simp only [bufA, bufF, ↓reduceIte]; exact hm2)
            extFramed fun m3 hm3 hD3 => ?_)
        exact hQ false 0#64 ec fvSt dyn2 H2 m3
          ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext2,
           hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ hFv7 (hm3 hD3)
          fun h => by cases h)
      (fun data nargs capB hd hdE ptrs argEs m1 hd0 hnLe hplen halen hsp htok hhdL hRhd
        hliveBvr hptrs hm1 => ?_)
    have hhdNe : hd ≠ 0#64 := liveExprIn_ne_zero hhdL
    rw [ite_eq_right hhdNe]
    have ⟨hNoHd, hNoArgs⟩ := (v2Tc4_noLitProjMData_mkAppSpine_iff hdE argEs).mp (hsp ▸ hNo)
    have ⟨hlcHd, hlcArgsI⟩ := lkExprLC_mkAppSpine_inv (hsp ▸ hlc)
    have hlcArgs : ∀ a ∈ argEs, lkExprLC a := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha; exact hlcArgsI i hi
    have ⟨hS7Hd, hS6Args⟩ := (v2Sort7Type_mkAppSpine_iff hdE argEs).mp (hsp ▸ hS7)
    obtain ⟨eFull', TFull, htrFull, hcbFull, hTFull⟩ := hIo1 rfl
    obtain ⟨hd', argVs0, hlen0, htrHd, _, rfl⟩ := trExprS_mkAppSpine_inv (hsp ▸ htrFull)
    obtain ⟨hdc, argVc0, hlenc0, hcbHd, _, hEq0⟩ := v2Tc4_trExprCastB_mkAppSpine_inv (hsp ▸ hcbFull)
    obtain ⟨rfl, rfl⟩ := v2Tc4_apps_inj_len (hlen0.trans hlenc0.symm) hEq0
    obtain ⟨Thd, hHdT⟩ := hasTypeCastB_apps_head hmE hTFull
    have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 0 0) (by simp [kBudget]) hInfMem
      (ih.1 hk hm1 hFv7 hCp hhdL hRhd hlcHd hNoHd (fun h => by cases h)
        (fun _ => ⟨v2Sort7OrBareSort_of_sort7 hS7Hd, Or.inl ⟨hd', Thd, htrHd, hcbHd, hHdT⟩⟩)
        fun okF fType errF fvSt1 dyn1 H1 m2 hst1 hFv1 hm2 hokF => ?_)
    dsimp only
    cases okF
    · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm2
      dsimp only [cCall0]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_free" t2 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_u64VecFree_ok htok hm2 extFramed fun m3 hm3 hD3 => ?_)
      exact hQ false 0#64 errF fvSt1 dyn1 H1 m3 hst1 hFv1 (hm3 hD3) fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm2
      obtain ⟨_, _, _, curE, hftL, hRelHd⟩ := hokF rfl
      have hBvr1 : LkExprListLiveBvr H1 argEs ptrs :=
        ia_listLiveBvr_mono_on hst1.2.2.1 (heapClosed_reach H _) hliveBvr fun p hp =>
          let ⟨_, _, hRp⟩ := hptrs p hp; hRp
      have hFvHd : ∀ id, v2LkExprHasFVar id curE → fvSt1 id ≠ none := fun id hid => by
        have ⟨hwfC, _⟩ := ia_wf_parts hm2
        have hcp1 := v2CtxCompatCastB_of_callStep hst1 hCp
        obtain ⟨r', _, htrR, _, _, _, _⟩ :=
          hRelHd.2.2.2.2.2.2 rfl Δ hd' Thd hwfC (fun _ => hcp1) htrHd hcbHd hHdT
        exact v2Tc4_lookupFVar_in_store hm2 id (ia_hasFVar_of_trExprS hRelHd.1 htrR id hid)
      refine ⟨nargs.toNat + 1, ia_ioTrue_loop G hmE hConst hLkNi hNoSh hM0 hvPos hcl hClean
        hAccel hUnfold extMono extFramed ih hk hm hCp hd0 hnLe hplen halen hsp htok he hRe hptrs
        hNoArgs hlcArgs hS6Args (hIo1 rfl) hQ nargs.toNat (i := 0#64) (j := 0#64)
        (by simp) (by simp) hst1 hFv1 hm2 hftL hBvr1 hRelHd.1
        (by simpa [lkExprLC] using hRelHd.2.1) hRelHd.2.2.1.1
        (by simpa [lkMkAppSpine] using hRelHd.2.2.1.2)
        (by simpa [lkMkAppSpine] using hRelHd.2.2.2.1) hFvHd
        fun Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0 => ?_⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, lkMkAppSpine, Nat.sub_zero,
        lkExpr_instantiatePure_nil] at hcp0 htr0 hcb0 ⊢
      exact hRelHd.2.2.2.2.2.2 rfl Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0

end

#assert_std3 v2Rank_inferApp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferApp
