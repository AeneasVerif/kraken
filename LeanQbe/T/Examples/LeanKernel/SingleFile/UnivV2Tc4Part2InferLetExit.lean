/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18g: `lean__tc_infer_let` (`v2Rank_inferLet`)
(`SingleFile/UnivV2Tc4Part2InferLet`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Rank_inferLet`** (`kBudget 0 k 5 0`) for BOTH `io = false` (full dependent checking via
`ih.1`, `v2Rank_lkEnsureSortCore`, `ih.1`, `v2Rank_lkIsDefEq`) and `io = true` (`TrExprCastB.letE`
peeling!), using `v2_inferLctxSave`, `v2Sem_instRev_objVec_ok`, `v2Sem_lctxMkLdeclFresh_ok`,
`v2_inferObjVecPush`, `v2Sem_cheapBeta_ok`, `v2Tc4_inferRel_of_cheapBeta`, abstract `hMkPi`
(`remDead = 1#32` → `lkMkPiLetPure` via `lkLctxMkBindingFold_eq_mkPiLetPure`),
`v2Sem_lctxValidateFvars_ok`, `v2Sem_objVecFree_ok`, and `v2_inferLctxRestore`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetExit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpBase (rcAddList)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivAlgLctxWpBind (LkBindingDecl lkLctxMkBindingFold lkLctxMkBindingFold_eq_mkPiLetPure)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs ObjVecTok)
open UnivTcInferCoreWpDefs (lkMkPiLetPure)
open UnivTcInferCoreWpBase2 (vLCtxOfBinders vLCtxAnonOfBinders vLCtxToVCtx_ofBinders
  trExprS_instantiateRev_fvars lkExpr_instantiatePure_bvr_le lkExpr_abstractPure_bvr_le)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiateRev_fvars)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData v2TcLkEnvNonIndBound8)
open Core.ProofsCoreAlgExprHelpers (lkExprCheapBetaReduce)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Lctx1
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta
open UnivV2Tc4Part2InferLetMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLetExit leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objVecFree :
    Extern.mk "lk_tc_obj_vec_free" t3 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkPi :
    Extern.mk "lk_lctx_mk_pi" inferT5i [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_validateFvars :
    Extern.mk "lk_lctx_validate_fvars" t3 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_instRev :
    Extern.mk "lk_expr_instantiate_rev" t4 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cheapBeta :
    Extern.mk "lk_expr_cheap_beta_reduce" t2 [i64] ∈ lkTcFullRecMod.externs := by mext

private abbrev LetBItem := LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool

private theorem lkExprHasFVar_to_v2 (id : LkName) :
    ∀ (e : LkExpr), lkExprHasFVar id e → v2LkExprHasFVar id e
  | .bvar _, h | .sort _, h | .const _ _, h | .mvar _, h | .lit _, h => False.elim h
  | .fvar _, h => h
  | .app f a, h => h.imp (lkExprHasFVar_to_v2 id f) (lkExprHasFVar_to_v2 id a)
  | .lam _ d b _, h | .forallE _ d b _, h =>
      h.imp (lkExprHasFVar_to_v2 id d) (lkExprHasFVar_to_v2 id b)
  | .letE _ t v b _, h => by
      rcases h with h1 | h2 | h3
      · exact Or.inl (lkExprHasFVar_to_v2 id t h1)
      · exact Or.inr (Or.inl (lkExprHasFVar_to_v2 id v h2))
      · exact Or.inr (Or.inr (lkExprHasFVar_to_v2 id b h3))
  | .mdata _ e, h | .proj _ _ e, h => lkExprHasFVar_to_v2 id e h

private theorem rcAdd1_swap (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext q; unfold rcAdd1; by_cases h1 : q = a <;> by_cases h2 : q = b <;>
    simp [h1, h2] <;> omega

private theorem rcAddList_snoc (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (x : BitVec 64) :
    rcAdd1 (rcAddList R ps) x = rcAddList R (ps ++ [x]) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, rcAddList]; rw [← ih, rcAdd1_swap]

private theorem rcAddList_add1_comm (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (x : BitVec 64) :
    rcAddList (rcAdd1 R x) ps = rcAdd1 (rcAddList R ps) x := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [rcAddList]; rw [ih, rcAdd1_swap]

private theorem rcAdd1_le (R : BitVec 64 → Nat) (x q : BitVec 64) : R q ≤ rcAdd1 R x q := by
  unfold rcAdd1; split <;> omega

private theorem rcAddList_le (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (q : BitVec 64) :
    R q ≤ rcAddList R ps q := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [rcAddList, rcAdd1]; split <;> omega

private theorem ilet_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; have := rcAdd1_le R x q; omega

private theorem ilet_supp_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)} {q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAddList R ps)) q := by
  unfold rcSupp rcFull at h ⊢; have := rcAddList_le R ps q; omega

private theorem msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => ilet_supp_add1 hq)

private theorem msStep_drop_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)}
    {H0 H1 : LkHeapMap} (h : MsStep R_env (rcAddList R ps) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => ilet_supp_list hq)

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x y : BitVec 64}
    (h : RcReachMs R_env R H y) : RcReachMs R_env (rcAdd1 R x) H y :=
  heapReach_mono_root (fun _ hq => ilet_supp_add1 hq) _ h

public theorem v2Ilet_liveName_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem ilet_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem ilet_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

private theorem ilet_hasLooseBVar_eqv : ∀ {e1 e2 : LkExpr} (k : Nat),
    lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
    e1.hasLooseBVar k = e2.hasLooseBVar k := by
  intro e1; induction e1 with
  | bvar i1 =>
    intro e2 k _ _ he; cases e2 with
    | bvar i2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he; rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 k _ _ he; cases e2 with
    | fvar _ => rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 k _ _ he; cases e2 with
    | mvar _ => rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 k _ _ he; cases e2 with
    | sort _ => rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 k _ _ he; cases e2 with
    | const _ _ => rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 k _ _ he; cases e2 with
    | lit _ => rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app f1 a1 ihf iha =>
    intro e2 k h1 h2 he; cases e2 with
    | app f2 a2 =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      simp only [LkExpr.hasLooseBVar, ihf k h1.1 h2.1 he.1, iha k h1.2 h2.2 he.2]
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ d1 b1 _ ihd ihb =>
    intro e2 k h1 h2 he; cases e2 with
    | lam _ d2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      simp only [LkExpr.hasLooseBVar, ihd k h1.1 h2.1 he.1, ihb (k + 1) h1.2 h2.2 he.2]
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ d1 b1 _ ihd ihb =>
    intro e2 k h1 h2 he; cases e2 with
    | forallE _ d2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      simp only [LkExpr.hasLooseBVar, ihd k h1.1 h2.1 he.1, ihb (k + 1) h1.2 h2.2 he.2]
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ t1 v1 b1 _ iht ihv ihb =>
    intro e2 k h1 h2 he; cases e2 with
    | letE _ t2 v2 b2 _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      simp only [LkExpr.hasLooseBVar, iht k h1.1.1 h2.1.1 he.1.1.2,
        ihv k h1.1.2 h2.1.2 he.1.2, ihb (k + 1) h1.2 h2.2 he.2]
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ _ => intro _ _ h1; simp [lkExprNoMData] at h1
  | proj _ _ c1 ih =>
    intro e2 k h1 h2 he; cases e2 with
    | proj _ _ c2 =>
      simp only [lkExprNoMData] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      simp only [LkExpr.hasLooseBVar, ih k h1 h2 he.2]
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

private theorem ilet_lowerLooseBVarsPure_eqv : ∀ {e1 e2 : LkExpr} (s d : Nat),
    lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
    (e1.lowerLooseBVarsPure s d).eqv (e2.lowerLooseBVarsPure s d) = true := by
  intro e1; induction e1 with
  | bvar i1 =>
    intro e2 s d _ _ he; cases e2 with
    | bvar i2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he
      exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 s d _ _ he; cases e2 with
    | fvar _ => by_cases hsd : d = 0 ∨ s < d <;> simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 s d _ _ he; cases e2 with
    | mvar _ => by_cases hsd : d = 0 ∨ s < d <;> simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 s d _ _ he; cases e2 with
    | sort _ => by_cases hsd : d = 0 ∨ s < d <;> simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 s d _ _ he; cases e2 with
    | const _ _ => by_cases hsd : d = 0 ∨ s < d <;> simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 s d _ _ he; cases e2 with
    | lit _ => by_cases hsd : d = 0 ∨ s < d <;> simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app f1 a1 ihf iha =>
    intro e2 s d h1 h2 he; cases e2 with
    | app f2 a2 =>
      by_cases hsd : d = 0 ∨ s < d
      · simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
      · simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
        simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
        simp only [LkExpr.lowerLooseBVarsPure, hsd, ↓reduceIte, LkExpr.eqv, LkExpr.eqWith,
          Bool.and_eq_true]
        exact ⟨ihf s d h1.1 h2.1 he.1, iha s d h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ d1 b1 _ ihd ihb =>
    intro e2 s d h1 h2 he; cases e2 with
    | lam _ d2 b2 _ =>
      by_cases hsd : d = 0 ∨ s < d
      · simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
      · simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
        simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
          Bool.and_eq_true] at he
        simp only [LkExpr.lowerLooseBVarsPure, hsd, ↓reduceIte, LkExpr.eqv, LkExpr.eqWith,
          Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
        exact ⟨ihd s d h1.1 h2.1 he.1, ihb (s + 1) d h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ d1 b1 _ ihd ihb =>
    intro e2 s d h1 h2 he; cases e2 with
    | forallE _ d2 b2 _ =>
      by_cases hsd : d = 0 ∨ s < d
      · simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
      · simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
        simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
          Bool.and_eq_true] at he
        simp only [LkExpr.lowerLooseBVarsPure, hsd, ↓reduceIte, LkExpr.eqv, LkExpr.eqWith,
          Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
        exact ⟨ihd s d h1.1 h2.1 he.1, ihb (s + 1) d h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ t1 v1 b1 _ iht ihv ihb =>
    intro e2 s d h1 h2 he; cases e2 with
    | letE _ t2 v2 b2 _ =>
      by_cases hsd : d = 0 ∨ s < d
      · simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
      · simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
        simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
        simp only [LkExpr.lowerLooseBVarsPure, hsd, ↓reduceIte, LkExpr.eqv, LkExpr.eqWith,
          Bool.and_eq_true]
        exact ⟨⟨⟨he.1.1.1, iht s d h1.1.1 h2.1.1 he.1.1.2⟩, ihv s d h1.1.2 h2.1.2 he.1.2⟩,
          ihb (s + 1) d h1.2 h2.2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ _ => intro _ _ _ h1; simp [lkExprNoMData] at h1
  | proj _ _ c1 ih =>
    intro e2 s d h1 h2 he; cases e2 with
    | proj _ _ c2 =>
      by_cases hsd : d = 0 ∨ s < d
      · simpa [LkExpr.lowerLooseBVarsPure, hsd] using he
      · simp only [lkExprNoMData] at h1 h2
        simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
        simp only [LkExpr.lowerLooseBVarsPure, hsd, ↓reduceIte, LkExpr.eqv, LkExpr.eqWith,
          Bool.and_eq_true]
        exact ⟨he.1, ih s d h1 h2 he.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

private theorem ilet_mkPiLetPure_eqv_rel {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt3 : SfFVarStore} {io : Bool}
    {e0E curE r1E : LkExpr} {bs : List LetBItem} {decls' : List (LkName × LkExpr × LkExpr)}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hReb : e0E = v2IletRebuild bs curE) (hNd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 = bs[j].2.2.2.2.1.instantiatePure 0 ((bs.map fun x =>
        LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1)
    (hStore3 : ∀ b ∈ bs, fvSt3 b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hNoC : tcNoLitProjMData curE = true) (hBvrC : curE.structLooseBVarRange ≤ bs.length)
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt3 S ∧
      (∀ id, v2LkExprHasFVar id (v2IletRebuild bs curE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels3 : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env lkenv lps v fvSt3 false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt3 ttE (.sort uE) ∧
        v2SemInferRel bud env lkenv lps v fvSt3 false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env lkenv lps v fvSt3 vtE bs[j].2.2.2.1)
    (hRelR1 : v2SemInferRel bud env lkenv lps v fvSt3 io
      (curE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E)
    (hdl' : decls'.length = bs.length)
    (hdm' : ∀ (j : Nat) (hj : j < bs.length),
      (decls'[j]'(hdl'.symm ▸ hj)).2.1 = bs[j].2.2.2.1 ∧
      (decls'[j]'(hdl'.symm ▸ hj)).2.2 = bs[j].2.2.2.2.2.1) :
    v2SemInferRel bud env lkenv lps v fvSt3 io e0E
      (lkMkPiLetPure r1E ((bs.map Prod.fst).map LkExpr.fvar) decls'
        (r1E.abstractPure 0 ((bs.map Prod.fst).map LkExpr.fvar))) := by
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by
    simp [fvs, fids, List.map_map, Function.comp_def]
  have hRelCanon := hReb ▸ v2Ilet_mkPiLetPure_sound G hcl hvPos hLkNi hNd
    (fun b hb => hReb ▸ hFresh b hb) hTyInst hValInst hDomBvr hDomNo hDomS7 hStore3
    hNoC hBvrC hSuppB hDomRels3 hRelR1
  let decls0 := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
  have hEqvMk : ∀ (d1 d2 : List (LkName × LkExpr × LkExpr)) (acc : LkExpr)
      (hlen : d1.length = d2.length),
      (∀ d ∈ d1, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true) →
      (∀ d ∈ d2, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true) →
      tcNoLitProjMData acc = true →
      (∀ (j : Nat) (hj : j < d1.length),
        d1[j].2.1 = (d2[j]'(hlen ▸ hj)).2.1 ∧ d1[j].2.2 = (d2[j]'(hlen ▸ hj)).2.2) →
      (lkMkPiLetPure r1E fvs d1 acc).eqv (lkMkPiLetPure r1E fvs d2 acc) = true := by
    intro d1; induction d1 with
    | nil => intro d2 acc hlen _ _ _ _; cases d2 with
      | nil => exact Core.ProofsTwoZone.lkExpr_eqWith_refl false _ | cons _ _ => simp at hlen
    | cons x1 r1 ihE =>
      intro d2 acc hlen hno1 hno2 hnoA hmatch; cases d2 with
      | nil => simp at hlen
      | cons x2 r2 =>
        have hx := hmatch 0 (by simp)
        have hrLen : r1.length = r2.length := by simp at hlen; exact hlen
        have hno1R : ∀ d ∈ r1, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true :=
          fun d hd => hno1 d (List.mem_cons_of_mem _ hd)
        have hno2R : ∀ d ∈ r2, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true :=
          fun d hd => hno2 d (List.mem_cons_of_mem _ hd)
        have hEqvR := ihE r2 acc hrLen hno1R hno2R hnoA
          (fun j hj => hmatch (j + 1) (by simp; omega))
        have hNm1 := v2Tc4_noMData_of_noLitProjMData (v2Ilet_mkPiLetPure_noLitProj r1E fvs r1 acc
          hno1R hnoA)
        have hNm2 := v2Tc4_noMData_of_noLitProjMData (v2Ilet_mkPiLetPure_noLitProj r1E fvs r2 acc
          hno2R hnoA)
        have hLbEq := ilet_hasLooseBVar_eqv 0 hNm1 hNm2 hEqvR
        simp only [lkMkPiLetPure, hrLen, hLbEq]
        split
        · simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true]
          exact ⟨⟨⟨⟨rfl, by simp⟩, hx.1 ▸ Core.ProofsTwoZone.lkExpr_eqWith_refl false _⟩,
            hx.2 ▸ Core.ProofsTwoZone.lkExpr_eqWith_refl false _⟩, hEqvR⟩
        · exact ilet_lowerLooseBVarsPure_eqv 1 1 hNm1 hNm2 hEqvR
  have hNoD0 : ∀ d ∈ decls0, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true :=
    fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomNo b hb
  have hNoD'List : ∀ d ∈ decls', tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true :=
    fun d hd => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      have hm := hdm' j (by omega); rw [hm.1, hm.2]; exact hDomNo _ (List.getElem_mem (by omega))
  have hEqvRes := hEqvMk decls0 decls' (r1E.abstractPure 0 fvs)
    (by simp [decls0, hdl']) hNoD0 hNoD'List
    (v2Tc4_noLitProjMData_abstractPure fvs _ 0 hRelR1.1)
    (fun j hj => by
      have hjB : j < bs.length := by simpa [decls0] using hj
      have hm := hdm' j hjB
      simpa [decls0] using ⟨hm.1.symm, hm.2.symm⟩)
  have hNoD' : tcNoLitProjMData (lkMkPiLetPure r1E fvs decls' (r1E.abstractPure 0 fvs)) = true :=
    v2Ilet_mkPiLetPure_noLitProj r1E fvs decls' _ hNoD'List
      (v2Tc4_noLitProjMData_abstractPure fvs _ 0 hRelR1.1)
  have hLcD' : lkExprLC (lkMkPiLetPure r1E fvs decls' (r1E.abstractPure 0 fvs)) := by
    have h1 := v2Ilet_mkPiLetPure_bvr_le r1E fvs decls' (r1E.abstractPure 0 fvs)
      (by simp [fvs, fids, hdl'])
      (fun d hd => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        have hjB : j < bs.length := by omega
        have hm := hdm' j hjB; rw [hm.1, hm.2, hTyInst j hjB, hValInst j hjB, ← hfvsEq]
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
          (e := bs[j].2.2.1) (off := 0) (by simp [fvs, fids]; have := (hDomBvr j hjB).1; omega)
        have h1 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
          (e := bs[j].2.2.2.2.1) (off := 0) (by simp [fvs, fids]; have := (hDomBvr j hjB).2; omega)
        exact ⟨Nat.eq_zero_of_le_zero h0, Nat.eq_zero_of_le_zero h1⟩)
      (by
        have hA := lkExpr_abstractPure_bvr_le (fvs := fvs) (e := r1E) (off := 0)
          (by simpa [lkExprLC] using hRelR1.2.1)
        simpa using hA)
    simp only [fvs, fids, List.length_map, hdl', Nat.sub_self] at h1
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h1
  rw [← hfvsEq] at hRelCanon
  have hNm0 := v2Tc4_noMData_of_noLitProjMData hRelCanon.1
  have hNm' := v2Tc4_noMData_of_noLitProjMData hNoD'
  refine ⟨hNoD', hLcD',
    ⟨(v2Sort7OrBareSort_eqv_iff hNm0 hNm' hEqvRes).mp hRelCanon.2.2.1.1,
     fun h6 => (v2Sort7Type_eqv_iff hNm0 hNm' hEqvRes).mp (hRelCanon.2.2.1.2 h6)⟩,
    v2FVarSuppRel_eqv_r hNm0 hNm' hEqvRes hRelCanon.2.2.2.1,
    fun hio1 uE hEq => ?_, fun hio0 => ?_, fun hio1 => ?_⟩
  · have h0 := hRelCanon.2.2.2.2.1 hio1 uE hEq
    rw [h0] at hEqvRes
    cases hD' : lkMkPiLetPure r1E fvs decls' (r1E.abstractPure 0 fvs) with
    | sort u2 =>
      rw [hD'] at hEqvRes; simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at hEqvRes
      exact congrArg LkExpr.sort hEqvRes.symm
    | _ => rw [hD'] at hEqvRes; simp [LkExpr.eqv, LkExpr.eqWith] at hEqvRes
  · obtain ⟨hS7, hEx, hExD, hAll⟩ := hRelCanon.2.2.2.2.2.1 hio0
    exact ⟨(v2Sort7Type_eqv_iff hNm0 hNm' hEqvRes).mp hS7, hEx, hExD,
      fun Δa ea' hwfA hcpA htrA =>
        let ⟨hcbA, r', u, htrR, hcbR, huWf, huLe, hea, hrS⟩ := hAll Δa ea' hwfA hcpA htrA
        ⟨hcbA, r', u, UnivTcCicEnvWpBase.trExprS_of_eqv hEqvRes htrR,
          v2TrCastB_of_eqv hEqvRes hcbR, huWf, huLe, hea, hrS⟩⟩
  · intro Δa ea' Ta hwfA hcpA htrA hcbA hTa
    obtain ⟨r', r2, htrR, hcbR, hveqv, hea, hGood⟩ :=
      hRelCanon.2.2.2.2.2.2 hio1 Δa ea' Ta hwfA hcpA htrA hcbA hTa
    refine ⟨r', r2, UnivTcCicEnvWpBase.trExprS_of_eqv hEqvRes htrR,
      v2TrCastB_of_eqv hEqvRes hcbR, hveqv, hea, fun hns => hGood fun uE hEq => ?_⟩
    rw [hEq] at hEqvRes
    cases hD' : lkMkPiLetPure r1E fvs decls' (r1E.abstractPure 0 fvs) with
    | sort u2 => exact hns u2 hD'
    | _ => rw [hD'] at hEqvRes; simp [LkExpr.eqv, LkExpr.eqWith] at hEqvRes

public theorem v2Ilet_trExprS_eq_trCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprS env lkenv lps Δ e e1 →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e2 →
      e1 = e2 := by
  intro Δ e e1 e2 h1 h2
  induction h1 generalizing e2 with
  | bvar hl1 => cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 => cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 => cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 => cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ihf iha => cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 => have hty := iht ht2; subst hty; rw [ihb hb2]
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 => have hty := iht ht2; subst hty; rw [ihb hb2]
  | letE _ _ _ _ _ iht ihv ihb =>
    cases h2 with
    | letE ht2 hv2 _ _ _ hb2 =>
      have hty := iht ht2; have hval := ihv hv2; subst hty; subst hval; exact ihb hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata hm2 => exact ih hm2
  | proj _ _ hPr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)

/-! ## 1. Error Cleanup & Exit-Branch Helpers -/

public theorem v2Ilet_clean_err {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0} {Γext : Env}
    {fvSt0 dyn0 H0 H1 R0 A0 F0 Δ0 k m0 m1 fvSt' dyn' H' m' fd' fs' fc' capB' ptrs' A' F' Δ' ec}
    {Q : Post tExpE}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt1 dyn1 H2 R2 Δ1 k1 m2},
      SfFVarStore.Le fvSt0 fvSt1 →
      (∀ id d, fvSt1 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H2 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H2 (rcAdd1 R2 dyn0.head) A0 F0 Δ1 k1 m2 →
      ∃ R3, (cell64 (cfg.tc + 8#64) dyn1.head ⋆ cell64 (cfg.tc + 16#64) dyn1.numIdx ⋆ R3) m2 ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R3) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1
            { dyn1 with head := dyn0.head, numIdx := dyn0.numIdx }
            H2 (rcAdd1 R2 dyn1.head) A0 F0 Δ0 k1 m'')
    (htok' : ObjVecTok A0 F0 fd' fs' fc' capB' ptrs' A' F')
    (hle' : SfFVarStore.Le fvSt0 fvSt')
    (hdisj' : ∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hst0' : MsStep cfg.R_env R0 H0 H')
    (hst1' : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H')
    (hlp' : dyn'.lpP = dyn0.lpP) (hrec' : dyn'.recD = dyn0.recD)
    (hmax' : dyn'.maxRecD = dyn0.maxRecD) (hfv' : v2FvStSort7 lps v fvSt')
    (hm' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAddList (rcAdd1 R0 dyn0.head) ptrs') A' F' Δ' k m')
    (hQ : ∀ ok r err fvSt1 dyn1 H2 m2,
      v2SemCallStep cfg Δ0 fvSt0 fvSt1 dyn0 dyn1 R0 H0 H2 →
      v2FvStSort7 lps v fvSt1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H2 (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m2 →
      (ok = true → False) → Q (ok, r, err, ()) m2) :
    cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
      (cfg.rt, fd', fs', ())
      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
        dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')) m' := by
  dsimp only [cCall0]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
    hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
    (v2Sem_objVecFree_ok htok' hm' extMono extFramed fun H2 m2 hst2 hm2 hD2 => ?_)
  have hm2' := hm2 hD2
  have hst12 : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H2 :=
    (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1' hst2).anti
      (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull rcAdd1 at hq ⊢
        by_cases h : q = dyn0.head <;> simp [h] at hq ⊢ <;> omega)
  refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm2'
    (hSave hle' hdisj' hst12 hm2') fun H3 m3 hst3 hm3 => ?_
  have hst03 : MsStep cfg.R_env R0 H0 H3 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0'
      (msStep_trans (v2Sem_to_noDangling hm')
        (fun q hq => ilet_live_full hm' q (ilet_supp_list (ilet_supp_add1 hq)))
        (msStep_drop_add1 hst2) hst3)
  exact hQ false 0#64 ec fvSt' { dyn' with head := dyn0.head, numIdx := dyn0.numIdx } H3 m3
    ⟨hle', hdisj', hst03, rfl, rfl, hlp', hrec', hmax'⟩ hfv' hm3 fun h => by cases h

private theorem ilet_exit_mkPi_ok {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0} {Γext : Env}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 dyn0 H0 H1 R0 A0 F0 Δ0 k io e0E m0 m1} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn0.head) A0 F0 Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
            H' (rcAdd1 R' dyn'.head) A0 F0 Δ0 k' m'')
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
      Q (ok, r, err, ()) m')
    {ptrs : List (BitVec 64)} {fvSt3 dyn3 H5 AL FL Δcur m5 bRaw r0 r1Raw res fd fs fc capB}
    {resE : LkExpr}
    (htok : ObjVecTok A0 F0 fd fs fc capB ptrs AL FL)
    (hLe03 : SfFVarStore.Le fvSt0 fvSt3)
    (hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hst05 : MsStep cfg.R_env R0 H0 H5)
    (hst15 : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H5)
    (hLp3 : dyn3.lpP = dyn0.lpP) (hRec3 : dyn3.recD = dyn0.recD)
    (hMax3 : dyn3.maxRecD = dyn0.maxRecD) (hFv3 : v2FvStSort7 lps v fvSt3)
    (hm5' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3 H5
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) bRaw) r0) r1Raw) res)
      AL FL Δcur k m5)
    (hresL5 : LiveExprIn H5 res resE)
    (hRelLet : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io e0E resE) :
    cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1Raw
      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, fd, fs, ())
            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx (fun m'' => Q (true, res, 0#32, ()) m''))))) m5 := by
  let R_base := rcAdd1 R0 dyn0.head
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
    (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ r1Raw res ▸ hm5') extMono extFramed
      fun _ H6 m6 hst6 hm6 hD6 => ?_)
  have hm6' := hm6 hD6
  have hresL6 := liveExprIn_mono_on hst6 (heapClosed_reach H5 _) reach_add1_root hresL5
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6')
    (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ r0 res ▸ hm6') extMono extFramed
      fun _ H7 m7 hst7 hm7 hD7 => ?_)
  have hm7' := hm7 hD7
  have hresL7 := liveExprIn_mono_on hst7 (heapClosed_reach H6 _) reach_add1_root hresL6
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7')
    (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ bRaw res ▸ hm7') extMono extFramed
      fun _ H8 m8 hst8 hm8 hD8 => ?_)
  have hm8' := hm8 hD8
  have hresL8 := liveExprIn_mono_on hst8 (heapClosed_reach H7 _) reach_add1_root hresL7
  have hm8R : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
      H8 (rcAddList (rcAdd1 R_base res) ptrs) AL FL Δcur k m8 := by
    rwa [rcAddList_add1_comm]
  dsimp only [cCall0]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
    hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm8R)
    (v2Sem_objVecFree_ok htok hm8R extMono extFramed fun H9 m9 hst9 hm9 hD9 => ?_)
  have hm9' := hm9 hD9
  have hresL9 := liveExprIn_mono_on hst9 (heapClosed_reach H8 _) reach_add1_root hresL8
  have hm9Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
      H9 (rcAdd1 (rcAdd1 R0 res) dyn0.head) A0 F0 Δcur k m9 := by
    rwa [rcAdd1_swap]
  have hst59 : MsStep cfg.R_env R_base H5 H9 :=
    msStep_trans (v2Sem_to_noDangling hm5')
      (fun q hq => ilet_live_full hm5' q
        (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))))
      (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6))))
      (msStep_trans (v2Sem_to_noDangling hm6')
        (fun q hq => ilet_live_full hm6' q
          (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq)))))
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst7)))
        (msStep_trans (v2Sem_to_noDangling hm7')
          (fun q hq => ilet_live_full hm7' q
            (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
          (msStep_drop_list (msStep_drop_add1 hst8)) (msStep_drop_add1 hst9)))
  have hst19 : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H9 :=
    (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15 hst59).anti
      (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull rcAdd1 at hq ⊢
        by_cases h : q = dyn0.head <;> simp [h] at hq ⊢ <;> omega)
  refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm9Swap
    (hSave hLe03 hDisj03 hst19 hm9Swap) fun H10 m10 hst10 hm10 => ?_
  have hresL10 := liveExprIn_mono_on hst10 (heapClosed_reach H9 _) reach_add1_root hresL9
  have hst010 : MsStep cfg.R_env R0 H0 H10 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05
      (msStep_trans (v2Sem_to_noDangling hm5')
        (fun q hq => ilet_live_full hm5' q
          (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list
            (ilet_supp_add1 hq)))))))
        (msStep_drop_add1 hst59) (msStep_drop_add1 hst10))
  exact hQ true res 0#32 fvSt3 { dyn3 with head := dyn0.head, numIdx := dyn0.numIdx } H10 m10
    ⟨hLe03, hDisj03, hst010, rfl, rfl, hLp3, hRec3, hMax3⟩ hFv3 hm10 fun _ => ⟨_, hresL10, hRelLet⟩

private theorem ilet_exit_mkPi {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hMkPi : ∀ {fvSt1 : SfFVarStore} {dyn1 : SfTcDyn} {H1 : LkHeapMap} {R1 : BitVec 64 → Nat}
      {A_b A1 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F_b F1 : Mem 64 → Prop} {Δ1 : VLCtx} {k1 : Nat}
      {d1 s1 c1 : BitVec 64} {cB1 : Nat} {ps1 : List (BitVec 64)} {fids1 : List LkName}
      {bp1 : BitVec 64} {bE1 : LkExpr} {remD : BitVec 32} {m1 : Mem 64} {Q1 : Post [i64]},
      ObjVecTok A_b F_b d1 s1 c1 cB1 ps1 A1 F1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H1 R1 A1 F1 Δ1 k1 m1 →
      LiveExprIn H1 bp1 bE1 → ∀ (hPlen : ps1.length = fids1.length),
      (∀ (i : Nat) (hi : i < ps1.length),
        LiveExprIn H1 ps1[i] (.fvar (fids1[i]'(hPlen ▸ hi))) ∧ RcReachMs cfg.R_env R1 H1 ps1[i]) →
      (∀ (i : Nat) (hi : i < fids1.length), ∃ vd, (some fids1[i], vd) ∈ Δ1.entries) →
      (∀ r H' m', MsStep cfg.R_env R1 H1 H' →
        ((r = 0#64 ∧
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H' R1 A1 F1 Δ1 k1
              m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (hds : ds.length = fids1.length),
           (∀ (i : Nat) (hi : i < fids1.length),
             match fvSt1 fids1[i], ds[i]'(hds.symm ▸ hi) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r
             (lkLctxMkBindingFold false (decide (remD ≠ 0#32)) (fids1.map LkExpr.fvar) ds
               (bE1.abstractPure 0 (fids1.map LkExpr.fvar))) ∧
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
             H' (rcAdd1 R1 r) A1 F1 Δ1 k1 m')) → Q1 (r, ()) m') →
      Γext "lk_lctx_mk_pi" inferT5i [i64]
        (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn0.head) A0 F0 Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
            H' (rcAdd1 R' dyn'.head) A0 F0 Δ0 k' m'')
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
      Q (ok, r, err, ()) m')
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    {curE r1E : LkExpr} {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvSt3 : SfFVarStore} {dyn3 : SfTcDyn} {H4 : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {m4 : Mem 64}
    {bRaw r0 r1Raw fd fs fc : BitVec 64} {capB : Nat}
    (hReb : e0E = v2IletRebuild bs curE)
    (hVlen : bsV.length = bs.length)
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hNotΔ0 : ∀ b ∈ bs, Δ0.lookupFVar b.1 = none)
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 = bs[j].2.2.2.2.1.instantiatePure 0
        ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1)
    (hStore3 : ∀ b ∈ bs, fvSt3 b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hDomRels3 : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env cfg.lkenv lps v fvSt3 false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt3 ttE (.sort uE) ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt3 false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env cfg.lkenv lps v fvSt3 vtE bs[j].2.2.2.1)
    (htok : ObjVecTok A0 F0 fd fs fc capB ptrs AL FL) (hPlen : ptrs.length = bs.length)
    (hPtrs4 : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn H4 ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
      RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) bRaw) r0) r1Raw) H4 ptrs[j])
    (hLe03 : SfFVarStore.Le fvSt0 fvSt3)
    (hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hst04 : MsStep cfg.R_env R0 H0 H4)
    (hst14 : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H4)
    (hLp3 : dyn3.lpP = dyn0.lpP) (hRec3 : dyn3.recD = dyn0.recD)
    (hMax3 : dyn3.maxRecD = dyn0.maxRecD) (hFv3 : v2FvStSort7 lps v fvSt3)
    (hm4Ok : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3 H4
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) bRaw) r0) r1Raw) AL FL
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m4)
    (hr1L4 : LiveExprIn H4 r1Raw r1E) (hNoC : tcNoLitProjMData curE = true)
    (hBvrC : curE.structLooseBVarRange ≤ bs.length)
    (hRelR1 : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io
      (curE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E) :
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3 (cfg.rt, d, s,
        ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx (fun m'' => Q res m'')) m'
    inferLctxMkPi (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc fs fd r1Raw 1#32
      (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1Raw
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
            (clean fd fs (false, 0#64, ec, ())))))
      (fun res => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1Raw
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
            (clean fd fs (true, res, 0#32, ()))))) m4 := by
  intro clean
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by simp [fvs, fids, List.map_map,
    Function.comp_def]
  have hDec3Err : ∀ {H' m' dyn' ec},
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn'
        H' (rcAdd1 (rcAdd1 (rcAdd1 R_cur bRaw) r0) r1Raw) AL FL Δcur k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1Raw
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
            (clean fd fs (false, 0#64, ec, ())))) m' := by
    intro H' m' dyn' ec hst0' hst1' hlp' hrec' hmax' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
    have hma' := hma hDa
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma')
      (v2Sem_dec_ok (extInv := extInv) hma' extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
    have hmb' := hmb hDb
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hmb')
      (v2Sem_dec_ok (extInv := extInv) hmb' extMono extFramed fun _ Hc mc hstc hmc hDc => ?_)
    have hst'c : MsStep cfg.R_env R_base H' Hc :=
      msStep_trans (v2Sem_to_noDangling hm')
        (fun q hq => ilet_live_full hm' q (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1
          (ilet_supp_list hq)))))
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hsta)))
        (msStep_trans (v2Sem_to_noDangling hma')
          (fun q hq => ilet_live_full hma' q (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
          (msStep_drop_list (msStep_drop_add1 hstb)) (msStep_drop_list hstc))
    exact v2Ilet_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok hLe03
      hDisj03
      (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0' (msStep_drop_add1 hst'c))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1' hst'c)
      hlp' hrec' hmax' hFv3 (hmc hDc) fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
        hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
  have hMemΔ4 : ∀ (j : Nat) (hj : j < fids.length), ∃ vd, (some fids[j], vd) ∈ Δcur.entries :=
    fun j hj => by
      have hjB : j < bs.length := by simpa [fids] using hj
      have h1 := hVfst j hjB
      simpa [Δcur, fids, ← h1] using v2_bs_mem_Δ (bsV := bsV) (Δ0 := Δ0) j (by omega)
  dsimp only [inferLctxMkPi, cCall1]
  refine cCall_fullRec_ext (ex := Extern.mk "lk_lctx_mk_pi" inferT5i [i64]) mext_mkPi
    (hMkPi htok hm4Ok hr1L4 (by simp [fids, hPlen])
      (fun j hj => by simpa [fids] using hPtrs4 j hj) hMemΔ4
      fun res H5 m5 hst5 hres => ?_)
  have hst05 : MsStep cfg.R_env R0 H0 H5 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst04
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1
        hst5)))))
  have hst15 : MsStep cfg.R_env R_base H1 H5 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst14
      (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst5))))
  rcases hres with ⟨rfl, hm5'⟩ | ⟨hresNe, ds, hdsLen, hdsMatch, hresL5, hm5'⟩
  · rw [ite_eq_left rfl]
    have hPtrs5 : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H5 p eE := fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨_, liveExprIn_mono_on hst5 (heapClosed_reach H4 _) (hPtrs4 j hj).2 (hPtrs4 j hj).1⟩
    refine v2_cCall_clean (ex := Extern.mk "lk_lctx_validate_fvars" t3 [i32])
      hClean mext_validateFvars (by decide) (by decide) (v2Sem_to_roDisj hm5')
      (v2Sem_lctxValidateFvars_ok htok hm5' hPtrs5 fun okV _ => ?_)
    dsimp only
    by_cases hok0 : okV = 0#32
    · rw [ite_eq_left hok0]
      have hr1L5 := liveExprIn_mono_on hst5 (heapClosed_reach H4 _) reach_add1_root hr1L4
      exact v2_mTcFail (extInv := extInv) hClean extMono hm5' (by decide)
        (liveExprIn_liveObjAtH hr1L5) (Or.inl rfl) (Or.inl rfl)
        fun ec H6 m6 dyn6 hext6 hdy6 hm6 =>
          hDec3Err
            (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05 (msStep_of_heapExt
              hext6))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15 (msStep_of_heapExt
              hext6))
            (hdy6.2.2.2.1.trans hLp3) (hdy6.2.2.2.2.1.trans hRec3) (hdy6.2.2.2.2.2.1.trans hMax3)
              hm6
    · rw [ite_eq_right hok0]
      exact v2_mTcFailOom (extInv := extInv) hClean extMono hm5'
        fun ec H6 m6 dyn6 hext6 hdy6 hm6 =>
          hDec3Err
            (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05 (msStep_of_heapExt
              hext6))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15 (msStep_of_heapExt
              hext6))
            (hdy6.2.2.2.1.trans hLp3) (hdy6.2.2.2.2.1.trans hRec3) (hdy6.2.2.2.2.2.1.trans hMax3)
              hm6
  · rw [ite_eq_right hresNe]
    have hDsDecls : ∃ (decls' : List (LkName × LkExpr × LkExpr)),
        ds = decls'.map (fun d => LkBindingDecl.ldecl d.1 d.2.1 d.2.2) ∧
        ∃ (hdl' : decls'.length = bs.length),
        ∀ (j : Nat) (hj : j < bs.length),
          (decls'[j]'(hdl'.symm ▸ hj)).2.1 = bs[j].2.2.2.1 ∧
          (decls'[j]'(hdl'.symm ▸ hj)).2.2 = bs[j].2.2.2.2.2.1 := by
      have hEach : ∀ (j : Nat) (hj : j < ds.length),
          ∃ nm, ds[j] = .ldecl nm (bs[j]'(by simp [fids] at hdsLen; omega)).2.2.2.1
            (bs[j]'(by simp [fids] at hdsLen; omega)).2.2.2.2.2.1 := by
        intro j hj; have hjF : j < fids.length := by omega
        have hjB : j < bs.length := by simpa [fids] using hjF
        have hm := hdsMatch j hjF; have hfv := hStore3 bs[j] (List.getElem_mem hjB)
        have hEqFid : fids[j] = bs[j].1 := by simp [fids]
        rw [hEqFid, hfv] at hm
        cases hd : ds[j] with
        | cdecl _ _ _ => rw [hd] at hm; exact False.elim hm
        | ldecl nm ty' val' => rw [hd] at hm; exact ⟨nm, by rw [hm.1, hm.2]⟩
      refine ⟨List.ofFn (fun i : Fin ds.length =>
        match ds[i.1] with | .ldecl nm ty v => (nm, ty, v) | .cdecl nm ty _ => (nm, ty, ty)),
        ?_, by simp [fids] at hdsLen; simp [hdsLen], fun j hj => ?_⟩
      · apply List.ext_getElem (by simp); intro i hi1 hi2
        obtain ⟨nm, hdi⟩ := hEach i hi1; simp [hdi]
      · obtain ⟨nm, hdi⟩ := hEach j (by simp [fids] at hdsLen; omega); simp [hdi]
    obtain ⟨decls', rfl, hdl', hdm'⟩ := hDsDecls
    rw [show decide ((1#32 : BitVec 32) ≠ 0#32) = true from by decide,
      lkLctxMkBindingFold_eq_mkPiLetPure r1E] at hresL5
    have hRelLet : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io e0E
        (lkMkPiLetPure r1E (fids.map LkExpr.fvar) decls'
          (r1E.abstractPure 0 (fids.map LkExpr.fvar))) :=
      ilet_mkPiLetPure_eqv_rel G hvPos hcl hLkNi hReb hNd hFresh hTyInst hValInst hDomBvr hDomNo
        hDomS7 hStore3 hNoC hBvrC
        ⟨fun id => Δ0.lookupFVar id ≠ none,
          v2FVarSuppClosed_of_compat (ilet_wf_parts hm0).2 hDisj03,
          fun id hid => hFvIn0 id (hReb ▸ hid), fun b hb h => h (hNotΔ0 b hb)⟩
        hDomRels3 hRelR1 hdl' hdm'
    exact ilet_exit_mkPi_ok (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave hQ
      htok hLe03 hDisj03 hst05 hst15 hLp3 hRec3 hMax3 hFv3 hm5' hresL5 hRelLet

public theorem v2Ilet_exit_branch {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0} {Γext : Env} {fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hMkPi : ∀ {fvSt1 dyn1 H1 R1 A_b F_b A1 F1 Δ1 k1 d1 s1 c1 cB1 ps1} {fids1 : List LkName}
      {bp1 bE1 remD m1} {Q1 : Post [i64]},
      ObjVecTok A_b F_b d1 s1 c1 cB1 ps1 A1 F1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H1 R1 A1 F1 Δ1 k1 m1 →
      LiveExprIn H1 bp1 bE1 → ∀ (hPlen : ps1.length = fids1.length),
      (∀ (i : Nat) (hi : i < ps1.length),
        LiveExprIn H1 ps1[i] (.fvar (fids1[i]'(hPlen ▸ hi))) ∧ RcReachMs cfg.R_env R1 H1 ps1[i]) →
      (∀ (i : Nat) (hi : i < fids1.length), ∃ vd, (some fids1[i], vd) ∈ Δ1.entries) →
      (∀ r H' m', MsStep cfg.R_env R1 H1 H' →
        ((r = 0#64 ∧
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H' R1 A1 F1 Δ1 k1
              m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (hds : ds.length = fids1.length),
           (∀ (i : Nat) (hi : i < fids1.length),
             match fvSt1 fids1[i], ds[i]'(hds.symm ▸ hi) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r
             (lkLctxMkBindingFold false (decide (remD ≠ 0#32)) (fids1.map LkExpr.fvar) ds
               (bE1.abstractPure 0 (fids1.map LkExpr.fvar))) ∧
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
             H' (rcAdd1 R1 r) A1 F1 Δ1 k1 m')) → Q1 (r, ()) m') →
      Γext "lk_lctx_mk_pi" inferT5i [i64]
        (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 dyn0 H0 H1 R0 A0 F0 Δ0 k io e0E m0 m1} {Q : Post tExpE} (hk : k ≤ fl) (hM0 : cfg.M = 0)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R' dyn0.head) A0 F0 Δ' k' m' →
      ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
        ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
          m''.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
            H' (rcAdd1 R' dyn'.head) A0 F0 Δ0 k' m'')
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
      Q (ok, r, err, ()) m')
    {curE : LkExpr} {bs : List (LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool)}
    {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL dynL HL AL FL mL e fd fs fc capB}
    (hReb : e0E = v2IletRebuild bs curE)
    (hVlen : bsV.length = bs.length)
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hNotΔ0 : ∀ b ∈ bs, Δ0.lookupFVar b.1 = none)
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 = bs[j].2.2.2.2.1.instantiatePure 0
        ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvStL b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hDomRels : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvStL ttE (.sort uE) ∧
        v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env cfg.lkenv lps v fvStL vtE bs[j].2.2.2.1)
    (htok : ObjVecTok A0 F0 fd fs fc capB ptrs AL FL) (hPlen : ptrs.length = bs.length)
    (hPtrs : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn HL ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL ptrs[j])
    (hLe0 : SfFVarStore.Le fvSt0 fvStL)
    (hDisj0 : ∀ id d, fvStL id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hSt0L : MsStep cfg.R_env R0 H0 HL)
    (hSt1L : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 HL)
    (hLpL : dynL.lpP = dyn0.lpP) (hRecL : dynL.recD = dyn0.recD)
    (hMaxL : dynL.maxRecD = dyn0.maxRecD) (hFvL : v2FvStSort7 lps v fvStL)
    (hmL : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAddList (rcAdd1 R0 dyn0.head) ptrs) AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL)
    (hCpL : v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩)
    (heL : LiveExprIn HL e curE) (hBvrC : curE.structLooseBVarRange ≤ bs.length)
    (hNoC : tcNoLitProjMData curE = true) (hS7C : v2Sort7Type lps v curE)
    (hIo0C : io = false → v2Sort6Bound lps v curE ∧ dynL.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE)
    (hIo1C : io = true →
      (∃ cur' Tcur,
        TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur) ∨
      ∃ uE u', curE = .sort uE ∧ lkLevelToVLevel lps uE = some u') :
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3 (cfg.rt, d, s,
        ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx (fun m'' => Q res m'')) m'
    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_expr_instantiate_rev" t4 i64
      (cfg.rt, e, fs, fd, ()) (fun bRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc bRaw
          (fun ec => clean fd fs (false, 0#64, ec, ())) (fun body =>
            cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lean__tc_infer_type_core" t3b tExpE
              (cfg.rt, cfg.tc, body, io, ()) (fun (okR0, r0, errR0, ()) m2 =>
                if okR0 = false then
                  cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                    (clean fd fs (false, 0#64, errR0, ())) m2
                else cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                  "lk_expr_cheap_beta_reduce"
                  t2 i64 (cfg.rt, r0, ()) (fun r1Raw =>
                    mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc r1Raw
                      (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
                        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                          (clean fd fs (false, 0#64, ec, ()))))
                      (fun r1 => inferLctxMkPi (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                        cfg.rt cfg.tc fs fd r1 1#32
                        (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                              (clean fd fs (false, 0#64, ec, ())))))
                        (fun res => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r1
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt r0
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                              (clean fd fs (true, res, 0#32, ()))))))) m2))) mL := by
  intro clean
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by simp [fvs, fids, List.map_map,
    Function.comp_def]
  have hBvrFvs : LkExprListLiveBvr HL fvs ptrs :=
    v2_liveBvr_of_fvars (by simp [fids, hPlen]) fun j hj => by simpa [fids] using (hPtrs j hj).1
  have hCleanErr : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' R_cur AL FL Δcur k m' →
      clean fd fs (false, 0#64, ec, ()) m' := fun hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
        =>
    v2Ilet_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok hle' hdisj'
      hst0' hst1'
      hlp' hrec' hmax' hfv' hm' fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
        hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
    hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hmL)
    (v2Sem_instRev_objVec_ok htok hmL extMono extFramed hM0 heL hBvrFvs
      fun bRaw H2 m2 hst2 hm2 hbL hD2 => ?_)
  dsimp only; have hm2' := hm2 hD2
  have hst02 : MsStep cfg.R_env R0 H0 H2 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hSt0L
      (msStep_drop_add1 (msStep_drop_list hst2))
  have hst12 : MsStep cfg.R_env R_base H1 H2 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hSt1L (msStep_drop_list hst2)
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2'
    (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
      hCleanErr hLe0 hDisj0
        (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02 (msStep_of_heapExt
          hext3))
        (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12 (msStep_of_heapExt
          hext3))
        (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
        hFvL hm3)
    (fun hbNe hm2Ok => ?_)
  have hbL2 := hbL hbNe
  let bodyE := curE.instantiatePure 0 fvs true
  have hlcBody : lkExprLC bodyE := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
      (e := curE) (off := 0) (by simp only [fvs, fids, List.length_map, Nat.zero_add]; exact hBvrC)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoBody : tcNoLitProjMData bodyE = true :=
    v2Tc4_noLitProjMData_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) curE 0 hNoC
  have hS7Body : v2Sort7Type lps v bodyE :=
    v2Sort7Type_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS7C
  have hFvBody : ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none := by
    intro id hid
    rcases v2LkExprHasFVar_instPure fvs true curE 0 hid with ht | ⟨a, ha, hai⟩
    · have hIn0 := hFvIn0 id (hReb ▸ (v2Ilet_hasFVar_rebuild bs curE).mpr (Or.inr ht))
      refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hIn0
      subst hEq; obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have hjB : j < bs.length := by omega
      have h1 := hVfst j hjB; rw [hpeq] at h1
      exact hFresh bs[j] (List.getElem_mem hjB)
        (h1 ▸ hReb ▸ (v2Ilet_hasFVar_rebuild bs curE).mpr (Or.inr ht))
    · obtain ⟨fid, hfid, rfl⟩ := List.mem_map.mp ha
      dsimp only [v2LkExprHasFVar] at hai; subst hai
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfid
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact hVfst j hj ▸ v2_lookupFVar_ofBinders_mem (List.getElem_mem (by omega : j < bsV.length))
  have hIo0Body : io = false → v2Sort6Bound lps v bodyE ∧ dynL.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyE ∧
      ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none := fun hio0 =>
    ⟨v2Sort6Bound_instPure fvs true
       (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 (hIo0C hio0).1,
     (hIo0C hio0).2.1,
     v2LevelsBound_instPure fvs true
       (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) curE 0 (hIo0C hio0).2.2,
     hFvBody⟩
  have hIo1Body : io = true → v2Sort7OrBareSort lps v bodyE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δcur bodyE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            Δcur bodyE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δcur.toVCtx e' T) ∨
        ∃ uE u', bodyE = .sort uE ∧ lkLevelToVLevel lps uE = some u') := fun hio1 => by
    rcases hIo1C hio1 with ⟨cur', Tcur, htrCur, hcbCur, hTCur⟩ | ⟨uE, u', hEqS, hu'⟩
    · have hndV : (bsV.map Prod.fst).Nodup := by
        have : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [fids, hVlen]); intro i hi1 hi2
          simp only [List.length_map] at hi1
          simpa [fids] using hVfst i (hVlen ▸ hi1)
        rw [this]; exact hNd
      have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
        apply List.ext_getElem (by simp [fvs, fids, hVlen]); intro i hi1 hi2
        simp only [List.length_map] at hi1
        simpa [fvs, fids] using hVfst i (hVlen ▸ hi1)
      have hFreshV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 curE := fun p hp => by
        obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
        have hjB : j < bs.length := by omega
        have h1 := hVfst j hjB; rw [hpeq] at h1
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh bs[j] (List.getElem_mem hjB)
            (h1 ▸ hReb ▸ (v2Ilet_hasFVar_rebuild bs curE).mpr (Or.inr hf))
      have htrB : TrExprS env cfg.lkenv lps Δcur bodyE cur' := by
        dsimp only [bodyE]; rw [← hfvsV]
        exact trExprS_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrC) htrCur
      have hcbB : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          Δcur bodyE cur' := by
        dsimp only [bodyE]; rw [← hfvsV]
        exact trExprCastB_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrC) hcbCur
      have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries) = Δcur.toVCtx := by
        simp only [Δcur, VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append,
          vLCtxToVCtx_ofBinders]
      exact ⟨v2Sort7OrBareSort_of_sort7 hS7Body, Or.inl ⟨cur', Tcur, htrB, hcbB, hVCtxEq ▸ hTCur⟩⟩
    · have hbSort : bodyE = .sort uE := by
        dsimp only [bodyE]; rw [hEqS]; unfold LkExpr.instantiatePure; split <;> rfl
      exact ⟨Or.inr ⟨uE, hbSort⟩, Or.inr ⟨uE, u', hbSort, hu'⟩⟩
  have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
    (ih.1 hk hm2Ok hFvL hCpL hbL2 reach_add1_root hlcBody hNoBody hIo0Body hIo1Body
      fun okR0 r0 errR0 fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokR0 => ?_)
  · simp [kBudget]
  dsimp only
  have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d h => hst3.1 id d (hLe0 id d h)
  have hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
    intro id d hd hlu0
    by_cases hMemB : ∃ p ∈ bsV, p.1 = id
    · obtain ⟨p, hp, rfl⟩ := hMemB
      obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have hjB : j < bs.length := by omega
      have h1 := hVfst j hjB; rw [hpeq] at h1
      have hInL := h1 ▸ hStore bs[j] (List.getElem_mem hjB)
      have hFv3Eq := hst3.1 _ _ hInL; rw [hFv3Eq] at hd; injection hd with hEqD; subst hEqD
      exact hDisj0 p.1 _ hInL hlu0
    · exact hDisj0 id d (hst3.2.1 id d hd
        (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0
  have hst03 : MsStep cfg.R_env R0 H0 H3 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst3.2.2.1)))
  have hst13 : MsStep cfg.R_env R_base H1 H3 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12
      (msStep_drop_list (msStep_drop_add1 hst3.2.2.1))
  have hLp3 : dyn3.lpP = dyn0.lpP := hst3.2.2.2.2.2.1.trans hLpL
  have hRec3 : dyn3.recD = dyn0.recD := hst3.2.2.2.2.2.2.1.trans hRecL
  have hMax3 : dyn3.maxRecD = dyn0.maxRecD := hst3.2.2.2.2.2.2.2.trans hMaxL
  cases okR0
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm3
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
      (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
    exact hCleanErr hLe03 hDisj03
      (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst03
        (msStep_drop_add1 (msStep_drop_list hst4)))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst13 (msStep_drop_list hst4))
      hLp3 hRec3 hMax3 hFv3 (hm4 hD4)
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm3
    obtain ⟨_, _, _, r0E, hr0L, hRelR0⟩ := hokR0 rfl
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_cheap_beta_reduce" t2 [i64])
      hClean mext_cheapBeta (by decide) (by decide) (v2Sem_to_roDisj hm3)
      (v2Sem_cheapBeta_ok hm3 extMono extFramed hr0L fun r1Raw H4 m4 hst4 hm4 hr1L hD4 => ?_)
    dsimp only; have hm4' := hm4 hD4
    have hst04 : MsStep cfg.R_env R0 H0 H4 :=
      msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst03
        (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst4))))
    have hst14 : MsStep cfg.R_env R_base H1 H4 :=
      msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst13
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst4)))
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm4'
      (fun ec H5 m5 dyn5 hr0 hext5 hdy5 hm5 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
        have hma' := hma hDa
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma')
          (v2Sem_dec_ok (extInv := extInv) hma' extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
        have hst5b : MsStep cfg.R_env R_base H5 Hb :=
          msStep_trans (v2Sem_to_noDangling hm5)
            (fun q hq => ilet_live_full hm5 q (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
            (msStep_drop_list (msStep_drop_add1 hsta)) (msStep_drop_list hstb)
        have hm4z : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
            H4 (rcAdd1 (rcAdd1 R_cur bRaw) r0) AL FL Δcur k m4 := by
          simpa only [hr0, ↓reduceIte] using hm4'
        exact hCleanErr hLe03 hDisj03
          (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst04
            (msStep_trans (v2Sem_to_noDangling hm4z)
              (fun q hq => ilet_live_full hm4z q
                (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list (ilet_supp_add1 hq)))))
              (msStep_of_heapExt hext5) (msStep_drop_add1 hst5b)))
          (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst14
            (msStep_trans (v2Sem_to_noDangling hm4z)
              (fun q hq => ilet_live_full hm4z q
                (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
              (msStep_of_heapExt hext5) hst5b))
          (hdy5.2.2.2.1.trans hLp3) (hdy5.2.2.2.2.1.trans hRec3) (hdy5.2.2.2.2.2.1.trans hMax3)
          hFv3 (hmb hDb))
      (fun hr1Ne hm4Ok => ?_)
    have hr1L4 := hr1L hr1Ne
    have hRelR1 : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io bodyE (lkExprCheapBetaReduce r0E)
      := by
      by_cases hBodyS : ∃ uE, bodyE = .sort uE
      · cases io
        · have hBvrR0 : r0E.BVarRangeBounded := liveExprIn_bvarBounded hr0L
          have hWhnf := v2Tc4_cheapBeta_whnfRel (fvSt :=
            fvSt3) G hmE hcl hvPos hRelR0.1 hRelR0.2.1 hBvrR0
          obtain ⟨hS70, hEx, hExD, hAll⟩ := hRelR0.2.2.2.2.2.1 rfl
          have hS71 := hWhnf.2.2.2.2.1 (fun _ => hFv3) hS70
          refine ⟨hWhnf.1, hWhnf.2.1, ⟨v2Sort7OrBareSort_of_sort7 hS71, fun _ => hS71⟩,
            v2FVarSuppRel_trans hRelR0.2.2.2.1 hWhnf.2.2.1,
            fun h => Bool.noConfusion h,
            fun _ => ⟨hS71, hEx, hExD, fun Δa ea' hwfA hcpA htrA => ?_⟩,
            fun h => Bool.noConfusion h⟩
          obtain ⟨hcbA, r0', u, htrR0, hcbR0, huWf, huLe, hea, hr0S⟩ := hAll Δa ea' hwfA hcpA htrA
          have hcpR : lkExprNoFVar r0E = false →
              v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δa := fun hnfR => hcpA (by
            cases hE : lkExprNoFVar bodyE with
            | false => rfl | true =>
              rw [v2FVarSuppRel_noFVar hRelR0.2.2.2.1 hE] at hnfR
              cases hnfR)
          obtain ⟨r1', htrR1, hcbR1, hdeq⟩ := hWhnf.2.2.2.2.2.2 Δa r0' (.sort u) hwfA hcpR htrR0
            hcbR0 hr0S
          exact ⟨hcbA, r1', u, htrR1, hcbR1, huWf, huLe, .defeq huLe hdeq hea,
            .trans (.symm hdeq) hdeq⟩
        · obtain ⟨uE, hEqS⟩ := hBodyS
          have hr0Eq : r0E = .sort (.succ uE) := hRelR0.2.2.2.2.1 rfl uE hEqS
          rw [hr0Eq]; dsimp only [lkExprCheapBetaReduce]; exact hr0Eq ▸ hRelR0
      · have hFvR0 : ∀ id, lkExprHasFVar id r0E → fvSt3 id ≠ none := by
          intro id hid; have ⟨hwfC, _⟩ := ilet_wf_parts hm3
          have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCpL
          have htrR0Ex : ∃ r0', TrExprS env cfg.lkenv lps Δcur r0E r0' := by
            cases io
            · obtain ⟨b', htrB, _⟩ := (hRelR0.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ =>
              hCp3) hFvBody
              obtain ⟨_, r0', _, htrR0, _, _, _, _, _⟩ :=
                (hRelR0.2.2.2.2.2.1 rfl).2.2.2 Δcur b' hwfC (fun _ => hCp3) htrB
              exact ⟨r0', htrR0⟩
            · obtain ⟨_, hT1⟩ := hIo1Body rfl
              rcases hT1 with ⟨b', Tb, htrB, hcbB, hTb⟩ | ⟨uE, _, hEqS, _⟩
              · obtain ⟨r0', _, htrR0, _, _, _, _⟩ :=
                  hRelR0.2.2.2.2.2.2 rfl Δcur b' Tb hwfC (fun _ => hCp3) htrB hcbB hTb
                exact ⟨r0', htrR0⟩
              · exact absurd ⟨uE, hEqS⟩ hBodyS
          obtain ⟨r0', htrR0⟩ := htrR0Ex
          have hHas : v2LkExprHasFVar id r0E := lkExprHasFVar_to_v2 id r0E hid
          exact v2Tc4_lookupFVar_in_store hm3 id (v2TrExprS_hasFVar_lookup hRelR0.1 htrR0 id hHas)
        exact v2Tc4_inferRel_of_cheapBeta G hmE hConst hcl hvPos (fun uE h => hBodyS ⟨uE, h⟩)
          (liveExprIn_bvarBounded hr0L) hFv3 hFvR0 hRelR0
    have hstL4 : MsStep cfg.R_env R_cur HL H4 :=
      msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hst2
        (msStep_trans (v2Sem_to_noDangling hm2Ok)
          (fun q hq => ilet_live_full hm2Ok q (ilet_supp_add1 hq))
          (msStep_drop_add1 hst3.2.2.1) (msStep_drop_add1 (msStep_drop_add1 hst4)))
    have hPtrs4 : ∀ (j : Nat) (hj : j < ptrs.length),
        LiveExprIn H4 ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
        RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R_cur bRaw) r0) r1Raw) H4 ptrs[j] := fun j hj =>
          by
      have hpL := hPtrs j hj
      have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)
      exact ⟨liveExprIn_mono_on hstL4 (heapClosed_reach HL _) hpL.2 hpL.1,
        reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1
          (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
            hstL4 (fun _ h => TwoZoneReach.root h) _ hpL.2)))⟩
    exact ilet_exit_mkPi G hvPos hcl hLkNi hClean hMkPi extMono extFramed hm0 hm1 hSave hQ hFvIn0
      hReb hVlen hVfst hNd hFresh hNotΔ0 hTyInst hValInst hDomBvr hDomNo hDomS7
      (fun b hb => hst3.1 _ _ (hStore b hb))
      (fun hio0 j hj =>
        let ⟨ttE, uE, vtE, h1, h2, h3, h4⟩ := hDomRels hio0 j hj
        ⟨ttE, uE, vtE, v2SemInferRel_mono_fvSt hst3.1 h1, v2SemWhnfRel_mono_fvSt hst3.1 h2,
          v2SemInferRel_mono_fvSt hst3.1 h3, v2SemDefEqRel_mono_fvSt hst3.1 h4⟩)
      htok hPlen hPtrs4 hLe03 hDisj03 hst04 hst14 hLp3 hRec3 hMax3 hFv3 hm4Ok hr1L4
      hNoC hBvrC (by rw [← hfvsEq]; exact hRelR1)

#assert_std3 v2Ilet_liveName_liveObjAtH
#assert_std3 v2Ilet_trExprS_eq_trCastB
#assert_std3 v2Ilet_clean_err
#assert_std3 v2Ilet_exit_branch

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetExit
