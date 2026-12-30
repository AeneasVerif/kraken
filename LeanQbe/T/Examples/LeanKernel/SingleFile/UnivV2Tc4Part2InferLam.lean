/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamExit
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
# V2 TC4 Entry Discharge Part 2 — Shard 18e: `lean__tc_infer_lambda` (`v2Rank_inferLambda`)
(`SingleFile/UnivV2Tc4Part2InferLam`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Rank_inferLambda`** (`kBudget 0 k 5 0`) for BOTH `io = false` (full domain checking via
`ih.1` + `v2Rank_lkEnsureSortCore`) and `io = true` (`v2Tc4_lam_inv` peeling), using
`v2_inferLctxSave`, `v2Sem_instRev_objVec_ok`, `v2Sem_lctxMkCdeclFresh_ok`, `v2_inferObjVecPush`,
`v2Sem_cheapBeta_ok`, `v2Tc4_inferRel_of_cheapBeta`, abstract `hMkPi` (discharged in `Top.lean`
via `v2Sem_lctxMkPi_semAt_ok`), `v2Sem_lctxValidateFvars_ok`, `v2Sem_objVecFree_ok`, and
`v2_inferLctxRestore`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLam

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
open UnivAlgLctxWpBind (LkBindingDecl lkLctxMkBindingFold)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs
  ObjVecTok objVecTok_empty)
open UnivTcInferCoreWpBase2 (vLCtxOfBinders vLCtxAnonOfBinders vLCtxToVCtx_ofBinders
  trExprS_instantiateRev_fvars lkExpr_instantiatePure_bvr_le)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiateRev_fvars)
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
open UnivV2Tc4Part2InferLamExit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLam leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_ctorGet :
    Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_binderInfo :
    Extern.mk "lk_expr_binder_info" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objVecFree :
    Extern.mk "lk_tc_obj_vec_free" t3 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_instRev :
    Extern.mk "lk_expr_instantiate_rev" t4 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cheapBeta :
    Extern.mk "lk_expr_cheap_beta_reduce" t2 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkCdeclFresh :
    Extern.mk "lk_lctx_mk_cdecl_fresh" inferT5i [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkPi :
    Extern.mk "lk_lctx_mk_pi" inferT5i [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_validateFvars :
    Extern.mk "lk_lctx_validate_fvars" t3 [i32] ∈ lkTcFullRecMod.externs := by mext

private abbrev LamBItem := LkName × LkName × LkExpr × LkExpr × LkBinderInfo

private theorem ilam_trExprS_eq_trCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δx : VLCtx} {ex : LkExpr} {e1 e2 : VExpr},
      TrExprS env lkenv lps Δx ex e1 →
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δx ex e2 →
      e1 = e2 := by
  intro Δx ex e1 e2 h1 h2; induction h1 generalizing e2 with
  | bvar hl1 => cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 => cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 => cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 => cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ih1 ih2 => cases h2 with | app h2a h2b => rw [ih1 h2a, ih2 h2b]
  | lam _ _ ih1 ih2 => cases h2 with | lam h2a h2b => have h := ih1 h2a; subst h; rw [ih2 h2b]
  | forallE _ _ ih1 ih2 =>
      cases h2 with | forallE h2a h2b => have h := ih1 h2a; subst h; rw [ih2 h2b]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
      cases h2 with | letE h2a h2b _ _ _ h2c =>
        have h1' := ih1 h2a; have h2' := ih2 h2b; subst h1'; subst h2'; exact ih3 h2c
  | lit => cases h2; rfl
  | mdata _ ih1 => cases h2 with | mdata h2a => exact ih1 h2a
  | proj _ _ hPr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)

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

private theorem ilam_lookupFVar_mem (fid : LkName) :
    ∀ (es : List (Option LkName × VLocalDecl)),
      vLCtxLookupFVar es fid ≠ none → ∃ d, (some fid, d) ∈ es
  | [], h => False.elim (h rfl)
  | (none, d0) :: rest, h => by
      cases d0 with
      | vlam _ =>
        cases h2 : vLCtxLookupFVar rest fid with
        | none => simp [vLCtxLookupFVar, h2] at h
        | some _ =>
          obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid rest (by rw [h2]; simp)
          exact ⟨d, List.mem_cons_of_mem _ hd⟩
      | vlet _ _ =>
        simp only [vLCtxLookupFVar] at h
        obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid rest h
        exact ⟨d, List.mem_cons_of_mem _ hd⟩
  | (some nm, d0) :: rest, h => by
      by_cases hEq : nm = fid
      · subst hEq; exact ⟨d0, List.mem_cons_self⟩
      · have hbf : (nm == fid) = false := beq_eq_false_iff_ne.mpr hEq
        cases d0 with
        | vlam _ =>
          cases h2 : vLCtxLookupFVar rest fid with
          | none => simp [vLCtxLookupFVar, hbf, h2] at h
          | some _ =>
            obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid rest (by rw [h2]; simp)
            exact ⟨d, List.mem_cons_of_mem _ hd⟩
        | vlet _ _ =>
          simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid rest h
          exact ⟨d, List.mem_cons_of_mem _ hd⟩

private theorem rcAdd1_swap (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext q; unfold rcAdd1; by_cases h1 : q = a <;> by_cases h2 : q = b <;>
    simp [h1, h2] <;> omega

private theorem rcAddList_snoc (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (x : BitVec 64) :
    rcAdd1 (rcAddList R ps) x = rcAddList R (ps ++ [x]) := by
  induction ps with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, rcAddList]; rw [← ih, rcAdd1_swap]

private theorem rcAddList_add1_comm (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (x : BitVec 64) :
    rcAddList (rcAdd1 R x) ps = rcAdd1 (rcAddList R ps) x := by
  induction ps with
  | nil => rfl
  | cons a rest ih => simp only [rcAddList]; rw [ih, rcAdd1_swap]

private theorem rcAdd1_le (R : BitVec 64 → Nat) (x q : BitVec 64) : R q ≤ rcAdd1 R x q := by
  unfold rcAdd1; split <;> omega

private theorem rcAddList_le (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (q : BitVec 64) :
    R q ≤ rcAddList R ps q := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [rcAddList, rcAdd1]; split <;> omega

private theorem ilam_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; have := rcAdd1_le R x q; omega

private theorem ilam_supp_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)} {q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAddList R ps)) q := by
  unfold rcSupp rcFull at h ⊢; have := rcAddList_le R ps q; omega

private theorem msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun q hq => by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)

private theorem msStep_drop_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)}
    {H0 H1 : LkHeapMap} (h : MsStep R_env (rcAddList R ps) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun q hq => by
    unfold rcSupp rcFull at hq ⊢; have := rcAddList_le R ps q; omega)

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x y : BitVec 64}
    (h : RcReachMs R_env R H y) : RcReachMs R_env (rcAdd1 R x) H y :=
  heapReach_mono_root
    (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega) _ h

private theorem ilam_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem ilam_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

/-! ## 1. Error Cleanup & Exit-Branch Helpers -/

private def ilamDepth : LkExpr → Nat
  | .lam _ _ b _ => ilamDepth b + 1
  | _ => 1

private theorem ilam_afterChk_bsNext_props {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ0 : VLCtx} {io : Bool} {e0E domRaw bodyRaw : LkExpr}
    {bn fid : LkName} {bi : LkBinderInfo} {d' : VExpr} {uD : VLevel}
    {bs : List LamBItem} {bsV : List (LkName × VLocalDecl)}
    {fvStL fvSt3 : SfFVarStore}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hVlen : bsV.length = bs.length)
    (hReb : e0E = v2IlamRebuild bs (.lam bn domRaw bodyRaw bi))
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hNotΔ0 : ∀ b ∈ bs, Δ0.lookupFVar b.1 = none)
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 =
        bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1))
    (hDomRels : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE uE, v2SemInferRel bud env lkenv lps v fvStL false bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvStL dtE (.sort uE))
    (hBvrDom : domRaw.structLooseBVarRange ≤ bs.length)
    (hNoDom : tcNoLitProjMData (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) =
      true)
    (hlcDom : lkExprLC (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hS7Dom : v2Sort7Type lps v (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hleL3 : SfFVarStore.Le fvStL fvSt3)
    (hCp3 : v2CtxCompatCastB bud env lkenv lps v fvSt3 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩)
    (htrD3 : TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d')
    (hcbD3 : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d')
    (huDLe : uD.eval v ≤ 8)
    (hDSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx d' (.sort uD))
    (hDomRel3 : io = false → ∃ dtE uE,
      v2SemInferRel bud env lkenv lps v fvSt3 false
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) dtE ∧
      v2SemWhnfRel bud env lkenv lps v fvSt3 dtE (.sort uE))
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hfidNone : fvSt3 fid = none)
    (hfidNotΔ : ∀ d, (some fid, d) ∉ (vLCtxOfBinders bsV ++ Δ0.entries)) :
    let domInst := domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true
    let fvSt4 : SfFVarStore := fun id => if id = fid then some (.cdecl domInst) else fvSt3 id
    let bsNext : List LamBItem := bs ++ [(fid, bn, domRaw, domInst, bi)]
    let bsVNext : List (LkName × VLocalDecl) := bsV ++ [(fid, .vlam d')]
    have hVlenN : bsVNext.length = bsNext.length := by simp [bsNext, bsVNext, hVlen]
    e0E = v2IlamRebuild bsNext bodyRaw ∧
    (∀ (j : Nat) (hj : j < bsNext.length), (bsVNext[j]'(hVlenN.symm ▸ hj)).1 = bsNext[j].1) ∧
    (bsNext.map Prod.fst).Nodup ∧ (∀ b ∈ bsNext, ¬ v2LkExprHasFVar b.1 e0E) ∧
    (∀ b ∈ bsNext, Δ0.lookupFVar b.1 = none) ∧
    (∀ (j : Nat) (hj : j < bsNext.length),
      bsNext[j].2.2.2.1 =
        bsNext[j].2.2.1.instantiatePure 0 ((bsNext.map fun x => LkExpr.fvar x.1).take j) true) ∧
    (∀ (j : Nat) (hj : j < bsNext.length), bsNext[j].2.2.1.structLooseBVarRange ≤ j) ∧
    (∀ b ∈ bsNext, tcNoLitProjMData b.2.2.2.1 = true) ∧
    (∀ b ∈ bsNext, v2Sort7Type lps v b.2.2.2.1) ∧
    (∀ b ∈ bsNext, fvSt4 b.1 = some (.cdecl b.2.2.2.1)) ∧
    (io = false → ∀ (j : Nat) (hj : j < bsNext.length),
      ∃ dtE uE, v2SemInferRel bud env lkenv lps v fvSt4 false bsNext[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt4 dtE (.sort uE)) ∧
    v2CtxCompatCastB bud env lkenv lps v fvSt4 ⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ := by
  intro domInst fvSt4 bsNext bsVNext hVlenN
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hLe34 : SfFVarStore.Le fvSt3 fvSt4 := fun id d hd => by
    dsimp only [fvSt4]; by_cases hEq : id = fid
    · subst hEq; rw [hfidNone] at hd; cases hd
    · rw [ite_eq_right hEq]; exact hd
  have hfidNotΔ0 : Δ0.lookupFVar fid = none := by
    have hmem := fun d hm => hfidNotΔ d (List.mem_append_right _ hm)
    cases hlu : vLCtxLookupFVar Δ0.entries fid with
    | none => exact hlu
    | some _ =>
      exfalso; obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid Δ0.entries (by rw [hlu]; simp)
      exact hmem d hd
  have hfidNotInBs : fid ∉ fids := fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have h1 := hleL3 _ _ (hStore b hb); rw [hfidNone] at h1; cases h1
  have hfidNotE0 : ¬ v2LkExprHasFVar fid e0E := fun hf => absurd hfidNotΔ0 (hFvIn0 fid hf)
  have hΔNext : (⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ : VLCtx) = Δcur.pushLam (some fid) d' := by
    simp [Δcur, bsVNext, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
  have hCp4Cur : v2CtxCompatCastB bud env lkenv lps v fvSt4 Δcur := by
    have hFrΔcur : ∀ id, Δcur.lookupFVar id ≠ none → id ≠ fid := fun id hlu hEq => by
      subst hEq; obtain ⟨d, hd⟩ := ilam_lookupFVar_mem id Δcur.entries hlu
      exact hfidNotΔ d hd
    exact ⟨fun id d e' hd hlu => hCp3.1 id d e' (by
        dsimp only [fvSt4] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu,
      fun id d e' hd hlu => hCp3.2 id d e' (by
        dsimp only [fvSt4] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu⟩
  have hCp4Next : v2CtxCompatCastB bud env lkenv lps v fvSt4 (Δcur.pushLam (some fid) d') :=
    v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hCp4Cur (by simp [fvSt4, domInst]) hlcDom
      (fun entry hmem hEq => hfidNotΔ entry.2
        (by rcases entry with ⟨o, d0⟩; dsimp only at hEq; subst hEq; exact hmem))
      htrD3 hcbD3 huDLe hDSort
  refine ⟨by rw [v2IlamRebuild_snoc]; exact hReb,
    fun j hj => by
      by_cases hjB : j < bs.length
      · simp [bsNext, bsVNext, List.getElem_append_left hjB,
          List.getElem_append_left (by omega : j < bsV.length), hVfst j hjB]
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simp [bsNext, bsVNext, hVlen],
    by
      rw [show bsNext.map Prod.fst = fids ++ [fid] by simp [bsNext, fids]]
      exact List.nodup_append.mpr ⟨hNd, by simp, fun x hx y hy hEq =>
        hfidNotInBs (by rw [List.mem_singleton.mp hy] at hEq; exact hEq ▸ hx)⟩,
    fun b hb => (List.mem_append.mp hb).elim (hFresh b)
      (fun h2 => by rw [List.mem_singleton.mp h2]; exact hfidNotE0),
    fun b hb => (List.mem_append.mp hb).elim (hNotΔ0 b)
      (fun h2 => by rw [List.mem_singleton.mp h2]; exact hfidNotΔ0),
    fun j hj => by
      by_cases hjB : j < bs.length
      · have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take j) =
            (bs.map fun x => LkExpr.fvar x.1).take j := by
          simp only [bsNext, List.map_append]
          exact List.take_append_of_le_length (by simp; omega)
        simp only [bsNext, List.getElem_append_left hjB, htk]; exact hDomInst j hjB
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq
        have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take bs.length) = fvs := by
          dsimp only [bsNext, fvs]
          rw [List.map_append, List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)]
        simp only [bsNext, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton, htk]; rfl,
    fun j hj => by
      by_cases hjB : j < bs.length
      · simp only [bsNext, List.getElem_append_left hjB]; exact hDomBvr j hjB
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simpa [bsNext] using hBvrDom,
    fun b hb => (List.mem_append.mp hb).elim (hDomNo b)
      (fun h2 => by rw [List.mem_singleton.mp h2]; exact hNoDom),
    fun b hb => (List.mem_append.mp hb).elim (hDomS7 b)
      (fun h2 => by rw [List.mem_singleton.mp h2]; exact hS7Dom),
    fun b hb => (List.mem_append.mp hb).elim (fun h1 => hLe34 _ _ (hleL3 _ _ (hStore b h1)))
      (fun h2 => by rw [List.mem_singleton.mp h2]; simp [fvSt4]),
    fun hio0 j hj => by
      by_cases hjB : j < bs.length
      · simp only [bsNext, List.getElem_append_left hjB]
        obtain ⟨dtE, uE, h1, h2⟩ := hDomRels hio0 j hjB
        exact ⟨dtE, uE, v2SemInferRel_mono_fvSt (fun id d h => hLe34 id d (hleL3 id d h)) h1,
          v2SemWhnfRel_mono_fvSt (fun id d h => hLe34 id d (hleL3 id d h)) h2⟩
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simp only [bsNext, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_singleton]
        obtain ⟨dtE, uE, h1, h2⟩ := hDomRel3 hio0
        exact ⟨dtE, uE, v2SemInferRel_mono_fvSt hLe34 h1, v2SemWhnfRel_mono_fvSt hLe34 h2⟩,
    hΔNext.symm ▸ hCp4Next⟩

private theorem ilam_afterChk {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
      {R' : BitVec 64 → Nat} {Δ' : VLCtx} {k' : Nat} {m' : Mem 64},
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
    {bn : LkName} {domRaw bodyRaw : LkExpr} {bi : LkBinderInfo}
    {bs : List LamBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat}
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length)
    (hPrev : e0E = v2IlamRebuild bs (.lam bn domRaw bodyRaw bi) ∧
      (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) ∧
      (bs.map Prod.fst).Nodup ∧ (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) ∧
      (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) ∧
      (∀ (j : Nat) (hj : j < bs.length),
        bs[j].2.2.2.1 =
          bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true) ∧
      (∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j) ∧
      (∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true) ∧
      (∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1) ∧
      (∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1)) ∧
      (io = false → ∀ (j : Nat) (hj : j < bs.length),
        ∃ dtE uE, v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.1 dtE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvStL dtE (.sort uE)) ∧
      ObjVecTok A0 F0 fd fs fc capB ptrs AL FL ∧
      (∀ (j : Nat) (hj : j < ptrs.length),
        LiveExprIn HL ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
        RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL ptrs[j]) ∧
      SfFVarStore.Le fvSt0 fvStL ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
        HL (rcAddList (rcAdd1 R0 dyn0.head) ptrs) AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL ∧
      LiveExprIn HL e (.lam bn domRaw bodyRaw bi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL e ∧
      domRaw.structLooseBVarRange ≤ bs.length ∧
      bodyRaw.structLooseBVarRange - 1 ≤ bs.length ∧
      tcNoLitProjMData (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) = true ∧
      tcNoLitProjMData bodyRaw = true ∧
      lkExprLC (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      v2Sort7Type lps v (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      v2Sort6Bound lps v bodyRaw ∧
      (io = false → dyn0.lpP ≠ 0#64 ∧
        LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyRaw))
    {fvSt3 : SfFVarStore} {dyn3 : SfTcDyn} {H3 : LkHeapMap} {m3 : Mem 64}
    {dRaw : BitVec 64} {d' : VExpr} {uD : VLevel}
    (hStep : SfFVarStore.Le fvStL fvSt3 ∧
      (∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      MsStep cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL H3 ∧
      MsStep cfg.R_env R0 H0 H3 ∧
      MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H3 ∧
      dyn3.lpP = dyn0.lpP ∧ dyn3.recD = dyn0.recD ∧ dyn3.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt3 ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
        H3 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) dRaw) AL FL
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m3 ∧
      v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ∧
      LiveExprIn H3 dRaw (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d' ∧
      uD.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx d' (.sort uD) ∧
      (io = false → ∃ dtE uE,
        v2SemInferRel bud env cfg.lkenv lps v fvSt3 false
          (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) dtE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt3 dtE (.sort uE)) ∧
      (io = true → ∃ body' Bcur,
        TrExprS env cfg.lkenv lps
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries)) body' Bcur))
    (ihBody : ∀ {bs' : List LamBItem} {bsV' : List (LkName × VLocalDecl)}
      {ptrs' : List (BitVec 64)} {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
      {A' : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F' : Mem 64 → Prop} {m' : Mem 64}
      {e' fd' fs' fc' : BitVec 64} {capB' : Nat},
      e0E = v2IlamRebuild bs' bodyRaw →
      ∀ (hVlen' : bsV'.length = bs'.length),
      (∀ (j : Nat) (hj : j < bs'.length), (bsV'[j]'(hVlen'.symm ▸ hj)).1 = bs'[j].1) →
      (bs'.map Prod.fst).Nodup → (∀ b ∈ bs', ¬ v2LkExprHasFVar b.1 e0E) →
      (∀ b ∈ bs', Δ0.lookupFVar b.1 = none) →
      (∀ (j : Nat) (hj : j < bs'.length),
        bs'[j].2.2.2.1 = bs'[j].2.2.1.instantiatePure 0
          ((bs'.map fun x => LkExpr.fvar x.1).take j) true) →
      (∀ (j : Nat) (hj : j < bs'.length), bs'[j].2.2.1.structLooseBVarRange ≤ j) →
      (∀ b ∈ bs', tcNoLitProjMData b.2.2.2.1 = true) →
      (∀ b ∈ bs', v2Sort7Type lps v b.2.2.2.1) →
      (∀ b ∈ bs', fvSt' b.1 = some (.cdecl b.2.2.2.1)) →
      (io = false → ∀ (j : Nat) (hj : j < bs'.length),
        ∃ dtE uE, v2SemInferRel bud env cfg.lkenv lps v fvSt' false bs'[j].2.2.2.1 dtE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' dtE (.sort uE)) →
      ObjVecTok A0 F0 fd' fs' fc' capB' ptrs' A' F' → ∀ (hPlen' : ptrs'.length = bs'.length),
      (∀ (j : Nat) (hj : j < ptrs'.length),
        LiveExprIn H' ptrs'[j] (.fvar (bs'[j]'(hPlen' ▸ hj)).1) ∧
        RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs') H' ptrs'[j]) →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAddList (rcAdd1 R0 dyn0.head) ptrs') A' F'
        ⟨vLCtxOfBinders bsV' ++ Δ0.entries⟩ k m' →
      v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' ⟨vLCtxOfBinders bsV' ++ Δ0.entries⟩ →
      LiveExprIn H' e' bodyRaw → RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs') H' e' →
      bodyRaw.structLooseBVarRange ≤ bs'.length → tcNoLitProjMData bodyRaw = true →
      v2Sort6Bound lps v bodyRaw →
      (io = false → dyn'.lpP ≠ 0#64 ∧
        LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyRaw) →
      (io = true → ∃ cur' Tcur,
        TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV' ++ Δ0.entries⟩ bodyRaw cur' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders bsV' ++ Δ0.entries⟩ bodyRaw cur' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV' ++ Δ0.entries)) cur' Tcur) →
      leanTcInferLambdaLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
        cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (ilamDepth bodyRaw) e' fd' fs' fc' m') :
    cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 0#32 (fun bnP =>
    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_expr_binder_info" t1 i32
      (e, ()) (fun biW =>
    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_lctx_mk_cdecl_fresh" inferT5i i64
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, bnP, dRaw, biW, ()) (fun fvRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc fvRaw
          (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
              (cfg.rt, fd, fs, ())
              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m''))))
          (fun fv =>
            inferObjVecPush (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt fd fs fc fv
              (fun d' s' _ => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
                (mTcFailOom (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc (fun ec =>
                  cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                    (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                      (cfg.rt, d', s', ())
                      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                        dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m''))))))
              (fun d' s' c' => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
                (cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 2#32 (fun eb =>
                  cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                    (leanTcInferLambdaLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                      cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (ilamDepth bodyRaw)
                      eb d' s' c')))))))) m3 := by
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hDomNo, hDomS7,
    hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrDom, hBvrBody,
    hNoDom, hNoBody, hlcDom, hS7Dom, hS6Body, hIo0Body⟩
  rcases hStep with ⟨hleL3, hDisj03, hstL3, hst03, hst13, hLp3, hRec3, hMax3, hFv3, hm3, hCp3,
    hdL3, htrD3, hcbD3, huDLe, hDSort, hDomRel3, hBodyIo1⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let domInst := domRaw.instantiatePure 0 fvs true
  have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d h => hleL3 id d (hLe0 id d h)
  have he3 : LiveExprIn H3 e (.lam bn domRaw bodyRaw bi) :=
    liveExprIn_mono_on hstL3 (heapClosed_reach HL _) hReL heL
  have hRe3 : RcReachMs cfg.R_env (rcAdd1 R_cur dRaw) H3 e := by
    have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilam_live_full hmL)
    exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
      hstL3 (fun _ h => TwoZoneReach.root h) _ hReL)
  dsimp only [cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm3)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm3 he3 hRe3
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩)))))))
      fun bnP hRbn _ _ _ _ _ _ hL0 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hbnL3 := hL0 bn domRaw bodyRaw bi rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
    hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm3)
    (v2Sem_binderInfo_ok hm3 he3 (Or.inl ⟨bn, domRaw, bodyRaw, bi, rfl⟩) fun biW => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_lctx_mk_cdecl_fresh" inferT5i [i64])
    hClean mext_mkCdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm3)
    (v2Sem_lctxMkCdeclFresh_ok hcl hLkNi hm3 extMono extFramed hbnL3 (hRbn _ hRe3)
      hdL3 reach_add1_root hlcDom htrD3 huDLe hDSort fun fvRaw H4 m4 hst4 hres4 => ?_)
  have hst04 : MsStep cfg.R_env R0 H0 H4 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst03
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst4)))
  have hst14 : MsStep cfg.R_env R_base H1 H4 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst13
      (msStep_drop_list (msStep_drop_add1 hst4))
  have hDecDErr : ∀ {fvSt' dyn' H' m' fd' fs' fc' capB' ptrs' A' F' Δ' ec},
      ObjVecTok A0 F0 fd' fs' fc' capB' ptrs' A' F' →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAddList R_base ptrs') dRaw) A' F' Δ' k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (cfg.rt, fd', fs', ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
            dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m''))) m' := by
    intro fvSt' dyn' H' m' fd' fs' fc' capB' ptrs' A' F' Δ' ec
      htok' hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
    exact v2Ilam_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok'
      hle' hdisj'
      (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst0'
        (msStep_drop_add1 (msStep_drop_list hsta)))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst1' (msStep_drop_list hsta))
      hlp' hrec' hmax' hfv' (hma hDa) fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
        hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
  rcases hres4 with ⟨rfl, hm4⟩ | ⟨fid, dyn4, hfvNe, hfidNone, hfidNotΔ, hfvL4, _, hLp4,
      hRec4, hMax4, _, _, hm4⟩
  · intro hD4
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_left rfl]; exact hm4 hD4)
      (fun ec H5 m5 dyn5 _ hext5 hdy5 hm5 =>
        hDecDErr htok hLe03 hDisj03
          (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst04
            (msStep_of_heapExt hext5))
          (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst14
            (msStep_of_heapExt hext5))
          (hdy5.2.2.2.1.trans hLp3) (hdy5.2.2.2.2.1.trans hRec3) (hdy5.2.2.2.2.2.1.trans hMax3)
          hFv3 hm5)
      (fun h => absurd rfl h)
  · intro hD4
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_right hfvNe]; exact hm4 hD4)
      (fun _ _ _ _ h _ _ _ => absurd h hfvNe)
      (fun _ hm4Ok => ?_)
    let fvSt4 : SfFVarStore := fun id => if id = fid then some (.cdecl domInst) else fvSt3 id
    have hLe34 : SfFVarStore.Le fvSt3 fvSt4 := fun id d hd => by
      dsimp only [fvSt4]; by_cases hEq : id = fid
      · subst hEq; rw [hfidNone] at hd; cases hd
      · rw [ite_eq_right hEq]; exact hd
    have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hLe34 id d (hLe03 id d h)
    have hfidNotΔ0 : Δ0.lookupFVar fid = none := by
      have hmem := fun d hm => hfidNotΔ d (List.mem_append_right _ hm)
      cases hlu : vLCtxLookupFVar Δ0.entries fid with
      | none => exact hlu
      | some _ =>
        exfalso
        obtain ⟨d, hd⟩ := ilam_lookupFVar_mem fid Δ0.entries (by rw [hlu]; simp)
        exact hmem d hd
    have hDisj04 : ∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
      intro id d hd hlu0; dsimp only [fvSt4] at hd
      by_cases hEq : id = fid
      · subst hEq; exact absurd hfidNotΔ0 hlu0
      · rw [ite_eq_right hEq] at hd; exact hDisj03 id d hd hlu0
    have hFv4 : v2FvStSort7 lps v fvSt4 :=
      ⟨fun id tyE hd => by
        dsimp only [fvSt4] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; injection hd with h1; injection h1 with h2
          subst h2; exact hS7Dom
        · rw [ite_eq_right hEq] at hd; exact hFv3.1 id tyE hd,
       fun id tyE valE hd => by
        dsimp only [fvSt4] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; cases hd
        · rw [ite_eq_right hEq] at hd; exact hFv3.2 id tyE valE hd⟩
    have hm4Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
        H4 (rcAdd1 (rcAdd1 R_cur dRaw) fvRaw) AL FL (Δcur.pushLam (some fid) d') k m4 := hm4Ok
    refine v2_inferObjVecPush (extInv := extInv) hClean extMono extFramed htok hm4Swap
      (fun H5 m5 hst5 hm5 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm5
          fun ec H6 m6 dyn6 hext6 hdy6 hm6 =>
            hDecDErr htok hLe04 hDisj04
              (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst04
                (msStep_trans (v2Sem_to_noDangling hm4Swap)
                  (fun q hq => ilam_live_full hm4Swap q
                    (ilam_supp_add1 (ilam_supp_add1 (ilam_supp_list (ilam_supp_add1 hq)))))
                  (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst5)))
                  (msStep_of_heapExt hext6)))
              (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst14
                (msStep_trans (v2Sem_to_noDangling hm4Swap)
                  (fun q hq => ilam_live_full hm4Swap q
                    (ilam_supp_add1 (ilam_supp_add1 (ilam_supp_list hq))))
                  (msStep_drop_list (msStep_drop_add1 hst5)) (msStep_of_heapExt hext6)))
              (hdy6.2.2.2.1.trans (hLp4.trans hLp3)) (hdy6.2.2.2.2.1.trans (hRec4.trans hRec3))
              (hdy6.2.2.2.2.2.1.trans (hMax4.trans hMax3)) hFv4 hm6)
      (fun d'P c' capB' A' F' m5 htok' hm5 => ?_)
    dsimp only [cDec, cGet]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_dec_scalar_ok hm5 fun _ _ => ?_)
    have he4 : LiveExprIn H4 e (.lam bn domRaw bodyRaw bi) :=
      liveExprIn_mono_on hst4 (heapClosed_reach H3 _) hRe3 he3
    have hRe4 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R_cur dRaw) fvRaw) H4 e := by
      have hfp3 := liveFootprint_reach (v2Sem_to_noDangling hm3) (ilam_live_full hm3)
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp3.2, hfp3.1⟩
        hst4 (fun _ h => TwoZoneReach.root h) _ hRe3)
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm5)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm5 he4 hRe4
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩)))))))))
        fun eb hRebP _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hebL4 := hL2 bn domRaw bodyRaw bi rfl rfl
    have hm5Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
        H4 (rcAdd1 (rcAddList R_base (ptrs ++ [fvRaw])) dRaw) A' F'
        (Δcur.pushLam (some fid) d') k m5 := by
      rw [← rcAddList_snoc, rcAdd1_swap]; exact hm5
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5Swap)
      (v2Sem_dec_ok (extInv := extInv) hm5Swap extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
    have hm6' := hm6 hD6
    let bsNext : List LamBItem := bs ++ [(fid, bn, domRaw, domInst, bi)]
    let bsVNext : List (LkName × VLocalDecl) := bsV ++ [(fid, .vlam d')]
    have hΔNext :
        (⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ : VLCtx) = Δcur.pushLam (some fid) d' := by
      simp [Δcur, bsVNext, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
    have hstL6 : MsStep cfg.R_env R_cur HL H6 :=
      msStep_trans (v2Sem_to_noDangling hmL) (ilam_live_full hmL) hstL3
        (msStep_trans (v2Sem_to_noDangling hm3)
          (fun q hq => ilam_live_full hm3 q (ilam_supp_add1 hq))
          (msStep_drop_add1 hst4)
          (by simpa [rcAddList_snoc] using
            msStep_drop_add1 (rcAddList_snoc R_base ptrs fvRaw ▸ hst6)))
    have hPtrsNext : ∀ (j : Nat) (hj : j < (ptrs ++ [fvRaw]).length),
        LiveExprIn H6 ((ptrs ++ [fvRaw])[j]'hj)
          (.fvar (bsNext[j]'(by simp [bsNext, hPlen] at hj ⊢; omega)).1) ∧
        RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H6 ((ptrs ++ [fvRaw])[j]'hj) := by
      intro j hj; by_cases hjP : j < ptrs.length
      · have hgl : (ptrs ++ [fvRaw])[j]'hj = ptrs[j]'hjP := List.getElem_append_left hjP
        have hgb : (bsNext[j]'(by simp [bsNext, hPlen] at hj ⊢; omega)).1 =
            (bs[j]'(by omega)).1 := by
          simp [bsNext, List.getElem_append_left (by omega : j < bs.length)]
        rw [hgl, hgb]
        have hpL := hPtrs j hjP
        have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilam_live_full hmL)
        refine ⟨liveExprIn_mono_on hstL6 (heapClosed_reach HL _) hpL.2 hpL.1, ?_⟩
        rw [← rcAddList_snoc]
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL6 (fun _ h => TwoZoneReach.root h) _ hpL.2)
      · have hjEq : j = ptrs.length := by simp at hj; omega
        subst hjEq
        have hgl : (ptrs ++ [fvRaw])[ptrs.length]'hj = fvRaw := by simp
        have hgb : (bsNext[ptrs.length]'(by simp [bsNext, hPlen])).1 = fid := by
          simp [bsNext, hPlen]
        rw [hgl, hgb]
        have hfvR : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H4 fvRaw := by
          rw [← rcAddList_snoc]; exact reach_add1_root
        have hfp4 := liveFootprint_reach (v2Sem_to_noDangling hm5Swap)
          (fun q hq => ilam_live_full hm5Swap q (ilam_supp_add1 hq))
        exact ⟨liveExprIn_mono_on hst6 (heapClosed_reach H4 _) hfvR hfvL4,
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp4.2, hfp4.1⟩
            hst6 (fun _ h => TwoZoneReach.root h) _ hfvR⟩
    have hRebNext : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H4 eb := by
      have hfp3 := liveFootprint_reach (v2Sem_to_noDangling hm3)
        (fun q hq => ilam_live_full hm3 q (ilam_supp_add1 hq))
      have hRe4' : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H4 e := by
        rw [← rcAddList_snoc]
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp3.2, hfp3.1⟩
          (msStep_drop_add1 hst4) (fun _ h => TwoZoneReach.root h) _
          (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
            ⟨(liveFootprint_reach (v2Sem_to_noDangling hmL) (ilam_live_full hmL)).2,
             (liveFootprint_reach (v2Sem_to_noDangling hmL) (ilam_live_full hmL)).1⟩
            hstL3 (fun _ h => TwoZoneReach.root h) _ hReL))
      exact hRebP _ hRe4'
    have hebL6 := liveExprIn_mono_on hst6 (heapClosed_reach H4 _) hRebNext hebL4
    have hReb6 : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H6 eb := by
      have hfp4 := liveFootprint_reach (v2Sem_to_noDangling hm5Swap)
        (fun q hq => ilam_live_full hm5Swap q (ilam_supp_add1 hq))
      exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp4.2, hfp4.1⟩
        hst6 (fun _ h => TwoZoneReach.root h) _ hRebNext
    obtain ⟨hRebN, hVfstN, hNdN, hFreshN, hNotΔ0N, hDomInstN, hDomBvrN, hDomNoN, hDomS7N,
      hStoreN, hDomRelsN, hCp4Next⟩ :=
      ilam_afterChk_bsNext_props hcl hLkNi hVlen hReb hVfst hNd hFresh hNotΔ0 hDomInst hDomBvr
        hDomNo hDomS7 hStore hDomRels hBvrDom hNoDom hlcDom hS7Dom hleL3 hCp3 htrD3 hcbD3
        huDLe hDSort hDomRel3 hFvIn0 hfidNone hfidNotΔ
    refine ihBody (bs' := bsNext) (bsV' := bsVNext) (ptrs' := ptrs ++ [fvRaw])
      hRebN (by simp [bsNext, bsVNext, hVlen]) hVfstN hNdN hFreshN hNotΔ0N hDomInstN hDomBvrN
      hDomNoN hDomS7N hStoreN hDomRelsN htok' (by simp [bsNext, hPlen]) hPtrsNext hLe04 hDisj04
      (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst04
        (msStep_drop_add1 (msStep_drop_list hst6)))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst14 (msStep_drop_list hst6))
      (hLp4.trans hLp3) (hRec4.trans hRec3) (hMax4.trans hMax3) hFv4 (hΔNext.symm ▸ hm6')
      hCp4Next hebL6 hReb6 (by simp [bsNext]; omega) hNoBody hS6Body
      (fun hio0 => ⟨by rw [hLp4, hLp3]; exact (hIo0Body hio0).1, (hIo0Body hio0).2⟩)
      (fun hio1 => by
        obtain ⟨body', Bcur, htrB, hcbB, hTB⟩ := hBodyIo1 hio1
        exact ⟨body', Bcur,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using htrB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hcbB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hTB⟩)

private theorem ilam_dom_meta {lps : List LkName} {v : Nat → Nat} {Δ0 : VLCtx}
    {e0E domRaw bodyRaw : LkExpr} {bn : LkName} {bi : LkBinderInfo}
    {bs : List LamBItem} {bsV : List (LkName × VLocalDecl)}
    (hVlen : bsV.length = bs.length)
    (hReb : e0E = v2IlamRebuild bs (.lam bn domRaw bodyRaw bi))
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hBvrDom : domRaw.structLooseBVarRange ≤ bs.length)
    (hNoDomRaw : tcNoLitProjMData domRaw = true)
    (hS6DomRaw : v2Sort6Bound lps v domRaw) :
    let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    let fvs := (bs.map Prod.fst).map LkExpr.fvar
    let domInst := domRaw.instantiatePure 0 fvs true
    lkExprLC domInst ∧ tcNoLitProjMData domInst = true ∧
    v2Sort6Bound lps v domInst ∧ v2Sort7Type lps v domInst ∧
    (∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none) := by
  intro Δcur fvs domInst
  have hlcDom : lkExprLC domInst := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
      (e := domRaw) (off := 0)
      (by simp only [fvs, List.length_map, Nat.zero_add]; exact hBvrDom)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoDom : tcNoLitProjMData domInst = true :=
    v2Tc4_noLitProjMData_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) domRaw 0 hNoDomRaw
  have hS6Dom : v2Sort6Bound lps v domInst :=
    v2Sort6Bound_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS6DomRaw
  have hS7Dom : v2Sort7Type lps v domInst := v2Sort6Bound_to_sort7Type hS6Dom
  have hFvDom : ∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none := by
    intro id hid
    rcases v2LkExprHasFVar_instPure fvs true domRaw 0 hid with hd | ⟨a, ha, hai⟩
    · have hIn0 := hFvIn0 id
        (hReb ▸ (v2Ilam_hasFVar_rebuild bs (.lam bn domRaw bodyRaw bi)).mpr (Or.inr (Or.inl hd)))
      refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hIn0
      subst hEq; obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have h1 := hVfst j (by omega); rw [hpeq] at h1
      exact hFresh bs[j] (List.getElem_mem (by omega))
        (h1 ▸ hReb ▸ (v2Ilam_hasFVar_rebuild bs (.lam bn domRaw bodyRaw bi)).mpr
          (Or.inr (Or.inl hd)))
    · obtain ⟨fid, hfid, rfl⟩ := List.mem_map.mp ha
      dsimp only [v2LkExprHasFVar] at hai; subst hai
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfid
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact hVfst j hj ▸ v2_lookupFVar_ofBinders_mem
        (List.getElem_mem (by omega : j < bsV.length))
  exact ⟨hlcDom, hNoDom, hS6Dom, hS7Dom, hFvDom⟩

private theorem ilam_disj_step {Δ0 : VLCtx} {bs : List LamBItem}
    {bsV : List (LkName × VLocalDecl)} {fvSt0 fvStA fvStB : SfFVarStore}
    (hVlen : bsV.length = bs.length)
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hStore : ∀ b ∈ bs, fvStA b.1 = some (.cdecl b.2.2.2.1))
    (hDisjA : ∀ id d, fvStA id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hLeAB : SfFVarStore.Le fvStA fvStB)
    (hDisjAB : ∀ id d, fvStB id = some d →
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).lookupFVar id ≠ none → fvStA id = some d) :
    ∀ id d, fvStB id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
  intro id d hd hlu0
  by_cases hMemB : ∃ p ∈ bsV, p.1 = id
  · obtain ⟨p, hp, rfl⟩ := hMemB
    obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
    have h1 := hVfst j (by omega); rw [hpeq] at h1
    have hInA := h1 ▸ hStore bs[j] (List.getElem_mem (by omega))
    have hFvBEq := hLeAB _ _ hInA; rw [hFvBEq] at hd; injection hd with hEqD; subst hEqD
    exact hDisjA p.1 _ hInA hlu0
  · exact hDisjA id d (hDisjAB id d hd
      (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0

private theorem ilam_loop_ioTrue_prep {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ0 : VLCtx} {e0E domRaw bodyRaw : LkExpr}
    {bn : LkName} {bi : LkBinderInfo} {bs : List LamBItem} {bsV : List (LkName × VLocalDecl)}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwfC : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx)
    (hVlen : bsV.length = bs.length)
    (hReb : e0E = v2IlamRebuild bs (.lam bn domRaw bodyRaw bi))
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hBvrDom : domRaw.structLooseBVarRange ≤ bs.length)
    (hIo1 : ∃ cur' Tcur,
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
        (.lam bn domRaw bodyRaw bi) cur' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (.lam bn domRaw bodyRaw bi) cur' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur) :
    let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    let domInst := domRaw.instantiatePure 0 ((bs.map Prod.fst).map LkExpr.fvar) true
    ∃ d' body' uD Bcur,
      TrExprS env lkenv lps Δcur domInst d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur domInst d' ∧
      uD.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δcur.toVCtx d' (.sort uD) ∧
      TrExprS env lkenv lps
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries)) body' Bcur := by
  intro Δcur domInst
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  obtain ⟨cur', Tcur, htrCur, hcbCur, hTCur⟩ := hIo1
  cases htrCur with
  | @lam _ _ _ _ _ d' body' htrDomRaw htrBodyRaw =>
    cases hcbCur with
    | lam hcbDomRaw hcbBodyRaw =>
      have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries) = Δcur.toVCtx := by
        simp only [Δcur, VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append,
          vLCtxToVCtx_ofBinders]
      obtain ⟨uD, Bcur, _, huDLe, hDSort, hBodyT, _⟩ :=
        v2Tc4_lam_inv G hvPos (hVCtxEq ▸ hwfC) hTCur
      have hndV : (bsV.map Prod.fst).Nodup := by
        have : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [fids, hVlen]); intro i hi1 hi2
          simp only [List.length_map] at hi1; simpa [fids] using hVfst i (hVlen ▸ hi1)
        rw [this]; exact hNd
      have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = (bs.map Prod.fst).map LkExpr.fvar := by
        apply List.ext_getElem (by simp [hVlen]); intro i hi1 hi2
        simp only [List.length_map] at hi1; simpa using hVfst i (hVlen ▸ hi1)
      have hFreshV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 domRaw := fun p hp => by
        obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
        have h1 := hVfst j (by omega); rw [hpeq] at h1
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh bs[j] (List.getElem_mem (by omega))
            (h1 ▸ hReb ▸ (v2Ilam_hasFVar_rebuild bs (.lam bn domRaw bodyRaw bi)).mpr
              (Or.inr (Or.inl hf)))
      have htrDomInst : TrExprS env lkenv lps Δcur domInst d' := by
        dsimp only [domInst]; rw [← hfvsV]
        exact trExprS_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrDom) htrDomRaw
      have hcbDomInst : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lkenv lps v Δcur domInst d' := by
        dsimp only [domInst]; rw [← hfvsV]
        exact trExprCastB_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrDom) hcbDomRaw
      exact ⟨d', body', uD, Bcur, htrDomInst, hcbDomInst, huDLe, hVCtxEq ▸ hDSort,
        by simpa [VLCtx.pushLam, vLCtxAnonOfBinders, List.reverse_append] using htrBodyRaw,
        by simpa [VLCtx.pushLam, vLCtxAnonOfBinders, List.reverse_append] using hcbBodyRaw,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, vLCtxAnonOfBinders, List.reverse_append] using hBodyT⟩

private theorem ilam_tag_is_lam {bn : LkName} {domRaw bodyRaw : LkExpr} {bi : LkBinderInfo}
    {tag : BitVec 32}
    (h0 : tag = 0#32 → ∃ i, LkExpr.lam bn domRaw bodyRaw bi = .bvar i)
    (h1 : tag = 1#32 → ∃ id, LkExpr.lam bn domRaw bodyRaw bi = .fvar id)
    (h2 : tag = 2#32 → ∃ id, LkExpr.lam bn domRaw bodyRaw bi = .mvar id)
    (h3 : tag = 3#32 → ∃ u, LkExpr.lam bn domRaw bodyRaw bi = .sort u)
    (h4 : tag = 4#32 → ∃ nm us, LkExpr.lam bn domRaw bodyRaw bi = .const nm us)
    (h5 : tag = 5#32 → ∃ fn arg, LkExpr.lam bn domRaw bodyRaw bi = .app fn arg)
    (h7 : tag = 7#32 → ∃ n d b i, LkExpr.lam bn domRaw bodyRaw bi = .forallE n d b i)
    (h9 : tag = 9#32 → ∃ l, LkExpr.lam bn domRaw bodyRaw bi = .lit l)
    (h10 : tag = 10#32 → ∃ m e, LkExpr.lam bn domRaw bodyRaw bi = .mdata m e)
    (h11 : tag = 11#32 → ∃ s i e, LkExpr.lam bn domRaw bodyRaw bi = .proj s i e)
    (hAll : (tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨ tag = 6#32 ∨
      tag = 9#32 ∨ tag = 10#32 ∨ tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
      ∃ n t v b nd, LkExpr.lam bn domRaw bodyRaw bi = .letE n t v b nd) :
    tag = 6#32 := by
  rcases hAll with hTag | ⟨_, _, _, _, _, hc⟩
  · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨_, hc⟩ := h0 h; cases hc
    · obtain ⟨_, hc⟩ := h3 h; cases hc
    · obtain ⟨_, hc⟩ := h2 h; cases hc
    · obtain ⟨_, _, _, _, hc⟩ := h7 h; cases hc
    · obtain ⟨_, _, hc⟩ := h4 h; cases hc
    · exact h
    · obtain ⟨_, hc⟩ := h9 h; cases hc
    · obtain ⟨_, _, hc⟩ := h10 h; cases hc
    · obtain ⟨_, hc⟩ := h1 h; cases hc
    · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
    · obtain ⟨_, _, hc⟩ := h5 h; cases hc
  · cases hc

private theorem ilam_loop {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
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
    (hAccel : ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k0 : Nat}
      {x : BitVec 64} {xE : LkExpr} {m0 : Mem 64} {Q0 : Post [i64]},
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
    (hUnfold : ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k0 : Nat}
      {x : BitVec 64} {xE : LkExpr} {m0 : Mem 64} {Q0 : Post [i64]},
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
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
              H' R1 A1 F1 Δ1 k1 m') ∨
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
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE} (hk : k ≤ fl) (hM0 : cfg.M = 0)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
      {R' : BitVec 64 → Nat} {Δ' : VLCtx} {k' : Nat} {m' : Mem 64},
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
      Q (ok, r, err, ()) m') :
    ∀ (n : Nat) (curE : LkExpr), ilamDepth curE = n →
      ∀ {bs : List LamBItem} {bsV : List (LkName × VLocalDecl)}
        {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat},
        e0E = v2IlamRebuild bs curE →
        ∀ (hVlen : bsV.length = bs.length),
        (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) →
        (bs.map Prod.fst).Nodup → (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) →
        (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) →
        (∀ (j : Nat) (hj : j < bs.length),
          bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0
            ((bs.map fun x => LkExpr.fvar x.1).take j) true) →
        (∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j) →
        (∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true) →
        (∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1) →
        (∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1)) →
        (io = false → ∀ (j : Nat) (hj : j < bs.length),
          ∃ dtE uE, v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.1 dtE ∧
            v2SemWhnfRel bud env cfg.lkenv lps v fvStL dtE (.sort uE)) →
        ObjVecTok A0 F0 fd fs fc capB ptrs AL FL → ∀ (hPlen : ptrs.length = bs.length),
        (∀ (j : Nat) (hj : j < ptrs.length),
          LiveExprIn HL ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
          RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL ptrs[j]) →
        SfFVarStore.Le fvSt0 fvStL →
        (∀ id d, fvStL id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
        MsStep cfg.R_env R0 H0 HL → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 HL →
        dynL.lpP = dyn0.lpP → dynL.recD = dyn0.recD → dynL.maxRecD = dyn0.maxRecD →
        v2FvStSort7 lps v fvStL →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
          HL (rcAddList (rcAdd1 R0 dyn0.head) ptrs) AL FL
          ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ →
        LiveExprIn HL e curE → RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL e →
        curE.structLooseBVarRange ≤ bs.length → tcNoLitProjMData curE = true →
        v2Sort6Bound lps v curE →
        (io = false → dynL.lpP ≠ 0#64 ∧
          LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE) →
        (io = true → ∃ cur' Tcur,
          TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur) →
        leanTcInferLambdaLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
          cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q n e fd fs fc mL := by
  intro n; induction n with
  | zero => intro xE hx; cases xE <;> simp [ilamDepth] at hx
  | succ m ihM =>
    intro curE hDep bs bsV ptrs fvStL dynL HL AL FL mL e fd fs fc capB
      hReb hVlen hVfst hNd hFresh hNotΔ0 hDomInst hDomBvr hDomNo hDomS7 hStore hDomRels
      htok hPlen hPtrs hLe0 hDisj0 hSt0L hSt1L hLpL hRecL hMaxL hFvL hmL hCpL heL hReL
      hBvrC hNoC hS6C hIo0C hIo1C
    by_cases hL : ∃ bn d b bi, curE = .lam bn d b bi
    · obtain ⟨bn, domRaw, bodyRaw, bi, rfl⟩ := hL
      have hDepB : ilamDepth bodyRaw = m := by simpa [ilamDepth] using hDep
      have ihBody := fun {bs' bsV' ptrs' fvSt' dyn' H' A' F' m' e' fd' fs' fc' capB'} =>
        ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (ptrs := ptrs') (fvStL := fvSt') (dynL := dyn')
          (HL := H') (AL := A') (FL := F') (mL := m') (e := e') (fd := fd') (fs := fs') (fc := fc')
          (capB := capB')
      rw [← hDepB]
      let R_base := rcAdd1 R0 dyn0.head
      let R_cur := rcAddList R_base ptrs
      let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      let fids := bs.map Prod.fst
      let fvs := fids.map LkExpr.fvar
      have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by
        simp [fvs, fids, List.map_map, Function.comp_def]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvrC
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoC
      have hBvrFvs : LkExprListLiveBvr HL fvs ptrs :=
        v2_liveBvr_of_fvars (by simp [fids, hPlen]) fun j hj => by simpa [fids] using (hPtrs j hj).1
      let domInst := domRaw.instantiatePure 0 fvs true
      obtain ⟨hlcDom, hNoDom, hS6Dom, hS7Dom, hFvDom⟩ :=
        ilam_dom_meta hVlen hReb hVfst hFresh hFvIn0 hBvrC.1 hNoC.1 hS6C.1
      have hCleanErr : ∀ {fvSt' dyn' H' m' ec},
          SfFVarStore.Le fvSt0 fvSt' →
          (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
          MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
          dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
          v2FvStSort7 lps v fvSt' →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
            H' R_cur AL FL Δcur k m' →
          cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, fd, fs, ())
            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
        fun hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm' =>
          v2Ilam_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok
            hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
            fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
              hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
      dsimp only [ilamDepth, leanTcInferLambdaLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL heL
          fun tag h0 h1 h2 h3 h4 h5 _ h7 _ h9 h10 h11 hAll => ?_)
      dsimp only; intro _
      rw [ite_eq_left (ilam_tag_is_lam h0 h1 h2 h3 h4 h5 h7 h9 h10 h11 hAll)]
      dsimp only [cGet, cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hmL heL hReL
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩))))))))
          fun domP _ _ _ _ _ _ _ _ hL1 _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hdomL := hL1 bn domRaw bodyRaw bi rfl rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
        hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_instRev_objVec_ok htok hmL extMono extFramed hM0 hdomL hBvrFvs
          fun dRaw H2 m2 hst2 hm2 hdL hD2 => ?_)
      dsimp only; have hm2' := hm2 hD2
      have hst02 : MsStep cfg.R_env R0 H0 H2 :=
        msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hSt0L
          (msStep_drop_add1 (msStep_drop_list hst2))
      have hst12 : MsStep cfg.R_env R_base H1 H2 :=
        msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hSt1L (msStep_drop_list hst2)
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2'
        (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
          hCleanErr hLe0 hDisj0
            (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst02
              (msStep_of_heapExt hext3))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst12
              (msStep_of_heapExt hext3))
            (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
            hFvL hm3)
        (fun hdNe hm2Ok => ?_)
      have hdL2 := hdL hdNe
      cases io
      · simp only [↓reduceIte]
        have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
        refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
          (ih.1 hk hm2Ok hFvL hCpL hdL2 reach_add1_root hlcDom hNoDom
            (fun _ => ⟨hS6Dom, (hIo0C rfl).1,
              v2LevelsBound_instPure fvs true
                (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial)
                domRaw 0 (hIo0C rfl).2.1,
              hFvDom⟩)
            (fun h => by cases h)
            fun okDt dt errDt fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokDt => ?_)
        · simp [kBudget]
        dsimp only
        have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d h => hst3.1 id d (hLe0 id d h)
        have hDisj03 := ilam_disj_step hVlen hVfst hStore hDisj0 hst3.1 hst3.2.1
        have hstL3 : MsStep cfg.R_env R_cur HL H3 :=
          msStep_trans (v2Sem_to_noDangling hmL) (ilam_live_full hmL) hst2
            (msStep_drop_add1 hst3.2.2.1)
        have hst03 : MsStep cfg.R_env R0 H0 H3 :=
          msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst02
            (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst3.2.2.1)))
        have hst13 : MsStep cfg.R_env R_base H1 H3 :=
          msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst12
            (msStep_drop_list (msStep_drop_add1 hst3.2.2.1))
        have hLp3 : dyn3.lpP = dyn0.lpP := hst3.2.2.2.2.2.1.trans hLpL
        have hRec3 : dyn3.recD = dyn0.recD := hst3.2.2.2.2.2.2.1.trans hRecL
        have hMax3 : dyn3.maxRecD = dyn0.maxRecD := hst3.2.2.2.2.2.2.2.trans hMaxL
        cases okDt
        · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm3
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
            (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
          exact hCleanErr hLe03 hDisj03
            (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst03
              (msStep_drop_add1 (msStep_drop_list hst4)))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst13
              (msStep_drop_list hst4))
            hLp3 hRec3 hMax3 hFv3 (hm4 hD4)
        · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm3
          obtain ⟨_, _, _, dtE, hdtL, hRelDt⟩ := hokDt rfl
          have hdL3 := liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2 _) reach_add1_root hdL2
          have hRd3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R_cur dRaw) dt) H3 dRaw :=
            reach_weaken_add1 reach_add1_root
          have ⟨hwfC, _⟩ := ilam_wf_parts hm3
          have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCpL
          obtain ⟨d', htrD3, hcbD3⟩ :=
            (hRelDt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvDom
          obtain ⟨_, dt', uDt, htrDt3, hcbDt3, _, huDtLe, hdDt3, hdtS3⟩ :=
            (hRelDt.2.2.2.2.2.1 rfl).2.2.2 Δcur d' hwfC (fun _ => hCp3) htrD3
          dsimp only [inferEnsureSortCall, cCall1]
          have hEsMem : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
          refine cCall_fullRec_fn (j := kBudget 0 k 4 0) ?_ hEsMem
            (v2Rank_lkEnsureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel
              hUnfold extMono extFramed ih hk hm3 hFv3 hCp3 hRelDt.2.2.1.1 hdtL reach_add1_root
              (liveExprIn_liveObjAtH hdL3) (Or.inr hRd3) hRelDt.2.1 hRelDt.1
              (fun _ => ⟨dt', .sort uDt, htrDt3, hcbDt3, hdtS3⟩)
              fun rawDs fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hds => ?_)
          · simp [kBudget]
          dsimp only
          have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hst4.1 id d (hLe03 id d h)
          have hDisj04 := ilam_disj_step hVlen hVfst
            (fun b hb => hst3.1 _ _ (hStore b hb)) hDisj03 hst4.1 hst4.2.1
          have hstL4 : MsStep cfg.R_env R_cur HL H4 :=
            msStep_trans (v2Sem_to_noDangling hmL) (ilam_live_full hmL) hstL3
              (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1))
          have hst04 : MsStep cfg.R_env R0 H0 H4 :=
            msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst03
              (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1))))
          have hst14 : MsStep cfg.R_env R_base H1 H4 :=
            msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst13
              (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1)))
          have hLp4 : dyn4.lpP = dyn0.lpP := hst4.2.2.2.2.2.1.trans hLp3
          have hRec4 : dyn4.recD = dyn0.recD := hst4.2.2.2.2.2.2.1.trans hRec3
          have hMax4 : dyn4.maxRecD = dyn0.maxRecD := hst4.2.2.2.2.2.2.2.trans hMax3
          refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm4
            (fun ec H5 m5 dyn5 hst5 hdy5 hm5 => by
              dsimp only [cDec]
              refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
                hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
                (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed
                  fun _ H6 m6 hst6 hm6 hD6 => ?_)
              have hm6' := hm6 hD6
              refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
                hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6')
                (v2Sem_dec_ok (extInv := extInv) hm6' extMono extFramed
                  fun _ H7 m7 hst7 hm7 hD7 => ?_)
              have hst47 : MsStep cfg.R_env R_base H4 H7 :=
                msStep_trans (v2Sem_to_noDangling hm4)
                  (fun q hq => ilam_live_full hm4 q
                    (by split
                        · exact ilam_supp_add1 (ilam_supp_add1 (ilam_supp_list hq))
                        · exact ilam_supp_add1 (ilam_supp_add1
                            (ilam_supp_add1 (ilam_supp_list hq)))))
                  (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst5)))
                  (msStep_trans (v2Sem_to_noDangling hm5)
                    (fun q hq => ilam_live_full hm5 q
                      (ilam_supp_add1 (ilam_supp_add1 (ilam_supp_list hq))))
                    (msStep_drop_list (msStep_drop_add1 hst6)) (msStep_drop_list hst7))
              exact hCleanErr hLe04 hDisj04
                (msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst04
                  (msStep_drop_add1 hst47))
                (msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst14 hst47)
                (hdy5.2.2.2.1.trans hLp4) (hdy5.2.2.2.2.1.trans hRec4)
                (hdy5.2.2.2.2.2.1.trans hMax4) hFv4 (hm7 hD7))
            (fun hdsNe hm4Ok => ?_)
          obtain ⟨uE, _, hSortRel⟩ := hds hdsNe
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4Ok)
            (v2Sem_dec_ok (extInv := extInv) hm4Ok extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
          have hm5' := hm5 hD5
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
            (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
          have hm6' := hm6 hD6
          have hCp4 := v2CtxCompatCastB_of_callStep hst4 hCp3
          obtain ⟨s', htrS, _, hdeqS⟩ :=
            hSortRel.2.2.2.2.2.2 Δcur dt' (.sort uDt) hwfC (fun _ => hCp4) htrDt3 hcbDt3 hdtS3
          cases htrS with
          | @sort _ _ uD _ =>
            have hdSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δcur.toVCtx d' (.sort uD) := .defeq huDtLe hdeqS hdDt3
            have huDLe : uD.eval v ≤ 8 := by
              have h7 := v2_hasTypeCastB_sort_le7 G hvPos hwfC
                (IsDefEqCastB.trans (.symm hdeqS) hdeqS)
              omega
            have hst46 : MsStep cfg.R_env (rcAdd1 R_cur dRaw) H4 H6 :=
              msStep_trans (v2Sem_to_noDangling hm4Ok)
                (fun q hq => ilam_live_full hm4Ok q (ilam_supp_add1 (ilam_supp_add1 hq)))
                (msStep_drop_add1 hst5) hst6
            have hdL4 := liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _)
              (reach_weaken_add1 reach_add1_root) hdL3
            have hdL6 := liveExprIn_mono_on hst46 (heapClosed_reach H4 _) reach_add1_root hdL4
            exact ilam_afterChk (extInv := extInv) hcl hLkNi hClean extMono extFramed hm0 hm1
              hSave hFvIn0 hQ hVlen hPlen
              ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hDomNo, hDomS7, hStore,
               hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrC.1, hBvrC.2, hfvsEq ▸ hNoDom,
               hNoC.2, hfvsEq ▸ hlcDom, hfvsEq ▸ hS7Dom, hS6C.2,
               fun _ => ⟨hLpL ▸ (hIo0C rfl).1, (hIo0C rfl).2.2⟩⟩
              ⟨fun id d h => hst4.1 id d (hst3.1 id d h), hDisj04,
               msStep_trans (v2Sem_to_noDangling hmL) (ilam_live_full hmL) hstL4
                 (msStep_drop_add1 hst46),
               msStep_trans (v2Sem_to_noDangling hm0) (ilam_live_full hm0) hst04
                 (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst46))),
               msStep_trans (v2Sem_to_noDangling hm1) (ilam_live_full hm1) hst14
                 (msStep_drop_list (msStep_drop_add1 hst46)),
               hLp4, hRec4, hMax4, hFv4, hm6', hCp4, hfvsEq ▸ hdL6, hfvsEq ▸ htrD3, hfvsEq ▸ hcbD3,
               huDLe, hdSort,
               fun _ => ⟨dtE, uE, hfvsEq ▸ v2SemInferRel_mono_fvSt hst4.1 hRelDt, hSortRel⟩,
               fun h => by cases h⟩
              (fun {bs' bsV' ptrs' fvSt' dyn' H' A' F' m' e' fd' fs' fc' capB'} => by
                rw [hDepB]
                exact ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (ptrs := ptrs') (fvStL := fvSt')
                  (dynL := dyn') (HL := H') (AL := A') (FL := F') (mL := m') (e := e')
                  (fd := fd') (fs := fs') (fc := fc') (capB := capB'))
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have ⟨hwfC, _⟩ := ilam_wf_parts hm2Ok
        obtain ⟨d', body', uD, Bcur, htrDomInst, hcbDomInst, huDLe, hDSort, htrB, hcbB, hBodyT⟩ :=
          ilam_loop_ioTrue_prep G hvPos hwfC hVlen hReb hVfst hNd hFresh hBvrC.1 (hIo1C rfl)
        exact ilam_afterChk (extInv := extInv) hcl hLkNi hClean extMono extFramed hm0 hm1
          hSave hFvIn0 hQ hVlen hPlen
          ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hDomNo, hDomS7, hStore,
           hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrC.1, hBvrC.2, hfvsEq ▸ hNoDom,
           hNoC.2, hfvsEq ▸ hlcDom, hfvsEq ▸ hS7Dom, hS6C.2, fun h => Bool.noConfusion h⟩
          ⟨fun _ _ h => h, hDisj0, hst2, hst02, hst12, hLpL, hRecL, hMaxL, hFvL, hm2Ok, hCpL,
           hfvsEq ▸ hdL2, hfvsEq ▸ htrDomInst, hfvsEq ▸ hcbDomInst, huDLe, hDSort,
           fun h => Bool.noConfusion h, fun _ => ⟨body', Bcur, htrB, hcbB, hBodyT⟩⟩
          (fun {bs' bsV' ptrs' fvSt' dyn' H' A' F' m' e' fd' fs' fc' capB'} => by
            rw [hDepB]
            exact ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (ptrs := ptrs') (fvStL := fvSt')
              (dynL := dyn') (HL := H') (AL := A') (FL := F') (mL := m') (e := e')
              (fd := fd') (fs := fs') (fc := fc') (capB := capB'))
    · have hNL : ∀ bn d b bi, curE ≠ .lam bn d b bi := fun bn d b bi h => hL ⟨bn, d, b, bi, h⟩
      dsimp only [leanTcInferLambdaLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL heL
          fun tag _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hne6 : tag ≠ 6#32 := fun h => by
        obtain ⟨bn, d, b, bi, hc⟩ := h6 h; exact hNL bn d b bi hc
      rw [ite_eq_right hne6]
      exact v2Ilam_exit_branch G hmE hConst hvPos hcl hLkNi hClean hMkPi extMono extFramed ih
        hk hM0 hm0 hm1 hSave hFvIn0 hQ hVlen hPlen
        ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hDomNo,
         hDomS7, hStore, hDomRels, htok, hPtrs, hLe0, hDisj0, hSt0L, hSt1L, hLpL, hRecL, hMaxL,
         hFvL, hmL, hCpL, heL, hBvrC, hNoC, hS6C, hIo0C, hIo1C⟩

public section

/-- Rank 5 (`kBudget 0 k 5 0`): `lean__tc_infer_lambda` for BOTH `io = false` and `io = true`! -/
theorem v2Rank_inferLambda {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k0 : Nat}
      {x : BitVec 64} {xE : LkExpr} {m0 : Mem 64} {Q0 : Post [i64]},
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
    (hUnfold : ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k0 : Nat}
      {x : BitVec 64} {xE : LkExpr} {m0 : Mem 64} {Q0 : Post [i64]},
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
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
              H' R1 A1 F1 Δ1 k1 m') ∨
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
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt : SfFVarStore} {dyn : SfTcDyn} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {A : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F : Mem 64 → Prop} {Δ : VLCtx} {k : Nat}
    {e : BitVec 64} {io : Bool} {nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
    {m : Mem 64} {Q : Post tExpE} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS6 : v2Sort6Bound lps v (.lam nm domE bodyE bi))
    (he : LiveExprIn H e (.lam nm domE bodyE bi)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.lam nm domE bodyE bi)) (hNo : tcNoLitProjMData (.lam nm domE bodyE bi) = true)
    (hIo0 : io = false → dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.lam nm domE bodyE bi) ∧
      ∀ id, v2LkExprHasFVar id (.lam nm domE bodyE bi) → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → ∃ e' T, TrExprS env cfg.lkenv lps Δ (.lam nm domE bodyE bi) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        Δ (.lam nm domE bodyE bi) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.lam nm domE bodyE bi) tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_infer_lambda" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_lambda ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_inferRem_intro hFn ?_
  change leanTcInferLambdaSpec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
    (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferLambdaSpec, mRd64]
  obtain ⟨⟨R1, hR1⟩, _, _, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, hR1, ?_⟩
  refine v2_inferLctxSave (extInv := extInv) hClean extMono hm fun H1 m1 hext1 hm1 hSave => ?_
  have hLiveHead : ∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head)) q →
      LkLiveObjAtH H q := by
    rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
      _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
    intro q hq
    have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env R p) q := by
      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq
      unfold UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit
      by_cases h : q = dyn.head <;> simp [h] at hq ⊢ <;> omega
    rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
    rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)
  have hSave1 : ∀ {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
      {R' : BitVec 64 → Nat} {Δ' : VLCtx} {k' : Nat} {m' : Mem 64},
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
            H' (rcAdd1 R' dyn'.head) A F Δ k' m'' :=
    fun hle hdisj hst => hSave hle hdisj (msStep_trans (v2Sem_to_noDangling hm) hLiveHead
      (msStep_of_heapExt hext1) hst)
  have hFvIn0 : ∀ id, v2LkExprHasFVar id (.lam nm domE bodyE bi) → Δ.lookupFVar id ≠ none := by
    cases io
    · exact (hIo0 rfl).2.2
    · obtain ⟨e', _, htr, _, _⟩ := hIo1 rfl
      exact v2TrExprS_hasFVar_lookup hNo htr
  refine ⟨ilamDepth (.lam nm domE bodyE bi),
    ilam_loop G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold hMkPi extMono extFramed ih
      hk hM0 hm hm1 hSave1 hFvIn0 hQ (ilamDepth (.lam nm domE bodyE bi))
      (.lam nm domE bodyE bi) rfl (bs := []) (bsV := []) (ptrs := [])
      rfl rfl (fun _ hj => by cases hj) List.nodup_nil (fun _ h => by cases h)
      (fun _ h => by cases h)
      (fun _ hj => by cases hj) (fun _ hj => by cases hj) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ hj => by cases hj)
      (objVecTok_empty A F) rfl (fun _ hj => by cases hj) (fun _ _ h => h) (fun _ _ h _ => h)
      (msStep_of_heapExt hext1) (msStep_refl _ _ _) rfl rfl rfl hFv7 hm1 hCp
      (liveExprIn_mono hext1.1 he)
      (reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
        ⟨(liveFootprint_reach (v2Sem_to_noDangling hm) (ilam_live_full hm)).2,
         (liveFootprint_reach (v2Sem_to_noDangling hm) (ilam_live_full hm)).1⟩
        (msStep_of_heapExt hext1) (fun _ h => TwoZoneReach.root h) _ hRe))
      (by simpa [lkExprLC] using hlc) hNo hS6
      (fun hio0 => ⟨(hIo0 hio0).1, (hIo0 hio0).2.1⟩) (fun hio1 => hIo1 hio1)⟩

end

#assert_std3 v2Rank_inferLambda

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLam
