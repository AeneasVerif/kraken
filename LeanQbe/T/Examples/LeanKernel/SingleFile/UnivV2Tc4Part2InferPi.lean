/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiExit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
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
(`SingleFile/UnivV2Tc4Part2InferPi`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPi

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone Core.Cert
open Env.Spec
open TypeChecker.Spec TypeChecker.Infer TypeChecker.Whnf TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpBase (rcAddList)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs
  ObjVecTok objVecTok_empty)
open UnivTcInferCoreWpBase (vLCtxToVCtx_append)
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
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2DeltaMeta (v2Tc4_vExprLevelEquiv_isDefEqCastB)
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta
open UnivV2Tc4Part2InferPiMeta
open UnivV2Tc4Part2InferPiExit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferPi leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_inc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_ctorGet :
    Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_binderInfo :
    Extern.mk "lk_expr_binder_info" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objVecFree :
    Extern.mk "lk_tc_obj_vec_free" t3 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_instRev :
    Extern.mk "lk_expr_instantiate_rev" t4 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkCdeclFresh :
    Extern.mk "lk_lctx_mk_cdecl_fresh" inferT5i [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkSort :
    Extern.mk "lk_expr_mk_sort" t2 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkImax :
    Extern.mk "lk_level_mk_imax" t4 [i64] ∈ lkTcFullRecMod.externs := by mext

/-! ## 1. Dual-`ObjVecTok` Swapping & Level `mkIMax` Helpers -/

private theorem ipi_lookupFVar_mem (fid : LkName) :
    ∀ (es : List (Option LkName × VLocalDecl)),
      vLCtxLookupFVar es fid ≠ none → ∃ d, (some fid, d) ∈ es
  | [], h => False.elim (h rfl)
  | (none, d0) :: rest, h => by
      cases d0 with
      | vlam _ =>
        cases h2 : vLCtxLookupFVar rest fid with
        | none => simp [vLCtxLookupFVar, h2] at h
        | some _ =>
          obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid rest (by rw [h2]; simp)
          exact ⟨d, List.mem_cons_of_mem _ hd⟩
      | vlet _ _ =>
        simp only [vLCtxLookupFVar] at h
        obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid rest h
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
            obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid rest (by rw [h2]; simp)
            exact ⟨d, List.mem_cons_of_mem _ hd⟩
        | vlet _ _ =>
          simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid rest h
          exact ⟨d, List.mem_cons_of_mem _ hd⟩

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

private theorem rcAddList_comm (R : BitVec 64 → Nat) (xs ys : List (BitVec 64)) :
    rcAddList (rcAddList R xs) ys = rcAddList (rcAddList R ys) xs := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp only [rcAddList]; rw [ih, rcAddList_add1_comm]

private theorem rcAdd1_le (R : BitVec 64 → Nat) (x q : BitVec 64) : R q ≤ rcAdd1 R x q := by
  unfold rcAdd1; split <;> omega

private theorem rcAddList_le (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (q : BitVec 64) :
    R q ≤ rcAddList R ps q := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [rcAddList, rcAdd1]; split <;> omega

private theorem ipi_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; have := rcAdd1_le R x q; omega

private theorem ipi_supp_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)} {q : BitVec 64}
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

private theorem reach_weaken_list {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {ps : List (BitVec 64)} {y : BitVec 64} (h : RcReachMs R_env R H y) :
    RcReachMs R_env (rcAddList R ps) H y :=
  heapReach_mono_root
    (fun q hq => by unfold rcSupp rcFull at hq ⊢; have := rcAddList_le R ps q; omega) _ h

private theorem ipi_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem ipi_wf_parts {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx ∧
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

private abbrev PiBItem := LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel

private theorem ipi_trExprS_eq_trCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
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

private def ipiDepth : LkExpr → Nat
  | .forallE _ _ b _ => ipiDepth b + 1
  | _ => 1

private theorem ipi_step_dec3_err {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    {fvSt0 fvSt' : SfFVarStore} {dyn0 dyn' : SfTcDyn} {H0 H1 H' : LkHeapMap}
    {R0 : BitVec 64 → Nat} {A0 A1' A2' : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {F0 F1' F2' : Mem 64 → Prop} {Δ0 Δ' : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 m' : Mem 64} {Q : Post tExpE}
    {fd' fs' fc' ud' us' uc' dRaw dt s1 : BitVec 64} {capBF' capBU' : Nat}
    {fPtrs' uPtrs' : List (BitVec 64)} {ec : BitVec 32}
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
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt1 : SfFVarStore} {dyn1 : SfTcDyn} {H2 : LkHeapMap}
      {R2 : BitVec 64 → Nat} {Δ1 : VLCtx} {k1 : Nat} {m2 : Mem 64},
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
    (hQ : ∀ ok r err fvSt1 dyn1 H2 m2,
      v2SemCallStep cfg Δ0 fvSt0 fvSt1 dyn0 dyn1 R0 H0 H2 →
      v2FvStSort7 lps v fvSt1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H2 (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m2 →
      (ok = true → ∃ tyE, LiveExprIn H2 r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt1 io e0E tyE) →
      Q (ok, r, err, ()) m2)
    (htokF' : ObjVecTok A0 F0 fd' fs' fc' capBF' fPtrs' A1' F1')
    (htokU' : ObjVecTok A1' F1' ud' us' uc' capBU' uPtrs' A2' F2')
    (hle' : SfFVarStore.Le fvSt0 fvSt')
    (hdisj' : ∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hst0' : MsStep cfg.R_env R0 H0 H')
    (hst1' : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H')
    (hlp' : dyn'.lpP = dyn0.lpP) (hrec' : dyn'.recD = dyn0.recD)
    (hmax' : dyn'.maxRecD = dyn0.maxRecD) (hfv' : v2FvStSort7 lps v fvSt')
    (hm' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAdd1 (rcAdd1 (rcAdd1
        (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs') uPtrs') dRaw) dt) s1)
      A2' F2' Δ' k m') :
    cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, ud', us', ())
            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
              (cfg.rt, fd', fs', ())
              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))))) m' := by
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
  have hst'c : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H' Hc :=
    msStep_trans (v2Sem_to_noDangling hm')
      (fun q hq => ipi_live_full hm' q
        (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq))))))
      (msStep_drop_list (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hsta))))
      (msStep_trans (v2Sem_to_noDangling hma')
        (fun q hq => ipi_live_full hma' q
          (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq)))))
        (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hstb)))
        (msStep_drop_list (msStep_drop_list hstc)))
  exact v2Ipi_clean (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htokF' htokU'
    (fun _ => Nat.le_refl _) hle' hdisj'
    (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst0' (msStep_drop_add1 hst'c))
    (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst1' hst'c)
    hlp' hrec' hmax' hfv' (hmc hDc)
    fun H4 m4 _ hst hfv hm4 => hQ false 0#64 ec _ _ H4 m4 hst hfv hm4 fun h => by cases h

private theorem ipi_step_bsNext_props {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ0 : VLCtx} {io : Bool} {e0E domRaw bodyRaw dtE : LkExpr}
    {bn fid : LkName} {bi : LkBinderInfo} {d' : VExpr} {uD uDom' : VLevel} {uDomE : LkLevel}
    {bs : List PiBItem} {bsV : List (LkName × VLocalDecl)} {fvStL fvSt4 : SfFVarStore}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hVlen : bsV.length = bs.length)
    (hReb : e0E = v2IpiRebuild bs (.forallE bn domRaw bodyRaw bi))
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hNotΔ0 : ∀ b ∈ bs, Δ0.lookupFVar b.1 = none)
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 =
        bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hStore : ∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1))
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dt0 u', lkLevelToVLevel lps bs[j].2.2.2.2.2 = some u' ∧
        (∀ id, v2LkExprHasFVar id dt0 → fvStL id ≠ none) ∧
        v2SemInferRel bud env lkenv lps v fvStL io bs[j].2.2.2.1 dt0 ∧
        v2SemWhnfRel bud env lkenv lps v fvStL dt0 (.sort bs[j].2.2.2.2.2))
    (hBvrDom : domRaw.structLooseBVarRange ≤ bs.length)
    (hlcDom : lkExprLC (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hleL4 : SfFVarStore.Le fvStL fvSt4)
    (hCp4 : v2CtxCompatCastB bud env lkenv lps v fvSt4 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩)
    (huDom' : lkLevelToVLevel lps uDomE = some uDom')
    (hFvDt4 : ∀ id, v2LkExprHasFVar id dtE → fvSt4 id ≠ none)
    (hInfDom4 : v2SemInferRel bud env lkenv lps v fvSt4 io
      (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) dtE)
    (hSortDom4 : v2SemWhnfRel bud env lkenv lps v fvSt4 dtE (.sort uDomE))
    (htrD4 : TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d')
    (hcbD4 : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d')
    (huDLe : uD.eval v ≤ 8)
    (hDSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx d' (.sort uD))
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hfidNone : fvSt4 fid = none)
    (hfidNotΔ : ∀ d, (some fid, d) ∉ (vLCtxOfBinders bsV ++ Δ0.entries)) :
    let domInst := domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true
    let fvSt6 : SfFVarStore := fun id => if id = fid then some (.cdecl domInst) else fvSt4 id
    let bsNext : List PiBItem := bs ++ [(fid, bn, domRaw, domInst, bi, uDomE)]
    let bsVNext : List (LkName × VLocalDecl) := bsV ++ [(fid, .vlam d')]
    have hVlenN : bsVNext.length = bsNext.length := by simp [bsNext, bsVNext, hVlen]
    e0E = v2IpiRebuild bsNext bodyRaw ∧
    (∀ (j : Nat) (hj : j < bsNext.length), (bsVNext[j]'(hVlenN.symm ▸ hj)).1 = bsNext[j].1) ∧
    (bsNext.map Prod.fst).Nodup ∧ (∀ b ∈ bsNext, ¬ v2LkExprHasFVar b.1 e0E) ∧
    (∀ b ∈ bsNext, Δ0.lookupFVar b.1 = none) ∧
    (∀ (j : Nat) (hj : j < bsNext.length),
      bsNext[j].2.2.2.1 =
        bsNext[j].2.2.1.instantiatePure 0 ((bsNext.map fun x => LkExpr.fvar x.1).take j) true) ∧
    (∀ (j : Nat) (hj : j < bsNext.length), bsNext[j].2.2.1.structLooseBVarRange ≤ j) ∧
    (∀ b ∈ bsNext, fvSt6 b.1 = some (.cdecl b.2.2.2.1)) ∧
    (∀ (j : Nat) (hj : j < bsNext.length),
      ∃ dt0 u', lkLevelToVLevel lps bsNext[j].2.2.2.2.2 = some u' ∧
        (∀ id, v2LkExprHasFVar id dt0 → fvSt6 id ≠ none) ∧
        v2SemInferRel bud env lkenv lps v fvSt6 io bsNext[j].2.2.2.1 dt0 ∧
        v2SemWhnfRel bud env lkenv lps v fvSt6 dt0 (.sort bsNext[j].2.2.2.2.2)) ∧
    v2CtxCompatCastB bud env lkenv lps v fvSt6 ⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ := by
  intro domInst fvSt6 bsNext bsVNext hVlenN
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hLe46 : SfFVarStore.Le fvSt4 fvSt6 := fun id d hd => by
    dsimp only [fvSt6]; by_cases hEq : id = fid
    · subst hEq; rw [hfidNone] at hd; cases hd
    · rw [ite_eq_right hEq]; exact hd
  have hfidNotΔ0 : Δ0.lookupFVar fid = none := by
    have hmem := fun d hm => hfidNotΔ d (List.mem_append_right _ hm)
    cases hlu : vLCtxLookupFVar Δ0.entries fid with
    | none => exact hlu
    | some _ =>
      exfalso; obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid Δ0.entries (by rw [hlu]; simp)
      exact hmem d hd
  have hfidNotInBs : fid ∉ fids := fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have h1 := hleL4 _ _ (hStore b hb); rw [hfidNone] at h1; cases h1
  have hfidNotE0 : ¬ v2LkExprHasFVar fid e0E := fun hf => absurd hfidNotΔ0 (hFvIn0 fid hf)
  have hΔNext : (⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ : VLCtx) = Δcur.pushLam (some fid) d' := by
    simp [Δcur, bsVNext, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
  have hCp6Cur : v2CtxCompatCastB bud env lkenv lps v fvSt6 Δcur := by
    have hFrΔcur : ∀ id, Δcur.lookupFVar id ≠ none → id ≠ fid := fun id hlu hEq => by
      subst hEq; obtain ⟨d, hd⟩ := ipi_lookupFVar_mem id Δcur.entries hlu
      exact hfidNotΔ d hd
    exact ⟨fun id d e' hd hlu => hCp4.1 id d e' (by
        dsimp only [fvSt6] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu,
      fun id d e' hd hlu => hCp4.2 id d e' (by
        dsimp only [fvSt6] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu⟩
  have hCp6Next : v2CtxCompatCastB bud env lkenv lps v fvSt6 (Δcur.pushLam (some fid) d') :=
    v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hCp6Cur (by simp [fvSt6, domInst]) hlcDom
      (fun entry hmem hEq => hfidNotΔ entry.2
        (by rcases entry with ⟨o, d0⟩; dsimp only at hEq; subst hEq; exact hmem))
      htrD4 hcbD4 huDLe hDSort
  refine ⟨by rw [v2IpiRebuild_snoc]; exact hReb,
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
    fun b hb => (List.mem_append.mp hb).elim (fun h1 => hLe46 _ _ (hleL4 _ _ (hStore b h1)))
      (fun h2 => by rw [List.mem_singleton.mp h2]; simp [fvSt6]),
    fun j hj => by
      by_cases hjB : j < bs.length
      · simp only [bsNext, List.getElem_append_left hjB]
        obtain ⟨dt0, u', hu', hFv0, h1, h2⟩ := hDomRels j hjB
        exact ⟨dt0, u', hu', fun id hid => by
            have hne := hFv0 id hid
            cases h0 : fvStL id with
            | none => exact absurd h0 hne
            | some d => rw [hLe46 id d (hleL4 id d h0)]; simp,
          v2SemInferRel_mono_fvSt (fun id d h => hLe46 id d (hleL4 id d h)) h1,
          v2SemWhnfRel_mono_fvSt (fun id d h => hLe46 id d (hleL4 id d h)) h2⟩
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simp only [bsNext, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_singleton]
        exact ⟨dtE, uDom', huDom', fun id hid => by
            have hne := hFvDt4 id hid
            cases h0 : fvSt4 id with
            | none => exact absurd h0 hne
            | some d => rw [hLe46 id d h0]; simp,
          v2SemInferRel_mono_fvSt hLe46 hInfDom4, v2SemWhnfRel_mono_fvSt hLe46 hSortDom4⟩,
    hΔNext.symm ▸ hCp6Next⟩

private theorem ipi_step_ptrsNext {ro cfg rawBase extInv bud env lps v pfx0 ng0
    fvStL fvSt4 fvSt6 dynL dyn4 dyn6 HL H5 H6 H9 R0 A2 A2' A2'' F2 F2' F2'' Δcur Δ6 k mL m5 m6}
    {bn fid : LkName} {domRaw bodyRaw domInst : LkExpr} {bi : LkBinderInfo} {uDomE : LkLevel}
    {bs : List PiBItem} {fPtrs uPtrs : List (BitVec 64)}
    {e eb dRaw dt s1 uP fvRaw : BitVec 64} {dyn0 : SfTcDyn}
    (hFlen : fPtrs.length = bs.length) (hUlen : uPtrs.length = bs.length)
    (hmL : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) A2 F2 Δcur k mL)
    (hm5U' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4 H5
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) (uPtrs ++ [uP]))
        dRaw) dt) s1) A2' F2' Δcur k m5)
    (hm6N : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6 H6
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) (fPtrs ++ [fvRaw]))
        (uPtrs ++ [uP])) dRaw) dt) s1) A2'' F2'' Δ6 k m6)
    (hFPtrs : ∀ (j : Nat) (hj : j < fPtrs.length),
      LiveExprIn HL fPtrs[j] (.fvar (bs[j]'(hFlen ▸ hj)).1) ∧
      RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL fPtrs[j])
    (hUPtrs : ∀ (j : Nat) (hj : j < uPtrs.length),
      LiveLevelIn HL uPtrs[j] (bs[j]'(hUlen ▸ hj)).2.2.2.2.2 ∧
      (bs[j]'(hUlen ▸ hj)).2.2.2.2.2.DepthBounded ∧
      RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL uPtrs[j])
    (hReL : RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL e)
    (hstL5 : MsStep cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL H5)
    (hst6 : MsStep cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1
      (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1) H5 H6)
    (hst69 : MsStep cfg.R_env
      (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) (fPtrs ++ [fvRaw])) (uPtrs ++ [uP])) H6 H9)
    (hfvL6 : LiveExprIn H6 fvRaw (.fvar fid))
    (huL5 : LiveLevelIn H5 uP uDomE) (hdbU : uDomE.DepthBounded)
    (hRebP : ∀ R', RcReachMs cfg.R_env R' H6 e → RcReachMs cfg.R_env R' H6 eb)
    (hebL6 : LiveExprIn H6 eb bodyRaw) :
    let R_next := rcAddList (rcAddList (rcAdd1 R0 dyn0.head) (fPtrs ++ [fvRaw])) (uPtrs ++ [uP])
    let bsNext : List PiBItem := bs ++ [(fid, bn, domRaw, domInst, bi, uDomE)]
    (∀ (j : Nat) (hj : j < (fPtrs ++ [fvRaw]).length),
      LiveExprIn H9 ((fPtrs ++ [fvRaw])[j]'hj)
        (.fvar (bsNext[j]'(by simp [bsNext, hFlen] at hj ⊢; omega)).1) ∧
      RcReachMs cfg.R_env R_next H9 ((fPtrs ++ [fvRaw])[j]'hj)) ∧
    (∀ (j : Nat) (hj : j < (uPtrs ++ [uP]).length),
      LiveLevelIn H9 ((uPtrs ++ [uP])[j]'hj)
        (bsNext[j]'(by simp [bsNext, hUlen] at hj ⊢; omega)).2.2.2.2.2 ∧
      (bsNext[j]'(by simp [bsNext, hUlen] at hj ⊢; omega)).2.2.2.2.2.DepthBounded ∧
      RcReachMs cfg.R_env R_next H9 ((uPtrs ++ [uP])[j]'hj)) ∧
    LiveExprIn H9 eb bodyRaw ∧ RcReachMs cfg.R_env R_next H9 eb := by
  intro R_next bsNext
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
  have hstL9 : MsStep cfg.R_env R_cur HL H9 :=
    msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hstL5
      (msStep_trans (v2Sem_to_noDangling hm5U')
        (fun q hq => ipi_live_full hm5U' q (by
          rw [← rcAddList_snoc]
          exact ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq)))))
        (by
          have h := msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6))
          rw [← rcAddList_snoc] at h; exact msStep_drop_add1 h)
        (by
          have h := hst69
          rw [← rcAddList_snoc, ← rcAddList_snoc, rcAddList_add1_comm] at h
          exact msStep_drop_add1 (msStep_drop_add1 h)))
  have hReb6N : RcReachMs cfg.R_env R_next H6 eb := by
    have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ipi_live_full hmL)
    have hstL6 : MsStep cfg.R_env R_cur HL H6 :=
      msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hstL5
        (by have h := msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6))
            rw [← rcAddList_snoc] at h; exact msStep_drop_add1 h)
    have hRe6' : RcReachMs cfg.R_env R_next H6 e := by
      dsimp only [R_next]; rw [← rcAddList_snoc, ← rcAddList_snoc, rcAddList_add1_comm]
      exact reach_weaken_add1 (reach_weaken_add1
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL6 (fun _ h => TwoZoneReach.root h) _ hReL))
    exact hRebP _ hRe6'
  have hfp6 := liveFootprint_reach (v2Sem_to_noDangling hm6N)
    (fun q hq => ipi_live_full hm6N q (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq))))
  refine ⟨fun j hj => ?_, fun j hj => ?_,
    liveExprIn_mono_on hst69 (heapClosed_reach H6 _) hReb6N hebL6,
    UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩
      hst69 (fun _ h => TwoZoneReach.root h) _ hReb6N⟩
  · by_cases hjP : j < fPtrs.length
    · have hgl : (fPtrs ++ [fvRaw])[j]'hj = fPtrs[j]'hjP := List.getElem_append_left hjP
      have hgb : (bsNext[j]'(by simp [bsNext, hFlen] at hj ⊢; omega)).1 =
          (bs[j]'(by omega)).1 := by
        simp [bsNext, List.getElem_append_left (by omega : j < bs.length)]
      rw [hgl, hgb]; have hpL := hFPtrs j hjP
      have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ipi_live_full hmL)
      refine ⟨liveExprIn_mono_on hstL9 (heapClosed_reach HL _) hpL.2 hpL.1, ?_⟩
      dsimp only [R_next]; rw [← rcAddList_snoc, ← rcAddList_snoc, rcAddList_add1_comm]
      exact reach_weaken_add1 (reach_weaken_add1
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL9 (fun _ h => TwoZoneReach.root h) _ hpL.2))
    · have hjEq : j = fPtrs.length := by simp at hj; omega
      subst hjEq
      have hgl : (fPtrs ++ [fvRaw])[fPtrs.length]'hj = fvRaw := by simp
      have hgb : (bsNext[fPtrs.length]'(by simp [bsNext, hFlen])).1 = fid := by
        simp [bsNext, hFlen]
      rw [hgl, hgb]
      have hfvR : RcReachMs cfg.R_env R_next H6 fvRaw := by
        dsimp only [R_next]; rw [← rcAddList_snoc R_base fPtrs fvRaw, rcAddList_add1_comm]
        exact reach_add1_root
      exact ⟨liveExprIn_mono_on hst69 (heapClosed_reach H6 _) hfvR hfvL6,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩
          hst69 (fun _ h => TwoZoneReach.root h) _ hfvR⟩
  · by_cases hjP : j < uPtrs.length
    · have hgl : (uPtrs ++ [uP])[j]'hj = uPtrs[j]'hjP := List.getElem_append_left hjP
      have hgb : (bsNext[j]'(by simp [bsNext, hUlen] at hj ⊢; omega)).2.2.2.2.2 =
          (bs[j]'(by omega)).2.2.2.2.2 := by
        simp [bsNext, List.getElem_append_left (by omega : j < bs.length)]
      rw [hgl, hgb]; have hpL := hUPtrs j hjP
      have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ipi_live_full hmL)
      refine ⟨liveLevelIn_mono_on hstL9 (heapClosed_reach HL _) hpL.2.2 hpL.1, hpL.2.1, ?_⟩
      dsimp only [R_next]; rw [← rcAddList_snoc, ← rcAddList_snoc, rcAddList_add1_comm]
      exact reach_weaken_add1 (reach_weaken_add1
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL9 (fun _ h => TwoZoneReach.root h) _ hpL.2.2))
    · have hjEq : j = uPtrs.length := by simp at hj; omega
      subst hjEq
      have hgl : (uPtrs ++ [uP])[uPtrs.length]'hj = uP := by simp
      have hgb : (bsNext[uPtrs.length]'(by simp [bsNext, hUlen])).2.2.2.2.2 = uDomE := by
        simp [bsNext, hUlen]
      rw [hgl, hgb]
      have huR5 : RcReachMs cfg.R_env
          (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList R_base fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1)
          H5 uP :=
        reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1
          (by rw [← rcAddList_snoc]; exact reach_add1_root)))
      have huL6 := liveLevelIn_mono_on hst6 (heapClosed_reach H5 _) huR5 huL5
      have huR6 : RcReachMs cfg.R_env R_next H6 uP := by
        dsimp only [R_next]; rw [← rcAddList_snoc]; exact reach_add1_root
      exact ⟨liveLevelIn_mono_on hst69 (heapClosed_reach H6 _) huR6 huL6, hdbU,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp6.2, hfp6.1⟩
          hst69 (fun _ h => TwoZoneReach.root h) _ huR6⟩

private theorem ipi_step_dec3_getBody {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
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
    {fvSt6 : SfFVarStore} {dyn6 : SfTcDyn} {H6 : LkHeapMap} {R_next : BitVec 64 → Nat}
    {A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F2 : Mem 64 → Prop} {Δ : VLCtx} {k : Nat}
    {m6 : Mem 64} {e dRaw dt s1 : BitVec 64} {bn : LkName} {domRaw bodyRaw : LkExpr}
    {bi : LkBinderInfo} {K : BitVec 64 → Mem 64 → Prop}
    (hm6 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6 H6
      (rcAdd1 (rcAdd1 (rcAdd1 R_next dRaw) dt) s1) A2 F2 Δ k m6)
    (he6 : LiveExprIn H6 e (.forallE bn domRaw bodyRaw bi))
    (hRe6 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R_next dRaw) dt) s1) H6 e)
    (hK : ∀ eb H9 m9,
      MsStep cfg.R_env R_next H6 H9 →
      LiveExprIn H6 eb bodyRaw →
      (∀ R', RcReachMs cfg.R_env R' H6 e → RcReachMs cfg.R_env R' H6 eb) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6 H9 R_next A2 F2 Δ k m9 →
      K eb m9) :
    cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
      (cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_ctor_get" [i64, i32] t1
        (e, 2#32, ()) (fun r =>
          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw (K r.1))))) m6 := by
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_dec_scalar_ok hm6 fun _ _ => ?_)
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 he6 hRe6
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩))))))))))))
      fun eb hRebP _ _ _ _ _ _ _ _ _ _ _ hF2 _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hebL6 := hF2 bn domRaw bodyRaw bi rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
    (v2Sem_dec_ok (extInv := extInv) hm6 extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
  have hm7' := hm7 hD7
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7')
    (v2Sem_dec_ok (extInv := extInv) hm7' extMono extFramed fun _ H8 m8 hst8 hm8 hD8 => ?_)
  have hm8' := hm8 hD8
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm8')
    (v2Sem_dec_ok (extInv := extInv) hm8' extMono extFramed fun _ H9 m9 hst9 hm9 hD9 => ?_)
  have hst69 : MsStep cfg.R_env R_next H6 H9 :=
    msStep_trans (v2Sem_to_noDangling hm6)
      (fun q hq => ipi_live_full hm6 q (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq))))
      (msStep_drop_add1 (msStep_drop_add1 hst7))
      (msStep_trans (v2Sem_to_noDangling hm7')
        (fun q hq => ipi_live_full hm7' q (ipi_supp_add1 (ipi_supp_add1 hq)))
        (msStep_drop_add1 hst8) hst9)
  exact hK eb H9 m9 hst69 hebL6 hRebP (hm9 hD9)

private theorem ipi_step_get_inc_u {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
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
    {fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {H4 : LkHeapMap} {R_pre : BitVec 64 → Nat}
    {A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F2 : Mem 64 → Prop} {Δ : VLCtx} {k : Nat}
    {m4 : Mem 64} {s1 : BitVec 64} {uDomE : LkLevel} {K : BitVec 64 → Mem 64 → Prop}
    (hm4 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4 H4
      (rcAdd1 R_pre s1) A2 F2 Δ k m4)
    (hs1 : LiveExprIn H4 s1 (.sort uDomE))
    (hK : ∀ uP H5 m5, LkHeapExt H4 H5 → LiveLevelIn H5 uP uDomE →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4 H5
        (rcAdd1 (rcAdd1 R_pre s1) uP) A2 F2 Δ k m5 → K uP m5) :
    cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) s1 0#32 (fun u =>
      cInc (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) u (K u)) m4 := by
  dsimp only [cGet, cInc]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm4)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm4 hs1 reach_add1_root
      (Or.inl ⟨rfl, uDomE, rfl⟩) fun uP _ hS0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have huL4 := hS0 uDomE rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm4)
    (v2Sem_inc_ok hm4 extMono (v2Ipi_liveLevel_liveObjAtH huL4) fun H5 m5 hext5 hm5 hD5 =>
      hK uP H5 m5 hext5 (liveLevelIn_mono hext5.1 huL4) (hm5 hD5))

private theorem ipi_step_afterSort {ro : RoState} {Ψ : CodeSpecEnv}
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
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : ∀ {fvSt' dyn' H' R' Δ' k' m'}, SfFVarStore.Le fvSt0 fvSt' →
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
    {bs : List PiBItem} {bsV : List (LkName × VLocalDecl)}
    {fPtrs uPtrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1 F2 : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capBF : Nat} {ud usz uc : BitVec 64} {capBU : Nat}
    (hVlen : bsV.length = bs.length) (hFlen : fPtrs.length = bs.length)
    (hUlen : uPtrs.length = bs.length)
    (hPrev : e0E = v2IpiRebuild bs (.forallE bn domRaw bodyRaw bi) ∧
      (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) ∧
      (bs.map Prod.fst).Nodup ∧ (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) ∧
      (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) ∧
      (∀ (j : Nat) (hj : j < bs.length),
        bs[j].2.2.2.1 =
          bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true) ∧
      (∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j) ∧
      (∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1)) ∧
      (∀ (j : Nat) (hj : j < bs.length),
        ∃ dtE u', lkLevelToVLevel lps bs[j].2.2.2.2.2 = some u' ∧
          (∀ id, v2LkExprHasFVar id dtE → fvStL id ≠ none) ∧
          v2SemInferRel bud env cfg.lkenv lps v fvStL io bs[j].2.2.2.1 dtE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvStL dtE (.sort bs[j].2.2.2.2.2)) ∧
      ObjVecTok A0 F0 fd fs fc capBF fPtrs A1 F1 ∧
      ObjVecTok A1 F1 ud usz uc capBU uPtrs A2 F2 ∧
      (∀ (j : Nat) (hj : j < fPtrs.length),
        LiveExprIn HL fPtrs[j] (.fvar (bs[j]'(hFlen ▸ hj)).1) ∧
        RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL fPtrs[j]) ∧
      (∀ (j : Nat) (hj : j < uPtrs.length),
        LiveLevelIn HL uPtrs[j] (bs[j]'(hUlen ▸ hj)).2.2.2.2.2 ∧
        (bs[j]'(hUlen ▸ hj)).2.2.2.2.2.DepthBounded ∧
        RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL uPtrs[j]) ∧
      SfFVarStore.Le fvSt0 fvStL ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
        HL (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) A2 F2
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL ∧
      LiveExprIn HL e (.forallE bn domRaw bodyRaw bi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL e ∧
      domRaw.structLooseBVarRange ≤ bs.length ∧
      bodyRaw.structLooseBVarRange - 1 ≤ bs.length ∧
      tcNoLitProjMData bodyRaw = true ∧ v2Sort7Type lps v bodyRaw ∧
      lkExprLC (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      v2Sort7Type lps v (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      (io = false → v2Sort6Bound lps v bodyRaw ∧ dyn0.lpP ≠ 0#64 ∧
        LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyRaw))
    {fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {H4 : LkHeapMap} {m4 : Mem 64}
    {dRaw dt s1 : BitVec 64} {d' : VExpr} {uD uDom' : VLevel} {uDomE : LkLevel} {dtE : LkExpr}
    (hStep : SfFVarStore.Le fvStL fvSt4 ∧
      (∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      MsStep cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL H4 ∧
      MsStep cfg.R_env R0 H0 H4 ∧
      MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H4 ∧
      dyn4.lpP = dyn0.lpP ∧ dyn4.recD = dyn0.recD ∧ dyn4.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt4 ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4 H4
        (rcAdd1 (rcAdd1 (rcAdd1
          (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) dRaw) dt) s1)
        A2 F2 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m4 ∧
      v2CtxCompatCastB bud env cfg.lkenv lps v fvSt4 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ∧
      LiveExprIn H4 dRaw (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
      LiveExprIn H4 s1 (.sort uDomE) ∧
      lkLevelToVLevel lps uDomE = some uDom' ∧
      (∀ id, v2LkExprHasFVar id dtE → fvSt4 id ≠ none) ∧
      v2SemInferRel bud env cfg.lkenv lps v fvSt4 io
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) dtE ∧
      v2SemWhnfRel bud env cfg.lkenv lps v fvSt4 dtE (.sort uDomE) ∧
      TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
        (domRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) d' ∧
      uD.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx d' (.sort uD) ∧
      (io = true → ∃ (body' : VExpr) (uB : VLevel), uB.eval v ≤ 8 ∧
        TrExprS env cfg.lkenv lps
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries))
          body' (.sort uB)))
    (ihBody : ∀ {bs' : List PiBItem} {bsV' : List (LkName × VLocalDecl)}
      {fPtrs' uPtrs' : List (BitVec 64)} {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
      {A1' A2' : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1' F2' : Mem 64 → Prop} {m' : Mem 64}
      {e' fd' fs' fc' : BitVec 64} {capBF' : Nat} {ud' usz' uc' : BitVec 64} {capBU' : Nat},
      bs' ≠ [] → e0E = v2IpiRebuild bs' bodyRaw →
      ∀ (hVlen' : bsV'.length = bs'.length),
      (∀ (j : Nat) (hj : j < bs'.length), (bsV'[j]'(hVlen'.symm ▸ hj)).1 = bs'[j].1) →
      (bs'.map Prod.fst).Nodup → (∀ b ∈ bs', ¬ v2LkExprHasFVar b.1 e0E) →
      (∀ b ∈ bs', Δ0.lookupFVar b.1 = none) →
      (∀ (j : Nat) (hj : j < bs'.length),
        bs'[j].2.2.2.1 = bs'[j].2.2.1.instantiatePure 0
          ((bs'.map fun x => LkExpr.fvar x.1).take j) true) →
      (∀ (j : Nat) (hj : j < bs'.length), bs'[j].2.2.1.structLooseBVarRange ≤ j) →
      (∀ b ∈ bs', fvSt' b.1 = some (.cdecl b.2.2.2.1)) →
      (∀ (j : Nat) (hj : j < bs'.length),
        ∃ dtE u', lkLevelToVLevel lps bs'[j].2.2.2.2.2 = some u' ∧
          (∀ id, v2LkExprHasFVar id dtE → fvSt' id ≠ none) ∧
          v2SemInferRel bud env cfg.lkenv lps v fvSt' io bs'[j].2.2.2.1 dtE ∧
          v2SemWhnfRel bud env cfg.lkenv lps v fvSt' dtE (.sort bs'[j].2.2.2.2.2)) →
      ObjVecTok A0 F0 fd' fs' fc' capBF' fPtrs' A1' F1' → ∀ (hFlen' : fPtrs'.length = bs'.length),
      ObjVecTok A1' F1' ud' usz' uc' capBU' uPtrs' A2' F2' →
      ∀ (hUlen' : uPtrs'.length = bs'.length),
      (∀ (j : Nat) (hj : j < fPtrs'.length),
        LiveExprIn H' fPtrs'[j] (.fvar (bs'[j]'(hFlen' ▸ hj)).1) ∧
        RcReachMs cfg.R_env
          (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs') uPtrs') H' fPtrs'[j]) →
      (∀ (j : Nat) (hj : j < uPtrs'.length),
        LiveLevelIn H' uPtrs'[j] (bs'[j]'(hUlen' ▸ hj)).2.2.2.2.2 ∧
        (bs'[j]'(hUlen' ▸ hj)).2.2.2.2.2.DepthBounded ∧
        RcReachMs cfg.R_env
          (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs') uPtrs') H' uPtrs'[j]) →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs') uPtrs') A2' F2'
        ⟨vLCtxOfBinders bsV' ++ Δ0.entries⟩ k m' →
      v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' ⟨vLCtxOfBinders bsV' ++ Δ0.entries⟩ →
      LiveExprIn H' e' bodyRaw →
      RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs') uPtrs') H' e' →
      bodyRaw.structLooseBVarRange ≤ bs'.length → tcNoLitProjMData bodyRaw = true →
      v2Sort7Type lps v bodyRaw →
      (io = false → v2Sort6Bound lps v bodyRaw ∧ dyn'.lpP ≠ 0#64 ∧
        LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyRaw) →
      (io = true → ∃ cur' uC, uC.eval v ≤ 8 ∧
        TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV' ++ Δ0.entries⟩ bodyRaw cur' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders bsV' ++ Δ0.entries⟩ bodyRaw cur' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV' ++ Δ0.entries)) cur' (.sort uC)) →
      leanTcInferPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
        cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (ipiDepth bodyRaw)
        e' fd' fs' fc' ud' usz' uc' m') :
    let clean (u1 s1 f1 sf1 : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (cfg.rt, u1, s1, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (cfg.rt, f1, sf1, ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
            dyn0.head dyn0.numIdx (fun m'' => Q res m''))) m'
    cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) s1 0#32 (fun u =>
      cInc (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) u (
        inferObjVecPush (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ud usz uc u
          (fun ud' us' _ => mTcFailOom (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                  (clean ud' us' fd fs (false, 0#64, ec, ()))))))
          (fun ud' us' uc' =>
            cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 0#32 (fun bnP =>
            cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_expr_binder_info" t1 i32
              (e, ()) (fun biW =>
            cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_lctx_mk_cdecl_fresh"
              inferT5i i64 (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, bnP, dRaw, biW, ())
              (fun fvRaw =>
                mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc fvRaw
                  (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
                    (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
                      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                        (clean ud' us' fd fs (false, 0#64, ec, ())))))
                  (fun fv =>
                    inferObjVecPush (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                      cfg.rt fd fs fc fv
                      (fun fd' fs' _ =>
                        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
                        (mTcFailOom (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc (fun ec =>
                          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                                (clean ud' us' fd' fs' (false, 0#64, ec, ())))))))
                      (fun fd' fs' fc' =>
                        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
                        (cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 2#32 (fun eb =>
                          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s1
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dt
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt dRaw
                                (leanTcInferPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                  cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (ipiDepth bodyRaw)
                                  eb fd' fs' fc' ud' us' uc'))))))))))))) m4 := by
  intro clean
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hStore, hDomRels,
    htokF, htokU, hFPtrs, hUPtrs, hLe0, hmL, heL, hReL, hBvrDom, hBvrBody,
    hNoBody, hS7Body, hlcDom, hS7Dom, hIo0Body⟩
  rcases hStep with ⟨hleL4, hDisj04, hstL4, hst04, hst14, hLp4, hRec4, hMax4, hFv4, hm4Ok, hCp4,
    hdL4, hs1L4, huDom', hFvDt4, hInfDom4, hSortDom4, htrD4, hcbD4, huDLe, hDSort, hBodyIo1⟩
  let R_base := rcAdd1 R0 dyn0.head; let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fvs := bs.map fun x => LkExpr.fvar x.1; let domInst := domRaw.instantiatePure 0 fvs true
  have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hleL4 id d (hLe0 id d h)
  refine ipi_step_get_inc_u (extInv := extInv) hClean extMono extFramed hm4Ok hs1L4
    fun uP H5 m5 hext5 huL5 hm5' => ?_
  have hst05 := msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst04
    (msStep_of_heapExt hext5)
  have hst15 := msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst14
    (msStep_of_heapExt hext5)
  refine v2_inferObjVecPush (extInv := extInv) hClean extMono extFramed htokU hm5'
    (fun H6 m6 hst6 hm6 =>
      v2_mTcFailOom (extInv := extInv) hClean extMono hm6 fun ec H7 m7 dyn7 hext7 hdy7 hm7 =>
        ipi_step_dec3_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave hQ
          htokF htokU hLe04 hDisj04
          (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst05
            (msStep_trans (v2Sem_to_noDangling hm5')
              (fun q hq => ipi_live_full hm5' q
                (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1
                  (ipi_supp_list (ipi_supp_list (ipi_supp_add1 hq))))))))
              (msStep_drop_add1 (msStep_drop_list (msStep_drop_list
                (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6))))))
              (msStep_of_heapExt hext7)))
          (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst15
            (msStep_trans (v2Sem_to_noDangling hm5')
              (fun q hq => ipi_live_full hm5' q
                (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1
                  (ipi_supp_list (ipi_supp_list hq)))))))
              (msStep_drop_list (msStep_drop_list
                (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6)))))
              (msStep_of_heapExt hext7)))
          (hdy7.2.2.2.1.trans hLp4) (hdy7.2.2.2.2.1.trans hRec4) (hdy7.2.2.2.2.2.1.trans hMax4)
          hFv4 hm7)
    (fun ud' uc' capBU' A2' F2' m5' htokU' hm5U => ?_)
  have hm5U' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4 H5
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList R_base fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1)
      A2' F2' Δcur k m5' := by
    rwa [← rcAddList_snoc, rcAdd1_swap _ uP dRaw, rcAdd1_swap _ uP dt, rcAdd1_swap _ uP s1]
  have hstL5 := msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hstL4
    (msStep_of_heapExt hext5)
  have he5 := liveExprIn_mono_on hstL5 (heapClosed_reach HL _) hReL heL
  have hRe5 : RcReachMs cfg.R_env
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList R_base fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1)
      H5 e := by
    have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ipi_live_full hmL)
    rw [← rcAddList_snoc]
    exact reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1
      (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
        hstL5 (fun _ h => TwoZoneReach.root h) _ hReL))))
  dsimp only [cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm5U')
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm5U' he5 hRe5
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩))))))))))
      fun bnP hRbn _ _ _ _ _ _ _ _ _ hF0 _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hbnL5 := hF0 bn domRaw bodyRaw bi rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
    hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm5U')
    (v2Sem_binderInfo_ok hm5U' he5 (Or.inr ⟨bn, domRaw, bodyRaw, bi, rfl⟩) fun biW => ?_)
  dsimp only; intro _
  have hdL5 := liveExprIn_mono hext5.1 hdL4
  have hRd5 : RcReachMs cfg.R_env
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAddList R_base fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1)
      H5 dRaw := reach_weaken_add1 (reach_weaken_add1 reach_add1_root)
  refine v2_cCall_clean (ex := Extern.mk "lk_lctx_mk_cdecl_fresh" inferT5i [i64])
    hClean mext_mkCdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm5U')
    (v2Sem_lctxMkCdeclFresh_ok hcl hLkNi hm5U' extMono extFramed hbnL5 (hRbn _ hRe5)
      hdL5 hRd5 hlcDom htrD4 huDLe hDSort fun fvRaw H6 m6 hst6 hres6 => ?_)
  have hst06 : MsStep cfg.R_env R0 H0 H6 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst05
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_list
        (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6))))))
  have hst16 : MsStep cfg.R_env R_base H1 H6 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst15
      (msStep_drop_list (msStep_drop_list
        (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6)))))
  rcases hres6 with ⟨rfl, hm6⟩ | ⟨fid, dyn6, hfvNe, hfidNone, hfidNotΔ, hfvL6, _, hLp6,
      hRec6, hMax6, _, _, hm6⟩
  · intro hD6
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_left rfl]; exact hm6 hD6)
      (fun ec H7 m7 dyn7 _ hext7 hdy7 hm7 =>
        ipi_step_dec3_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave hQ
          htokF htokU' hLe04 hDisj04
          (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst06
            (msStep_of_heapExt hext7))
          (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst16
            (msStep_of_heapExt hext7))
          (hdy7.2.2.2.1.trans hLp4) (hdy7.2.2.2.2.1.trans hRec4) (hdy7.2.2.2.2.2.1.trans hMax4)
          hFv4 hm7)
      (fun h => absurd rfl h)
  · intro hD6
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_right hfvNe]; exact hm6 hD6)
      (fun _ _ _ _ h _ _ _ => absurd h hfvNe)
      (fun _ hm6Ok => ?_)
    let fvSt6 : SfFVarStore := fun id => if id = fid then some (.cdecl domInst) else fvSt4 id
    have hLe46 : SfFVarStore.Le fvSt4 fvSt6 := fun id d hd => by
      dsimp only [fvSt6]; by_cases hEq : id = fid
      · subst hEq; rw [hfidNone] at hd; cases hd
      · rw [ite_eq_right hEq]; exact hd
    have hLe06 : SfFVarStore.Le fvSt0 fvSt6 := fun id d h => hLe46 id d (hLe04 id d h)
    have hfidNotΔ0 : Δ0.lookupFVar fid = none := by
      have hmem := fun d hm => hfidNotΔ d (List.mem_append_right _ hm)
      cases hlu : vLCtxLookupFVar Δ0.entries fid with
      | none => exact hlu
      | some _ =>
        exfalso; obtain ⟨d, hd⟩ := ipi_lookupFVar_mem fid Δ0.entries (by rw [hlu]; simp)
        exact hmem d hd
    have hDisj06 : ∀ id d, fvSt6 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
      intro id d hd hlu0; dsimp only [fvSt6] at hd
      by_cases hEq : id = fid
      · subst hEq; exact absurd hfidNotΔ0 hlu0
      · rw [ite_eq_right hEq] at hd; exact hDisj04 id d hd hlu0
    have hFv6 : v2FvStSort7 lps v fvSt6 :=
      ⟨fun id tyE hd => by
        dsimp only [fvSt6] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; injection hd with h1; injection h1 with h2
          subst h2; exact hS7Dom
        · rw [ite_eq_right hEq] at hd; exact hFv4.1 id tyE hd,
       fun id tyE valE hd => by
        dsimp only [fvSt6] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; cases hd
        · rw [ite_eq_right hEq] at hd; exact hFv4.2 id tyE valE hd⟩
    obtain ⟨A1s, F1s, F2s, htokUs, htokFs, hF2sTo, hF2sFrom⟩ := v2Ipi_objVecTok_swap htokF htokU'
    have hm6Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6 H6
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1
          (rcAddList (rcAddList R_base fPtrs) (uPtrs ++ [uP])) dRaw) dt) s1) fvRaw)
        A2' F2s (Δcur.pushLam (some fid) d') k m6 := v2Ipi_inv_mapF hF2sTo hm6Ok
    refine v2_inferObjVecPush (extInv := extInv) hClean extMono extFramed htokFs hm6Swap
      (fun H7 m7 hst7 hm7 => by
        have hm7Back := v2Ipi_inv_mapF hF2sFrom hm7
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7Back)
          (v2Sem_dec_scalar_ok hm7Back fun _ _ => ?_)
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm7Back
          fun ec H8 m8 dyn8 hext8 hdy8 hm8 =>
            ipi_step_dec3_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave hQ
              htokF htokU' hLe06 hDisj06
              (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst06
                (msStep_trans (v2Sem_to_noDangling hm6Swap)
                  (fun q hq => ipi_live_full hm6Swap q
                    (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1
                      (ipi_supp_list (ipi_supp_list (ipi_supp_add1 hq))))))))
                  (msStep_drop_add1 (msStep_drop_list (msStep_drop_list
                    (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst7))))))
                  (msStep_of_heapExt hext8)))
              (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst16
                (msStep_trans (v2Sem_to_noDangling hm6Swap)
                  (fun q hq => ipi_live_full hm6Swap q
                    (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1
                      (ipi_supp_list (ipi_supp_list hq)))))))
                  (msStep_drop_list (msStep_drop_list
                    (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst7)))))
                  (msStep_of_heapExt hext8)))
              (hdy8.2.2.2.1.trans (hLp6.trans hLp4)) (hdy8.2.2.2.2.1.trans (hRec6.trans hRec4))
              (hdy8.2.2.2.2.2.1.trans (hMax6.trans hMax4)) hFv6 hm8)
      (fun fd' fc' capBF' A2'' F2'' m6' htokFs' hm6F => ?_)
    obtain ⟨A1N, F1N, F2N, htokFN, htokUN, hFNTo, _⟩ := v2Ipi_objVecTok_swap htokUs htokFs'
    have hm6N : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn6 H6
        (rcAdd1 (rcAdd1 (rcAdd1
          (rcAddList (rcAddList R_base (fPtrs ++ [fvRaw])) (uPtrs ++ [uP])) dRaw) dt) s1)
        A2'' F2N (Δcur.pushLam (some fid) d') k m6' := by
      have h := v2Ipi_inv_mapF hFNTo hm6F
      rw [← rcAddList_snoc R_base fPtrs fvRaw,
        rcAddList_add1_comm (rcAddList R_base fPtrs) (uPtrs ++ [uP]) fvRaw,
        rcAdd1_swap _ fvRaw dRaw, rcAdd1_swap _ fvRaw dt, rcAdd1_swap _ fvRaw s1]
      exact h
    have he6 := liveExprIn_mono_on hst6 (heapClosed_reach H5 _) hRe5 he5
    have hRe6 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1
          (rcAddList (rcAddList R_base (fPtrs ++ [fvRaw])) (uPtrs ++ [uP])) dRaw) dt) s1)
        H6 e := by
      have hfp5 := liveFootprint_reach (v2Sem_to_noDangling hm5U') (ipi_live_full hm5U')
      rw [← rcAddList_snoc R_base fPtrs fvRaw, rcAddList_add1_comm,
        rcAdd1_swap _ fvRaw dRaw, rcAdd1_swap _ fvRaw dt, rcAdd1_swap _ fvRaw s1]
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp5.2, hfp5.1⟩
        hst6 (fun _ h => TwoZoneReach.root h) _ hRe5)
    refine ipi_step_dec3_getBody (extInv := extInv)
      (K := fun eb => leanTcInferPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
        cfg.st dyn0.head dyn0.numIdx io Q (ipiDepth bodyRaw) eb fd' (fs + 1#64) fc' ud'
        (usz + 1#64) uc')
      hClean extMono extFramed hm6N he6 hRe6
      fun eb H9 m9 hst69 hebL6 hRebP hm9' => ?_
    let bsNext : List PiBItem := bs ++ [(fid, bn, domRaw, domInst, bi, uDomE)]
    let bsVNext : List (LkName × VLocalDecl) := bsV ++ [(fid, .vlam d')]
    have hΔNext : (⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ : VLCtx) =
      Δcur.pushLam (some fid) d' :=
      by simp [Δcur, bsVNext, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
    obtain ⟨hFPtrsNext, hUPtrsNext, hebL9, hReb9⟩ :=
      ipi_step_ptrsNext hFlen hUlen hmL hm5U' hm6N hFPtrs hUPtrs hReL hstL5 hst6 hst69 hfvL6 huL5
        (by obtain ⟨_, _, _, hdb⟩ := hs1L4; exact hdb) hRebP hebL6
    obtain ⟨hRebN, hVfstN, hNdN, hFreshN, hNotΔ0N, hDomInstN, hDomBvrN, hStoreN, hDomRelsN,
      hCp6Next⟩ :=
      ipi_step_bsNext_props hcl hLkNi hVlen hReb hVfst hNd hFresh hNotΔ0 hDomInst hDomBvr
        hStore hDomRels hBvrDom hlcDom hleL4 hCp4 huDom' hFvDt4 hInfDom4 hSortDom4
        htrD4 hcbD4 huDLe hDSort hFvIn0 hfidNone hfidNotΔ
    refine ihBody (bs' := bsNext) (bsV' := bsVNext)
      (fPtrs' := fPtrs ++ [fvRaw]) (uPtrs' := uPtrs ++ [uP])
      (by simp [bsNext]) hRebN (by simp [bsNext, bsVNext, hVlen]) hVfstN hNdN hFreshN hNotΔ0N
      hDomInstN hDomBvrN hStoreN hDomRelsN htokFN (by simp [bsNext, hFlen]) htokUN
      (by simp [bsNext, hUlen]) hFPtrsNext hUPtrsNext hLe06 hDisj06
      (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst06
        (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst69))))
      (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst16
        (msStep_drop_list (msStep_drop_list hst69)))
      (hLp6.trans hLp4) (hRec6.trans hRec4) (hMax6.trans hMax4) hFv6 (hΔNext.symm ▸ hm9')
      hCp6Next hebL9 hReb9 (by simp [bsNext]; omega) hNoBody hS7Body
      (fun hio0 => ⟨(hIo0Body hio0).1, by rw [hLp6, hLp4]; exact (hIo0Body hio0).2.1,
        (hIo0Body hio0).2.2⟩)
      (fun hio1 => by
        obtain ⟨body', uB, huBLe, htrB, hcbB, hTB⟩ := hBodyIo1 hio1
        exact ⟨body', uB, huBLe,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using htrB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hcbB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hTB⟩)

private theorem ipi_loop_io1DomParts {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    {Δ0 : VLCtx} {e0E : LkExpr} {bn : LkName} {domRaw bodyRaw : LkExpr} {bi : LkBinderInfo}
    {bs : List PiBItem} {bsV : List (LkName × VLocalDecl)}
    (hVlen : bsV.length = bs.length)
    (hReb : e0E = v2IpiRebuild bs (.forallE bn domRaw bodyRaw bi))
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hBvrDom : domRaw.structLooseBVarRange ≤ bs.length)
    (hIo1 : ∃ cur' Tcur,
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
        (.forallE bn domRaw bodyRaw bi) cur' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (.forallE bn domRaw bodyRaw bi) cur' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur ∧
      (bs ≠ [] → ∃ uC : VLevel, uC.eval v ≤ 8 ∧ Tcur = .sort uC)) :
    let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    let fvs := (bs.map Prod.fst).map LkExpr.fvar
    let domInst := domRaw.instantiatePure 0 fvs true
    ∃ d' body' uD0 uB0,
      uD0.eval v ≤ 8 ∧ uB0.eval v ≤ 8 ∧
      TrExprS env lkenv lps Δcur domInst d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur domInst d' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δcur.toVCtx d' (.sort uD0) ∧
      TrExprS env lkenv lps
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries))
        body' (.sort uB0) := by
  dsimp only
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  let domInst := domRaw.instantiatePure 0 fvs true
  obtain ⟨cur', Tcur, htrCur, hcbCur, hTCur, _⟩ := hIo1
  cases htrCur with
  | @forallE _ _ _ _ _ d' body' htrDomRaw htrBodyRaw =>
    cases hcbCur with
    | forallE hcbDomRaw hcbBodyRaw =>
      obtain ⟨uD0, huD0Le, hDS0⟩ := hmE.metaCast.pi_inv hTCur
      obtain ⟨uB0, huB0Le, hBS0⟩ := hmE.metaCast.pi_inv_cod hTCur
      have hndV : (bsV.map Prod.fst).Nodup := by
        have : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [fids, hVlen]); intro i hi1 hi2
          simp only [List.length_map] at hi1; simpa [fids] using hVfst i (hVlen ▸ hi1)
        rw [this]; exact hNd
      have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
        apply List.ext_getElem (by simp [fvs, fids, hVlen]); intro i hi1 hi2
        simp only [List.length_map] at hi1; simpa [fvs, fids] using hVfst i (hVlen ▸ hi1)
      have hFreshV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 domRaw := fun p hp => by
        obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
        have h1 := hVfst j (by omega); rw [hpeq] at h1
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh bs[j] (List.getElem_mem (by omega))
            (h1 ▸ hReb ▸ (v2Ipi_hasFVar_rebuild bs (.forallE bn domRaw bodyRaw bi)).mpr
              (Or.inr (Or.inl hf)))
      have htrDomInst : TrExprS env lkenv lps Δcur domInst d' := by
        dsimp only [domInst]; rw [← hfvsV]
        exact trExprS_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrDom) htrDomRaw
      have hcbDomInst : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lkenv lps v Δcur domInst d' := by
        dsimp only [domInst]; rw [← hfvsV]
        exact trExprCastB_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrDom) hcbDomRaw
      have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries) = Δcur.toVCtx := by
        simp only [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      exact ⟨d', body', uD0, uB0, huD0Le, huB0Le, htrDomInst, hcbDomInst, hVCtxEq ▸ hDS0,
        by simpa [VLCtx.pushLam, vLCtxAnonOfBinders, List.reverse_append] using htrBodyRaw,
        by simpa [VLCtx.pushLam, vLCtxAnonOfBinders, List.reverse_append] using hcbBodyRaw,
        by simpa [VLCtx.toVCtx, vLCtxToVCtx, vLCtxAnonOfBinders, List.reverse_append] using hBS0⟩

private theorem ipi_loop_dtGood {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    {Δcur : VLCtx} {fvSt3 : SfFVarStore} {io : Bool} {domInst dtE : LkExpr}
    {bn : LkName} {bodyRaw : LkExpr} {bsV : List (LkName × VLocalDecl)} {Δ0 : VLCtx}
    (hwfC : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δcur.toVCtx)
    (hCp3 : v2CtxCompatCastB bud env lkenv lps v fvSt3 Δcur)
    (hFvDom : ∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none)
    (hInStore : ∀ id, Δcur.lookupFVar id ≠ none → fvSt3 id ≠ none)
    (hRelDt : v2SemInferRel bud env lkenv lps v fvSt3 io domInst dtE)
    (hIo1DomParts : io = true → ∃ d' body' uD0 uB0,
      uD0.eval v ≤ 8 ∧ uB0.eval v ≤ 8 ∧
      TrExprS env lkenv lps Δcur domInst d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur domInst d' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δcur.toVCtx d' (.sort uD0) ∧
      TrExprS env lkenv lps
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries))
        body' (.sort uB0)) :
    (∀ uE, dtE ≠ .sort uE) →
      ∃ dt' Tdt, TrExprS env lkenv lps Δcur dtE dt' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          Δcur dtE dt' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δcur.toVCtx dt' Tdt := by
  intro hns
  cases io
  · obtain ⟨d', htrD, _⟩ := (hRelDt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvDom
    obtain ⟨_, dt', uDt, htrDt, hcbDt, _, _, _, hDtS⟩ :=
      (hRelDt.2.2.2.2.2.1 rfl).2.2.2 Δcur d' hwfC (fun _ => hCp3) htrD
    exact ⟨dt', .sort uDt, htrDt, hcbDt, hDtS⟩
  · obtain ⟨d', _, uD0, _, _, _, htrD, hcbD, hDS0, _, _, _⟩ := hIo1DomParts rfl
    obtain ⟨dt', r2, htrDt, hcbDt, hveqv, _, hGood⟩ :=
      hRelDt.2.2.2.2.2.2 rfl Δcur d' (.sort uD0) hwfC (fun _ => hCp3) htrD hcbD hDS0
    obtain ⟨uDt, _, hr2S⟩ := hGood hns
    have hdtWf : dt'.LevelWF lps.length := by
      refine v2Ipi_trExprS_levelWF_lc (fun id v0 hid hlu => ?_) hRelDt.2.1 hRelDt.1 htrDt
      have hne := hInStore id (v2TrExprS_hasFVar_lookup hRelDt.1 htrDt id hid)
      cases hfv : fvSt3 id with
      | none => exact absurd hfv hne
      | some d =>
        have hc := hCp3.1 id d v0 hfv hlu
        cases d with
        | cdecl _ =>
          obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
        | ldecl _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
    have hdeq :=
      v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst (v2Ipi_vExprLevelEquiv_symm hveqv) hdtWf hr2S
    exact ⟨dt', .sort uDt, htrDt, hcbDt, .trans (.symm hdeq) hdeq⟩

private theorem ipi_loop_domInfo {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {Δcur : VLCtx} {fvSt3 fvSt4 : SfFVarStore} {io : Bool} {domInst dtE : LkExpr}
    {uDomE : LkLevel} {bn : LkName} {bodyRaw : LkExpr} {bsV : List (LkName × VLocalDecl)}
    {Δ0 : VLCtx}
    (hwfC : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δcur.toVCtx)
    (hCp3 : v2CtxCompatCastB bud env lkenv lps v fvSt3 Δcur)
    (hCp4 : v2CtxCompatCastB bud env lkenv lps v fvSt4 Δcur)
    (hFvDom : ∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none)
    (hInStore4 : ∀ id, Δcur.lookupFVar id ≠ none → fvSt4 id ≠ none)
    (hRelDt : v2SemInferRel bud env lkenv lps v fvSt3 io domInst dtE)
    (hSortRel : v2SemWhnfRel bud env lkenv lps v fvSt4 dtE (.sort uDomE))
    (hIo1DomParts : io = true → ∃ d' body' uD0 uB0,
      uD0.eval v ≤ 8 ∧ uB0.eval v ≤ 8 ∧
      TrExprS env lkenv lps Δcur domInst d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur domInst d' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δcur.toVCtx d' (.sort uD0) ∧
      TrExprS env lkenv lps
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries))
        body' (.sort uB0)) :
    (∀ id, v2LkExprHasFVar id dtE → fvSt4 id ≠ none) ∧
    ∃ d' uD uDom',
      lkLevelToVLevel lps uDomE = some uDom' ∧
      TrExprS env lkenv lps Δcur domInst d' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur domInst d' ∧
      uD.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δcur.toVCtx d' (.sort uD) ∧
      (io = true → ∃ body' uB, uB.eval v ≤ 8 ∧
        TrExprS env lkenv lps
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries⟩ bodyRaw body' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(bn, .vlam d')]) ++ Δ0.entries))
          body' (.sort uB)) := by
  have hFvDt4 : ∀ id, v2LkExprHasFVar id dtE → fvSt4 id ≠ none := fun id hid => by
    have htrEx : ∃ dt', TrExprS env lkenv lps Δcur dtE dt' := by
      cases io
      · obtain ⟨d', htrD, _⟩ := (hRelDt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvDom
        obtain ⟨_, dt', _, htrDt, _, _, _, _, _⟩ :=
          (hRelDt.2.2.2.2.2.1 rfl).2.2.2 Δcur d' hwfC (fun _ => hCp3) htrD
        exact ⟨dt', htrDt⟩
      · obtain ⟨d', _, uD0, _, _, _, htrD, hcbD, hDS0, _, _, _⟩ := hIo1DomParts rfl
        obtain ⟨dt', _, htrDt, _, _, _, _⟩ :=
          hRelDt.2.2.2.2.2.2 rfl Δcur d' (.sort uD0) hwfC (fun _ => hCp3) htrD hcbD hDS0
        exact ⟨dt', htrDt⟩
    obtain ⟨dt', htrDt⟩ := htrEx
    exact hInStore4 id (v2TrExprS_hasFVar_lookup hRelDt.1 htrDt id hid)
  refine ⟨hFvDt4, ?_⟩
  cases io
  · obtain ⟨d', htrD, hcbD⟩ := (hRelDt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvDom
    obtain ⟨_, dt', uDt, htrDt, hcbDt, _, huDtLe, hdDt, hdtS⟩ :=
      (hRelDt.2.2.2.2.2.1 rfl).2.2.2 Δcur d' hwfC (fun _ => hCp3) htrD
    obtain ⟨s', htrS, _, hdeqS⟩ :=
      hSortRel.2.2.2.2.2.2 Δcur dt' (.sort uDt) hwfC (fun _ => hCp4) htrDt hcbDt hdtS
    cases htrS with
    | @sort _ _ uD huD =>
      have huD7 := v2_hasTypeCastB_sort_le7 G hvPos hwfC
        (IsDefEqCastB.trans (.symm hdeqS) hdeqS)
      exact ⟨d', uD, uD, huD, htrD, hcbD, by omega, .defeq huDtLe hdeqS hdDt, fun h => by cases h⟩
  · obtain ⟨d', body', uD0, uB0, huD0Le, huB0Le, htrD, hcbD, hDS0, htrB, hcbB, hBS0⟩ :=
      hIo1DomParts rfl
    obtain ⟨dt', r2, htrDt, hcbDt, hveqv, _, hGood⟩ :=
      hRelDt.2.2.2.2.2.2 rfl Δcur d' (.sort uD0) hwfC (fun _ => hCp3) htrD hcbD hDS0
    have huDom'Ex : ∃ uDom', lkLevelToVLevel lps uDomE = some uDom' := by
      by_cases hdtS : ∃ u1, dtE = .sort u1
      · obtain ⟨u1, hEqS1⟩ := hdtS
        have hEqU := hSortRel.2.2.2.1 u1 hEqS1; injection hEqU with hEqU'
        rw [hEqS1] at htrDt
        cases htrDt with | @sort _ _ u1' hu1' => exact ⟨u1', hEqU'.symm ▸ hu1'⟩
      · obtain ⟨uDt, _, hr2S⟩ := hGood fun u1 h => hdtS ⟨u1, h⟩
        have hdtWf : dt'.LevelWF lps.length := by
          refine v2Ipi_trExprS_levelWF_lc (fun id v0 hid hlu => ?_) hRelDt.2.1 hRelDt.1 htrDt
          have hne := hFvDt4 id hid
          cases hfv : fvSt4 id with
          | none => exact absurd hfv hne
          | some d =>
            have hc := hCp4.1 id d v0 hfv hlu
            cases d with
            | cdecl _ =>
              obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
              exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
            | ldecl _ _ =>
              obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
              exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
        have hdeq := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
          (v2Ipi_vExprLevelEquiv_symm hveqv) hdtWf hr2S
        obtain ⟨s', htrS, _, _⟩ := hSortRel.2.2.2.2.2.2 Δcur dt' (.sort uDt) hwfC (fun _ => hCp4)
          htrDt hcbDt (.trans (.symm hdeq) hdeq)
        cases htrS with | @sort _ _ u1' hu1' => exact ⟨u1', hu1'⟩
    obtain ⟨uDom', huDom'⟩ := huDom'Ex
    exact ⟨d', uD0, uDom', huDom', htrD, hcbD, huD0Le, hDS0,
      fun _ => ⟨body', uB0, huB0Le, htrB, hcbB, hBS0⟩⟩

private theorem ipi_loop_tag7_and_getDom {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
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
    {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap} {R_base : BitVec 64 → Nat}
    {A0 A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 F1 F2 : Mem 64 → Prop}
    {Δcur : VLCtx} {k : Nat} {mL : Mem 64} {e fd fs fc : BitVec 64} {capBF : Nat}
    {ud usz uc : BitVec 64} {capBU : Nat} {fPtrs uPtrs : List (BitVec 64)}
    {bn : LkName} {domRaw bodyRaw : LkExpr} {bi : LkBinderInfo} {fvs : List LkExpr}
    {K_else : Mem 64 → Prop} {K_ok : BitVec 64 → Mem 64 → Prop}
    (hM0 : cfg.M = 0)
    (htokF : ObjVecTok A0 F0 fd fs fc capBF fPtrs A1 F1)
    (htokU : ObjVecTok A1 F1 ud usz uc capBU uPtrs A2 F2)
    (hmL : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL HL
      (rcAddList (rcAddList R_base fPtrs) uPtrs) A2 F2 Δcur k mL)
    (heL : LiveExprIn HL e (.forallE bn domRaw bodyRaw bi))
    (hReL : RcReachMs cfg.R_env (rcAddList (rcAddList R_base fPtrs) uPtrs) HL e)
    (hBvrFvs : LkExprListLiveBvr HL fvs fPtrs)
    (hK : ∀ dRaw H2 m2,
      MsStep cfg.R_env (rcAddList (rcAddList R_base fPtrs) uPtrs) HL H2 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL H2
        (if dRaw = 0#64 then rcAddList (rcAddList R_base fPtrs) uPtrs
         else rcAdd1 (rcAddList (rcAddList R_base fPtrs) uPtrs) dRaw) A2 F2 Δcur k m2 →
      (dRaw ≠ 0#64 → LiveExprIn H2 dRaw (domRaw.instantiatePure 0 fvs true)) →
      K_ok dRaw m2) :
    cTag (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e
      (fun tag m1 => if tag = 7#32 then
          cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 1#32 (fun domP =>
            cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_expr_instantiate_rev"
              t4 i64 (cfg.rt, domP, fs, fd, ()) K_ok) m1
        else K_else m1) mL := by
  let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
  dsimp only [cTag]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL heL
      fun tag h0 h1 h2 h3 h4 h5 h6 _ h8 h9 h10 h11 hAll => ?_)
  dsimp only; intro _
  have htag7 : tag = 7#32 := by
    rcases hAll with hTag | ⟨_, _, _, _, _, hc⟩
    · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨_, hc⟩ := h0 h; cases hc
      · obtain ⟨_, hc⟩ := h3 h; cases hc
      · obtain ⟨_, hc⟩ := h2 h; cases hc
      · exact h
      · obtain ⟨_, _, hc⟩ := h4 h; cases hc
      · obtain ⟨_, _, _, _, hc⟩ := h6 h; cases hc
      · obtain ⟨_, hc⟩ := h9 h; cases hc
      · obtain ⟨_, _, hc⟩ := h10 h; cases hc
      · obtain ⟨_, hc⟩ := h1 h; cases hc
      · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
      · obtain ⟨_, _, hc⟩ := h5 h; cases hc
    · cases hc
  rw [ite_eq_left htag7]
  dsimp only [cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hmL)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hmL heL hReL
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, bn, domRaw, bodyRaw, bi, rfl⟩)))))))))))
      fun domP _ _ _ _ _ _ _ _ _ _ _ hF1 _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hdomL := hF1 bn domRaw bodyRaw bi rfl rfl
  obtain ⟨A1', F1', F2', htokU', htokF', hF2To, hF2From⟩ := v2Ipi_objVecTok_swap htokF htokU
  have hmLSwap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAddList (rcAddList R_base uPtrs) fPtrs) A2 F2' Δcur k mL :=
    rcAddList_comm R_base fPtrs uPtrs ▸ v2Ipi_inv_mapF hF2To hmL
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
    hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hmLSwap)
    (v2Sem_instRev_objVec_ok htokF' hmLSwap extMono extFramed hM0 hdomL hBvrFvs
      fun dRaw H2 m2 hst2 hm2 hdL hD2 => ?_)
  dsimp only
  have hm2' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      H2 (if dRaw = 0#64 then R_cur else rcAdd1 R_cur dRaw) A2 F2 Δcur k m2 := by
    have h := v2Ipi_inv_mapF hF2From (hm2 hD2)
    by_cases hd0 : dRaw = 0#64
    · rw [ite_eq_left hd0] at h ⊢; rwa [rcAddList_comm R_base uPtrs fPtrs] at h
    · rw [ite_eq_right hd0] at h ⊢; rwa [rcAddList_comm R_base uPtrs fPtrs] at h
  have hst2C : MsStep cfg.R_env R_cur HL H2 := by
    dsimp only [R_cur]; rw [rcAddList_comm]; exact hst2
  exact hK dRaw H2 m2 hst2C hm2' hdL

private theorem ipi_loop {ro : RoState} {Ψ : CodeSpecEnv}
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
    (hNoE0 : tcNoLitProjMData e0E = true)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
      Q (ok, r, err, ()) m') :
    ∀ (n : Nat) (curE : LkExpr), ipiDepth curE = n →
      ∀ {bs : List PiBItem} {bsV : List (LkName × VLocalDecl)}
        {fPtrs uPtrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1 F2 : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capBF : Nat} {ud usz uc : BitVec 64} {capBU : Nat},
        (bs ≠ [] ∨ ∃ nm d b bi, curE = .forallE nm d b bi) →
        e0E = v2IpiRebuild bs curE →
        ∀ (hVlen : bsV.length = bs.length),
        (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) →
        (bs.map Prod.fst).Nodup → (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) →
        (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) →
        (∀ (j : Nat) (hj : j < bs.length),
          bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0
            ((bs.map fun x => LkExpr.fvar x.1).take j) true) →
        (∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j) →
        (∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1)) →
        (∀ (j : Nat) (hj : j < bs.length),
          ∃ dtE u', lkLevelToVLevel lps bs[j].2.2.2.2.2 = some u' ∧
            (∀ id, v2LkExprHasFVar id dtE → fvStL id ≠ none) ∧
            v2SemInferRel bud env cfg.lkenv lps v fvStL io bs[j].2.2.2.1 dtE ∧
            v2SemWhnfRel bud env cfg.lkenv lps v fvStL dtE (.sort bs[j].2.2.2.2.2)) →
        ObjVecTok A0 F0 fd fs fc capBF fPtrs A1 F1 → ∀ (hFlen : fPtrs.length = bs.length),
        ObjVecTok A1 F1 ud usz uc capBU uPtrs A2 F2 → ∀ (hUlen : uPtrs.length = bs.length),
        (∀ (j : Nat) (hj : j < fPtrs.length),
          LiveExprIn HL fPtrs[j] (.fvar (bs[j]'(hFlen ▸ hj)).1) ∧
          RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL fPtrs[j])
            →
        (∀ (j : Nat) (hj : j < uPtrs.length),
          LiveLevelIn HL uPtrs[j] (bs[j]'(hUlen ▸ hj)).2.2.2.2.2 ∧
          (bs[j]'(hUlen ▸ hj)).2.2.2.2.2.DepthBounded ∧
          RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL uPtrs[j])
            →
        SfFVarStore.Le fvSt0 fvStL →
        (∀ id d, fvStL id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
        MsStep cfg.R_env R0 H0 HL → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 HL →
        dynL.lpP = dyn0.lpP → dynL.recD = dyn0.recD → dynL.maxRecD = dyn0.maxRecD →
        v2FvStSort7 lps v fvStL →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
          HL (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) A2 F2
          ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL →
        v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ →
        LiveExprIn HL e curE →
        RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL e →
        curE.structLooseBVarRange ≤ bs.length → tcNoLitProjMData curE = true →
        v2Sort7Type lps v curE →
        (io = false → v2Sort6Bound lps v curE ∧ dynL.lpP ≠ 0#64 ∧
          LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE) →
        (io = true → ∃ cur' Tcur,
          TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur ∧
          (bs ≠ [] → ∃ uC : VLevel, uC.eval v ≤ 8 ∧ Tcur = .sort uC)) →
        leanTcInferPiLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
          cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q n
          e fd fs fc ud usz uc mL := by
  intro n; induction n with
  | zero => intro xE hx; cases xE <;> simp [ipiDepth] at hx
  | succ m ihM =>
    intro curE hDep bs bsV fPtrs uPtrs fvStL dynL HL A1 A2 F1 F2 mL e fd fs fc capBF ud usz uc capBU
      hBsOr hReb hVlen hVfst hNd hFresh hNotΔ0 hDomInst hDomBvr hStore hDomRels
      htokF hFlen htokU hUlen hFPtrs hUPtrs hLe0 hDisj0 hSt0L hSt1L hLpL hRecL hMaxL hFvL hmL hCpL
      heL hReL hBvrC hNoC hS7C hIo0C hIo1C
    by_cases hF : ∃ bn d b bi, curE = .forallE bn d b bi
    · obtain ⟨bn, domRaw, bodyRaw, bi, rfl⟩ := hF
      have hDepB : ipiDepth bodyRaw = m := by simpa [ipiDepth] using hDep
      have ihBody := fun {bs' bsV' fPtrs' uPtrs' fvSt' dyn' H' A1' F1' A2' F2' m' e' fd' fs' fc'
          capBF' ud' usz' uc' capBU'} =>
        ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (fPtrs := fPtrs') (uPtrs := uPtrs')
          (fvStL := fvSt') (dynL := dyn') (HL := H') (A1 := A1') (F1 := F1') (A2 := A2')
          (F2 := F2') (mL := m') (e := e') (fd := fd') (fs := fs') (fc := fc') (capBF := capBF')
          (ud := ud') (usz := usz') (uc := uc') (capBU := capBU')
      rw [← hDepB]
      let R_base := rcAdd1 R0 dyn0.head
      let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
      let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      let fids := bs.map Prod.fst
      let fvs := fids.map LkExpr.fvar
      have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by simp [fvs, fids, List.map_map,
        Function.comp_def]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvrC
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoC
      have hBvrFvs : LkExprListLiveBvr HL fvs fPtrs :=
        v2_liveBvr_of_fvars (by simp [fids, hFlen]) fun j hj =>
          by simpa [fids] using (hFPtrs j hj).1
      let domInst := domRaw.instantiatePure 0 fvs true
      have hlcDom : lkExprLC domInst := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
          (e := domRaw) (off := 0)
            (by simp only [fvs, fids, List.length_map, Nat.zero_add]; exact hBvrC.1)
        unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
      have hNoDom : tcNoLitProjMData domInst = true :=
        v2Tc4_noLitProjMData_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) domRaw 0 hNoC.1
      have hS7Dom : v2Sort7Type lps v domInst :=
        v2Sort7Type_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS7C.1
      have hFvDom : ∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none := by
        intro id hid
        rcases v2LkExprHasFVar_instPure fvs true domRaw 0 hid with hd | ⟨a, ha, hai⟩
        · have hIn0 := hFvIn0 id (hReb ▸ (v2Ipi_hasFVar_rebuild bs (.forallE bn domRaw bodyRaw
          bi)).mpr (Or.inr (Or.inl hd)))
          refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hIn0
          subst hEq; obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
          have h1 := hVfst j (by omega); rw [hpeq] at h1
          exact hFresh bs[j] (List.getElem_mem (by omega))
            (h1 ▸ hReb ▸ (v2Ipi_hasFVar_rebuild bs (.forallE bn domRaw bodyRaw bi)).mpr (Or.inr
              (Or.inl hd)))
        · obtain ⟨fid, hfid, rfl⟩ := List.mem_map.mp ha
          dsimp only [v2LkExprHasFVar] at hai; subst hai
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfid
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          exact hVfst j hj ▸ v2_lookupFVar_ofBinders_mem (List.getElem_mem (by omega : j <
            bsV.length))
      have hCleanErr : ∀ {fvSt' dyn' H' m' ec},
          SfFVarStore.Le fvSt0 fvSt' →
          (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
          MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
          dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
          v2FvStSort7 lps v fvSt' →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R_cur A2 F2 Δcur k
            m' →
          cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3 (cfg.rt, ud,
            usz, ())
            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3 (cfg.rt,
              fd, fs, ())
              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
        fun {fvSt' dyn' H' m' ec} hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm' =>
          v2Ipi_clean (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htokF htokU (fun _
            => Nat.le_refl _)
            hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
            fun H4 m4 _ hst hfv hm4 => hQ false 0#64 ec _ _ H4 m4 hst hfv hm4 fun h => by cases h
      dsimp only [ipiDepth, leanTcInferPiLoop]
      refine ipi_loop_tag7_and_getDom (extInv := extInv) hClean extMono extFramed hM0 htokF htokU
        hmL heL hReL hBvrFvs fun dRaw H2 m2 hst2C hm2' hdL => ?_
      have hst02 : MsStep cfg.R_env R0 H0 H2 :=
        msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hSt0L
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst2C)))
      have hst12 : MsStep cfg.R_env R_base H1 H2 :=
        msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hSt1L
          (msStep_drop_list (msStep_drop_list hst2C))
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2'
        (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
          hCleanErr hLe0 hDisj0
            (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst02 (msStep_of_heapExt
              hext3))
            (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst12 (msStep_of_heapExt
              hext3))
            (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
            hFvL hm3)
        (fun hdNe hm2Ok => ?_)
      have hdL2 := hdL hdNe
      have hIo0Dom : io = false → v2Sort6Bound lps v domInst ∧ dynL.lpP ≠ 0#64 ∧
          LkExprLevelsBound (fun u => u ≤ 8) bud env lps v domInst ∧
          ∀ id, v2LkExprHasFVar id domInst → Δcur.lookupFVar id ≠ none := fun hio0 =>
        ⟨v2Sort6Bound_instPure fvs true
           (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 (hIo0C hio0).1.1,
         (hIo0C hio0).2.1,
         v2LevelsBound_instPure fvs true
           (fun a ha => by
             obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) domRaw 0 (hIo0C hio0).2.2.1,
         hFvDom⟩
      have hIo1DomParts := fun hio1 => ipi_loop_io1DomParts hmE hVlen hReb hVfst hNd
        hFresh hBvrC.1 (hIo1C hio1)
      have hIo1Dom : io = true → v2Sort7OrBareSort lps v domInst ∧
          ((∃ e' T, TrExprS env cfg.lkenv lps Δcur domInst e' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δcur domInst e' ∧
              HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δcur.toVCtx e' T) ∨
            ∃ uE u', domInst = .sort uE ∧ lkLevelToVLevel lps uE = some u') := fun hio1 => by
        obtain ⟨d', _, uD0, _, _, _, htrD, hcbD, hDS0, _, _, _⟩ := hIo1DomParts hio1
        exact ⟨v2Sort7OrBareSort_of_sort7 hS7Dom, Or.inl ⟨d', .sort uD0, htrD, hcbD, hDS0⟩⟩
      have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
        (ih.1 hk hm2Ok hFvL hCpL hdL2 reach_add1_root hlcDom hNoDom hIo0Dom hIo1Dom
          fun okDt dt errDt fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokDt => ?_)
      · simp [kBudget]
      dsimp only
      have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d h => hst3.1 id d (hLe0 id d h)
      have hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
        intro id d hd hlu0
        by_cases hMemB : ∃ p ∈ bsV, p.1 = id
        · obtain ⟨p, hp, rfl⟩ := hMemB
          obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
          have h1 := hVfst j (by omega); rw [hpeq] at h1
          have hInL := h1 ▸ hStore bs[j] (List.getElem_mem (by omega))
          have hFv3Eq := hst3.1 _ _ hInL; rw [hFv3Eq] at hd; injection hd with hEqD; subst hEqD
          exact hDisj0 p.1 _ hInL hlu0
        · exact hDisj0 id d (hst3.2.1 id d hd
            (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0
      have hstL3 : MsStep cfg.R_env R_cur HL H3 :=
        msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hst2C (msStep_drop_add1
          hst3.2.2.1)
      have hst03 : MsStep cfg.R_env R0 H0 H3 :=
        msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst02
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst3.2.2.1))))
      have hst13 : MsStep cfg.R_env R_base H1 H3 :=
        msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst12
          (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst3.2.2.1)))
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
          (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst03
            (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst4))))
          (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst13
            (msStep_drop_list (msStep_drop_list hst4)))
          hLp3 hRec3 hMax3 hFv3 (hm4 hD4)
      · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm3
        obtain ⟨_, _, _, dtE, hdtL, hRelDt⟩ := hokDt rfl
        have hdL3 := liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2 _) reach_add1_root hdL2
        have hRd3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R_cur dRaw) dt) H3 dRaw :=
          reach_weaken_add1 reach_add1_root
        have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCpL
        have hDtGood := ipi_loop_dtGood G hmE hConst (ipi_wf_parts hm3).1 hCp3 hFvDom
          (v2Tc4_lookupFVar_in_store hm3) hRelDt hIo1DomParts
        dsimp only [inferEnsureSortCall, cCall1]
        have hEsMem : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
        refine cCall_fullRec_fn (j := kBudget 0 k 4 0) ?_ hEsMem
          (v2Rank_lkEnsureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
            extMono extFramed ih hk hm3 hFv3 hCp3 hRelDt.2.2.1.1 hdtL reach_add1_root
            (liveExprIn_liveObjAtH hdL3) (Or.inr hRd3) hRelDt.2.1 hRelDt.1 hDtGood
            fun rawDs fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hds => ?_)
        · simp [kBudget]
        dsimp only
        have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hst4.1 id d (hLe03 id d h)
        have hDisj04 : ∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
          intro id d hd hlu0
          by_cases hMemB : ∃ p ∈ bsV, p.1 = id
          · obtain ⟨p, hp, rfl⟩ := hMemB
            obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
            have h1 := hVfst j (by omega); rw [hpeq] at h1
            have hIn3 := hst3.1 _ _ (h1 ▸ hStore bs[j] (List.getElem_mem (by omega)))
            have hFv4Eq := hst4.1 _ _ hIn3; rw [hFv4Eq] at hd; injection hd with hEqD; subst hEqD
            exact hDisj03 p.1 _ hIn3 hlu0
          · exact hDisj03 id d (hst4.2.1 id d hd
              (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0
        have hstL4 : MsStep cfg.R_env R_cur HL H4 :=
          msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hstL3
            (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1))
        have hst04 : MsStep cfg.R_env R0 H0 H4 :=
          msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst03
            (msStep_drop_add1 (msStep_drop_list (msStep_drop_list (msStep_drop_add1
              (msStep_drop_add1 hst4.2.2.1)))))
        have hst14 : MsStep cfg.R_env R_base H1 H4 :=
          msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst13
            (msStep_drop_list (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1))))
        have hLp4 : dyn4.lpP = dyn0.lpP := hst4.2.2.2.2.2.1.trans hLp3
        have hRec4 : dyn4.recD = dyn0.recD := hst4.2.2.2.2.2.2.1.trans hRec3
        have hMax4 : dyn4.maxRecD = dyn0.maxRecD := hst4.2.2.2.2.2.2.2.trans hMax3
        refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm4
          (fun ec H5 m5 dyn5 hst5 hdy5 hm5 => by
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
              (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
            have hm6' := hm6 hD6
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6')
              (v2Sem_dec_ok (extInv := extInv) hm6' extMono extFramed fun _ H7 m7 hst7 hm7 hD7 =>
                ?_)
            have hst47 : MsStep cfg.R_env R_base H4 H7 :=
              msStep_trans (v2Sem_to_noDangling hm4)
                (fun q hq => ipi_live_full hm4 q
                  (by split
                      · exact ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq)))
                      · exact ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list
                        (ipi_supp_list hq))))))
                (msStep_drop_list (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst5))))
                (msStep_trans (v2Sem_to_noDangling hm5)
                  (fun q hq => ipi_live_full hm5 q (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list
                    (ipi_supp_list hq)))))
                  (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst6)))
                  (msStep_drop_list (msStep_drop_list hst7)))
            exact hCleanErr hLe04 hDisj04
              (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst04 (msStep_drop_add1
                hst47))
              (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst14 hst47)
              (hdy5.2.2.2.1.trans hLp4) (hdy5.2.2.2.2.1.trans hRec4) (hdy5.2.2.2.2.2.1.trans hMax4)
              hFv4 (hm7 hD7))
          (fun hdsNe hm4Ok => ?_)
        obtain ⟨uDomE, hs1L4, hSortRel⟩ := hds hdsNe
        have hdL4 := liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) (reach_weaken_add1
          reach_add1_root) hdL3
        have ⟨hwfC, _⟩ := ipi_wf_parts hm4Ok
        have hCp4 := v2CtxCompatCastB_of_callStep hst4 hCp3
        obtain ⟨hFvDt4, d', uD, uDom', huDom', htrD4, hcbD4, huDLe, hDSort, hBodyIo1⟩ :=
          ipi_loop_domInfo G hmE hConst hvPos hwfC hCp3 hCp4 hFvDom
            (v2Tc4_lookupFVar_in_store hm4Ok) hRelDt hSortRel hIo1DomParts
        exact ipi_step_afterSort (extInv := extInv) hcl hLkNi hClean extMono extFramed hm0 hm1 hSave
          hFvIn0 hQ
          hVlen hFlen hUlen
          ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hStore, hDomRels,
           htokF, htokU, hFPtrs, hUPtrs, hLe0, hmL, heL, hReL, hBvrC.1, hBvrC.2, hNoC.2, hS7C.2,
           hfvsEq ▸ hlcDom, hfvsEq ▸ hS7Dom,
           fun hio0 => ⟨(hIo0C hio0).1.2, hLpL ▸ (hIo0C hio0).2.1, (hIo0C hio0).2.2.2⟩⟩
          ⟨fun id d h => hst4.1 id d (hst3.1 id d h), hDisj04, hstL4, hst04, hst14, hLp4, hRec4,
            hMax4,
           hFv4, hm4Ok, hCp4, hfvsEq ▸ hdL4, hs1L4, huDom', hFvDt4,
           hfvsEq ▸ v2SemInferRel_mono_fvSt hst4.1 hRelDt, hSortRel, hfvsEq ▸ htrD4, hfvsEq ▸ hcbD4,
           huDLe, hDSort, hBodyIo1⟩
          (fun {bs' bsV' fPtrs' uPtrs' fvSt' dyn' H' A1' A2' F1' F2' m' e' fd' fs' fc' capBF' ud'
            usz' uc' capBU'}
            hBs' hReb' hVlen' hVfst' hNd' hFresh' hNΔ' hDI' hDB' hSt' hDR' hTF' hFL' hTU' hUL'
            hFP' hUP' hL0' hD0' hS0' hS1' hLp' hRc' hMx' hFv' hm' hCp' he' hRe' hBvr' hNo' hS7'
            hI0' hI1' => by
            rw [hDepB]
            exact ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (fPtrs := fPtrs') (uPtrs := uPtrs')
              (fvStL := fvSt') (dynL := dyn') (HL := H') (A1 := A1') (A2 := A2') (F1 := F1')
              (F2 := F2') (mL := m') (e := e') (fd := fd') (fs := fs') (fc := fc') (capBF := capBF')
              (ud := ud') (usz := usz') (uc := uc') (capBU := capBU')
              (Or.inl hBs') hReb' hVlen' hVfst' hNd' hFresh' hNΔ' hDI' hDB' hSt' hDR' hTF' hFL'
              hTU' hUL' hFP' hUP' hL0' hD0' hS0' hS1' hLp' hRc' hMx' hFv' hm' hCp' he' hRe' hBvr'
              hNo' hS7' hI0'
              fun hio1 => let ⟨c', uC, huCLe, htr, hcb, hT⟩ := hI1' hio1; ⟨c', .sort uC, htr, hcb,
                hT, fun _ => ⟨uC, huCLe, rfl⟩⟩)
    · have hNP : ∀ nm d b bi, curE ≠ .forallE nm d b bi := fun nm d b bi h => hF ⟨nm, d, b, bi, h⟩
      have hBsNe : bs ≠ [] := hBsOr.resolve_right fun ⟨nm, d, b, bi, hc⟩ => hNP nm d b bi hc
      dsimp only [leanTcInferPiLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL heL fun tag _ _ _ _ _ _ _ h7 _ _
          _ _ _ => ?_)
      dsimp only; intro _
      have hne7 : tag ≠ 7#32 := fun h => by
        obtain ⟨nm, d, b, bi, hc⟩ := h7 h; exact hNP nm d b bi hc
      rw [ite_eq_right hne7]
      exact v2Ipi_exit_branch G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono
        extFramed ih
        hk hM0 hm0 hm1 hSave hNoE0 hFvIn0 hQ hVlen hFlen hUlen
        ⟨hBsNe, hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hStore, hDomRels,
         htokF, htokU, hFPtrs, hUPtrs, hLe0, hDisj0, hSt0L, hSt1L, hLpL, hRecL, hMaxL,
         hFvL, hmL, hCpL, heL, hBvrC, hNoC, hS7C, hIo0C, fun hio1 => by
          obtain ⟨cur', Tcur, htr, hcb, hT, hPos⟩ := hIo1C hio1
          obtain ⟨uC, huCLe, rfl⟩ := hPos hBsNe; exact ⟨cur', uC, huCLe, htr, hcb, hT⟩⟩

public section

/-- Rank 5 (`kBudget 0 k 5 0`): `lean__tc_infer_pi` for BOTH `io = false` and `io = true`! -/
theorem v2Rank_inferPi {ro : RoState} {Ψ : CodeSpecEnv}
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
    (hS7 : v2Sort7Type lps v (.forallE nm domE bodyE bi))
    (he : LiveExprIn H e (.forallE nm domE bodyE bi)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.forallE nm domE bodyE bi))
    (hNo : tcNoLitProjMData (.forallE nm domE bodyE bi) = true)
    (hIo0 : io = false → v2Sort6Bound lps v (.forallE nm domE bodyE bi) ∧ dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.forallE nm domE bodyE bi) ∧
      ∀ id, v2LkExprHasFVar id (.forallE nm domE bodyE bi) → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → ∃ e' T, TrExprS env cfg.lkenv lps Δ (.forallE nm domE bodyE bi) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        Δ (.forallE nm domE bodyE bi) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.forallE nm domE bodyE bi) tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_infer_pi" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_pi ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_inferRem_intro hFn ?_
  change leanTcInferPiSpec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
    (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferPiSpec, mRd64]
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
  have hFvIn0 : ∀ id, v2LkExprHasFVar id (.forallE nm domE bodyE bi) → Δ.lookupFVar id ≠ none := by
    cases io
    · exact (hIo0 rfl).2.2.2
    · obtain ⟨e', _, htr, _, _⟩ := hIo1 rfl
      exact v2TrExprS_hasFVar_lookup hNo htr
  refine ⟨ipiDepth (.forallE nm domE bodyE bi),
    ipi_loop G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold extMono extFramed ih
      hk hM0 hm hm1 hSave1 hNo hFvIn0 hQ (ipiDepth (.forallE nm domE bodyE bi))
      (.forallE nm domE bodyE bi) rfl (bs := []) (bsV := [])
      (fPtrs := []) (uPtrs := []) (Or.inr ⟨nm, domE, bodyE, bi, rfl⟩)
      rfl rfl (fun _ hj => by cases hj) List.nodup_nil (fun _ h => by cases h)
      (fun _ h => by cases h)
      (fun _ hj => by cases hj) (fun _ hj => by cases hj) (fun _ h => by cases h)
      (fun _ hj => by cases hj) (objVecTok_empty A F) rfl (objVecTok_empty A F) rfl
      (fun _ hj => by cases hj) (fun _ hj => by cases hj) (fun _ _ h => h) (fun _ _ h _ => h)
      (msStep_of_heapExt hext1) (msStep_refl _ _ _) rfl rfl rfl hFv7 hm1 hCp
      (liveExprIn_mono hext1.1 he)
      (reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
        ⟨(liveFootprint_reach (v2Sem_to_noDangling hm) (ipi_live_full hm)).2,
         (liveFootprint_reach (v2Sem_to_noDangling hm) (ipi_live_full hm)).1⟩
        (msStep_of_heapExt hext1) (fun _ h => TwoZoneReach.root h) _ hRe))
      (by simpa [lkExprLC] using hlc) hNo hS7
      (fun hio0 => ⟨(hIo0 hio0).1, (hIo0 hio0).2.1, (hIo0 hio0).2.2.1⟩)
      (fun hio1 => let ⟨e', T, htr, hcb, hT⟩ := hIo1 hio1; ⟨e', T, htr, hcb, hT, fun h =>
        absurd rfl h⟩)⟩

end

#assert_std3 v2Rank_inferPi

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPi
