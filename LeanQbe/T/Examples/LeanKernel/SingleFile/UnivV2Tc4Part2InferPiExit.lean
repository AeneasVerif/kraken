/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiMeta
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
(`SingleFile/UnivV2Tc4Part2InferPiExit`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiExit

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
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root bv64_ult_iff bv64_sub_toNat)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LkHeapNoDanglingH liveExprIn_liveObjAtH
  liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs ObjVecTok)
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
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferPiExit leaked arch imports: {arch.toList}"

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

public theorem v2Ipi_clean {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    {fvSt0 fvSt' : SfFVarStore} {dyn0 dyn' : SfTcDyn} {H0 H1 H' : LkHeapMap}
    {R0 R_res : BitVec 64 → Nat} {A0 A1' A2' : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {F0 F1' F2' : Mem 64 → Prop} {Δ0 Δ' : VLCtx} {k : Nat} {m0 m1 m' : Mem 64}
    {fd' fs' fc' ud' usz' uc' : BitVec 64} {capBF' capBU' : Nat}
    {fPtrs' uPtrs' : List (BitVec 64)} {res : Tup Val tExpE}
    {Q : Post tExpE}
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
    (htokF : ObjVecTok A0 F0 fd' fs' fc' capBF' fPtrs' A1' F1')
    (htokU : ObjVecTok A1' F1' ud' usz' uc' capBU' uPtrs' A2' F2')
    (hR_le : ∀ q, R0 q ≤ R_res q)
    (hle' : SfFVarStore.Le fvSt0 fvSt')
    (hdisj' : ∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hst0' : MsStep cfg.R_env R0 H0 H')
    (hst1' : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H')
    (hlp' : dyn'.lpP = dyn0.lpP) (hrec' : dyn'.recD = dyn0.recD)
    (hmax' : dyn'.maxRecD = dyn0.maxRecD) (hfv' : v2FvStSort7 lps v fvSt')
    (hm' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAddList (rcAddList (rcAdd1 R_res dyn0.head) fPtrs') uPtrs') A2' F2' Δ' k m')
    (hCont : ∀ H4 m4,
      MsStep cfg.R_env R_res H' H4 →
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
        R0 H0 H4 →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
        { dyn' with head := dyn0.head, numIdx := dyn0.numIdx } H4 R_res A0 F0 Δ0 k m4 →
      Q res m4) :
    cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
      (cfg.rt, ud', usz', ())
      (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (cfg.rt, fd', fs', ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx (fun m'' => Q res m''))) m' := by
  dsimp only [cCall0]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
    hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
    (v2Sem_objVecFree_ok htokU hm' extMono extFramed fun H2 m2 hst2 hm2 hD2 => ?_)
  have hm2' := hm2 hD2
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
    hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_objVecFree_ok htokF hm2' extMono extFramed fun H3 m3 hst3 hm3 hD3 => ?_)
  have hm3' := hm3 hD3
  have hst'3R : MsStep cfg.R_env (rcAdd1 R_res dyn0.head) H' H3 :=
    msStep_trans (v2Sem_to_noDangling hm')
      (fun q hq => ipi_live_full hm' q (by
        unfold rcSupp rcFull at hq ⊢; have := rcAddList_le (rcAdd1 R_res dyn0.head) fPtrs' q
        have := rcAddList_le (rcAddList (rcAdd1 R_res dyn0.head) fPtrs') uPtrs' q; omega))
      (msStep_drop_list hst2) hst3
  have hst13 : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H1 H3 :=
    (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst1'
      (hst'3R.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull rcAdd1 at hq ⊢; have := hR_le q
        by_cases h : q = dyn0.head <;> simp [h] at hq ⊢ <;> omega))).anti
      (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull rcAdd1 at hq ⊢
        by_cases h : q = dyn0.head <;> simp [h] at hq ⊢ <;> omega)
  refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm3'
    (hSave hle' hdisj' hst13 hm3')
    fun H4 m4 hst4 hm4 => ?_
  have hst'4 : MsStep cfg.R_env R_res H' H4 :=
    msStep_trans (v2Sem_to_noDangling hm')
      (fun q hq => ipi_live_full hm' q (by
        unfold rcSupp rcFull at hq ⊢; have := rcAddList_le (rcAdd1 R_res dyn0.head) fPtrs' q
        have := rcAddList_le (rcAddList (rcAdd1 R_res dyn0.head) fPtrs') uPtrs' q
        unfold rcAdd1 at *; split at * <;> omega))
      (msStep_drop_add1 hst'3R) hst4
  have hst04 : MsStep cfg.R_env R0 H0 H4 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst0'
      (hst'4.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull at hq ⊢; have := hR_le q; omega))
  exact hCont H4 m4 hst'4 ⟨hle', hdisj', hst04, rfl, rfl, hlp', hrec', hmax'⟩ hfv' hm4

private theorem ipi_imax_loop {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    {fvSt : SfFVarStore} {dyn : SfTcDyn} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1 F2 : Mem 64 → Prop} {Δ : VLCtx} {k : Nat}
    {ud usz uc : BitVec 64} {capBU : Nat} {uPtrs : List (BitVec 64)} {uEs : List LkLevel}
    {onDone : BitVec 64 → Mem 64 → Prop} {onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop}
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
    (hNoD0 : LkHeapNoDanglingH H0)
    (hLive0 : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H0 q)
    (htokU : ObjVecTok A1 F1 ud usz uc capBU uPtrs A2 F2)
    (huLen : uEs.length = uPtrs.length)
    (huMeta : ∀ (j : Nat) (hj : j < uPtrs.length),
      (uEs[j]'(huLen.symm ▸ hj)).DepthBounded ∧
      (∃ u', lkLevelToVLevel lps (uEs[j]'(huLen.symm ▸ hj)) = some u'))
    {uBodyE : LkLevel}
    (hOnErr : ∀ rLvl ec H' m' dyn',
      MsStep cfg.R_env R H0 H' →
      dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (rcAdd1 R rLvl) A2 F2 Δ k m' →
      onErr rLvl ec m')
    (hOnDone : ∀ rLvl rLvlE w' H' m',
      MsStep cfg.R_env R H0 H' →
      LiveLevelIn H' rLvl rLvlE → rLvlE.DepthBounded →
      lkLevelToVLevel lps rLvlE = some w' →
      (∀ ρ, rLvlE.eval ρ = (uEs.foldr LkLevel.imax uBodyE).eval ρ) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H' (rcAdd1 R rLvl) A2 F2 Δ k m' →
      onDone rLvl m') :
    ∀ (rem : Nat) {i rLvl : BitVec 64} {rLvlE : LkLevel} {w' : VLevel} {HL mL},
      i.toNat = rem → rem ≤ uPtrs.length →
      MsStep cfg.R_env R H0 HL →
      LiveLevelIn HL rLvl rLvlE → rLvlE.DepthBounded →
      lkLevelToVLevel lps rLvlE = some w' →
      (∀ ρ, rLvlE.eval ρ = ((uEs.drop rem).foldr LkLevel.imax uBodyE).eval ρ) →
      (∀ (j : Nat) (hj : j < uPtrs.length),
        LiveLevelIn HL uPtrs[j] (uEs[j]'(by omega)) ∧ RcReachMs cfg.R_env R HL uPtrs[j]) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        HL (rcAdd1 R rLvl) A2 F2 Δ k mL →
      leanTcInferPiImaxLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
        cfg.rt cfg.tc cfg.st ud onDone onErr (rem + 1) i rLvl mL := by
  intro rem; induction rem with
  | zero =>
    intro i rLvl rLvlE w' HL mL hi _ hstL hrL hdbL hwL hEvL _ hmL
    dsimp only [leanTcInferPiImaxLoop]
    have hult : (0#64 : BitVec 64).ult i = false := by
      cases h : (0#64 : BitVec 64).ult i with
      | false => rfl
      | true => have hlt := (bv64_ult_iff 0#64 i).mp h; simp at hlt; omega
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hOnDone rLvl rLvlE w' HL mL hstL hrL hdbL hwL
      (by simpa [List.drop_zero] using hEvL) hmL
  | succ rem' ih =>
    intro i rLvl rLvlE w' HL mL hi hle hstL hrL hdbL hwL hEvL huPtrsL hmL
    dsimp only [leanTcInferPiImaxLoop]
    have hult : (0#64 : BitVec 64).ult i = true :=
      (bv64_ult_iff 0#64 i).mpr (by simp; omega)
    rw [hult]; simp only [↓reduceIte]
    have hi'ToNat : (i - 1#64).toNat = rem' := by
      rw [bv64_sub_toNat i 1#64 (by simp; omega)]; simp; omega
    have hremLt : rem' < uPtrs.length := by omega
    obtain ⟨R3, hR3⟩ := (v2Sem_inv_ptrs hmL).2.2.1
    dsimp only [mRd64]; refine ⟨cfg.pool, R3, hR3, ?_⟩
    obtain ⟨Ru, hRu⟩ := v2Sem_inv_objVec_rd64 htokU hmL rem' hremLt
    have hOffEq : (i - 1#64) * 8#64 = BitVec.ofNat 64 (rem' * 8) := by
      apply BitVec.eq_of_toNat_eq
      have hMul : ((i - 1#64) * 8#64).toNat = (rem' * 8) % 2 ^ 64 := by
        simp [BitVec.toNat_mul, hi'ToNat]
      simp [hMul]
    rw [hOffEq]; refine ⟨uPtrs[rem']'hremLt, Ru, hRu, ?_⟩
    dsimp only [cCall1]
    have huiL := (huPtrsL rem' hremLt).1
    have hdbUi := (huMeta rem' hremLt).1
    obtain ⟨u', hu'⟩ := (huMeta rem' hremLt).2
    refine v2_cCall_clean (ex := Extern.mk "lk_level_mk_imax" t4 [i64])
      hClean mext_mkImax (by decide) (by decide) (v2Sem_to_roDisj hmL)
      (v2Sem_levelMkIMax_ok hmL extMono extFramed huiL hdbUi hrL hdbL
        fun nxtRaw H1 m1 hst1 hm1 hnxtL hD1 => ?_)
    dsimp only; have hm1' := hm1 hD1
    have hst01 : MsStep cfg.R_env R H0 H1 :=
      msStep_trans hNoD0 hLive0 hstL (msStep_drop_add1 hst1)
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm1'
      (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 =>
        hOnErr rLvl ec H2 m2 dyn2
          (msStep_trans hNoD0 hLive0 hst01 (msStep_of_heapExt hext2))
          hdy2.2.2.2.1 hdy2.2.2.2.2.1 hdy2.2.2.2.2.2.1 hm2)
      (fun hne hm1Ok => ?_)
    obtain ⟨hnxtL1, hdbNxt⟩ := hnxtL hne
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm1Ok)
      (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap R rLvl nxtRaw ▸ hm1Ok) extMono extFramed
        fun _ H2 m2 hst2 hm2 hD2 => ?_)
    have hm2' := hm2 hD2
    have hnxtL2 := liveLevelIn_mono_on hst2 (heapClosed_reach H1 _) reach_add1_root hnxtL1
    have hstL2 : MsStep cfg.R_env R HL H2 :=
      msStep_trans (v2Sem_to_noDangling hmL)
        (fun q hq => ipi_live_full hmL q (by
          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
        (msStep_drop_add1 hst1) (msStep_drop_add1 hst2)
    have hst02 : MsStep cfg.R_env R H0 H2 := msStep_trans hNoD0 hLive0 hstL hstL2
    have huPtrs2 : ∀ (j : Nat) (hj : j < uPtrs.length),
        LiveLevelIn H2 uPtrs[j] (uEs[j]'(by omega)) ∧
        RcReachMs cfg.R_env R H2 uPtrs[j] := fun j hj => by
      have hpL := huPtrsL j hj
      have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL)
        (fun q hq => ipi_live_full hmL q (ipi_supp_add1 hq))
      exact ⟨liveLevelIn_mono_on hstL2 (heapClosed_reach HL _) hpL.2 hpL.1,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL2 (fun _ h => TwoZoneReach.root h) _ hpL.2⟩
    obtain ⟨wNxt, hwNxt⟩ := v2Ipi_lkLevelToVLevel_mkIMax hu' hwL
    have hEvNxt : ∀ ρ, (LkLevel.mkIMax (uEs[rem']'(by omega)) rLvlE).eval ρ =
        ((uEs.drop rem').foldr LkLevel.imax uBodyE).eval ρ := fun ρ => by
      rw [Core.ProofsData.lkLevel_mkIMax_sem,
        List.drop_eq_getElem_cons (by omega : rem' < uEs.length)]
      simp only [List.foldr_cons, LkLevel.eval, hEvL ρ]
    exact ih hi'ToNat (by omega) hst02 hnxtL2 hdbNxt hwNxt hEvNxt huPtrs2 hm2'

private theorem ipi_exit_imax {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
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
    (hNoE0 : tcNoLitProjMData e0E = true)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
      Q (ok, r, err, ()) m')
    {curE btE : LkExpr} {uBodyE : LkLevel} {uB' : VLevel}
    {bs : List PiBItem} {Δcur : VLCtx} {fPtrs uPtrs : List (BitVec 64)}
    {fvStL fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {HL H4 : LkHeapMap}
    {A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1 F2 : Mem 64 → Prop} {m4 : Mem 64}
    {bRaw bt rawS fd fs fc : BitVec 64} {capBF : Nat} {ud usz uc : BitVec 64} {capBU : Nat}
    (hBsNe : bs ≠ []) (hReb : e0E = v2IpiRebuild bs curE)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hNotΔ0 : ∀ b ∈ bs, Δ0.lookupFVar b.1 = none)
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hStore : ∀ b ∈ bs, fvStL b.1 = some (.cdecl b.2.2.2.1))
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE u', lkLevelToVLevel lps bs[j].2.2.2.2.2 = some u' ∧
        (∀ id, v2LkExprHasFVar id dtE → fvStL id ≠ none) ∧
        v2SemInferRel bud env cfg.lkenv lps v fvStL io bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvStL dtE (.sort bs[j].2.2.2.2.2))
    (htokF : ObjVecTok A0 F0 fd fs fc capBF fPtrs A1 F1) (hFlen : fPtrs.length = bs.length)
    (htokU : ObjVecTok A1 F1 ud usz uc capBU uPtrs A2 F2) (hUlen : uPtrs.length = bs.length)
    (hUPtrs : ∀ (j : Nat) (hj : j < uPtrs.length),
      LiveLevelIn HL uPtrs[j] (bs[j]'(hUlen ▸ hj)).2.2.2.2.2 ∧
      (bs[j]'(hUlen ▸ hj)).2.2.2.2.2.DepthBounded ∧
      RcReachMs cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL uPtrs[j])
    (hNoD_L : LkHeapNoDanglingH HL)
    (hLive_L : ∀ q, rcSupp (rcFull cfg.R_env
      (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs)) q → LkLiveObjAtH HL q)
    (hBvrC : curE.structLooseBVarRange ≤ bs.length)
    (hLeL4 : SfFVarStore.Le fvStL fvSt4) (hLe04 : SfFVarStore.Le fvSt0 fvSt4)
    (hDisj04 : ∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hstL4 : MsStep cfg.R_env (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) HL H4)
    (hst04 : MsStep cfg.R_env R0 H0 H4) (hst14 : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H4)
    (hLp4 : dyn4.lpP = dyn0.lpP) (hRec4 : dyn4.recD = dyn0.recD)
    (hMax4 : dyn4.maxRecD = dyn0.maxRecD) (hFv4 : v2FvStSort7 lps v fvSt4)
    (hm4Ok : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
      H4 (rcAdd1 (rcAdd1 (rcAdd1
        (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) bRaw) bt) rawS)
      A2 F2 Δcur k m4)
    (hsL4 : LiveExprIn H4 rawS (.sort uBodyE)) (hdbBody : uBodyE.DepthBounded)
    (huB' : lkLevelToVLevel lps uBodyE = some uB')
    (hFvBt4 : ∀ id, v2LkExprHasFVar id btE → fvSt4 id ≠ none)
    (hRelBt4 : v2SemInferRel bud env cfg.lkenv lps v fvSt4 io
      (curE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) btE)
    (hSortRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt4 btE (.sort uBodyE)) :
    let clean (ud' us' fd' fs' : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (cfg.rt, ud', us', ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (cfg.rt, fd', fs', ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
            dyn0.head dyn0.numIdx (fun m'' => Q res m''))) m'
    cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) rawS 0#32 (fun sl =>
    cInc (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) sl (fun m5 =>
      let cleanTail (rl : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rl
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawS
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bt
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
                (clean ud usz fd fs res)))) m'
      ∃ kI : Nat, leanTcInferPiImaxLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
        cfg.rt cfg.tc cfg.st ud
        (fun rLvl => cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
          "lk_expr_mk_sort" t2 i64 (cfg.rt, rLvl, ()) (fun resRaw =>
            mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc resRaw
              (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
              (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
        (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ())) kI fs sl m5)) m4 := by
  intro clean
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
  let R_loop := rcAdd1 (rcAdd1 (rcAdd1 R_cur bRaw) bt) rawS
  let uEs := bs.map fun x => x.2.2.2.2.2
  have hCleanErr : ∀ {dyn' : SfTcDyn} {H' : LkHeapMap} {m' : Mem 64} {ec : BitVec 32},
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn' H' R_cur A2 F2 Δcur k m' →
      clean ud usz fd fs (false, 0#64, ec, ()) m' :=
    fun {dyn' H' m' ec} hst0' hst1' hlp' hrec' hmax' hm' =>
    v2Ipi_clean (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htokF htokU
      (fun _ => Nat.le_refl _) hLe04 hDisj04 hst0' hst1' hlp' hrec' hmax' hFv4 hm'
      fun H2 m2 _ hst hfv hm2 => hQ false 0#64 ec _ _ H2 m2 hst hfv hm2 fun h => by cases h
  dsimp only [cGet, cInc]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm4Ok)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm4Ok hsL4 reach_add1_root
      (Or.inl ⟨rfl, uBodyE, rfl⟩) fun sl _ hS0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hslL4 := hS0 uBodyE rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm4Ok)
    (v2Sem_inc_ok hm4Ok extMono (v2Ipi_liveLevel_liveObjAtH hslL4) fun H5 m5 hext5 hm5 hD5 => ?_)
  have hm5' := hm5 hD5
  have hslL5 := liveLevelIn_mono hext5.1 hslL4
  have hstL5 : MsStep cfg.R_env R_cur HL H5 :=
    msStep_trans hNoD_L hLive_L hstL4 (msStep_of_heapExt hext5)
  have hst05 : MsStep cfg.R_env R0 H0 H5 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst04 (msStep_of_heapExt hext5)
  have hst15 : MsStep cfg.R_env R_base H1 H5 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst14 (msStep_of_heapExt hext5)
  have hDec4Err : ∀ {H' m' dyn' rl ec},
      MsStep cfg.R_env R_loop H5 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      (rl = 1#64 ∧ v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn'
          H' R_loop A2 F2 Δcur k m' ∨
       v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn'
          H' (rcAdd1 R_loop rl) A2 F2 Δcur k m') →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rl
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawS
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bt
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
              (clean ud usz fd fs (false, 0#64, ec, ()))))) m' := by
    intro H' m' dyn' rl ec hst5' hlp' hrec' hmax' hCase
    have hDec3 : ∀ {Ha ma}, MsStep cfg.R_env R_loop H5 Ha →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn'
          Ha R_loop A2 F2 Δcur k ma →
        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawS
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bt
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bRaw
              (clean ud usz fd fs (false, 0#64, ec, ())))) ma := by
      intro Ha ma hst5a hma
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma)
        (v2Sem_dec_ok (extInv := extInv) hma extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
      have hmb' := hmb hDb
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hmb')
        (v2Sem_dec_ok (extInv := extInv) hmb' extMono extFramed fun _ Hc mc hstc hmc hDc => ?_)
      have hmc' := hmc hDc
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hmc')
        (v2Sem_dec_ok (extInv := extInv) hmc' extMono extFramed fun _ Hd md hstd hmd hDd => ?_)
      have hstad : MsStep cfg.R_env R_cur Ha Hd :=
        msStep_trans (v2Sem_to_noDangling hma)
          (fun q hq => ipi_live_full hma q (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq))))
          (msStep_drop_add1 (msStep_drop_add1 hstb))
          (msStep_trans (v2Sem_to_noDangling hmb')
            (fun q hq => ipi_live_full hmb' q (ipi_supp_add1 (ipi_supp_add1 hq)))
            (msStep_drop_add1 hstc) hstd)
      have hst5d : MsStep cfg.R_env R_cur H5 Hd :=
        msStep_trans (v2Sem_to_noDangling hm5')
          (fun q hq => ipi_live_full hm5' q
            (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq)))))
          (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst5a))) hstad
      exact hCleanErr
        (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst05
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst5d))))
        (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst15
          (msStep_drop_list (msStep_drop_list hst5d)))
        hlp' hrec' hmax' (hmd hDd)
    dsimp only [cDec]
    rcases hCase with ⟨rfl, hm'⟩ | hm'
    · refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_scalar_ok hm' fun _ _ => hDec3 hst5' hm')
    · refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa =>
          hDec3 (msStep_trans (v2Sem_to_noDangling hm5')
            (fun q hq => ipi_live_full hm5' q (ipi_supp_add1 hq)) hst5' hsta) (hma hDa))
  have huPtrs5 : ∀ (j : Nat) (hj : j < uPtrs.length),
      LiveLevelIn H5 uPtrs[j] (uEs[j]'(by simp [uEs]; omega)) ∧
      RcReachMs cfg.R_env R_loop H5 uPtrs[j] := fun j hj => by
    have hpL := hUPtrs j hj
    have hfpL := liveFootprint_reach hNoD_L hLive_L
    refine ⟨by simpa [uEs] using liveLevelIn_mono_on hstL5 (heapClosed_reach HL _) hpL.2.2 hpL.1,
      reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hstL5 (fun _ h => TwoZoneReach.root h) _ hpL.2.2)))⟩
  have hfsEq : fs.toNat = uPtrs.length := by rw [htokF.1, hFlen, ← hUlen]
  refine ⟨uPtrs.length + 1, ipi_imax_loop (extInv := extInv) (uBodyE := uBodyE)
    hClean extMono extFramed
    (v2Sem_to_noDangling hm5') (fun q hq => ipi_live_full hm5' q (ipi_supp_add1 hq))
    htokU (by simp [uEs, hUlen])
    (fun j hj => ⟨by simpa [uEs] using (hUPtrs j hj).2.1, by
      obtain ⟨_, u', hu', _, _, _⟩ := hDomRels j (by omega); exact ⟨u', by simpa [uEs] using hu'⟩⟩)
    (fun rLvl ec H' m' dyn' hst' hlp' hrec' hmax' hm' =>
      hDec4Err hst' (hlp'.trans hLp4) (hrec'.trans hRec4) (hmax'.trans hMax4) (Or.inr hm'))
    (fun rLvl rLvlE w' H6 m6 hst56 hrL6 hdb6 hw6 hEv6 hm6 => by
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_mk_sort" t2 [i64])
        hClean mext_mkSort (by decide) (by decide) (v2Sem_to_roDisj hm6)
        (v2Sem_exprMkSort_ok (extInv := extInv) hm6 extMono extFramed hrL6 hdb6
          fun resRaw H7 m7 hst67 hm7 hresL hD7 => ?_)
      dsimp only; have hm7' := hm7 hD7
      have hst57 : MsStep cfg.R_env R_loop H5 H7 :=
        msStep_trans (v2Sem_to_noDangling hm5')
          (fun q hq => ipi_live_full hm5' q (ipi_supp_add1 hq))
          hst56 hst67
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm7'
        (fun ec H8 m8 dyn8 _ hext8 hdy8 hm8 =>
          hDec4Err (msStep_trans (v2Sem_to_noDangling hm5')
            (fun q hq => ipi_live_full hm5' q (ipi_supp_add1 hq))
            hst57 (msStep_of_heapExt hext8))
            (hdy8.2.2.2.1.trans hLp4) (hdy8.2.2.2.2.1.trans hRec4) (hdy8.2.2.2.2.2.1.trans hMax4)
            (Or.inl ⟨rfl, hm8⟩))
        (fun hresNe hm7Ok => ?_)
      have hresL7 := hresL hresNe
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7Ok)
        (v2Sem_dec_scalar_ok hm7Ok fun _ _ => ?_)
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7Ok)
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ rawS resRaw ▸ hm7Ok) extMono extFramed
          fun _ H8 m8 hst8 hm8 hD8 => ?_)
      have hm8' := hm8 hD8
      have hresL8 := liveExprIn_mono_on hst8 (heapClosed_reach H7 _) reach_add1_root hresL7
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm8')
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ bt resRaw ▸ hm8') extMono extFramed
          fun _ H9 m9 hst9 hm9 hD9 => ?_)
      have hm9' := hm9 hD9
      have hresL9 := liveExprIn_mono_on hst9 (heapClosed_reach H8 _) reach_add1_root hresL8
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm9')
        (v2Sem_dec_ok (extInv := extInv) (rcAdd1_swap _ bRaw resRaw ▸ hm9') extMono extFramed
          fun _ H10 m10 hst10 hm10 hD10 => ?_)
      have hm10' := hm10 hD10
      have hresL10 := liveExprIn_mono_on hst10 (heapClosed_reach H9 _) reach_add1_root hresL9
      have hm10R : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
          H10 (rcAddList (rcAddList (rcAdd1 (rcAdd1 R0 resRaw) dyn0.head) fPtrs) uPtrs)
          A2 F2 Δcur k m10 := by
        rw [rcAdd1_swap R0 resRaw dyn0.head, rcAddList_add1_comm, rcAddList_add1_comm]; exact hm10'
      have hst710 : MsStep cfg.R_env R_cur H7 H10 :=
        msStep_trans (v2Sem_to_noDangling hm7Ok)
          (fun q hq => ipi_live_full hm7Ok q
            (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq)))))
          (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst8)))
          (msStep_trans (v2Sem_to_noDangling hm8')
            (fun q hq => ipi_live_full hm8' q (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq))))
            (msStep_drop_add1 (msStep_drop_add1 hst9)) (msStep_drop_add1 hst10))
      have hst510 : MsStep cfg.R_env R_cur H5 H10 :=
        msStep_trans (v2Sem_to_noDangling hm5')
          (fun q hq => ipi_live_full hm5' q
            (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_add1 hq)))))
          (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst57))) hst710
      refine v2Ipi_clean (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htokF htokU
        (fun q => by unfold rcAdd1; split <;> omega) hLe04 hDisj04
        (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst05
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst510))))
        (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst15
          (msStep_drop_list (msStep_drop_list hst510)))
        hLp4 hRec4 hMax4 hFv4 hm10R fun H11 m11 hst1011 hCall hFvF hm11 => ?_
      have hresL11 := liveExprIn_mono_on hst1011 (heapClosed_reach H10 _) reach_add1_root hresL10
      have hRelPi : v2SemInferRel bud env cfg.lkenv lps v fvSt4 io e0E (.sort rLvlE) := by
        rw [hReb]
        have hSuppB : ∃ S, v2FVarSuppClosed fvSt4 S ∧
            (∀ id, v2LkExprHasFVar id (v2IpiRebuild bs curE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1 :=
          ⟨fun id => Δ0.lookupFVar id ≠ none,
            v2FVarSuppClosed_of_compat (ipi_wf_parts hm0).2 hDisj04,
            fun id hid => hFvIn0 id (hReb ▸ hid),
            fun b hb h => h (hNotΔ0 b hb)⟩
        exact v2Ipi_pure_sound G hmE hConst hcl hvPos hLkNi hBsNe rfl hNd
          (fun b hb => hReb ▸ hFresh b hb) hDomInst hDomBvr
          (fun b hb => hLeL4 _ _ (hStore b hb)) (hReb ▸ hNoE0) hBvrC hSuppB
          (fun j hj => by
            obtain ⟨dtE, u', hu', hFvD, h1, h2⟩ := hDomRels j hj
            exact ⟨dtE, u', hu', fun id hid => by
                have hne := hFvD id hid
                cases h0 : fvStL id with
                | none => exact absurd h0 hne
                | some d => rw [hLeL4 id d h0]; simp,
              v2SemInferRel_mono_fvSt hLeL4 h1,
              v2SemWhnfRel_mono_fvSt hLeL4 h2⟩)
          ⟨btE, uB', huB', hFvBt4, hRelBt4, hSortRel⟩ hw6 hEv6
      exact hQ true resRaw 0#32 fvSt4 _ H11 m11 hCall hFvF hm11 fun _ => ⟨_, hresL11, hRelPi⟩)
    uPtrs.length hfsEq (Nat.le_refl _) (msStep_refl _ _ _) hslL5 hdbBody huB'
    (fun ρ => by rw [List.drop_of_length_le (by simp [uEs, hUlen])]; rfl) huPtrs5 hm5'⟩

private theorem ipi_exit_body_meta {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ0 : VLCtx} {io : Bool} {e0E curE : LkExpr}
    {lpP : BitVec 64} {bs : List PiBItem} {bsV : List (LkName × VLocalDecl)}
    (hVlen : bsV.length = bs.length) (hReb : e0E = v2IpiRebuild bs curE)
    (hVfst : ∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1)
    (hNd : (bs.map Prod.fst).Nodup) (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hBvrC : curE.structLooseBVarRange ≤ bs.length) (hNoC : tcNoLitProjMData curE = true)
    (hS7C : v2Sort7Type lps v curE)
    (hIo0C : io = false → v2Sort6Bound lps v curE ∧ lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE)
    (hIo1C : io = true → ∃ (cur' : VExpr) (uC : VLevel), uC.eval v ≤ 8 ∧
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' (.sort uC)) :
    let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    let fvs := (bs.map Prod.fst).map LkExpr.fvar
    let bodyE := curE.instantiatePure 0 fvs true
    lkExprLC bodyE ∧ tcNoLitProjMData bodyE = true ∧
    (∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none) ∧
    (io = false → v2Sort6Bound lps v bodyE ∧ lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyE ∧
      ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none) ∧
    (io = true → v2Sort7OrBareSort lps v bodyE ∧
      ((∃ e' T, TrExprS env lkenv lps Δcur bodyE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δcur bodyE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δcur.toVCtx e' T) ∨
        ∃ uE u', bodyE = .sort uE ∧ lkLevelToVLevel lps uE = some u')) := by
  intro Δcur fvs bodyE
  let fids := bs.map Prod.fst
  have hlcBody : lkExprLC bodyE := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
      (e := curE) (off := 0)
      (by simp only [fvs, List.length_map, Nat.zero_add]; exact hBvrC)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoBody : tcNoLitProjMData bodyE = true :=
    v2Tc4_noLitProjMData_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) curE 0 hNoC
  have hFvBody : ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none := by
    intro id hid
    rcases v2LkExprHasFVar_instPure fvs true curE 0 hid with ht | ⟨a, ha, hai⟩
    · have hIn0 := hFvIn0 id (hReb ▸ (v2Ipi_hasFVar_rebuild bs curE).mpr (Or.inr ht))
      refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hIn0
      subst hEq; obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have hjB : j < bs.length := by omega
      have h1 := hVfst j hjB; rw [hpeq] at h1
      exact hFresh bs[j] (List.getElem_mem hjB)
        (h1 ▸ hReb ▸ (v2Ipi_hasFVar_rebuild bs curE).mpr (Or.inr ht))
    · obtain ⟨fid, hfid, rfl⟩ := List.mem_map.mp ha
      dsimp only [v2LkExprHasFVar] at hai; subst hai
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfid
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact hVfst j hj ▸ v2_lookupFVar_ofBinders_mem
        (List.getElem_mem (by omega : j < bsV.length))
  have hIo0Body : io = false → v2Sort6Bound lps v bodyE ∧ lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyE ∧
      ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none := fun hio0 =>
    ⟨v2Sort6Bound_instPure fvs true
       (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 (hIo0C hio0).1,
     (hIo0C hio0).2.1,
     v2LevelsBound_instPure fvs true
       (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial)
       curE 0 (hIo0C hio0).2.2,
     hFvBody⟩
  have hIo1Body : io = true → v2Sort7OrBareSort lps v bodyE ∧
      ((∃ e' T, TrExprS env lkenv lps Δcur bodyE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δcur bodyE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δcur.toVCtx e' T) ∨
        ∃ uE u', bodyE = .sort uE ∧ lkLevelToVLevel lps uE = some u') := fun hio1 => by
    obtain ⟨cur', uC, _, htrCur, hcbCur, hTCur⟩ := hIo1C hio1
    have hndV : (bsV.map Prod.fst).Nodup := by
      have : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [fids, hVlen]); intro i hi1 hi2
        simp only [List.length_map] at hi1; simpa [fids] using hVfst i (hVlen ▸ hi1)
      rw [this]; exact hNd
    have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
      apply List.ext_getElem (by simp [fvs, hVlen]); intro i hi1 hi2
      simp only [List.length_map] at hi1; simpa [fvs] using hVfst i (hVlen ▸ hi1)
    have hFreshV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 curE := fun p hp => by
      obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have hjB : j < bs.length := by omega
      have h1 := hVfst j hjB; rw [hpeq] at h1
      exact v2_noFVar_of_not_hasFVar fun hf =>
        hFresh bs[j] (List.getElem_mem hjB)
          (h1 ▸ hReb ▸ (v2Ipi_hasFVar_rebuild bs curE).mpr (Or.inr hf))
    have htrB : TrExprS env lkenv lps Δcur bodyE cur' := by
      dsimp only [bodyE]; rw [← hfvsV]
      exact trExprS_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrC) htrCur
    have hcbB : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δcur bodyE cur' := by
      dsimp only [bodyE]; rw [← hfvsV]
      exact trExprCastB_instantiateRev_fvars hndV hFreshV (hVlen.symm ▸ hBvrC) hcbCur
    have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries) = Δcur.toVCtx := by
      simp only [Δcur, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
    exact ⟨v2Sort7OrBareSort_of_sort7
        (v2Sort7Type_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS7C),
      Or.inl ⟨cur', .sort uC, htrB, hcbB, hVCtxEq ▸ hTCur⟩⟩
  exact ⟨hlcBody, hNoBody, hFvBody, hIo0Body, hIo1Body⟩

private theorem ipi_exit_bt_levelWF {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F
    Δ k m} {btE : LkExpr} {bt' : VExpr}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hlc : lkExprLC btE) (hNo : tcNoLitProjMData btE = true)
    (htrBt : TrExprS env cfg.lkenv lps Δ btE bt') : bt'.LevelWF lps.length := by
  refine v2Ipi_trExprS_levelWF_lc (fun id v0 hid hlu => ?_) hlc hNo htrBt
  have hne := v2Tc4_lookupFVar_in_store hm id (v2TrExprS_hasFVar_lookup hNo htrBt id hid)
  cases hfv : fvSt id with
  | none => exact absurd hfv hne
  | some d =>
    have hc := hCp.1 id d v0 hfv hlu
    cases d with
    | cdecl _ =>
      obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
      exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
    | ldecl _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
      exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1

private theorem ipi_exit_bt_good {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3 H3 R3 A2
    F2 Δcur k m3} {io : Bool} {bodyE btE : LkExpr}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hm3 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3
      H3 R3 A2 F2 Δcur k m3)
    (hCp3 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δcur)
    (hFvBody : ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none)
    (hIo1Body : io = true → v2Sort7OrBareSort lps v bodyE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δcur bodyE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            Δcur bodyE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δcur.toVCtx e' T) ∨
        ∃ uE u', bodyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'))
    (hRelBt : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io bodyE btE) :
    (∀ uE, btE ≠ .sort uE) →
      ∃ bt' Tbt, TrExprS env cfg.lkenv lps Δcur btE bt' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          Δcur btE bt' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δcur.toVCtx bt' Tbt := by
  intro hns; have ⟨hwfC, _⟩ := ipi_wf_parts hm3
  cases io
  · obtain ⟨b', htrB, _⟩ := (hRelBt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvBody
    obtain ⟨_, bt', uBt, htrBt, hcbBt, _, _, _, hBtS⟩ :=
      (hRelBt.2.2.2.2.2.1 rfl).2.2.2 Δcur b' hwfC (fun _ => hCp3) htrB
    exact ⟨bt', .sort uBt, htrBt, hcbBt, hBtS⟩
  · obtain ⟨_, hT1⟩ := hIo1Body rfl
    rcases hT1 with ⟨b', Tb, htrB, hcbB, hTb⟩ | ⟨uE, _, hEqS, _⟩
    · obtain ⟨bt', r2, htrBt, hcbBt, hveqv, _, hGood⟩ :=
        hRelBt.2.2.2.2.2.2 rfl Δcur b' Tb hwfC (fun _ => hCp3) htrB hcbB hTb
      obtain ⟨uBt, _, hr2S⟩ := hGood hns
      have hbtWf := ipi_exit_bt_levelWF hm3 hCp3 hRelBt.2.1 hRelBt.1 htrBt
      have hdeq := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
        (v2Ipi_vExprLevelEquiv_symm hveqv) hbtWf hr2S
      exact ⟨bt', .sort uBt, htrBt, hcbBt, .trans (.symm hdeq) hdeq⟩
    · exact absurd (hRelBt.2.2.2.2.1 rfl uE hEqS) (hns (.succ uE))

private theorem ipi_exit_after_sort_meta {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 fvSt4
    dyn4 H4 R4 A2 F2 Δcur k m4} {io : Bool} {bodyE btE : LkExpr} {uBodyE : LkLevel}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hm4Ok : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
      H4 R4 A2 F2 Δcur k m4)
    (hCp3 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δcur)
    (hCp4 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt4 Δcur)
    (hFvBody : ∀ id, v2LkExprHasFVar id bodyE → Δcur.lookupFVar id ≠ none)
    (hIo1Body : io = true → v2Sort7OrBareSort lps v bodyE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δcur bodyE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            Δcur bodyE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δcur.toVCtx e' T) ∨
        ∃ uE u', bodyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'))
    (hRelBt : v2SemInferRel bud env cfg.lkenv lps v fvSt3 io bodyE btE)
    (hSortRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt4 btE (.sort uBodyE)) :
    (∃ uB', lkLevelToVLevel lps uBodyE = some uB') ∧
    (∀ id, v2LkExprHasFVar id btE → fvSt4 id ≠ none) := by
  have ⟨hwfC, _⟩ := ipi_wf_parts hm4Ok
  refine ⟨?_, fun id hid => ?_⟩
  · cases io
    · obtain ⟨b', htrB, _⟩ := (hRelBt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvBody
      obtain ⟨_, bt', uBt, htrBt, hcbBt, _, _, _, hBtS⟩ :=
        (hRelBt.2.2.2.2.2.1 rfl).2.2.2 Δcur b' hwfC (fun _ => hCp3) htrB
      obtain ⟨s', htrS, _, _⟩ :=
        hSortRel.2.2.2.2.2.2 Δcur bt' (.sort uBt) hwfC (fun _ => hCp4) htrBt hcbBt hBtS
      cases htrS with | @sort _ _ uB' huB' => exact ⟨uB', huB'⟩
    · obtain ⟨_, hT1⟩ := hIo1Body rfl
      rcases hT1 with ⟨b', Tb, htrB, hcbB, hTb⟩ | ⟨uE, u', hEqS, hu'⟩
      · obtain ⟨bt', r2, htrBt, hcbBt, hveqv, _, hGood⟩ :=
          hRelBt.2.2.2.2.2.2 rfl Δcur b' Tb hwfC (fun _ => hCp3) htrB hcbB hTb
        by_cases hbtS : ∃ u1, btE = .sort u1
        · obtain ⟨u1, hEqS1⟩ := hbtS
          have hEqU := hSortRel.2.2.2.1 u1 hEqS1; injection hEqU with hEqU'
          rw [hEqS1] at htrBt
          cases htrBt with | @sort _ _ u1' hu1' => exact ⟨u1', hEqU'.symm ▸ hu1'⟩
        · obtain ⟨uBt, _, hr2S⟩ := hGood fun u1 h => hbtS ⟨u1, h⟩
          have hbtWf := ipi_exit_bt_levelWF hm4Ok hCp4 hRelBt.2.1 hRelBt.1 htrBt
          have hdeq := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
            (v2Ipi_vExprLevelEquiv_symm hveqv) hbtWf hr2S
          obtain ⟨s', htrS, _, _⟩ :=
            hSortRel.2.2.2.2.2.2 Δcur bt' (.sort uBt) hwfC (fun _ => hCp4) htrBt hcbBt
              (.trans (.symm hdeq) hdeq)
          cases htrS with | @sort _ _ uB' huB' => exact ⟨uB', huB'⟩
      · have hbtS := hRelBt.2.2.2.2.1 rfl uE hEqS
        have hEqU := hSortRel.2.2.2.1 (.succ uE) hbtS; injection hEqU with hEqU'
        exact ⟨.succ u', by rw [hEqU']; simp [lkLevelToVLevel, hu']⟩
  · have htrEx : ∃ bt', TrExprS env cfg.lkenv lps Δcur btE bt' := by
      cases io
      · obtain ⟨b', htrB, _⟩ := (hRelBt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvBody
        obtain ⟨_, bt', _, htrBt, _, _, _, _, _⟩ :=
          (hRelBt.2.2.2.2.2.1 rfl).2.2.2 Δcur b' hwfC (fun _ => hCp3) htrB
        exact ⟨bt', htrBt⟩
      · obtain ⟨_, hT1⟩ := hIo1Body rfl
        rcases hT1 with ⟨b', Tb, htrB, hcbB, hTb⟩ | ⟨uE, _, hEqS, _⟩
        · obtain ⟨bt', _, htrBt, _, _, _, _⟩ :=
            hRelBt.2.2.2.2.2.2 rfl Δcur b' Tb hwfC (fun _ => hCp3) htrB hcbB hTb
          exact ⟨bt', htrBt⟩
        · rw [hRelBt.2.2.2.2.1 rfl uE hEqS] at hid; cases hid
    obtain ⟨bt', htrBt⟩ := htrEx
    exact v2Tc4_lookupFVar_in_store hm4Ok id (v2TrExprS_hasFVar_lookup hRelBt.1 htrBt id hid)

public theorem v2Ipi_exit_branch {ro : RoState} {Ψ : CodeSpecEnv}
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
      Q (ok, r, err, ()) m')
    {curE : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo × LkLevel)}
    {bsV : List (LkName × VLocalDecl)}
    {fPtrs uPtrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {A1 A2 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F1 F2 : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capBF : Nat} {ud usz uc : BitVec 64} {capBU : Nat}
    (hVlen : bsV.length = bs.length)
    (hFlen : fPtrs.length = bs.length) (hUlen : uPtrs.length = bs.length)
    (hLoop : bs ≠ [] ∧ e0E = v2IpiRebuild bs curE ∧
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
      (∀ id d, fvStL id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      MsStep cfg.R_env R0 H0 HL ∧
      MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 HL ∧
      dynL.lpP = dyn0.lpP ∧ dynL.recD = dyn0.recD ∧ dynL.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvStL ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
        HL (rcAddList (rcAddList (rcAdd1 R0 dyn0.head) fPtrs) uPtrs) A2 F2
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL ∧
      v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ∧
      LiveExprIn HL e curE ∧ curE.structLooseBVarRange ≤ bs.length ∧
      tcNoLitProjMData curE = true ∧ v2Sort7Type lps v curE ∧
      (io = false → v2Sort6Bound lps v curE ∧ dynL.lpP ≠ 0#64 ∧
        LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE) ∧
      (io = true → ∃ (cur' : VExpr) (uC : VLevel), uC.eval v ≤ 8 ∧
        TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' (.sort uC))) :
    let clean (u1 s1 f1 sf1 : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (cfg.rt, u1, s1, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (cfg.rt, f1, sf1, ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
            dyn0.head dyn0.numIdx (fun m'' => Q res m''))) m'
    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_expr_instantiate_rev" t4 i64
      (cfg.rt, e, fs, fd, ()) (fun bRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc bRaw
          (fun ec => clean ud usz fd fs (false, 0#64, ec, ())) (fun body =>
            cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lean__tc_infer_type_core" t3b tExpE
              (cfg.rt, cfg.tc, body, io, ()) (fun (okBt, bt, errBt, ()) m2 =>
                if okBt = false then
                  cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                    (clean ud usz fd fs (false, 0#64, errBt, ())) m2
                else inferEnsureSortCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                  cfg.rt cfg.tc bt body
                  (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bt
                    (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                      (clean ud usz fd fs (false, 0#64, ec, ()))))
                  (fun s => cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) s 0#32 (fun sl =>
                    cInc (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) sl (fun m3 =>
                      let cleanTail (rl : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
                        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rl
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt s
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt bt
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt body
                                (clean ud usz fd fs res)))) m'
                      ∃ kI : Nat,
                        leanTcInferPiImaxLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                        cfg.rt cfg.tc cfg.st ud
                        (fun rLvl => cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                          "lk_expr_mk_sort" t2 i64 (cfg.rt, rLvl, ()) (fun resRaw =>
                            mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc resRaw
                              (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
                              (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
                        (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ()))
                        kI fs sl m3))) m2))) mL := by
  intro clean
  rcases hLoop with ⟨hBsNe, hReb, hVfst, hNd, hFresh, hNotΔ0, hDomInst, hDomBvr, hStore, hDomRels,
    htokF, htokU, hFPtrs, hUPtrs, hLe0, hDisj0, hSt0L, hSt1L, hLpL, hRecL, hMaxL, hFvL,
    hmL, hCpL, heL, hBvrC, hNoC, hS7C, hIo0C, hIo1C⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList (rcAddList R_base fPtrs) uPtrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := fids.map LkExpr.fvar
  let uEs := bs.map fun x => x.2.2.2.2.2
  have hfvsEq : fvs = bs.map fun x => LkExpr.fvar x.1 := by
    simp [fvs, fids, List.map_map, Function.comp_def]
  have hBvrFvs : LkExprListLiveBvr HL fvs fPtrs :=
    v2_liveBvr_of_fvars (by simp [fids, hFlen]) fun j hj => by simpa [fids] using (hFPtrs j hj).1
  have hCleanErr : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R_cur A2 F2 Δcur k m' →
      clean ud usz fd fs (false, 0#64, ec, ()) m' :=
    fun {fvSt' dyn' H' m' ec} hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm' =>
      v2Ipi_clean (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htokF htokU
        (fun _ => Nat.le_refl _) hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
        fun H4 m4 _ hst hfv hm4 => hQ false 0#64 ec _ _ H4 m4 hst hfv hm4 fun h => by cases h
  -- Swap `htokF`/`htokU` so `htokF` is outer for `v2Sem_instRev_objVec_ok`, then swap back!
  obtain ⟨A1', F1', F2', htokU', htokF', hF2To, hF2From⟩ := v2Ipi_objVecTok_swap htokF htokU
  have hmLSwap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      HL (rcAddList (rcAddList R_base uPtrs) fPtrs) A2 F2' Δcur k mL := by
    rw [rcAddList_comm]; exact v2Ipi_inv_mapF hF2To hmL
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
    hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hmLSwap)
    (v2Sem_instRev_objVec_ok htokF' hmLSwap extMono extFramed hM0 heL hBvrFvs
      fun bRaw H2 m2 hst2 hm2 hbL hD2 => ?_)
  dsimp only
  have hm2' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      H2 (if bRaw = 0#64 then R_cur else rcAdd1 R_cur bRaw) A2 F2 Δcur k m2 := by
    have h := v2Ipi_inv_mapF hF2From (hm2 hD2)
    by_cases hb0 : bRaw = 0#64
    · rw [ite_eq_left hb0] at h ⊢; rwa [rcAddList_comm R_base uPtrs fPtrs] at h
    · rw [ite_eq_right hb0] at h ⊢; rwa [rcAddList_comm R_base uPtrs fPtrs] at h
  have hst2C : MsStep cfg.R_env R_cur HL H2 := by
    dsimp only [R_cur]; rw [rcAddList_comm]; exact hst2
  have hst02 : MsStep cfg.R_env R0 H0 H2 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hSt0L
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_list hst2C)))
  have hst12 : MsStep cfg.R_env R_base H1 H2 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hSt1L
      (msStep_drop_list (msStep_drop_list hst2C))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2'
    (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
      hCleanErr hLe0 hDisj0
        (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst02 (msStep_of_heapExt hext3))
        (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst12 (msStep_of_heapExt hext3))
        (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
        hFvL hm3)
    (fun hbNe hm2Ok => ?_)
  have hbL2 := hbL hbNe
  let bodyE := curE.instantiatePure 0 fvs true
  obtain ⟨hlcBody, hNoBody, hFvBody, hIo0Body, hIo1Body⟩ :=
    ipi_exit_body_meta hVlen hReb hVfst hNd hFresh hFvIn0 hBvrC hNoC hS7C hIo0C hIo1C
  have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
    (ih.1 hk hm2Ok hFvL hCpL hbL2 reach_add1_root hlcBody hNoBody hIo0Body hIo1Body
      fun okBt bt errBt fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokBt => ?_)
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
    msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst02
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst3.2.2.1))))
  have hst13 : MsStep cfg.R_env R_base H1 H3 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst12
      (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst3.2.2.1)))
  have hLp3 : dyn3.lpP = dyn0.lpP := hst3.2.2.2.2.2.1.trans hLpL
  have hRec3 : dyn3.recD = dyn0.recD := hst3.2.2.2.2.2.2.1.trans hRecL
  have hMax3 : dyn3.maxRecD = dyn0.maxRecD := hst3.2.2.2.2.2.2.2.trans hMaxL
  cases okBt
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
    obtain ⟨_, _, _, btE, hbtL, hRelBt⟩ := hokBt rfl
    have hbL3 := liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2 _) reach_add1_root hbL2
    have hRb3 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R_cur bRaw) bt) H3 bRaw :=
      reach_weaken_add1 reach_add1_root
    have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCpL
    have hBtGood := ipi_exit_bt_good G hmE hConst hm3 hCp3 hFvBody hIo1Body hRelBt
    dsimp only [inferEnsureSortCall, cCall1]
    have hEsMem : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 4 0) ?_ hEsMem
      (v2Rank_lkEnsureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
        extMono extFramed ih hk hm3 hFv3 hCp3 hRelBt.2.2.1.1 hbtL reach_add1_root
        (liveExprIn_liveObjAtH hbL3) (Or.inr hRb3) hRelBt.2.1 hRelBt.1 hBtGood
        fun rawS fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hs => ?_)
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
    have hst04 : MsStep cfg.R_env R0 H0 H4 :=
      msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst03
        (msStep_drop_add1 (msStep_drop_list (msStep_drop_list
          (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1)))))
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
          (v2Sem_dec_ok (extInv := extInv) hm6' extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
        have hst47 : MsStep cfg.R_env R_base H4 H7 :=
          msStep_trans (v2Sem_to_noDangling hm4)
            (fun q hq => ipi_live_full hm4 q
              (by split
                  · exact ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq)))
                  · exact ipi_supp_add1 (ipi_supp_add1
                      (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq))))))
            (msStep_drop_list (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst5))))
            (msStep_trans (v2Sem_to_noDangling hm5)
              (fun q hq => ipi_live_full hm5 q
                (ipi_supp_add1 (ipi_supp_add1 (ipi_supp_list (ipi_supp_list hq)))))
              (msStep_drop_list (msStep_drop_list (msStep_drop_add1 hst6)))
              (msStep_drop_list (msStep_drop_list hst7)))
        exact hCleanErr hLe04 hDisj04
          (msStep_trans (v2Sem_to_noDangling hm0) (ipi_live_full hm0) hst04
            (msStep_drop_add1 hst47))
          (msStep_trans (v2Sem_to_noDangling hm1) (ipi_live_full hm1) hst14 hst47)
          (hdy5.2.2.2.1.trans hLp4) (hdy5.2.2.2.2.1.trans hRec4) (hdy5.2.2.2.2.2.1.trans hMax4)
          hFv4 (hm7 hD7))
      (fun hsNe hm4Ok => ?_)
    obtain ⟨uBodyE, hsL4, hSortRel⟩ := hs hsNe
    have hdbBody : uBodyE.DepthBounded := by obtain ⟨_, _, _, hdb⟩ := hsL4; exact hdb
    have hCp4 := v2CtxCompatCastB_of_callStep hst4 hCp3
    obtain ⟨⟨uB', huB'⟩, hFvBt4⟩ :=
      ipi_exit_after_sort_meta G hmE hConst hm4Ok hCp3 hCp4 hFvBody hIo1Body hRelBt hSortRel
    have hstL4 : MsStep cfg.R_env R_cur HL H4 :=
      msStep_trans (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hst2C
        (msStep_trans (v2Sem_to_noDangling hm2Ok)
          (fun q hq => ipi_live_full hm2Ok q (ipi_supp_add1 hq))
          (msStep_drop_add1 hst3.2.2.1) (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1)))
    exact ipi_exit_imax (extInv := extInv) G hmE hConst hvPos hcl hLkNi hClean extMono extFramed
      hm0 hm1 hSave hNoE0 hFvIn0 hQ hBsNe hReb hNd hFresh hNotΔ0 hDomInst hDomBvr hStore hDomRels
      htokF hFlen htokU hUlen hUPtrs (v2Sem_to_noDangling hmL) (ipi_live_full hmL) hBvrC
      (fun id d h => hst4.1 id d (hst3.1 id d h)) hLe04 hDisj04 hstL4 hst04 hst14
      hLp4 hRec4 hMax4 hFv4 hm4Ok hsL4 hdbBody huB' hFvBt4
      (by rw [← hfvsEq]; exact v2SemInferRel_mono_fvSt hst4.1 hRelBt) hSortRel

#assert_std3 v2Ipi_clean
#assert_std3 v2Ipi_exit_branch

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiExit
