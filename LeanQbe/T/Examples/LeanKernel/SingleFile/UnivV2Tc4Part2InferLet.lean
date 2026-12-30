/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetExit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLet

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.Engine TypeChecker.EngineProofs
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
open UnivV2Tc4Part2InferLetMeta
open UnivV2Tc4Part2InferLetExit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLet leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_ctorGet :
    Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_instRev :
    Extern.mk "lk_expr_instantiate_rev" t4 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_mkLdeclFresh :
    Extern.mk "lk_lctx_mk_ldecl_fresh" inferT6 [i64] ∈ lkTcFullRecMod.externs := by mext

private abbrev LetBItem := LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool

private theorem ilet_lookupFVar_mem (fid : LkName) :
    ∀ (es : List (Option LkName × VLocalDecl)),
      vLCtxLookupFVar es fid ≠ none → ∃ d, (some fid, d) ∈ es
  | [], h => False.elim (h rfl)
  | (none, d0) :: rest, h => by
      cases d0 with
      | vlam _ =>
        cases h2 : vLCtxLookupFVar rest fid with
        | none => simp [vLCtxLookupFVar, h2] at h
        | some _ =>
          obtain ⟨d, hd⟩ := ilet_lookupFVar_mem fid rest (by rw [h2]; simp)
          exact ⟨d, List.mem_cons_of_mem _ hd⟩
      | vlet _ _ =>
        simp only [vLCtxLookupFVar] at h
        obtain ⟨d, hd⟩ := ilet_lookupFVar_mem fid rest h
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
            obtain ⟨d, hd⟩ := ilet_lookupFVar_mem fid rest (by rw [h2]; simp)
            exact ⟨d, List.mem_cons_of_mem _ hd⟩
        | vlet _ _ =>
          simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨d, hd⟩ := ilet_lookupFVar_mem fid rest h
          exact ⟨d, List.mem_cons_of_mem _ hd⟩

private theorem ilet_tag_letE_eq8 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e ln ty val b nd m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e (.letE ln ty val b nd)) (hQ : Q (8#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_obj_tag" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.tag_has
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
  have hinv := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz) hSub.1
  have heS := UnivMpzBoundLeReach.liveExprIn_mask_iff.mp (hH ▸ he)
  exact UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv heS hQ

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

private theorem ilet_liveName_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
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
    SfCtxCompatCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcp, _⟩
  exact ⟨hwfC, hcp⟩

/-! ## 2. `leanTcInferLetLoop` & `v2Rank_inferLet` (`kBudget 0 k 5 0`) -/

private def iletDepth : LkExpr → Nat
  | .letE _ _ _ b _ => iletDepth b + 1
  | _ => 1

private abbrev IletClean (ro : RoState) (Ψ : CodeSpecEnv) (Γext : Env) : Prop :=
  ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
    e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
    ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
      sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
        (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
      Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False)

private abbrev IletAccel (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (Γext : Env) : Prop :=
  ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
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
    Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False)

private abbrev IletUnfold (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (Γext : Env) : Prop :=
  ∀ {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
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
    Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False)

private abbrev IletMkPi (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (Γext : Env) : Prop :=
  ∀ {fvSt1 : SfFVarStore} {dyn1 : SfTcDyn} {H1 : LkHeapMap} {R1 : BitVec 64 → Nat}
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
      (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False)

private abbrev IletExtMono
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop) :
    Prop :=
  ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
    extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0

private abbrev IletExtFramed
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop) :
    Prop :=
  ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
    extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0)

private abbrev IletSaveFn (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (fvSt0 : SfFVarStore) (dyn0 : SfTcDyn)
    (H1 : LkHeapMap) (A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap) (F0 : Mem 64 → Prop)
    (Δ0 : VLCtx) : Prop :=
  ∀ {fvSt' : SfFVarStore} {dyn' : SfTcDyn} {H' : LkHeapMap}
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
          H' (rcAdd1 R' dyn'.head) A0 F0 Δ0 k' m''

private abbrev IletQFn (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (fvSt0 : SfFVarStore) (dyn0 : SfTcDyn)
    (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (F0 : Mem 64 → Prop) (Δ0 : VLCtx) (k : Nat) (io : Bool) (e0E : LkExpr)
    (Q : Post tExpE) : Prop :=
  ∀ ok r err fvSt' dyn' H' m',
    v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R0 H0 H' →
    v2FvStSort7 lps v fvSt' →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 Δ0 k m' →
    (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
      v2SemInferRel bud env cfg.lkenv lps v fvSt' io e0E tyE) →
    Q (ok, r, err, ()) m'

private abbrev IletLoopSpec (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (Γext : Env) (fvSt0 : SfFVarStore) (dyn0 : SfTcDyn)
    (H0 H1 : LkHeapMap) (R0 : BitVec 64 → Nat) (A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (F0 : Mem 64 → Prop) (Δ0 : VLCtx) (k : Nat) (io : Bool) (e0E : LkExpr) (Q : Post tExpE)
    (curE : LkExpr) (n : Nat) : Prop :=
  ∀ {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat},
    e0E = v2IletRebuild bs curE →
    ∀ (hVlen : bsV.length = bs.length),
    (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) →
    (bs.map Prod.fst).Nodup → (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) →
    (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) →
    (∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0
        ((bs.map fun x => LkExpr.fvar x.1).take j) true) →
    (∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 = bs[j].2.2.2.2.1.instantiatePure 0
        ((bs.map fun x => LkExpr.fvar x.1).take j) true) →
    (∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j) →
    (∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true) →
    (∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1) →
    (∀ b ∈ bs, fvStL b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1)) →
    (io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvStL ttE (.sort uE) ∧
        v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env cfg.lkenv lps v fvStL vtE bs[j].2.2.2.1) →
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
    v2Sort7Type lps v curE →
    (io = false → v2Sort6Bound lps v curE ∧ dynL.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v curE) →
    (io = true →
      (∃ cur' Tcur,
        TrExprS env cfg.lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ curE cur' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries)) cur' Tcur) ∨
      ∃ uE u', curE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    leanTcInferLetLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
      cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q n e fd fs fc mL

private abbrev IletAfterPrev (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (fvSt0 : SfFVarStore) (dyn0 : SfTcDyn)
    (R0 : BitVec 64 → Nat) (A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap) (F0 : Mem 64 → Prop)
    (Δ0 : VLCtx) (k : Nat) (io : Bool) (e0E : LkExpr)
    (ln : LkName) (tyRaw valRaw bodyRaw : LkExpr) (nd : Bool)
    (bs : List LetBItem) (bsV : List (LkName × VLocalDecl))
    (ptrs : List (BitVec 64)) (fvStL : SfFVarStore) (dynL : SfTcDyn) (HL : LkHeapMap)
    (AL : LeanQbe.T.Std.Alloc.Spec.AllocMap) (FL : Mem 64 → Prop) (mL : Mem 64)
    (e fd fs fc : BitVec 64) (capB : Nat)
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length) : Prop :=
  e0E = v2IletRebuild bs (.letE ln tyRaw valRaw bodyRaw nd) ∧
  (∀ (j : Nat) (hj : j < bs.length), (bsV[j]'(hVlen.symm ▸ hj)).1 = bs[j].1) ∧
  (bs.map Prod.fst).Nodup ∧ (∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 e0E) ∧
  (∀ b ∈ bs, Δ0.lookupFVar b.1 = none) ∧
  (∀ (j : Nat) (hj : j < bs.length),
    bs[j].2.2.2.1 =
      bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true) ∧
  (∀ (j : Nat) (hj : j < bs.length),
    bs[j].2.2.2.2.2.1 = bs[j].2.2.2.2.1.instantiatePure 0
      ((bs.map fun x => LkExpr.fvar x.1).take j) true) ∧
  (∀ (j : Nat) (hj : j < bs.length),
    bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j) ∧
  (∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true) ∧
  (∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1) ∧
  (∀ b ∈ bs, fvStL b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1)) ∧
  (io = false → ∀ (j : Nat) (hj : j < bs.length),
    ∃ ttE uE vtE,
      v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.1 ttE ∧
      v2SemWhnfRel bud env cfg.lkenv lps v fvStL ttE (.sort uE) ∧
      v2SemInferRel bud env cfg.lkenv lps v fvStL false bs[j].2.2.2.2.2.1 vtE ∧
      v2SemDefEqRel bud env cfg.lkenv lps v fvStL vtE bs[j].2.2.2.1) ∧
  ObjVecTok A0 F0 fd fs fc capB ptrs AL FL ∧
  (∀ (j : Nat) (hj : j < ptrs.length),
    LiveExprIn HL ptrs[j] (.fvar (bs[j]'(hPlen ▸ hj)).1) ∧
    RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL ptrs[j]) ∧
  SfFVarStore.Le fvSt0 fvStL ∧
  v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
    HL (rcAddList (rcAdd1 R0 dyn0.head) ptrs) AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k mL ∧
  LiveExprIn HL e (.letE ln tyRaw valRaw bodyRaw nd) ∧
  RcReachMs cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL e ∧
  tyRaw.structLooseBVarRange ≤ bs.length ∧
  valRaw.structLooseBVarRange ≤ bs.length ∧
  bodyRaw.structLooseBVarRange - 1 ≤ bs.length ∧
  tcNoLitProjMData (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) = true ∧
  tcNoLitProjMData (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) = true ∧
  tcNoLitProjMData bodyRaw = true ∧
  lkExprLC (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  lkExprLC (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  v2Sort7Type lps v (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  v2Sort6Bound lps v (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  v2Sort7Type lps v bodyRaw ∧
  (io = false → v2Sort6Bound lps v bodyRaw ∧ dyn0.lpP ≠ 0#64 ∧
    LkExprLevelsBound (fun u => u ≤ 8) bud env lps v bodyRaw)

private abbrev IletAfterStep (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (fvSt0 : SfFVarStore) (dyn0 : SfTcDyn)
    (H0 H1 : LkHeapMap) (R0 : BitVec 64 → Nat) (Δ0 : VLCtx) (k : Nat) (io : Bool)
    (ln : LkName) (tyRaw valRaw bodyRaw : LkExpr)
    (bs : List LetBItem) (bsV : List (LkName × VLocalDecl))
    (ptrs : List (BitVec 64)) (fvStL : SfFVarStore) (HL : LkHeapMap)
    (AL : LeanQbe.T.Std.Alloc.Spec.AllocMap) (FL : Mem 64 → Prop)
    (fvSt4 : SfFVarStore) (dyn4 : SfTcDyn) (H4 : LkHeapMap) (m4 : Mem 64)
    (tyP valP : BitVec 64) (ty' val' : VExpr) (uT : VLevel) : Prop :=
  SfFVarStore.Le fvStL fvSt4 ∧
  (∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
  MsStep cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL H4 ∧
  MsStep cfg.R_env R0 H0 H4 ∧
  MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H4 ∧
  dyn4.lpP = dyn0.lpP ∧ dyn4.recD = dyn0.recD ∧ dyn4.maxRecD = dyn0.maxRecD ∧
  v2FvStSort7 lps v fvSt4 ∧
  v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
    H4 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) tyP) valP) AL FL
    ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m4 ∧
  v2CtxCompatCastB bud env cfg.lkenv lps v fvSt4 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ∧
  LiveExprIn H4 tyP (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  LiveExprIn H4 valP (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ∧
  TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ty' ∧
  TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
    ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ty' ∧
  TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) val' ∧
  TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
    ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
    (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) val' ∧
  uT.eval v ≤ 8 ∧
  HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
    (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx ty' (.sort uT) ∧
  HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
    (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx val' ty' ∧
  (io = false → ∃ ttE uE vtE,
    v2SemInferRel bud env cfg.lkenv lps v fvSt4 false
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ttE ∧
    v2SemWhnfRel bud env cfg.lkenv lps v fvSt4 ttE (.sort uE) ∧
    v2SemInferRel bud env cfg.lkenv lps v fvSt4 false
      (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) vtE ∧
    v2SemDefEqRel bud env cfg.lkenv lps v fvSt4 vtE
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)) ∧
  (io = true →
    (∃ body' Tcur,
      TrExprS env cfg.lkenv lps
        ⟨vLCtxAnonOfBinders (bsV ++ [(ln, .vlet ty' val')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV ++ [(ln, .vlet ty' val')]) ++ Δ0.entries⟩ bodyRaw body' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (vLCtxToVCtx (vLCtxAnonOfBinders (bsV ++ [(ln, .vlet ty' val')]) ++ Δ0.entries))
        body' Tcur) ∨
    ∃ uE u', bodyRaw = .sort uE ∧ lkLevelToVLevel lps uE = some u')

private theorem ilet_afterChk_finish {ro : RoState}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    {ln : LkName} {tyRaw valRaw bodyRaw : LkExpr} {nd : Bool}
    {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat}
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length)
    (hPrev : IletAfterPrev ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 R0 A0 F0 Δ0 k io
      e0E ln tyRaw valRaw bodyRaw nd bs bsV ptrs fvStL dynL HL AL FL mL e fd fs fc capB hVlen hPlen)
    {fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {H4 : LkHeapMap} {m4 : Mem 64}
    {tyP valP : BitVec 64} {ty' val' : VExpr} {uT : VLevel}
    (hStep : IletAfterStep ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 H1 R0 Δ0 k io
      ln tyRaw valRaw bodyRaw bs bsV ptrs fvStL HL AL FL fvSt4 dyn4 H4 m4 tyP valP ty' val' uT)
    (ihBody : IletLoopSpec ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fvSt0 dyn0 H0 H1 R0 A0
      F0 Δ0 k io e0E Q bodyRaw (iletDepth bodyRaw))
    {fid : LkName} {fvRaw eb d'P c' : BitVec 64} {capB' : Nat}
    {dyn5 : SfTcDyn} {H5 H6 H7 : LkHeapMap}
    {A' : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F' : Mem 64 → Prop} {m6 m7 : Mem 64}
    (hfidNone : fvSt4 fid = none)
    (hfidNotΔ : ∀ d, (some fid, d) ∉ (vLCtxOfBinders bsV ++ Δ0.entries))
    (hfidNotΔ0 : Δ0.lookupFVar fid = none)
    (hfvL5 : LiveExprIn H5 fvRaw (.fvar fid))
    (hLp5 : dyn5.lpP = dyn4.lpP) (hRec5 : dyn5.recD = dyn4.recD)
    (hMax5 : dyn5.maxRecD = dyn4.maxRecD)
    (htok' : ObjVecTok A0 F0 d'P (fs + 1#64) c' capB' (ptrs ++ [fvRaw]) A' F')
    (hst5 : MsStep cfg.R_env
      (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) tyP) valP) H4 H5)
    (hst05 : MsStep cfg.R_env R0 H0 H5) (hst15 : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H5)
    (hst6 : MsStep cfg.R_env (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) (ptrs ++ [fvRaw])) tyP) H5 H6)
    (hst7 : MsStep cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) (ptrs ++ [fvRaw])) H6 H7)
    (hRebP : ∀ p, RcReachMs cfg.R_env p H5 e → RcReachMs cfg.R_env p H5 eb)
    (hebL5 : LiveExprIn H5 eb bodyRaw)
    (hm6Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0
      (fun id => if id = fid then
        some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
          (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id) dyn5
      H5 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) (ptrs ++ [fvRaw])) tyP) valP) A' F'
      ((⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).pushLet (some fid) ty' val') k m6)
    (hm7' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0
      (fun id => if id = fid then
        some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
          (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id) dyn5
      H7 (rcAddList (rcAdd1 R0 dyn0.head) (ptrs ++ [fvRaw])) A' F'
      ((⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).pushLet (some fid) ty' val') k m7)
    (hLe45 : SfFVarStore.Le fvSt4 (fun id => if id = fid then
      some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
        (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id))
    (hLe05 : SfFVarStore.Le fvSt0 (fun id => if id = fid then
      some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
        (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id))
    (hDisj05 : ∀ id d, (if id = fid then
      some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
        (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id) = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hFv5 : v2FvStSort7 lps v (fun id => if id = fid then
      some (.ldecl (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true)
        (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
      else fvSt4 id)) :
    leanTcInferLetLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
      cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (iletDepth bodyRaw)
      eb d'P (fs + 1#64) c' m7 := by
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
    hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrTy, hBvrVal, hBvrBody,
    hNoTy, hNoVal, hNoBody, hlcTy, hlcVal, hS7Ty, hS6Val, hS7Body, hIo0Body⟩
  rcases hStep with ⟨hleL4, hDisj04, hstL4, hst04, hst14, hLp4, hRec4, hMax4, hFv4, hm4, hCp4,
    htyL4, hvalL4, htrT4, hcbT4, htrV4, hcbV4, huTLe, htySort, hvalT, hDomRel4, hBodyIo1⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let tyInst := tyRaw.instantiatePure 0 fvs true
  let valInst := valRaw.instantiatePure 0 fvs true
  let fvSt5 : SfFVarStore := fun id => if id = fid then some (.ldecl tyInst valInst) else fvSt4 id
  let bsNext : List LetBItem := bs ++ [(fid, ln, tyRaw, tyInst, valRaw, valInst, nd)]
  let bsVNext : List (LkName × VLocalDecl) := bsV ++ [(fid, .vlet ty' val')]
  have hΔNext : (⟨vLCtxOfBinders bsVNext ++ Δ0.entries⟩ : VLCtx) =
      Δcur.pushLet (some fid) ty' val' := by
    simp [Δcur, bsVNext, VLCtx.pushLet, vLCtxOfBinders, List.reverse_append]
  have hfidNotInBs : fid ∉ fids := fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have h1 := hleL4 _ _ (hStore b hb); rw [hfidNone] at h1; cases h1
  have hfidNotE0 : ¬ v2LkExprHasFVar fid e0E := fun hf => absurd hfidNotΔ0 (hFvIn0 fid hf)
  have hst57 : MsStep cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H5 H7 :=
    msStep_trans (v2Sem_to_noDangling hm6Swap)
      (fun q hq => ilet_live_full hm6Swap q (ilet_supp_add1 (ilet_supp_add1 hq)))
      (msStep_drop_add1 hst6) hst7
  have hstL7 : MsStep cfg.R_env R_cur HL H7 :=
    msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL4
      (msStep_trans (v2Sem_to_noDangling hm4)
        (fun q hq => ilet_live_full hm4 q (ilet_supp_add1 (ilet_supp_add1 hq)))
        (msStep_drop_add1 (msStep_drop_add1 hst5))
        (by simpa [rcAddList_snoc] using
          msStep_drop_add1 (rcAddList_snoc R_base ptrs fvRaw ▸ hst57)))
  have hPtrsNext : ∀ (j : Nat) (hj : j < (ptrs ++ [fvRaw]).length),
      LiveExprIn H7 ((ptrs ++ [fvRaw])[j]'hj)
        (.fvar (bsNext[j]'(by simp [bsNext, hPlen] at hj ⊢; omega)).1) ∧
      RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H7 ((ptrs ++ [fvRaw])[j]'hj) := by
    intro j hj; by_cases hjP : j < ptrs.length
    · have hgl : (ptrs ++ [fvRaw])[j]'hj = ptrs[j]'hjP := List.getElem_append_left hjP
      have hgb : (bsNext[j]'(by simp [bsNext, hPlen] at hj ⊢; omega)).1 =
          (bs[j]'(by omega)).1 := by
        simp [bsNext, List.getElem_append_left (by omega : j < bs.length)]
      rw [hgl, hgb]
      have hpL := hPtrs j hjP
      have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)
      refine ⟨liveExprIn_mono_on hstL7 (heapClosed_reach HL _) hpL.2 hpL.1, ?_⟩
      rw [← rcAddList_snoc]
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
        hstL7 (fun _ h => TwoZoneReach.root h) _ hpL.2)
    · have hjEq : j = ptrs.length := by simp at hj; omega
      subst hjEq
      have hgl : (ptrs ++ [fvRaw])[ptrs.length]'hj = fvRaw := by simp
      have hgb : (bsNext[ptrs.length]'(by simp [bsNext, hPlen])).1 = fid := by simp [bsNext, hPlen]
      rw [hgl, hgb]
      have hfvR : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H5 fvRaw := by
        rw [← rcAddList_snoc]; exact reach_add1_root
      have hfp5 := liveFootprint_reach (v2Sem_to_noDangling hm6Swap)
        (fun q hq => ilet_live_full hm6Swap q (ilet_supp_add1 (ilet_supp_add1 hq)))
      exact ⟨liveExprIn_mono_on hst57 (heapClosed_reach H5 _) hfvR hfvL5,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp5.2, hfp5.1⟩
          hst57 (fun _ h => TwoZoneReach.root h) _ hfvR⟩
  have hRebNext : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H5 eb := by
    have hfp4 := liveFootprint_reach (v2Sem_to_noDangling hm4)
      (fun q hq => ilet_live_full hm4 q (ilet_supp_add1 (ilet_supp_add1 hq)))
    have hRe5' : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H5 e := by
      rw [← rcAddList_snoc]
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp4.2, hfp4.1⟩
        (msStep_drop_add1 (msStep_drop_add1 hst5)) (fun _ h => TwoZoneReach.root h) _
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
          ⟨(liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)).2,
           (liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)).1⟩
          hstL4 (fun _ h => TwoZoneReach.root h) _ hReL))
    exact hRebP _ hRe5'
  have hebL7 := liveExprIn_mono_on hst57 (heapClosed_reach H5 _) hRebNext hebL5
  have hReb7 : RcReachMs cfg.R_env (rcAddList R_base (ptrs ++ [fvRaw])) H7 eb := by
    have hfp5 := liveFootprint_reach (v2Sem_to_noDangling hm6Swap)
      (fun q hq => ilet_live_full hm6Swap q (ilet_supp_add1 (ilet_supp_add1 hq)))
    exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp5.2, hfp5.1⟩
      hst57 (fun _ h => TwoZoneReach.root h) _ hRebNext
  have hCp5Cur : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt5 Δcur := by
    have hFrΔcur : ∀ id, Δcur.lookupFVar id ≠ none → id ≠ fid := fun id hlu hEq => by
      subst hEq
      obtain ⟨d, hd⟩ := ilet_lookupFVar_mem id Δcur.entries hlu
      exact hfidNotΔ d hd
    exact ⟨fun id d e' hd hlu => hCp4.1 id d e' (by
        dsimp only [fvSt5] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu,
      fun id d e' hd hlu => hCp4.2 id d e' (by
        dsimp only [fvSt5] at hd
        rw [ite_eq_right (hFrΔcur id (by rw [hlu]; simp))] at hd; exact hd) hlu⟩
  have hCp5Next :
      v2CtxCompatCastB bud env cfg.lkenv lps v fvSt5 (Δcur.pushLet (some fid) ty' val') :=
    v2CtxCompatCastB_pushLet_ldecl hLkNi hCp5Cur (by simp [fvSt5, tyInst, valInst, fvs])
      hlcTy hlcVal
      (fun entry hmem hEq => hfidNotΔ entry.2
        (by rcases entry with ⟨o, d0⟩; dsimp only at hEq; subst hEq; exact hmem))
      htrT4 htrV4 hcbT4 hcbV4 huTLe htySort hvalT
  refine ihBody (bs := bsNext) (bsV := bsVNext) (ptrs := ptrs ++ [fvRaw])
    (by rw [v2IletRebuild_snoc]; exact hReb) (by simp [bsNext, bsVNext, hVlen])
    (fun j hj => by
      by_cases hjB : j < bs.length
      · simp [bsNext, bsVNext, List.getElem_append_left hjB,
          List.getElem_append_left (by omega : j < bsV.length), hVfst j hjB]
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simp [bsNext, bsVNext, hVlen])
    (by
      rw [show bsNext.map Prod.fst = fids ++ [fid] by simp [bsNext, fids]]
      exact List.nodup_append.mpr ⟨hNd, by simp,
        fun x hx y hy hEq =>
          hfidNotInBs (by rw [List.mem_singleton.mp hy] at hEq; exact hEq ▸ hx)⟩)
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · exact hFresh b h1
      · rw [List.mem_singleton.mp h2]; exact hfidNotE0)
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · exact hNotΔ0 b h1
      · rw [List.mem_singleton.mp h2]; exact hfidNotΔ0)
    (fun j hj => by
      by_cases hjB : j < bs.length
      · have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take j) =
            (bs.map fun x => LkExpr.fvar x.1).take j := by
          simp only [bsNext, List.map_append]
          exact List.take_append_of_le_length (by simp; omega)
        simp only [bsNext, List.getElem_append_left hjB, htk]; exact hTyInst j hjB
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq
        have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take bs.length) = fvs := by
          dsimp only [bsNext, fvs]
          rw [List.map_append, List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)]
        simp only [bsNext, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton, htk]; rfl)
    (fun j hj => by
      by_cases hjB : j < bs.length
      · have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take j) =
            (bs.map fun x => LkExpr.fvar x.1).take j := by
          simp only [bsNext, List.map_append]
          exact List.take_append_of_le_length (by simp; omega)
        simp only [bsNext, List.getElem_append_left hjB, htk]; exact hValInst j hjB
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq
        have htk : ((bsNext.map fun x => LkExpr.fvar x.1).take bs.length) = fvs := by
          dsimp only [bsNext, fvs]
          rw [List.map_append, List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)]
        simp only [bsNext, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton, htk]; rfl)
    (fun j hj => by
      by_cases hjB : j < bs.length
      · simp only [bsNext, List.getElem_append_left hjB]; exact hDomBvr j hjB
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simpa [bsNext] using ⟨hBvrTy, hBvrVal⟩)
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · exact hDomNo b h1
      · rw [List.mem_singleton.mp h2]; exact ⟨hNoTy, hNoVal⟩)
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · exact hDomS7 b h1
      · rw [List.mem_singleton.mp h2]; exact ⟨hS7Ty, hS6Val⟩)
    (fun b hb => by
      rcases List.mem_append.mp hb with h1 | h2
      · exact hLe45 _ _ (hleL4 _ _ (hStore b h1))
      · rw [List.mem_singleton.mp h2]; dsimp only [tyInst, valInst, fvs]; simp)
    (fun hio0 j hj => by
      by_cases hjB : j < bs.length
      · simp only [bsNext, List.getElem_append_left hjB]
        obtain ⟨ttE, uE, vtE, h1, h2, h3, h4⟩ := hDomRels hio0 j hjB
        have hst05' : SfFVarStore.Le fvStL fvSt5 := fun id d h => hLe45 id d (hleL4 id d h)
        exact ⟨ttE, uE, vtE, v2SemInferRel_mono_fvSt hst05' h1, v2SemWhnfRel_mono_fvSt hst05' h2,
          v2SemInferRel_mono_fvSt hst05' h3, v2SemDefEqRel_mono_fvSt hst05' h4⟩
      · have hjEq : j = bs.length := by simp [bsNext] at hj; omega
        subst hjEq; simp only [bsNext, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_singleton]
        obtain ⟨ttE, uE, vtE, h1, h2, h3, h4⟩ := hDomRel4 hio0
        exact ⟨ttE, uE, vtE, v2SemInferRel_mono_fvSt hLe45 h1, v2SemWhnfRel_mono_fvSt hLe45 h2,
          v2SemInferRel_mono_fvSt hLe45 h3, v2SemDefEqRel_mono_fvSt hLe45 h4⟩)
    htok' (by simp [bsNext, hPlen]) hPtrsNext hLe05 hDisj05
    (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05
      (msStep_drop_add1 (msStep_drop_list hst57)))
    (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15 (msStep_drop_list hst57))
    (hLp5.trans hLp4) (hRec5.trans hRec4) (hMax5.trans hMax4) hFv5 (hΔNext.symm ▸ hm7')
    (hΔNext.symm ▸ hCp5Next) hebL7 hReb7 (by simp [bsNext]; omega) hNoBody hS7Body
    (fun hio0 => ⟨(hIo0Body hio0).1, by rw [hLp5, hLp4]; exact (hIo0Body hio0).2.1,
      (hIo0Body hio0).2.2⟩)
    (fun hio1 => by
      rcases hBodyIo1 hio1 with ⟨body', Tcur, htrB, hcbB, hTB⟩ | ⟨uE, u', hEqS, hu'⟩
      · exact Or.inl ⟨body', Tcur,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using htrB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hcbB,
          by simpa [bsVNext, vLCtxAnonOfBinders, List.reverse_append] using hTB⟩
      · exact Or.inr ⟨uE, u', hEqS, hu'⟩)

private abbrev IletAfterChkK (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg) (Γext : Env)
    (dyn0 : SfTcDyn) (k : Nat) (io : Bool) (Q : Post tExpE) (bodyRaw : LkExpr)
    (e fd fs fc tyP valP : BitVec 64) (m : Mem 64) : Prop :=
  cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 0#32 (fun lnP =>
  cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_lctx_mk_ldecl_fresh" inferT6 i64
    (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, lnP, tyP, valP, ()) (fun fvRaw =>
      mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc fvRaw
        (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valP
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyP
            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
              (cfg.rt, fd, fs, ())
              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))))
        (fun fv =>
          inferObjVecPush (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt fd fs fc fv
            (fun d' s' _ => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
              (mTcFailOom (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc (fun ec =>
                cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valP
                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyP
                    (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                      (cfg.rt, d', s', ())
                      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                        cfg.rt cfg.tc dyn0.head dyn0.numIdx
                        (fun m'' => Q (false, 0#64, ec, ()) m'')))))))
            (fun d' s' c' => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt 1#64
              (cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 3#32 (fun eb =>
                cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valP
                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyP
                    (leanTcInferLetLoop (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                      cfg.rt cfg.tc cfg.st dyn0.head dyn0.numIdx io Q (iletDepth bodyRaw)
                      eb d' s' c')))))))) m

private theorem ilet_afterChk {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : IletClean ro Ψ Γext)
    (extMono : IletExtMono extInv) (extFramed : IletExtFramed extInv)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : IletSaveFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H1 A0 F0 Δ0)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : IletQFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k io e0E Q)
    {ln : LkName} {tyRaw valRaw bodyRaw : LkExpr} {nd : Bool}
    {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat}
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length)
    (hPrev : IletAfterPrev ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 R0 A0 F0 Δ0 k io
      e0E ln tyRaw valRaw bodyRaw nd bs bsV ptrs fvStL dynL HL AL FL mL e fd fs fc capB hVlen hPlen)
    {fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {H4 : LkHeapMap} {m4 : Mem 64}
    {tyP valP : BitVec 64} {ty' val' : VExpr} {uT : VLevel}
    (hStep : IletAfterStep ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 H1 R0 Δ0 k io
      ln tyRaw valRaw bodyRaw bs bsV ptrs fvStL HL AL FL fvSt4 dyn4 H4 m4 tyP valP ty' val' uT)
    (ihBody : IletLoopSpec ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fvSt0 dyn0 H0 H1 R0 A0
      F0 Δ0 k io e0E Q bodyRaw (iletDepth bodyRaw)) :
    IletAfterChkK cfg Γext dyn0 k io Q bodyRaw e fd fs fc tyP valP m4 := by
  have hPrev0 := hPrev; have hStep0 := hStep
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
    hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrTy, hBvrVal, hBvrBody,
    hNoTy, hNoVal, hNoBody, hlcTy, hlcVal, hS7Ty, hS6Val, hS7Body, hIo0Body⟩
  rcases hStep with ⟨hleL4, hDisj04, hstL4, hst04, hst14, hLp4, hRec4, hMax4, hFv4, hm4, hCp4,
    htyL4, hvalL4, htrT4, hcbT4, htrV4, hcbV4, huTLe, htySort, hvalT, hDomRel4, hBodyIo1⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let tyInst := tyRaw.instantiatePure 0 fvs true
  let valInst := valRaw.instantiatePure 0 fvs true
  have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hleL4 id d (hLe0 id d h)
  have he4 : LiveExprIn H4 e (.letE ln tyRaw valRaw bodyRaw nd) :=
    liveExprIn_mono_on hstL4 (heapClosed_reach HL _) hReL heL
  have hRe4 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R_cur tyP) valP) H4 e := by
    have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)
    exact reach_weaken_add1 (reach_weaken_add1
      (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
        hstL4 (fun _ h => TwoZoneReach.root h) _ hReL))
  dsimp only [IletAfterChkK, cGet, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm4)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm4 he4 hRe4
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨rfl, ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩)))))))))))))
      fun lnP hRln _ _ _ _ _ _ _ _ _ _ _ _ hL0 _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hlnL4 := hL0 ln tyRaw valRaw bodyRaw nd rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_lctx_mk_ldecl_fresh" inferT6 [i64])
    hClean mext_mkLdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm4)
    (v2Sem_lctxMkLdeclFresh_ok hLkNi hm4 extMono extFramed hlnL4 (hRln _ hRe4)
      htyL4 (reach_weaken_add1 reach_add1_root) hvalL4 reach_add1_root hlcTy hlcVal
      htrT4 htrV4 huTLe htySort hvalT fun fvRaw H5 m5 hst5 hres5 => ?_)
  have hst05 : MsStep cfg.R_env R0 H0 H5 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst04
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst5))))
  have hst15 : MsStep cfg.R_env R_base H1 H5 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst14
      (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst5)))
  have hDec2Err : ∀ {fvSt' dyn' H' m' fd' fs' fc' capB' ptrs' A' F' Δ' ec},
      ObjVecTok A0 F0 fd' fs' fc' capB' ptrs' A' F' →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 (rcAddList R_base ptrs') tyP) valP) A' F' Δ' k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valP
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyP
          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, fd', fs', ())
            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' := by
    intro fvSt' dyn' H' m' fd' fs' fc' capB' ptrs' A' F' Δ' ec
      htok' hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
    have hma' := hma hDa
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma')
      (v2Sem_dec_ok (extInv := extInv) hma' extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
    have hst'b : MsStep cfg.R_env R_base H' Hb :=
      msStep_trans (v2Sem_to_noDangling hm')
        (fun q hq => ilet_live_full hm' q (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
        (msStep_drop_list (msStep_drop_add1 hsta)) (msStep_drop_list hstb)
    exact v2Ilet_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok' hle'
      hdisj'
      (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0' (msStep_drop_add1 hst'b))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1' hst'b)
      hlp' hrec' hmax' hfv' (hmb hDb) fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
        hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
  rcases hres5 with ⟨rfl, hm5⟩ | ⟨fid, dyn5, hfvNe, hfidNone, hfidNotΔ, hfvL5, _, hLp5,
      hRec5, hMax5, _, _, hm5⟩
  · intro hD5
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_left rfl]; exact hm5 hD5)
      (fun ec H6 m6 dyn6 _ hext6 hdy6 hm6 =>
        hDec2Err htok hLe04 hDisj04
          (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05
            (msStep_of_heapExt hext6))
          (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15
            (msStep_of_heapExt hext6))
          (hdy6.2.2.2.1.trans hLp4) (hdy6.2.2.2.2.1.trans hRec4) (hdy6.2.2.2.2.2.1.trans hMax4)
          hFv4 hm6)
      (fun h => absurd rfl h)
  · intro hD5
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_right hfvNe]; exact hm5 hD5)
      (fun _ _ _ _ h _ _ _ => absurd h hfvNe)
      (fun _ hm5Ok => ?_)
    let fvSt5 : SfFVarStore := fun id => if id = fid then some (.ldecl tyInst valInst) else fvSt4 id
    have hLe45 : SfFVarStore.Le fvSt4 fvSt5 := fun id d hd => by
      dsimp only [fvSt5]; by_cases hEq : id = fid
      · subst hEq; rw [hfidNone] at hd; cases hd
      · rw [ite_eq_right hEq]; exact hd
    have hLe05 : SfFVarStore.Le fvSt0 fvSt5 := fun id d h => hLe45 id d (hLe04 id d h)
    have hfidNotΔ0 : Δ0.lookupFVar fid = none := by
      have hmem := fun d hm => hfidNotΔ d (List.mem_append_right _ hm)
      cases hlu : vLCtxLookupFVar Δ0.entries fid with
      | none => exact hlu
      | some _ =>
        exfalso
        obtain ⟨d, hd⟩ := ilet_lookupFVar_mem fid Δ0.entries (by rw [hlu]; simp)
        exact hmem d hd
    have hDisj05 : ∀ id d, fvSt5 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
      intro id d hd hlu0; dsimp only [fvSt5] at hd
      by_cases hEq : id = fid
      · subst hEq; exact absurd hfidNotΔ0 hlu0
      · rw [ite_eq_right hEq] at hd; exact hDisj04 id d hd hlu0
    have hFv5 : v2FvStSort7 lps v fvSt5 :=
      ⟨fun id tyE hd => by
        dsimp only [fvSt5] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; cases hd
        · rw [ite_eq_right hEq] at hd; exact hFv4.1 id tyE hd,
       fun id tyE valE hd => by
        dsimp only [fvSt5] at hd; by_cases hEq : id = fid
        · rw [ite_eq_left hEq] at hd; injection hd with h1; injection h1 with h2 h3
          subst h2; subst h3; exact ⟨hS7Ty, hS6Val⟩
        · rw [ite_eq_right hEq] at hd; exact hFv4.2 id tyE valE hd⟩
    have hm5Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt5 dyn5
        H5 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyP) valP) fvRaw) AL FL
        (Δcur.pushLet (some fid) ty' val') k m5 := hm5Ok
    refine v2_inferObjVecPush (extInv := extInv) hClean extMono extFramed htok hm5Swap
      (fun H6 m6 hst6 hm6 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
          (v2Sem_dec_scalar_ok hm6 fun _ _ => ?_)
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm6
          fun ec H7 m7 dyn7 hext7 hdy7 hm7 =>
            hDec2Err htok hLe05 hDisj05
              (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05
                (msStep_trans (v2Sem_to_noDangling hm5Swap)
                  (fun q hq => ilet_live_full hm5Swap q
                    (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1
                      (ilet_supp_list (ilet_supp_add1 hq))))))
                  (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst6))))
                  (msStep_of_heapExt hext7)))
              (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15
                (msStep_trans (v2Sem_to_noDangling hm5Swap)
                  (fun q hq => ilet_live_full hm5Swap q
                    (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq)))))
                  (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst6)))
                  (msStep_of_heapExt hext7)))
              (hdy7.2.2.2.1.trans (hLp5.trans hLp4)) (hdy7.2.2.2.2.1.trans (hRec5.trans hRec4))
              (hdy7.2.2.2.2.2.1.trans (hMax5.trans hMax4)) hFv5 hm7)
      (fun d'P c' capB' A' F' m6 htok' hm6 => ?_)
    dsimp only [cDec, cGet]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_dec_scalar_ok hm6 fun _ _ => ?_)
    have he5 : LiveExprIn H5 e (.letE ln tyRaw valRaw bodyRaw nd) :=
      liveExprIn_mono_on hst5 (heapClosed_reach H4 _) hRe4 he4
    have hRe5 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyP) valP) fvRaw) H5 e := by
      have hfp4 := liveFootprint_reach (v2Sem_to_noDangling hm4) (ilet_live_full hm4)
      exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp4.2, hfp4.1⟩
        hst5 (fun _ h => TwoZoneReach.root h) _ hRe4)
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm6)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 he5 hRe5
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩))))))))))))))))
        fun eb hRebP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL3 _ _ _ _ => ?_)
    dsimp only; intro _
    have hebL5 := hL3 ln tyRaw valRaw bodyRaw nd rfl rfl
    have hm6Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt5 dyn5
        H5 (rcAdd1 (rcAdd1 (rcAddList R_base (ptrs ++ [fvRaw])) tyP) valP) A' F'
        (Δcur.pushLet (some fid) ty' val') k m6 := by
      rw [← rcAddList_snoc, rcAdd1_swap _ fvRaw tyP, rcAdd1_swap _ fvRaw valP]; exact hm6
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6Swap)
      (v2Sem_dec_ok (extInv := extInv) hm6Swap extMono extFramed fun _ H6 m6' hst6 hm6' hD6 => ?_)
    have hm6'' := hm6' hD6
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6'')
      (v2Sem_dec_ok (extInv := extInv) hm6'' extMono extFramed fun _ H7 m7 hst7 hm7 hD7 => ?_)
    exact ilet_afterChk_finish (extInv := extInv) hLkNi hm0 hm1 hFvIn0 hVlen hPlen hPrev0 hStep0
      ihBody hfidNone hfidNotΔ hfidNotΔ0 hfvL5 hLp5 hRec5 hMax5 htok' hst5 hst05 hst15 hst6 hst7
      hRebP hebL5 hm6Swap (hm7 hD7) hLe45 hLe05 hDisj05 hFv5

private theorem ilet_loop_ioFalse_val {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : IletClean ro Ψ Γext)
    (extMono : IletExtMono extInv) (extFramed : IletExtFramed extInv)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE} (hk : k ≤ fl)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : IletSaveFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H1 A0 F0 Δ0)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : IletQFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H0 R0 A0 F0 Δ0 k false e0E Q)
    {ln : LkName} {tyRaw valRaw bodyRaw : LkExpr} {nd : Bool}
    {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat}
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length)
    (hPrev : IletAfterPrev ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 R0 A0 F0 Δ0 k
      false e0E ln tyRaw valRaw bodyRaw nd bs bsV ptrs fvStL dynL HL AL FL mL
      e fd fs fc capB hVlen hPlen)
    (ihBody : IletLoopSpec ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fvSt0 dyn0 H0 H1 R0 A0
      F0 Δ0 k false e0E Q bodyRaw (iletDepth bodyRaw))
    {tyRawP valRawP tt rawTs : BitVec 64}
    {fvSt3 fvSt4 : SfFVarStore} {dyn4 : SfTcDyn} {H4 : LkHeapMap} {m4 : Mem 64}
    {ttE : LkExpr} {uE : LkLevel} {ty' tt' : VExpr} {uTt : VLevel}
    (hLeL3 : SfFVarStore.Le fvStL fvSt3) (hLe34 : SfFVarStore.Le fvSt3 fvSt4)
    (hLe04 : SfFVarStore.Le fvSt0 fvSt4)
    (hDisj04 : ∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hstL4 : MsStep cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL H4)
    (hst04 : MsStep cfg.R_env R0 H0 H4) (hst14 : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H4)
    (hLp4 : dyn4.lpP = dyn0.lpP) (hRec4 : dyn4.recD = dyn0.recD)
    (hMax4 : dyn4.maxRecD = dyn0.maxRecD)
    (hFv4 : v2FvStSort7 lps v fvSt4)
    (hm4Ok : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt4 dyn4
      H4 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs)
        tyRawP) valRawP) tt) rawTs) AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m4)
    (hCp4 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt4 ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩)
    (hwfC : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx)
    (hRelTt : v2SemInferRel bud env cfg.lkenv lps v fvSt3 false
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ttE)
    (hSortRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt4 ttE (.sort uE))
    (htyL4 : LiveExprIn H4 tyRawP (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hvalL4 : LiveExprIn H4 valRawP
      (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (htrT3 : TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ty')
    (hcbT3 : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) ty')
    (htrTt3 : TrExprS env cfg.lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ttE tt')
    (hcbTt3 : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ ttE tt')
    (huTtLe : uTt.eval v ≤ 8)
    (htyTt3 : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx ty' tt')
    (httS3 : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).toVCtx tt' (.sort uTt))
    (hLvVal : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v valRaw)
    (hFvVal : ∀ id, v2LkExprHasFVar id
      (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) →
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).lookupFVar id ≠ none)
    (hDec2Err0 : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) tyRawP) valRawP)
        AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, fd, fs, ())
            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))) m') :
    cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lean__tc_infer_type_core" t3b tExpE
      (cfg.rt, cfg.tc, valRawP, false, ()) (fun (okVt, vt, errVt, ()) m5 =>
        if okVt = false then
          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                  (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                    (cfg.rt, fd, fs, ())
                    (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                      dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, errVt, ()) m'')))))) m5
        else
          inferIsDefEqCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc vt tyRawP
            (fun ec =>
              cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                    (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                        (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                          "lk_tc_obj_vec_free" t3 (cfg.rt, fd, fs, ())
                          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                            cfg.rt cfg.tc dyn0.head dyn0.numIdx
                            (fun m'' => Q (false, 0#64, ec, ()) m''))))))))
            (fun eq m6 =>
              if eq = false then
                cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 0#32 (fun lnP =>
                  mTcFail (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc 8#32
                    vt tyRawP lnP (fun ec =>
                      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                                (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                  "lk_tc_obj_vec_free" t3 (cfg.rt, fd, fs, ())
                                  (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                    cfg.rt cfg.tc dyn0.head dyn0.numIdx
                                    (fun m'' => Q (false, 0#64, ec, ()) m''))))))))) m6
              else
                cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
                    (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                      (IletAfterChkK cfg Γext dyn0 k false Q bodyRaw
                        e fd fs fc tyRawP valRawP))) m6) m5)
      m4 := by
  have hPrev0 := hPrev
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
    hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrTy, hBvrVal, hBvrBody,
    hNoTy, hNoVal, hNoBody, hlcTy, hlcVal, hS7Ty, hS6Val, hS7Body, hIo0Body⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hRval4 : RcReachMs cfg.R_env
      (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) H4 valRawP :=
    reach_weaken_add1 (reach_weaken_add1 reach_add1_root)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
    (ih.1 hk hm4Ok hFv4 hCp4 hvalL4 hRval4 hlcVal hNoVal
      (fun _ => ⟨hS6Val, hLp4 ▸ (hIo0Body rfl).2.1,
        v2LevelsBound_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) valRaw 0 hLvVal,
        hFvVal⟩)
      (fun h => by cases h)
      fun okVt vt errVt fvSt5 dyn5 H5 m5 hst5 hFv5 hm5 hokVt => ?_)
  · simp [kBudget]
  dsimp only
  have hLe05 : SfFVarStore.Le fvSt0 fvSt5 := fun id d h => hst5.1 id d (hLe04 id d h)
  have hDisj05 : ∀ id d, fvSt5 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
    intro id d hd hlu0
    by_cases hMemB : ∃ p ∈ bsV, p.1 = id
    · obtain ⟨p, hp, rfl⟩ := hMemB
      obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
      have h1 := hVfst j (by omega); rw [hpeq] at h1
      have hIn4 := hLe34 _ _ (hLeL3 _ _ (h1 ▸ hStore bs[j] (List.getElem_mem (by omega))))
      have hFv5Eq := hst5.1 _ _ hIn4; rw [hFv5Eq] at hd; injection hd with hEqD; subst hEqD
      exact hDisj04 p.1 _ hIn4 hlu0
    · exact hDisj04 id d (hst5.2.1 id d hd
        (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0
  have hstL5 : MsStep cfg.R_env R_cur HL H5 :=
    msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL4
      (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst5.2.2.1))))
  have hst05 : MsStep cfg.R_env R0 H0 H5 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst04
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
        (msStep_drop_add1 (msStep_drop_add1 hst5.2.2.1))))))
  have hst15 : MsStep cfg.R_env R_base H1 H5 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst14
      (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
        (msStep_drop_add1 (msStep_drop_add1 hst5.2.2.1)))))
  have hLp5 : dyn5.lpP = dyn0.lpP := hst5.2.2.2.2.2.1.trans hLp4
  have hRec5 : dyn5.recD = dyn0.recD := hst5.2.2.2.2.2.2.1.trans hRec4
  have hMax5 : dyn5.maxRecD = dyn0.maxRecD := hst5.2.2.2.2.2.2.2.trans hMax4
  have hDec4Err : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) AL FL Δcur k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
              (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                (cfg.rt, fd, fs, ())
                (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                  dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))))) m' := by
    intro fvSt' dyn' H' m' ec hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
    have hma' := hma hDa
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma')
      (v2Sem_dec_ok (extInv := extInv) hma' extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
    have hst'b : MsStep cfg.R_env R_base H' Hb :=
      msStep_trans (v2Sem_to_noDangling hm')
        (fun q hq => ilet_live_full hm' q
          (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))))
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hsta))))
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hstb)))
    exact hDec2Err0 hle' hdisj'
      (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0' (msStep_drop_add1 hst'b))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1' hst'b)
      hlp' hrec' hmax' hfv' (hmb hDb)
  cases okVt
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm5
    exact hDec4Err hLe05 hDisj05 hst05 hst15 hLp5 hRec5 hMax5 hFv5 hm5
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm5
    obtain ⟨_, _, _, vtE, hvtL5, hRelVt⟩ := hokVt rfl
    have hCp5 := v2CtxCompatCastB_of_callStep hst5 hCp4
    have hRty4 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) H4 tyRawP :=
      reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 reach_add1_root))
    have htyL5 := liveExprIn_mono_on hst5.2.2.1 (heapClosed_reach H4 _) hRty4 htyL4
    have hvalL5 := liveExprIn_mono_on hst5.2.2.1 (heapClosed_reach H4 _) hRval4 hvalL4
    have hRty5 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) vt)
        H5 tyRawP :=
      reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 reach_add1_root)))
    obtain ⟨s', htrS, _, hdeqS⟩ :=
      hSortRel.2.2.2.2.2.2 Δcur tt' (.sort uTt) hwfC (fun _ => hCp4) htrTt3 hcbTt3 httS3
    cases htrS with
    | @sort _ _ uT _ =>
      have htySort5 : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δcur.toVCtx ty' (.sort uT) := .defeq huTtLe hdeqS htyTt3
      have huTLe : uT.eval v ≤ 8 := by
        have h7 :=
          v2_hasTypeCastB_sort_le7 G hvPos hwfC (IsDefEqCastB.trans (.symm hdeqS) hdeqS)
        omega
      obtain ⟨val', htrV5, hcbV5⟩ :=
        (hRelVt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp5) hFvVal
      obtain ⟨_, vt', uVt, htrVt5, hcbVt5, _, huVtLe, hvalVt5, hvtS5⟩ :=
        (hRelVt.2.2.2.2.2.1 rfl).2.2.2 Δcur val' hwfC (fun _ => hCp5) htrV5
      dsimp only [inferIsDefEqCall, cCall1]
      have hDeMem : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
      refine cCall_fullRec_fn (j := kBudget 0 k 2 0) ?_ hDeMem
        (v2Rank_lkIsDefEq (extInv := extInv) hClean extMono ih hk hm5 hFv5 hCp5
          (Or.inl ⟨hRelVt.2.2.1.1, v2Sort7OrBareSort_of_sort7 hS7Ty⟩)
          hvtL5 reach_add1_root htyL5 hRty5 hRelVt.2.1 hlcTy hRelVt.1 hNoTy
          (Or.inr (Or.inl ⟨vt', ty', uVt, uT, htrVt5, htrT3, hcbVt5, hcbT3,
            hvtS5, htySort5⟩))
          fun rDe fvSt6 dyn6 H6 m6 hst6 hFv6 hm6 hDe => ?_)
      · simp [kBudget]
      dsimp only
      have hLe06 : SfFVarStore.Le fvSt0 fvSt6 := fun id d h => hst6.1 id d (hLe05 id d h)
      have hDisj06 :
          ∀ id d, fvSt6 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
        intro id d hd hlu0
        by_cases hMemB : ∃ p ∈ bsV, p.1 = id
        · obtain ⟨p, hp, rfl⟩ := hMemB
          obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
          have h1 := hVfst j (by omega); rw [hpeq] at h1
          have hIn5 := hst5.1 _ _
            (hLe34 _ _ (hLeL3 _ _ (h1 ▸ hStore bs[j] (List.getElem_mem (by omega)))))
          have hFv6Eq := hst6.1 _ _ hIn5; rw [hFv6Eq] at hd; injection hd with hEqD; subst hEqD
          exact hDisj05 p.1 _ hIn5 hlu0
        · exact hDisj05 id d (hst6.2.1 id d hd
            (v2_lookupFVar_ofBinders_ne (fun p hp hEq => hMemB ⟨p, hp, hEq⟩) hlu0)) hlu0
      have hstL6 : MsStep cfg.R_env R_cur HL H6 :=
        msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL5
          (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1
            (msStep_drop_add1 (msStep_drop_add1 hst6.2.2.1)))))
      have hst06 : MsStep cfg.R_env R0 H0 H6 :=
        msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst05
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
            (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6.2.2.1)))))))
      have hst16 : MsStep cfg.R_env R_base H1 H6 :=
        msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst15
          (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
            (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst6.2.2.1))))))
      have hLp6 : dyn6.lpP = dyn0.lpP := hst6.2.2.2.2.2.1.trans hLp5
      have hRec6 : dyn6.recD = dyn0.recD := hst6.2.2.2.2.2.2.1.trans hRec5
      have hMax6 : dyn6.maxRecD = dyn0.maxRecD := hst6.2.2.2.2.2.2.2.trans hMax5
      have hDec5Err : ∀ {dyn' H' m' ec},
          MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
          dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt6 dyn'
            H' (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) vt)
            AL FL Δcur k m' →
          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt rawTs
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                    (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                      (cfg.rt, fd, fs, ())
                      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                        dyn0.head dyn0.numIdx
                        (fun m'' => Q (false, 0#64, ec, ()) m''))))))) m' := by
        intro dyn' H' m' ec hst0' hst1' hlp' hrec' hmax' hm'
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
          (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
        exact hDec4Err hLe06 hDisj06
          (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0'
            (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
              (msStep_drop_add1 (msStep_drop_add1 hsta)))))))
          (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1'
            (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1
              (msStep_drop_add1 (msStep_drop_add1 hsta))))))
          hlp' hrec' hmax' hFv6 (hma hDa)
      by_cases hr2 : rDe = 2#32
      · rw [ite_eq_left hr2]
        refine v2_mTcErrCode (extInv := extInv) hClean extMono hm6 (by decide)
          fun ec H7 m7 dyn7 hext7 hdy7 hm7 =>
            hDec5Err
              (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst06
                (msStep_of_heapExt hext7))
              (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst16
                (msStep_of_heapExt hext7))
              (hdy7.2.2.2.1.trans hLp6) (hdy7.2.2.2.2.1.trans hRec6)
              (hdy7.2.2.2.2.2.1.trans hMax6) hm7
      · rw [ite_eq_right hr2]
        by_cases hr1 : rDe = 1#32
        · simp only [hr1, decide_true, Bool.true_eq_false, ↓reduceIte]
          have hDeqRel := hDe hr1
          have hCp6 := v2CtxCompatCastB_of_callStep hst6 hCp5
          have hdeqV : IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δcur.toVCtx vt' ty' (.sort uT) :=
            (hDeqRel.2 Δcur vt' ty' hwfC (fun _ => hCp6) htrVt5 htrT3 hcbVt5 hcbT3
              (.sort uVt) (.sort uT) hvtS5 htySort5).2
          have hvalT6 : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δcur.toVCtx val' ty' := .defeq huTLe hdeqV hvalVt5
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm6)
            (v2Sem_dec_ok (extInv := extInv) hm6 extMono extFramed
              fun _ H7 m7 hst7 hm7 hD7 => ?_)
          have hm7' := hm7 hD7
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm7')
            (v2Sem_dec_ok (extInv := extInv) hm7' extMono extFramed
              fun _ H8 m8 hst8 hm8 hD8 => ?_)
          have hm8' := hm8 hD8
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm8')
            (v2Sem_dec_ok (extInv := extInv) hm8' extMono extFramed
              fun _ H9 m9 hst9 hm9 hD9 => ?_)
          have hm9' := hm9 hD9
          have hst69 : MsStep cfg.R_env (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) H6 H9 :=
            msStep_trans (v2Sem_to_noDangling hm6)
              (fun q hq => ilet_live_full hm6 q
                (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 hq))))
              (msStep_drop_add1 (msStep_drop_add1 hst7))
              (msStep_trans (v2Sem_to_noDangling hm7')
                (fun q hq => ilet_live_full hm7' q (ilet_supp_add1 (ilet_supp_add1 hq)))
                (msStep_drop_add1 hst8) hst9)
          have htyL6 := liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _) hRty5 htyL5
          have hvalL6 := liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _)
            (reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 reach_add1_root))) hvalL5
          have htyL9 := liveExprIn_mono_on hst69 (heapClosed_reach H6 _)
            (reach_weaken_add1 reach_add1_root) htyL6
          have hvalL9 := liveExprIn_mono_on hst69 (heapClosed_reach H6 _)
            reach_add1_root hvalL6
          have hleL6 : SfFVarStore.Le fvStL fvSt6 :=
            fun id d h => hst6.1 id d (hst5.1 id d (hLe34 id d (hLeL3 id d h)))
          exact ilet_afterChk (extInv := extInv) hLkNi hClean extMono extFramed hm0 hm1 hSave
            hFvIn0 hQ hVlen hPlen hPrev0
            ⟨hleL6, hDisj06,
             msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL6
               (msStep_drop_add1 (msStep_drop_add1 hst69)),
             msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst06
               (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst69)))),
             msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst16
               (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst69))),
             hLp6, hRec6, hMax6, hFv6, hm9', hCp6, htyL9, hvalL9,
             htrT3, hcbT3, htrV5, hcbV5, huTLe, htySort5, hvalT6,
             fun _ => ⟨ttE, uE, vtE,
               v2SemInferRel_mono_fvSt (fun id d h => hst6.1 id d (hst5.1 id d (hLe34 id d h)))
                 hRelTt,
               v2SemWhnfRel_mono_fvSt (fun id d h => hst6.1 id d (hst5.1 id d h)) hSortRel,
               v2SemInferRel_mono_fvSt hst6.1 hRelVt, hDeqRel⟩,
             fun h => by cases h⟩ ihBody
        · simp only [hr1, decide_false, ↓reduceIte]
          have he6 : LiveExprIn H6 e (.letE ln tyRaw valRaw bodyRaw nd) :=
            liveExprIn_mono_on hstL6 (heapClosed_reach HL _) hReL heL
          have hRe6 : RcReachMs cfg.R_env
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) rawTs) vt)
              H6 e := by
            have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)
            exact reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1 (reach_weaken_add1
              (reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
                hstL6 (fun _ h => TwoZoneReach.root h) _ hReL)))))
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm6)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm6 he6 hRe6
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl ⟨rfl, ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩)))))))))))))
              fun lnP _ _ _ _ _ _ _ _ _ _ _ _ _ hL0 _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          have hlnL6 := hL0 ln tyRaw valRaw bodyRaw nd rfl rfl
          have hvtL6 :=
            liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _) reach_add1_root hvtL5
          have htyL6 := liveExprIn_mono_on hst6.2.2.1 (heapClosed_reach H5 _) hRty5 htyL5
          exact v2_mTcFail (extInv := extInv) hClean extMono hm6 (by decide)
            (liveExprIn_liveObjAtH hvtL6) (liveExprIn_liveObjAtH htyL6)
            (v2Ilet_liveName_liveObjAtH hlnL6)
            fun ec H7 m7 dyn7 hext7 hdy7 hm7 =>
              hDec5Err
                (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst06
                  (msStep_of_heapExt hext7))
                (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst16
                  (msStep_of_heapExt hext7))
                (hdy7.2.2.2.1.trans hLp6) (hdy7.2.2.2.2.1.trans hRec6)
                (hdy7.2.2.2.2.2.1.trans hMax6) hm7

private theorem ilet_loop_ioFalse_ty {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : IletClean ro Ψ Γext)
    (hAccel : IletAccel ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
    (hUnfold : IletUnfold ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
    (extMono : IletExtMono extInv) (extFramed : IletExtFramed extInv)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE} (hk : k ≤ fl)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : IletSaveFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H1 A0 F0 Δ0)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : IletQFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H0 R0 A0 F0 Δ0 k false e0E Q)
    {ln : LkName} {tyRaw valRaw bodyRaw : LkExpr} {nd : Bool}
    {bs : List LetBItem} {bsV : List (LkName × VLocalDecl)}
    {ptrs : List (BitVec 64)} {fvStL : SfFVarStore} {dynL : SfTcDyn} {HL : LkHeapMap}
    {AL : LeanQbe.T.Std.Alloc.Spec.AllocMap} {FL : Mem 64 → Prop} {mL : Mem 64}
    {e fd fs fc : BitVec 64} {capB : Nat}
    (hVlen : bsV.length = bs.length) (hPlen : ptrs.length = bs.length)
    (hPrev : IletAfterPrev ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 R0 A0 F0 Δ0 k
      false e0E ln tyRaw valRaw bodyRaw nd bs bsV ptrs fvStL dynL HL AL FL mL
      e fd fs fc capB hVlen hPlen)
    (ihBody : IletLoopSpec ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fvSt0 dyn0 H0 H1 R0 A0
      F0 Δ0 k false e0E Q bodyRaw (iletDepth bodyRaw))
    {tyRawP valRawP : BitVec 64} {H2b : LkHeapMap} {m2b : Mem 64}
    (hDisj0 : ∀ id d, fvStL id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d)
    (hstL2b : MsStep cfg.R_env (rcAddList (rcAdd1 R0 dyn0.head) ptrs) HL H2b)
    (hst02b : MsStep cfg.R_env R0 H0 H2b) (hst12b : MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H2b)
    (hLpL : dynL.lpP = dyn0.lpP) (hRecL : dynL.recD = dyn0.recD)
    (hMaxL : dynL.maxRecD = dyn0.maxRecD)
    (hFvL : v2FvStSort7 lps v fvStL)
    (hm2bOk : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
      H2b (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 dyn0.head) ptrs) tyRawP) valRawP)
      AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m2b)
    (hCpL : v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩)
    (htyL2b : LiveExprIn H2b tyRawP
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hvalL2bOk : LiveExprIn H2b valRawP
      (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true))
    (hS6Ty : v2Sort6Bound lps v tyRaw)
    (hLvTy : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v tyRaw)
    (hLvVal : LkExprLevelsBound (fun u => u ≤ 8) bud env lps v valRaw)
    (hFvTy : ∀ id, v2LkExprHasFVar id
      (tyRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) →
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).lookupFVar id ≠ none)
    (hFvVal : ∀ id, v2LkExprHasFVar id
      (valRaw.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) →
      (⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ : VLCtx).lookupFVar id ≠ none)
    (hCleanErr : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env (rcAdd1 R0 dyn0.head) H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAddList (rcAdd1 R0 dyn0.head) ptrs) AL FL ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ k m' →
      cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (cfg.rt, fd, fs, ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')) m') :
    cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lean__tc_infer_type_core" t3b tExpE
      (cfg.rt, cfg.tc, tyRawP, false, ()) (fun (okTt, tt, errTt, ()) m3 =>
        if okTt = false then
          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
              (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                (cfg.rt, fd, fs, ())
                (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                  dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, errTt, ()) m'')))) m3
        else
          inferEnsureSortCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc tt tyRawP
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                  (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                    (cfg.rt, fd, fs, ())
                    (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
                      dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m''))))))
            (fun ts =>
              cCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lean__tc_infer_type_core" t3b
                tExpE (cfg.rt, cfg.tc, valRawP, false, ()) (fun (okVt, vt, errVt, ()) m5 =>
                  if okVt = false then
                    cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ts
                      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                            (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                              "lk_tc_obj_vec_free" t3 (cfg.rt, fd, fs, ())
                              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                cfg.rt cfg.tc dyn0.head dyn0.numIdx
                                (fun m'' => Q (false, 0#64, errVt, ()) m'')))))) m5
                  else
                    inferIsDefEqCall (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc
                      vt tyRawP
                      (fun ec =>
                        cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ts
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
                                (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
                                  (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                    "lk_tc_obj_vec_free" t3 (cfg.rt, fd, fs, ())
                                    (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                      cfg.rt cfg.tc dyn0.head dyn0.numIdx
                                      (fun m'' => Q (false, 0#64, ec, ()) m''))))))))
                      (fun eq m6 =>
                        if eq = false then
                          cGet (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) e 0#32 (fun lnP =>
                            mTcFail (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.tc 8#32
                              vt tyRawP lnP (fun ec =>
                                cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                                  (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ts
                                    (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                                      (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                        cfg.rt valRawP
                                        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                          cfg.rt tyRawP
                                          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                            "lk_tc_obj_vec_free" t3 (cfg.rt, fd, fs, ())
                                            (inferLctxRestore
                                              (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
                                              cfg.rt cfg.tc dyn0.head dyn0.numIdx
                                              (fun m'' => Q (false, 0#64, ec, ()) m''))))))))) m6
                        else
                          cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt vt
                            (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt ts
                              (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tt
                                (IletAfterChkK cfg Γext dyn0 k false Q bodyRaw
                                  e fd fs fc tyRawP valRawP))) m6) m5)) m3) m2b := by
  have hPrev0 := hPrev
  rcases hPrev with ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
    hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrTy, hBvrVal, hBvrBody,
    hNoTy, hNoVal, hNoBody, hlcTy, hlcVal, hS7Ty, hS6Val, hS7Body, hIo0Body⟩
  let R_base := rcAdd1 R0 dyn0.head
  let R_cur := rcAddList R_base ptrs
  let Δcur : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hDec2Err0 : ∀ {fvSt' dyn' H' m' ec},
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env R0 H0 H' → MsStep cfg.R_env R_base H1 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) AL FL Δcur k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt valRawP
        (cDec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt tyRawP
          (cCall0 (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (cfg.rt, fd, fs, ())
            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' := by
    intro fvSt' dyn' H' m' ec hle' hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
    have hma' := hma hDa
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hma')
      (v2Sem_dec_ok (extInv := extInv) hma' extMono extFramed fun _ Hb mb hstb hmb hDb => ?_)
    have hst'b : MsStep cfg.R_env R_base H' Hb :=
      msStep_trans (v2Sem_to_noDangling hm')
        (fun q hq => ilet_live_full hm' q (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq))))
        (msStep_drop_list (msStep_drop_add1 hsta)) (msStep_drop_list hstb)
    exact hCleanErr hle' hdisj'
      (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst0' (msStep_drop_add1 hst'b))
      (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst1' hst'b)
      hlp' hrec' hmax' hfv' (hmb hDb)
  have hInfMem : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 0 0) ?_ hInfMem
    (ih.1 hk hm2bOk hFvL hCpL htyL2b (reach_weaken_add1 reach_add1_root) hlcTy hNoTy
      (fun _ => ⟨v2Sort6Bound_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS6Ty,
        hLpL ▸ (hIo0Body rfl).2.1,
        v2LevelsBound_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) tyRaw 0 hLvTy,
        hFvTy⟩)
      (fun h => by cases h)
      fun okTt tt errTt fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokTt => ?_)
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
    msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL2b
      (msStep_drop_add1 (msStep_drop_add1 hst3.2.2.1))
  have hst03 : MsStep cfg.R_env R0 H0 H3 :=
    msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02b
      (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst3.2.2.1))))
  have hst13 : MsStep cfg.R_env R_base H1 H3 :=
    msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12b
      (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst3.2.2.1)))
  have hLp3 : dyn3.lpP = dyn0.lpP := hst3.2.2.2.2.2.1.trans hLpL
  have hRec3 : dyn3.recD = dyn0.recD := hst3.2.2.2.2.2.2.1.trans hRecL
  have hMax3 : dyn3.maxRecD = dyn0.maxRecD := hst3.2.2.2.2.2.2.2.trans hMaxL
  cases okTt
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm3
    exact hDec2Err0 hLe03 hDisj03 hst03 hst13 hLp3 hRec3 hMax3 hFv3 hm3
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm3
    obtain ⟨_, _, _, ttE, httL3, hRelTt⟩ := hokTt rfl
    have htyL3 := liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2b _)
      (reach_weaken_add1 reach_add1_root) htyL2b
    have hvalL3 := liveExprIn_mono_on hst3.2.2.1 (heapClosed_reach H2b _)
      reach_add1_root hvalL2bOk
    have hRty3 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAdd1 R_cur tyRawP) valRawP) tt) H3 tyRawP :=
      reach_weaken_add1 (reach_weaken_add1 reach_add1_root)
    have ⟨hwfC, _⟩ := ilet_wf_parts hm3
    have hCp3 := v2CtxCompatCastB_of_callStep hst3 hCpL
    obtain ⟨ty', htrT3, hcbT3⟩ :=
      (hRelTt.2.2.2.2.2.1 rfl).2.2.1 Δcur hwfC (fun _ => hCp3) hFvTy
    obtain ⟨_, tt', uTt, htrTt3, hcbTt3, _, huTtLe, htyTt3, httS3⟩ :=
      (hRelTt.2.2.2.2.2.1 rfl).2.2.2 Δcur ty' hwfC (fun _ => hCp3) htrT3
    dsimp only [inferEnsureSortCall, cCall1]
    have hEsMem : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 4 0) ?_ hEsMem
      (v2Rank_lkEnsureSortCore (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
        extMono extFramed ih hk hm3 hFv3 hCp3 hRelTt.2.2.1.1 httL3 reach_add1_root
        (liveExprIn_liveObjAtH htyL3) (Or.inr hRty3) hRelTt.2.1 hRelTt.1
        (fun _ => ⟨tt', .sort uTt, htrTt3, hcbTt3, httS3⟩)
        fun rawTs fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hts => ?_)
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
      msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hstL3
        (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1)))
    have hst04 : MsStep cfg.R_env R0 H0 H4 :=
      msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst03
        (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1
          (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1)))))
    have hst14 : MsStep cfg.R_env R_base H1 H4 :=
      msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst13
        (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst4.2.2.1))))
    have hLp4 : dyn4.lpP = dyn0.lpP := hst4.2.2.2.2.2.1.trans hLp3
    have hRec4 : dyn4.recD = dyn0.recD := hst4.2.2.2.2.2.2.1.trans hRec3
    have hMax4 : dyn4.maxRecD = dyn0.maxRecD := hst4.2.2.2.2.2.2.2.trans hMax3
    refine v2_mAdoptTcRes (extInv := extInv) hClean extMono extFramed hm4
      (fun ec H5 m5 dyn5 hst5 hdy5 hm5 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5)
          (v2Sem_dec_ok (extInv := extInv) hm5 extMono extFramed fun _ H6 m6 hst6 hm6 hD6 => ?_)
        have hst46 : MsStep cfg.R_env R_base H4 H6 :=
          msStep_trans (v2Sem_to_noDangling hm4)
            (fun q hq => ilet_live_full hm4 q (by
              split
              · exact ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1 (ilet_supp_list hq)))
              · exact ilet_supp_add1 (ilet_supp_add1 (ilet_supp_add1
                  (ilet_supp_add1 (ilet_supp_list hq))))))
            (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 (msStep_drop_add1 hst5))))
            (msStep_drop_list (msStep_drop_add1 (msStep_drop_add1 hst6)))
        exact hDec2Err0 hLe04 hDisj04
          (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst04
            (msStep_drop_add1 hst46))
          (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst14 hst46)
          (hdy5.2.2.2.1.trans hLp4) (hdy5.2.2.2.2.1.trans hRec4)
          (hdy5.2.2.2.2.2.1.trans hMax4) hFv4 (hm6 hD6))
      (fun htsNe hm4Ok => ?_)
    obtain ⟨uE, _, hSortRel⟩ := hts htsNe
    have hCp4 := v2CtxCompatCastB_of_callStep hst4 hCp3
    have htyL4 := liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _) hRty3 htyL3
    have hvalL4 := liveExprIn_mono_on hst4.2.2.1 (heapClosed_reach H3 _)
      (reach_weaken_add1 reach_add1_root) hvalL3
    exact ilet_loop_ioFalse_val (extInv := extInv) G hvPos hLkNi hClean extMono extFramed ih
      hk hm0 hm1 hSave hFvIn0 hQ hVlen hPlen hPrev0 ihBody hst3.1 hst4.1 hLe04 hDisj04
      hstL4 hst04 hst14 hLp4 hRec4 hMax4 hFv4 hm4Ok hCp4 hwfC hRelTt hSortRel
      htyL4 hvalL4 htrT3 hcbT3 htrTt3 hcbTt3 huTtLe htyTt3 httS3 hLvVal hFvVal
      (fun {_ _ _ _ _} => hDec2Err0)

private theorem ilet_loop {ro : RoState} {Ψ : CodeSpecEnv}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : LeanQbe.T.Std.Alloc.Spec.AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → LeanQbe.T.Std.Alloc.Spec.AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hClean : IletClean ro Ψ Γext)
    (hAccel : IletAccel ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
    (hUnfold : IletUnfold ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
    (hMkPi : IletMkPi ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
    (extMono : IletExtMono extInv) (extFramed : IletExtFramed extInv)
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt0 : SfFVarStore} {dyn0 : SfTcDyn} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
    {io : Bool} {e0E : LkExpr} {m0 m1 : Mem 64} {Q : Post tExpE} (hk : k ≤ fl) (hM0 : cfg.M = 0)
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k m0)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H1 (rcAdd1 R0 dyn0.head) A0 F0 Δ0 k m1)
    (hSave : IletSaveFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H1 A0 F0 Δ0)
    (hFvIn0 : ∀ id, v2LkExprHasFVar id e0E → Δ0.lookupFVar id ≠ none)
    (hQ : IletQFn ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
      H0 R0 A0 F0 Δ0 k io e0E Q) :
    ∀ (n : Nat) (curE : LkExpr), iletDepth curE = n →
      IletLoopSpec ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fvSt0 dyn0 H0 H1 R0 A0 F0 Δ0 k
        io e0E Q curE n := by
  intro n; induction n with
  | zero => intro xE hx; cases xE <;> simp [iletDepth] at hx
  | succ m ihM =>
    intro curE hDep bs bsV ptrs fvStL dynL HL AL FL mL e fd fs fc capB
      hReb hVlen hVfst hNd hFresh hNotΔ0 hTyInst hValInst hDomBvr hDomNo hDomS7 hStore hDomRels
      htok hPlen hPtrs hLe0 hDisj0 hSt0L hSt1L hLpL hRecL hMaxL hFvL hmL hCpL heL hReL
      hBvrC hNoC hS7C hIo0C hIo1C
    by_cases hL : ∃ ln t v b nd, curE = .letE ln t v b nd
    · obtain ⟨ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩ := hL
      have hDepB : iletDepth bodyRaw = m := by simpa [iletDepth] using hDep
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
      let tyInst := tyRaw.instantiatePure 0 fvs true
      let valInst := valRaw.instantiatePure 0 fvs true
      have hlcTy : lkExprLC tyInst := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
          (e := tyRaw) (off := 0)
          (by simp only [fvs, fids, List.length_map, Nat.zero_add]; exact hBvrC.1.1)
        unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
      have hlcVal : lkExprLC valInst := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
          (e := valRaw) (off := 0)
          (by simp only [fvs, fids, List.length_map, Nat.zero_add]; exact hBvrC.1.2)
        unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
      have hNoTy : tcNoLitProjMData tyInst = true :=
        v2Tc4_noLitProjMData_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) tyRaw 0 hNoC.1.1
      have hNoVal : tcNoLitProjMData valInst = true :=
        v2Tc4_noLitProjMData_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) valRaw 0 hNoC.1.2
      have hS7Ty : v2Sort7Type lps v tyInst :=
        v2Sort7Type_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS7C.1
      have hS6Val : v2Sort6Bound lps v valInst :=
        v2Sort6Bound_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS7C.2.1
      have hFvSub : ∀ (raw : LkExpr),
          (∀ id, v2LkExprHasFVar id raw → v2LkExprHasFVar id e0E) →
          ∀ id, v2LkExprHasFVar id (raw.instantiatePure 0 fvs true) →
            Δcur.lookupFVar id ≠ none := by
        intro raw hsub id hid
        rcases v2LkExprHasFVar_instPure fvs true raw 0 hid with hd | ⟨a, ha, hai⟩
        · refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) (hFvIn0 id (hsub id hd))
          subst hEq; obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
          have h1 := hVfst j (by omega); rw [hpeq] at h1
          exact hFresh bs[j] (List.getElem_mem (by omega)) (h1 ▸ hsub _ hd)
        · obtain ⟨fid, hfid, rfl⟩ := List.mem_map.mp ha
          dsimp only [v2LkExprHasFVar] at hai; subst hai
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfid
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          exact hVfst j hj ▸
            v2_lookupFVar_ofBinders_mem (List.getElem_mem (by omega : j < bsV.length))
      have hFvTy : ∀ id, v2LkExprHasFVar id tyInst → Δcur.lookupFVar id ≠ none :=
        hFvSub tyRaw fun id h =>
          hReb ▸ (v2Ilet_hasFVar_rebuild bs (.letE ln tyRaw valRaw bodyRaw nd)).mpr
            (Or.inr (Or.inl h))
      have hFvVal : ∀ id, v2LkExprHasFVar id valInst → Δcur.lookupFVar id ≠ none :=
        hFvSub valRaw fun id h =>
          hReb ▸ (v2Ilet_hasFVar_rebuild bs (.letE ln tyRaw valRaw bodyRaw nd)).mpr
            (Or.inr (Or.inr (Or.inl h)))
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
          v2Ilet_clean_err (extInv := extInv) hClean extMono extFramed hm0 hm1 hSave htok hle'
            hdisj' hst0' hst1' hlp' hrec' hmax' hfv' hm'
            fun ok r err fv1 dy1 H2 m2 hst hfv hm2 hF =>
              hQ ok r err fv1 dy1 H2 m2 hst hfv hm2 fun hok => (hF hok).elim
      dsimp only [leanTcInferLetLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (ilet_tag_letE_eq8 hmL heL ?_)
      intro _; dsimp only
      rw [ite_eq_left rfl]
      dsimp only [IletAfterChkK, cGet, cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hmL heL hReL
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩))))))))))))))
          fun lTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL1 _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      have htyRawL := hL1 ln tyRaw valRaw bodyRaw nd rfl rfl
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
        hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_instRev_objVec_ok htok hmL extMono extFramed hM0 htyRawL hBvrFvs
          fun tyRawP H2 m2 hst2 hm2 htyL2 hD2 => ?_)
      dsimp only; have hm2' := hm2 hD2
      have hst02 : MsStep cfg.R_env R0 H0 H2 :=
        msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hSt0L
          (msStep_drop_add1 (msStep_drop_list hst2))
      have hst12 : MsStep cfg.R_env R_base H1 H2 :=
        msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hSt1L (msStep_drop_list hst2)
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2'
        (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
          hCleanErr hLe0 hDisj0
            (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02
              (msStep_of_heapExt hext3))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12
              (msStep_of_heapExt hext3))
            (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
            hFvL hm3)
        (fun htyNe hm2Ok => ?_)
      have htyL2Ok := htyL2 htyNe
      have he2 : LiveExprIn H2 e (.letE ln tyRaw valRaw bodyRaw nd) :=
        liveExprIn_mono_on hst2 (heapClosed_reach HL _) hReL heL
      have hRe2 : RcReachMs cfg.R_env (rcAdd1 R_cur tyRawP) H2 e := by
        have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (ilet_live_full hmL)
        exact reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
          hst2 (fun _ h => TwoZoneReach.root h) _ hReL)
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_ctorGet (by decide) (by decide) (v2Sem_to_roDisj hm2Ok)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2Ok he2 hRe2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, ln, tyRaw, valRaw, bodyRaw, nd, rfl⟩)))))))))))))))
          fun lVal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hvalRawL := hL2 ln tyRaw valRaw bodyRaw nd rfl rfl
      have hBvrFvs2 : LkExprListLiveBvr H2 fvs ptrs :=
        v2_liveBvr_of_fvars (by simp [fids, hPlen]) fun j hj => by
          have hp := hPtrs j hj
          simpa [fids] using liveExprIn_mono_on hst2 (heapClosed_reach HL _) hp.2 hp.1
      have hm2Swap : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
          H2 (rcAddList (rcAdd1 R_base tyRawP) ptrs) AL FL Δcur k m2 := by
        rwa [rcAddList_add1_comm]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 [i64])
        hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm2Swap)
        (v2Sem_instRev_objVec_ok htok hm2Swap extMono extFramed hM0 hvalRawL hBvrFvs2
          fun valRawP H2b m2b hst2b hm2b hvalL2b hD2b => ?_)
      dsimp only
      have hm2b' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
          H2b (if valRawP = 0#64 then rcAdd1 R_cur tyRawP
            else rcAdd1 (rcAdd1 R_cur tyRawP) valRawP)
          AL FL Δcur k m2b := by
        have h := hm2b hD2b
        by_cases hv0 : valRawP = 0#64
        · rw [ite_eq_left hv0] at h ⊢; rwa [rcAddList_add1_comm] at h
        · rw [ite_eq_right hv0] at h ⊢; rwa [rcAddList_add1_comm] at h
      have hst2bC : MsStep cfg.R_env (rcAdd1 R_cur tyRawP) H2 H2b :=
        rcAddList_add1_comm R_base ptrs tyRawP ▸ hst2b
      have hstL2b : MsStep cfg.R_env R_cur HL H2b :=
        msStep_trans (v2Sem_to_noDangling hmL) (ilet_live_full hmL) hst2 (msStep_drop_add1 hst2bC)
      have hst02b : MsStep cfg.R_env R0 H0 H2b :=
        msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02
          (msStep_drop_add1 (msStep_drop_list (msStep_drop_add1 hst2bC)))
      have hst12b : MsStep cfg.R_env R_base H1 H2b :=
        msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12
          (msStep_drop_list (msStep_drop_add1 hst2bC))
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm2b'
        (fun ec H3 m3 dyn3 hr0 hext3 hdy3 hm3 => by
          dsimp only [cDec]
          refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
            hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
            (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ Ha ma hsta hma hDa => ?_)
          have hm2bz : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
              H2b (rcAdd1 R_cur tyRawP) AL FL Δcur k m2b := by
            simpa only [hr0, ↓reduceIte] using hm2b'
          have hst2ba : MsStep cfg.R_env R_base H2b Ha :=
            msStep_trans (v2Sem_to_noDangling hm2bz)
              (fun q hq => ilet_live_full hm2bz q (ilet_supp_add1 (ilet_supp_list hq)))
              (msStep_of_heapExt hext3) (msStep_drop_list hsta)
          exact hCleanErr hLe0 hDisj0
            (msStep_trans (v2Sem_to_noDangling hm0) (ilet_live_full hm0) hst02b
              (msStep_drop_add1 hst2ba))
            (msStep_trans (v2Sem_to_noDangling hm1) (ilet_live_full hm1) hst12b hst2ba)
            (hdy3.2.2.2.1.trans hLpL) (hdy3.2.2.2.2.1.trans hRecL) (hdy3.2.2.2.2.2.1.trans hMaxL)
            hFvL (hma hDa))
        (fun hvalNe hm2bOk => ?_)
      have htyL2b : LiveExprIn H2b tyRawP tyInst :=
        liveExprIn_mono_on hst2bC (heapClosed_reach H2 _) reach_add1_root htyL2Ok
      have hvalL2bOk := hvalL2b hvalNe
      cases io
      · simp only [↓reduceIte]
        exact ilet_loop_ioFalse_ty (extInv := extInv) G hvPos hcl hLkNi hNoSh hClean hAccel hUnfold
          extMono extFramed ih hk hm0 hm1 hSave hFvIn0 hQ hVlen hPlen
          ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
           hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL, hBvrC.1.1, hBvrC.1.2, hBvrC.2,
           hfvsEq ▸ hNoTy, hfvsEq ▸ hNoVal, hNoC.2, hfvsEq ▸ hlcTy, hfvsEq ▸ hlcVal,
           hfvsEq ▸ hS7Ty, hfvsEq ▸ hS6Val, hS7C.2.2,
           fun _ => ⟨(hIo0C rfl).1.2.2, hLpL ▸ (hIo0C rfl).2.1, (hIo0C rfl).2.2.2.2⟩⟩
          (fun {bs' bsV' ptrs' fvSt' dyn' H' A' F' m' e' fd' fs' fc' capB'} => by
            rw [hDepB]
            exact ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (ptrs := ptrs') (fvStL := fvSt')
              (dynL := dyn') (HL := H') (AL := A') (FL := F') (mL := m') (e := e')
              (fd := fd') (fs := fs') (fc := fc') (capB := capB'))
          hDisj0 hstL2b hst02b hst12b hLpL hRecL hMaxL hFvL hm2bOk hCpL
          (hfvsEq ▸ htyL2b) (hfvsEq ▸ hvalL2bOk)
          (hIo0C rfl).1.1 (hIo0C rfl).2.2.1 (hIo0C rfl).2.2.2.1
          (hfvsEq ▸ hFvTy) (hfvsEq ▸ hFvVal) (fun {_ _ _ _ _} => hCleanErr)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rcases hIo1C rfl with ⟨cur', Tcur, htrCur, hcbCur, hTCur⟩ | ⟨_, _, hc, _⟩
        · cases htrCur with
          | @letE _ _ _ _ _ _ ty' val' _ _ htrTyRaw htrValRaw _ _ htrBodyRaw =>
            cases hcbCur with
            | @letE _ _ _ _ _ _ tyc' valc' _ uT hcbTyRaw hcbValRaw
                huTLe htySort hvalT hcbBodyRaw =>
              have hEqT : ty' = tyc' := v2Ilet_trExprS_eq_trCastB hLkNi htrTyRaw hcbTyRaw
              subst tyc'
              have hEqV : val' = valc' := v2Ilet_trExprS_eq_trCastB hLkNi htrValRaw hcbValRaw
              subst valc'
              have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ0.entries) = Δcur.toVCtx := by
                simp only [Δcur, VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append,
                  vLCtxToVCtx_ofBinders]
              have hndV : (bsV.map Prod.fst).Nodup := by
                have : bsV.map Prod.fst = fids := by
                  apply List.ext_getElem (by simp [fids, hVlen]); intro i hi1 hi2
                  simp only [List.length_map] at hi1; simpa [fids] using hVfst i (hVlen ▸ hi1)
                rw [this]; exact hNd
              have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
                apply List.ext_getElem (by simp [fvs, fids, hVlen]); intro i hi1 hi2
                simp only [List.length_map] at hi1; simpa [fvs, fids] using hVfst i (hVlen ▸ hi1)
              have hFrTy : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tyRaw :=
                  fun p hp => by
                obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
                have h1 := hVfst j (by omega); rw [hpeq] at h1
                exact v2_noFVar_of_not_hasFVar fun hf =>
                  hFresh bs[j] (List.getElem_mem (by omega))
                    (h1 ▸ hReb ▸ (v2Ilet_hasFVar_rebuild bs (.letE ln tyRaw valRaw bodyRaw nd)).mpr
                      (Or.inr (Or.inl hf)))
              have hFrVal : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 valRaw :=
                  fun p hp => by
                obtain ⟨j, hj, hpeq⟩ := List.mem_iff_getElem.mp hp
                have h1 := hVfst j (by omega); rw [hpeq] at h1
                exact v2_noFVar_of_not_hasFVar fun hf =>
                  hFresh bs[j] (List.getElem_mem (by omega))
                    (h1 ▸ hReb ▸ (v2Ilet_hasFVar_rebuild bs (.letE ln tyRaw valRaw bodyRaw nd)).mpr
                      (Or.inr (Or.inr (Or.inl hf))))
              have htrTyInst : TrExprS env cfg.lkenv lps Δcur tyInst ty' := by
                dsimp only [tyInst]; rw [← hfvsV]
                exact trExprS_instantiateRev_fvars hndV hFrTy (hVlen.symm ▸ hBvrC.1.1) htrTyRaw
              have hcbTyInst : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  cfg.lkenv lps v Δcur tyInst ty' := by
                dsimp only [tyInst]; rw [← hfvsV]
                exact trExprCastB_instantiateRev_fvars hndV hFrTy (hVlen.symm ▸ hBvrC.1.1) hcbTyRaw
              have htrValInst : TrExprS env cfg.lkenv lps Δcur valInst val' := by
                dsimp only [valInst]; rw [← hfvsV]
                exact trExprS_instantiateRev_fvars hndV hFrVal (hVlen.symm ▸ hBvrC.1.2) htrValRaw
              have hcbValInst : TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  cfg.lkenv lps v Δcur valInst val' := by
                dsimp only [valInst]; rw [← hfvsV]
                exact trExprCastB_instantiateRev_fvars hndV hFrVal (hVlen.symm ▸ hBvrC.1.2)
                  hcbValRaw
              exact ilet_afterChk (extInv := extInv) (ty' := ty') (val' := val') (uT := uT)
                hLkNi hClean extMono extFramed hm0 hm1 hSave hFvIn0 hQ hVlen hPlen
                ⟨hReb, hVfst, hNd, hFresh, hNotΔ0, hTyInst, hValInst, hDomBvr, hDomNo, hDomS7,
                 hStore, hDomRels, htok, hPtrs, hLe0, hmL, heL, hReL,
                 hBvrC.1.1, hBvrC.1.2, hBvrC.2,
                 by rw [← hfvsEq]; exact hNoTy, by rw [← hfvsEq]; exact hNoVal, hNoC.2,
                 by rw [← hfvsEq]; exact hlcTy, by rw [← hfvsEq]; exact hlcVal,
                 by rw [← hfvsEq]; exact hS7Ty, by rw [← hfvsEq]; exact hS6Val,
                 hS7C.2.2, fun h => Bool.noConfusion h⟩
                ⟨fun _ _ h => h, hDisj0, hstL2b, hst02b, hst12b, hLpL, hRecL, hMaxL, hFvL,
                 hm2bOk, hCpL,
                 by rw [← hfvsEq]; exact htyL2b, by rw [← hfvsEq]; exact hvalL2bOk,
                 by rw [← hfvsEq]; exact htrTyInst, by rw [← hfvsEq]; exact hcbTyInst,
                 by rw [← hfvsEq]; exact htrValInst, by rw [← hfvsEq]; exact hcbValInst,
                 huTLe, hVCtxEq ▸ htySort, hVCtxEq ▸ hvalT, fun h => Bool.noConfusion h,
                 fun _ => Or.inl ⟨cur', Tcur,
                  by simpa [VLCtx.pushLet, vLCtxAnonOfBinders, List.reverse_append]
                    using htrBodyRaw,
                  by simpa [VLCtx.pushLet, vLCtxAnonOfBinders, List.reverse_append]
                    using hcbBodyRaw,
                  by simpa [VLCtx.toVCtx, vLCtxToVCtx, vLCtxAnonOfBinders, List.reverse_append]
                    using hTCur⟩⟩
                (fun {bs' bsV' ptrs' fvSt' dyn' H' A' F' m' e' fd' fs' fc' capB'} => by
                  rw [hDepB]
                  exact ihM bodyRaw hDepB (bs := bs') (bsV := bsV') (ptrs := ptrs')
                    (fvStL := fvSt') (dynL := dyn') (HL := H') (AL := A') (FL := F') (mL := m')
                    (e := e') (fd := fd') (fs := fs') (fc := fc') (capB := capB'))
        · cases hc
    · have hNL : ∀ ln t v b nd, curE ≠ .letE ln t v b nd :=
        fun ln t v b nd h => hL ⟨ln, t, v, b, nd, h⟩
      dsimp only [leanTcInferLetLoop, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_objTag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL heL
          fun tag _ _ _ _ _ _ _ _ h8 _ _ _ _ => ?_)
      dsimp only; intro _
      have hne8 : tag ≠ 8#32 := fun h => by
        obtain ⟨ln, t, v, b, nd, hc⟩ := h8 h; exact hNL ln t v b nd hc
      rw [ite_eq_right hne8]
      exact v2Ilet_exit_branch G hmE hConst hvPos hcl hLkNi hClean hMkPi extMono extFramed ih
        hk hM0 hm0 hm1 hSave hFvIn0 hQ hReb hVlen hVfst hNd hFresh hNotΔ0 hTyInst hValInst hDomBvr
        hDomNo hDomS7 hStore hDomRels htok hPlen hPtrs hLe0 hDisj0 hSt0L hSt1L hLpL hRecL hMaxL
        hFvL hmL hCpL heL hBvrC hNoC hS7C hIo0C hIo1C

public section

/-- Rank 5 (`kBudget 0 k 5 0`): `lean__tc_infer_let` for BOTH `io = false` and `io = true`! -/
theorem v2Rank_inferLet {ro : RoState} {Ψ : CodeSpecEnv}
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
    {e : BitVec 64} {io : Bool} {nm : LkName} {tyE valE bodyE : LkExpr} {nd : Bool}
    {m : Mem 64} {Q : Post tExpE} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hS7 : v2Sort7Type lps v (.letE nm tyE valE bodyE nd))
    (he : LiveExprIn H e (.letE nm tyE valE bodyE nd)) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC (.letE nm tyE valE bodyE nd))
    (hNo : tcNoLitProjMData (.letE nm tyE valE bodyE nd) = true)
    (hIo0 : io = false → v2Sort6Bound lps v (.letE nm tyE valE bodyE nd) ∧ dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.letE nm tyE valE bodyE nd) ∧
      ∀ id, v2LkExprHasFVar id (.letE nm tyE valE bodyE nd) → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → ∃ e' T, TrExprS env cfg.lkenv lps Δ (.letE nm tyE valE bodyE nd) e' ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        Δ (.letE nm tyE valE bodyE nd) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ rTyE, LiveExprIn H' r rTyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.letE nm tyE valE bodyE nd) rTyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 5 0) "lean__tc_infer_let" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_let ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  have hEq : kBudget 0 k 5 0 = (kBudget 0 k 5 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_inferRem_intro hFn ?_
  change leanTcInferLetSpec (lkTcFullStepPrev Γext (kBudget 0 k 5 0 - 1))
    (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferLetSpec, mRd64]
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
  have hFvIn0 : ∀ id, v2LkExprHasFVar id (.letE nm tyE valE bodyE nd) → Δ.lookupFVar id ≠ none := by
    cases io
    · exact (hIo0 rfl).2.2.2
    · obtain ⟨e', _, htr, _, _⟩ := hIo1 rfl
      exact v2TrExprS_hasFVar_lookup hNo htr
  refine ⟨iletDepth (.letE nm tyE valE bodyE nd),
    ilet_loop G hmE hConst hvPos hcl hLkNi hNoSh hClean hAccel hUnfold hMkPi extMono extFramed ih
      hk hM0 hm hm1 hSave1 hFvIn0 hQ (iletDepth (.letE nm tyE valE bodyE nd))
      (.letE nm tyE valE bodyE nd) rfl (bs := []) (bsV := []) (ptrs := [])
      rfl rfl (fun _ hj => by cases hj) List.nodup_nil (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ hj => by cases hj) (fun _ hj => by cases hj)
      (fun _ hj => by cases hj) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ hj => by cases hj)
      (objVecTok_empty A F) rfl (fun _ hj => by cases hj) (fun _ _ h => h) (fun _ _ h _ => h)
      (msStep_of_heapExt hext1) (msStep_refl _ _ _) rfl rfl rfl hFv7 hm1 hCp
      (liveExprIn_mono hext1.1 he)
      (reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
        ⟨(liveFootprint_reach (v2Sem_to_noDangling hm) (ilet_live_full hm)).2,
         (liveFootprint_reach (v2Sem_to_noDangling hm) (ilet_live_full hm)).1⟩
        (msStep_of_heapExt hext1) (fun _ h => TwoZoneReach.root h) _ hRe))
      (by simpa [lkExprLC] using hlc) hNo hS7
      (fun hio0 => ⟨(hIo0 hio0).1, (hIo0 hio0).2.1, (hIo0 hio0).2.2.1⟩)
      (fun hio1 => Or.inl (hIo1 hio1))⟩

end

#assert_std3 v2Rank_inferLet

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLet
