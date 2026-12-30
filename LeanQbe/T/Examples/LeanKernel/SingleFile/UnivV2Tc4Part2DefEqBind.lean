/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBindMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqLower
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferMeta
import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19f: `is_def_eq_binding` (`rk = 2`) &
`quick_is_def_eq` (`rk = 3`) (`SingleFile/UnivV2Tc4Part2DefEqBind`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2_mObjVecPushExpr`: exact-RC `mObjVecPushExpr` on `v2TcSemInvB` + `ObjVecTok`.
2. `v2Rank_isDefEqBinding` (`rk = 2`): `lean__tc_is_def_eq_binding` (peeling arbitrary `.lam` or
   `.forallE` telescopes, handling both fresh fvars and `lkDontCareExpr` entries!).
3. `v2Rank_quickIsDefEq` (`rk = 3`): `lean__tc_quick_is_def_eq` (pointer eq, `lk_expr_eqv`,
   `s0` `.defEq` pset hit, `is_def_eq_binding`, `.sort` `lk_level_is_equivalent`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBind

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.DefEq TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpBase (rcAddList)
open UnivAlgExprWpCtors (lkDontCareExpr)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn SfPsetSlot)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkHeapNoDanglingH LkLiveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs ObjVecTok
  objVecTok_empty)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprFVarsGenFresh v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivTcInferCoreWpBase2 (lkExpr_instantiatePure_bvr_le)
open UnivV2Tc4Part2WhnfMeta (v2Tc4_noLitProjMData_instPure)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2DefEqLower
open UnivV2Tc4Part2DefEqMeta
open UnivV2Tc4Part2DefEqBindMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqBind leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mext_tag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_get : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_inc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_dec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_hasLB :
    Extern.mk "lk_expr_has_loose_bvars" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_binderInfo :
    Extern.mk "lk_expr_binder_info" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cdeclFresh :
    Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1 ∈
      lkTcFullRecMod.externs := by mext
private theorem mext_mkDontCare :
    Extern.mk "lk_tc_mk_dont_care" t1 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_instRev :
    Extern.mk "lk_expr_instantiate_rev" t4 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_objVecFree :
    Extern.mk "lk_tc_obj_vec_free" t3 [] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_vecNextCap :
    Extern.mk "lk_tc_vec_next_cap" t2 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_u64VecAlloc :
    Extern.mk "lk_tc_u64_vec_alloc" t3 [i64] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_exprEqv :
    Extern.mk "lk_expr_eqv" t4 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_psetContains :
    Extern.mk "lk_expr_pset_contains" t5 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_lvlEquiv :
    Extern.mk "lk_level_is_equivalent" t4 [i32] ∈ lkTcFullRecMod.externs := by mext

private theorem db_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem db_supp_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)} {q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAddList R ps)) q := by
  induction ps with
  | nil => exact h
  | cons p tl ih => exact db_supp_add1 ih

private theorem db_msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => db_supp_add1 hq)

private theorem db_msStep_drop_list {R_env R : BitVec 64 → Nat} {ps : List (BitVec 64)}
    {H0 H1 : LkHeapMap} (h : MsStep R_env (rcAddList R ps) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => db_supp_list hq)

private theorem db_reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem db_reach_weaken_add1 {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  heapReach_mono_root (fun _ hq => db_supp_add1 hq) p h

private theorem db_reach_weaken_list {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {ps : List (BitVec 64)} {p : BitVec 64}
    (h : RcReachMs R_env R H p) : RcReachMs R_env (rcAddList R ps) H p :=
  heapReach_mono_root (fun _ hq => db_supp_list hq) p h

private theorem db_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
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

private theorem db_wf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

private theorem db_callStep_of_heapExt {cfg Δ fvSt dyn R H1 H2} (h : LkHeapExt H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, msStep_of_heapExt h, rfl, rfl, rfl, rfl, rfl⟩

private theorem db_callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem rcAddList_snoc (R : BitVec 64 → Nat) (ps : List (BitVec 64)) (x : BitVec 64) :
    rcAddList R (ps ++ [x]) = rcAdd1 (rcAddList R ps) x := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    rw [List.cons_append]; simp only [rcAddList, ih]
    funext q; unfold rcAdd1; omega

private theorem db_rcAddList_mem {R0 : BitVec 64 → Nat} {ps : List (BitVec 64)} {p : BitVec 64}
    (hp : p ∈ ps) : 0 < rcAddList R0 ps p := by
  induction ps with
  | nil => cases hp
  | cons q tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [rcAddList, rcAdd1, ↓reduceIte]; omega
    · simp only [rcAddList, rcAdd1]; have := ih htl; split <;> omega

private theorem db_reach_of_heapLe {R : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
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

private def db_bindDepth (isLam : Bool) : LkExpr → Nat
  | .lam _ _ b _ => if isLam then db_bindDepth true b + 1 else 0
  | .forallE _ _ b _ => if isLam then 0 else db_bindDepth false b + 1
  | _ => 0

private theorem db_listLive_snoc {H : LkHeapMap} {es : List LkExpr} {ps : List (BitVec 64)}
    {e : LkExpr} {p : BitVec 64}
    (hl : LkExprListLiveBvr H es ps) (he : LiveExprIn H p e) :
    LkExprListLiveBvr H (es ++ [e]) (ps ++ [p]) := by
  induction es generalizing ps with
  | nil => cases ps with | nil => exact ⟨he, trivial⟩ | cons _ _ => exact hl.elim
  | cons hd tl ih =>
    cases ps with
    | nil => exact hl.elim
    | cons p0 ptl => exact ⟨hl.1, ih hl.2⟩

private theorem db_listLive_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H0 H1) (hclS : HeapClosed H0 S) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H0 es ps → (∀ p ∈ ps, S p) → LkExprListLiveBvr H1 es ps
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | _ :: _, p :: _, ⟨h1, h2⟩, hall =>
    ⟨liveExprIn_mono_on hle hclS (hall p List.mem_cons_self) h1,
     db_listLive_mono_on hle hclS h2 fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩

private theorem db_suppClosed_of_ctx {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt fvSt' dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (hLe : SfFVarStore.Le fvSt fvSt') :
    v2FVarSuppClosed fvSt' (fun id => Δ.lookupFVar id ≠ none) := by
  refine ⟨fun id tyE hfv' hlu j hj => ?_,
    fun id tyE valE hfv' hlu => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have hne := v2Tc4_lookupFVar_in_store hm id hlu
    cases h0 : fvSt id with
    | none => exact absurd h0 hne
    | some d =>
      have hEq := hLe id d h0; rw [hEq] at hfv'; injection hfv' with hd; subst hd
      cases hlk : Δ.lookupFVar id with
      | none => exact absurd hlk hlu
      | some e0 =>
        obtain ⟨_, _, _, _, htrT, _, _, _⟩ := hCp.1 id (.cdecl tyE) e0 h0 hlk
        exact v2TrExprS_hasFVar_lookup_any htrT j hj
  · have hne := v2Tc4_lookupFVar_in_store hm id hlu
    cases h0 : fvSt id with
    | none => exact absurd h0 hne
    | some d =>
      have hEq := hLe id d h0; rw [hEq] at hfv'; injection hfv' with hd; subst hd
      cases hlk : Δ.lookupFVar id with
      | none => exact absurd hlk hlu
      | some e0 =>
        obtain ⟨_, _, _, _, _, _, _, htrT, _, _, _, _, _⟩ := hCp.1 id (.ldecl tyE valE) e0 h0 hlk
        exact v2TrExprS_hasFVar_lookup_any htrT j hj
  · have hne := v2Tc4_lookupFVar_in_store hm id hlu
    cases h0 : fvSt id with
    | none => exact absurd h0 hne
    | some d =>
      have hEq := hLe id d h0; rw [hEq] at hfv'; injection hfv' with hd; subst hd
      cases hlk : Δ.lookupFVar id with
      | none => exact absurd hlk hlu
      | some e0 =>
        obtain ⟨_, _, _, _, _, _, _, _, htrV, _, _, _, _⟩ := hCp.1 id (.ldecl tyE valE) e0 h0 hlk
        exact v2TrExprS_hasFVar_lookup_any htrV j hj

private theorem db_fvarsFresh_of_inStore {pfx0 pfx ng0 ngIdx fvSt}
    (hWfFv : v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt) :
    ∀ {eE : LkExpr}, tcNoLitProjMData eE = true →
      (∀ id, v2LkExprHasFVar id eE → fvSt id ≠ none) →
      lkExprFVarsGenFresh pfx ngIdx eE ∧
        (lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE) := by
  intro eE; induction eE with
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _; exact ⟨trivial, fun h => by simp [lkExprNoFVar] at h⟩
  | fvar id =>
    intro _ hin
    have hne := hin id rfl
    cases hfv : fvSt id with
    | none => exact absurd hfv hne
    | some d => exact ⟨(hWfFv id d hfv).2, fun _ => (hWfFv id d hfv).1⟩
  | app _ _ ihf iha =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hf := ihf hNo.1 fun id h => hin id (Or.inl h)
    have ha := iha hNo.2 fun id h => hin id (Or.inr h)
    refine ⟨⟨hf.1, ha.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with hf0 | ha0
    · exact hf.2 hf0 hfr.1
    · exact ha.2 ha0 hfr.2
  | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hd := ihd hNo.1 fun id h => hin id (Or.inl h)
    have hb := ihb hNo.2 fun id h => hin id (Or.inr h)
    refine ⟨⟨hd.1, hb.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with hd0 | hb0
    · exact hd.2 hd0 hfr.1
    · exact hb.2 hb0 hfr.2
  | letE _ _ _ _ _ iht ihv ihb =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have ht := iht hNo.1.1 fun id h => hin id (Or.inl h)
    have hv := ihv hNo.1.2 fun id h => hin id (Or.inr (Or.inl h))
    have hb := ihb hNo.2 fun id h => hin id (Or.inr (Or.inr h))
    refine ⟨⟨ht.1, hv.1, hb.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with (ht0 | hv0) | hb0
    · exact ht.2 ht0 hfr.1
    · exact hv.2 hv0 hfr.2.1
    · exact hb.2 hb0 hfr.2.2
  | mdata _ _ _ | proj _ _ _ _ => intro hNo; simp [tcNoLitProjMData] at hNo

private theorem db_tag_of_bind (isLam : Bool) {e : LkExpr} {tk : BitVec 32} {nm d b bi}
    (heq : e = if isLam then .lam nm d b bi else .forallE nm d b bi)
    (h0 : tk = 0#32 → ∃ i, e = .bvar i) (h1 : tk = 1#32 → ∃ n, e = .fvar n)
    (h2 : tk = 2#32 → ∃ n, e = .mvar n) (h3 : tk = 3#32 → ∃ u, e = .sort u)
    (h4 : tk = 4#32 → ∃ n us, e = .const n us) (h5 : tk = 5#32 → ∃ f a, e = .app f a)
    (h6 : tk = 6#32 → ∃ n d b bi, e = .lam n d b bi)
    (h7 : tk = 7#32 → ∃ n d b bi, e = .forallE n d b bi)
    (h9 : tk = 9#32 → ∃ l, e = .lit l) (h10 : tk = 10#32 → ∃ m x, e = .mdata m x)
    (h11 : tk = 11#32 → ∃ t i s, e = .proj t i s)
    (hAll : (tk = 0#32 ∨ tk = 3#32 ∨ tk = 2#32 ∨ tk = 7#32 ∨ tk = 4#32 ∨ tk = 6#32 ∨
        tk = 9#32 ∨ tk = 10#32 ∨ tk = 1#32 ∨ tk = 11#32 ∨ tk = 5#32) ∨
      ∃ n t v b nd, e = .letE n t v b nd) :
    tk = if isLam then 6#32 else 7#32 := by
  subst heq
  rcases hAll with hTag | ⟨_, _, _, _, _, hL⟩
  · rcases hTag with h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨_, hc⟩ := h0 h; cases isLam <;> cases hc
    · obtain ⟨_, hc⟩ := h3 h; cases isLam <;> cases hc
    · obtain ⟨_, hc⟩ := h2 h; cases isLam <;> cases hc
    · cases isLam with | false => exact h | true => obtain ⟨_, _, _, _, hc⟩ := h7 h; cases hc
    · obtain ⟨_, _, hc⟩ := h4 h; cases isLam <;> cases hc
    · cases isLam with | true => exact h | false => obtain ⟨_, _, _, _, hc⟩ := h6 h; cases hc
    · obtain ⟨_, hc⟩ := h9 h; cases isLam <;> cases hc
    · obtain ⟨_, _, hc⟩ := h10 h; cases isLam <;> cases hc
    · obtain ⟨_, hc⟩ := h1 h; cases isLam <;> cases hc
    · obtain ⟨_, _, _, hc⟩ := h11 h; cases isLam <;> cases hc
    · obtain ⟨_, _, hc⟩ := h5 h; cases isLam <;> cases hc
  · cases isLam <;> cases hL

private theorem db_inst_bind (isLam : Bool) (n : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (substs : List LkExpr) :
    (if isLam then LkExpr.lam n d b bi else .forallE n d b bi).instantiatePure 0 substs true =
      if isLam then .lam n (d.instantiatePure 0 substs true) (b.instantiatePure 1 substs true) bi
      else .forallE n (d.instantiatePure 0 substs true) (b.instantiatePure 1 substs true) bi := by
  cases isLam with
  | false => exact v2Bind_instRev_forallE ..
  | true => exact v2Bind_instRev_lam ..

public section

/-! ## 1. Exact-RC `mObjVecPushExpr` on `v2TcSemInvB` -/

theorem v2_mObjVecPushExpr {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A_base F_base A F Δ k
      data sz cap capB ptrs o m}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R o) A F Δ k m)
    (hFail : ∀ H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m' →
      cont data sz cap 0#32 m')
    (hOk : ∀ d' c' capB' A' F' m',
      ObjVecTok A_base F_base d' (sz + 1#64) c' capB' (ptrs ++ [o]) A' F' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R o) A' F' Δ k m' →
      cont d' (sz + 1#64) c' 1#32 m') :
    mObjVecPushExpr (lkTcFullStepPrev Γext n) cfg.rt data sz cap o cont m := by
  dsimp only [mObjVecPushExpr]
  have hStore : ∀ {d c cB A1 F1 m1},
      ObjVecTok A_base F_base d sz c cB ptrs A1 F1 → sz.toNat < c.toNat →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R o) A1 F1 Δ k m1 →
      mWr64 (d + sz * 8#64) o (cDec (lkTcFullStepPrev Γext n) cfg.rt 1#64
        (cont d (sz + 1#64) c 1#32)) m1 := by
    intro d c cB A1 F1 m1 htok1 hlt1 hm1
    dsimp only [mWr64, cDec]
    obtain ⟨old, R0, hR0, hUpd⟩ := v2Sem_inv_objVec_push64 htok1 hlt1 hm1
    obtain ⟨R0', hR0', hR0'Upd⟩ := v2_cell64_roDisj hR0 (v2Sem_to_roDisj hm1)
    refine ⟨old, R0', hR0', fun m2 hm2 => ?_⟩
    obtain ⟨hm2R, hD2⟩ := hR0'Upd _ m2 hm2
    obtain ⟨htok2, hm2'⟩ := hUpd o m2 hm2R hD2
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_dec_scalar_ok hm2' fun _ _ => hOk d c cB A1 _ m2 htok2 hm2')
  have hDoFail : ∀ {m1}, v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R o) A F Δ k m1 →
      cDec (lkTcFullStepPrev Γext n) cfg.rt o
        (cDec (lkTcFullStepPrev Γext n) cfg.rt 1#64 (cont data sz cap 0#32)) m1 := by
    intro m1 hm1; dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm1)
      (v2Sem_dec_ok (extInv := extInv) hm1 extMono extFramed fun _ H' m' hst hm' hD' => ?_)
    have hm'' := hm' hD'
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm'')
      (v2Sem_dec_scalar_ok hm'' fun _ _ => hFail H' m' hst hm'')
  have hszLeCap : sz.toNat ≤ cap.toNat := htok.2.1
  have hcapLeMax : cap.toNat ≤ 0x01000000 := htok.2.2.1
  by_cases hEq : sz = cap
  · rw [ite_eq_left hEq]
    have hwantToNat : (sz + 1#64).toNat = sz.toNat + 1 := by
      have : sz.toNat + 1 < 2 ^ 64 := by omega
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt this]
    have hUltTrue : cap.ult (sz + 1#64) = true := by
      have h2 := congrArg BitVec.toNat hEq
      simp [BitVec.ult, hwantToNat, h2]
    rw [ite_eq_right (by simp [hUltTrue])]
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_vec_next_cap" t2 [i64])
      hClean mext_vecNextCap (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_vecNextCap_ok fun ncap hnc _ => ?_)
    dsimp only
    by_cases hnc0 : ncap = 0#64
    · rw [ite_eq_left hnc0]; exact hDoFail hm
    · rw [ite_eq_right hnc0]
      obtain ⟨hncGe, hncLe⟩ := hnc hnc0
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_alloc" t3 [i64])
        hClean mext_u64VecAlloc (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_u64VecAlloc_objVec_ok htok hm (by omega) hncLe fun raw m1 hres hD1 => ?_)
      dsimp only
      rcases hres with ⟨rfl, hm1⟩ | ⟨capB', A', F', hrawNe, htok', hm1⟩
      · rw [ite_eq_left rfl]; exact hDoFail (hm1 hD1)
      · rw [ite_eq_right hrawNe]; exact hStore htok' (by omega) (hm1 hD1)
  · rw [ite_eq_right hEq]
    have hlt : sz.toNat < cap.toNat := by
      have : sz.toNat ≠ cap.toNat := fun h => hEq (BitVec.eq_of_toNat_eq h); omega
    exact hStore htok hlt hm

/-! ## 2. Rank 2 (`lean__tc_is_def_eq_binding`) -/

end

section

variable {ro : RoState} {Ψ : CodeSpecEnv} {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg}
  {rawBase : AllocMap}
  {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
  {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
  {pfx0 : LkName} {ng0 : Nat} {Γext : Env} {fl : Nat}
  (G : V2NonIndGEnvState boundedHierarchy8 bud env)
  (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
  (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
  (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hM0 : cfg.M = 0)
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

section

include hM0 hClean extMono extFramed ih

private theorem db_bindFinish
    {fvSt0 fvSt dyn0 dyn H0 H R A0 F0 A F Δ0 Δ k data sz cap capB ptrs substs t s tE sE m Q}
    (hk : k ≤ fl)
    (htok : ObjVecTok A0 F0 data sz cap capB ptrs A F)
    (hInv : SfFVarStore.Le fvSt0 fvSt ∧
      (∀ id d, fvSt id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      (∀ id, Δ0.lookupFVar id ≠ none → Δ.lookupFVar id ≠ none) ∧
      LkHeapNoDanglingH H0 ∧
      (∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H ∧
      dyn.lpP = dyn0.lpP ∧ dyn.recD = dyn0.recD ∧ dyn.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      LkExprListLiveBvr H substs ptrs ∧ (∀ a ∈ substs, lkExprLC a ∧ tcNoLitProjMData a = true) ∧
      tE.structLooseBVarRange ≤ substs.length ∧ sE.structLooseBVarRange ≤ substs.length ∧
      tcNoLitProjMData tE = true ∧ tcNoLitProjMData sE = true ∧
      LiveExprIn H t tE ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H t ∧
      LiveExprIn H s sE ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H s ∧
      v2DefEqSortOk lps v (tE.instantiatePure 0 substs true) (sE.instantiatePure 0 substs true) ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ
        (tE.instantiatePure 0 substs true) (sE.instantiatePure 0 substs true) ∧
      (∀ {fvSt' dyn' H' R' Δ' k' m'},
        SfFVarStore.Le fvSt0 fvSt' →
        (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
        MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R' dyn0.head) A0 F0 Δ' k' m' →
        ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) dyn0.head ⋆ cell64 (cfg.tc + 16#64) dyn0.numIdx ⋆ R2) m'' →
            m''.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with head := dyn0.head, numIdx := dyn0.numIdx }
              H' (rcAdd1 R' dyn'.head) A0 F0 Δ0 k' m''))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAddList (rcAdd1 R dyn0.head) ptrs) A F Δ k m)
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ0 fvSt0 fvSt' dyn0 dyn' R H0 H' →
      SfFVarStore.Le fvSt fvSt' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A0 F0 Δ0 k m' →
      (ok = true → eq = true →
        v2SemDefEqRel bud env cfg.lkenv lps v fvSt'
          (tE.instantiatePure 0 substs true) (sE.instantiatePure 0 substs true)) →
      Q (ok, eq, err, ()) m') :
    leanTcBindFinish (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
      dyn0.head dyn0.numIdx data sz t s Q m := by
  rcases hInv with ⟨hLe0, hDisj0, hLook0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0, hFv, hCp,
    hSubL, hSubOk, hBvrT, hBvrS, hNoT, hNoS, htL, hRt, hsL, hRs, hSortI, hPreI, hSave⟩
  have hCleanExit : ∀ {fvSt' dyn' H' m'} ok eq err,
      SfFVarStore.Le fvSt0 fvSt' →
      SfFVarStore.Le fvSt fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAddList (rcAdd1 R dyn0.head) ptrs) A F Δ k m' →
      (ok = true → eq = true →
        v2SemDefEqRel bud env cfg.lkenv lps v fvSt'
          (tE.instantiatePure 0 substs true) (sE.instantiatePure 0 substs true)) →
      leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
        dyn0.head dyn0.numIdx data sz Q (ok, eq, err, ()) m' := by
    intro fvSt' dyn' H' m' ok eq err hLe0' hLe' hDisj' hst' hlp' hrec' hmax' hFv' hm' hRes
    dsimp only [leanTcBindClean, cCall0]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
      hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_objVecFree_ok (extInv := extInv) htok hm' extMono extFramed
        fun H2 m2 hst2 hm2 hD2 => ?_)
    have hm2' := hm2 hD2
    have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 := msStep_trans hNd0 hLive0 hst' hst2
    have hst02H : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn0.head) H0 H2 :=
      hst02.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢
        split at hq
        · subst_vars; simp; omega
        · simp at hq; omega)
    refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm2'
      (hSave hLe0' hDisj' hst02H hm2') fun H3 m3 hst3 hm3 =>
        hQ ok eq err fvSt' { dyn' with head := dyn0.head, numIdx := dyn0.numIdx } H3 m3
          ⟨hLe0', hDisj', msStep_trans hNd0 (fun q hq => hLive0 q (db_supp_add1 hq))
            (db_msStep_drop_add1 hst02) hst3, rfl, rfl, hlp', hrec', hmax'⟩ hLe' hFv' hm3 hRes
  dsimp only [leanTcBindFinish, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 t1)
    hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_instRev_objVec_ok htok hm extMono extFramed hM0 htL hSubL
      fun tiRaw H1 m1 hst1 hm1 hti hD1 => ?_)
  dsimp only
  have hst01 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H1 :=
    msStep_trans hNd0 hLive0 hst0 (db_msStep_drop_list hst1)
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm1 hD1)
    (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 =>
      hCleanExit false false ec hLe0 (fun _ _ h => h) hDisj0
        (msStep_trans hNd0 hLive0 hst01 (msStep_of_heapExt hext2))
        (hdy2.2.2.2.1.trans hlp0) (hdy2.2.2.2.2.1.trans hrec0) (hdy2.2.2.2.2.2.1.trans hmax0)
        hFv hm2 fun h => by cases h)
    fun htiNe hm1' => ?_
  have htiL := hti htiNe
  have hsL1 : LiveExprIn H1 s sE := liveExprIn_mono_on hst1 (heapClosed_reach H _) hRs hsL
  have hfp := liveFootprint_reach (v2Sem_to_noDangling hm) (db_live_full hm)
  have hRs1 : RcReachMs cfg.R_env (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) tiRaw) H1 s :=
    db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst1
      (fun _ h => TwoZoneReach.root h) _ hRs)
  have hSubL1 : LkExprListLiveBvr H1 substs ptrs :=
    db_listLive_mono_on hst1 (heapClosed_reach H _) hSubL fun p hp =>
      TwoZoneReach.root (by
        have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
        unfold rcSupp rcFull; omega)
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 t1)
    hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm1')
    (v2Sem_instRev_objVec_ok htok hm1' extMono extFramed hM0 hsL1 hSubL1
      fun siRaw H2 m2 hst2 hm2 hsi hD2 => ?_)
  dsimp only
  have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
    msStep_trans hNd0 hLive0 hst01 (db_msStep_drop_list (db_msStep_drop_add1 hst2))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm2 hD2)
    (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
        (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
          hCleanExit false false ec hLe0 (fun _ _ h => h) hDisj0
            (msStep_trans hNd0 hLive0 hst02
              (msStep_trans (v2Sem_to_noDangling (hm2 hD2))
                (fun q hq => db_live_full (hm2 hD2) q (by
                  by_cases h0 : siRaw = 0#64
                  · rw [ite_eq_left h0]; exact db_supp_add1 (db_supp_list hq)
                  · rw [ite_eq_right h0]; exact db_supp_add1 (db_supp_add1 (db_supp_list hq))))
                (msStep_of_heapExt hext3)
                (db_msStep_drop_list hst4)))
            (hdy3.2.2.2.1.trans hlp0) (hdy3.2.2.2.2.1.trans hrec0) (hdy3.2.2.2.2.2.1.trans hmax0)
            hFv (hm4 hD4) fun h => by cases h))
    fun hsiNe hm2' => ?_
  have hsiL := hsi hsiNe
  have htiL2 : LiveExprIn H2 tiRaw (tE.instantiatePure 0 substs true) :=
    liveExprIn_mono_on hst2 (heapClosed_reach H1 _) db_reach_add1_root htiL
  have hfp1 := liveFootprint_reach (v2Sem_to_noDangling hm1') (db_live_full hm1')
  have hRti2 : RcReachMs cfg.R_env
      (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) tiRaw) siRaw) H2 tiRaw :=
    db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst2
      (fun _ h => TwoZoneReach.root h) _ db_reach_add1_root)
  have hlcTi : lkExprLC (tE.instantiatePure 0 substs true) := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
      (fun a ha => (hSubOk a ha).1) (e := tE) (off := 0) (by omega)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hlcSi : lkExprLC (sE.instantiatePure 0 substs true) := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
      (fun a ha => (hSubOk a ha).1) (e := sE) (off := 0) (by omega)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoTi : tcNoLitProjMData (tE.instantiatePure 0 substs true) = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) tE 0 hNoT
  have hNoSi : tcNoLitProjMData (sE.instantiatePure 0 substs true) = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) sE 0 hNoS
  have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
    (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm2' hFv hCp hSortI
      htiL2 hRti2 hsiL db_reach_add1_root hlcTi hlcSi hNoTi hNoSi hPreI
      fun okE eqE errE fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokE => ?_)
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
    (v2Sem_dec_ok (extInv := extInv) hm3 extMono extFramed fun _ H4 m4 hst4 hm4 hD4 => ?_)
  have hm4' := hm4 hD4
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4')
    (v2Sem_dec_ok (extInv := extInv) hm4' extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
  have hm5' := hm5 hD5
  have hst05 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H5 :=
    msStep_trans hNd0 hLive0 hst02
      (msStep_trans (v2Sem_to_noDangling hm2')
        (fun q hq => db_live_full hm2' q (db_supp_add1 (db_supp_add1 (db_supp_list hq))))
        (db_msStep_drop_list (db_msStep_drop_add1 (db_msStep_drop_add1 hst3.2.2.1)))
        (msStep_trans (v2Sem_to_noDangling hm3)
          (fun q hq => db_live_full hm3 q (db_supp_add1 (db_supp_add1 (db_supp_list hq))))
          (db_msStep_drop_list (db_msStep_drop_add1 hst4))
          (db_msStep_drop_list hst5)))
  have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d h => hst3.1 id d (hLe0 id d h)
  have hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d :=
    fun id d hd hlu0 => hDisj0 id d (hst3.2.1 id d hd (hLook0 id hlu0)) hlu0
  exact hCleanExit okE eqE errE hLe03 hst3.1 hDisj03 hst05
    (hst3.2.2.2.2.2.1.trans hlp0) (hst3.2.2.2.2.2.2.1.trans hrec0)
    (hst3.2.2.2.2.2.2.2.trans hmax0) hFv3 hm5' hokE

end

section

variable {fvSt0 fvSt : SfFVarStore} {dyn0 : SfTcDyn} {H0 : LkHeapMap}
  {R : BitVec 64 → Nat} {A0 : AllocMap} {F0 : Mem 64 → Prop} {Δ0 : VLCtx} {k : Nat}
  {isLam : Bool} {ptrs : List (BitVec 64)} {substs : List LkExpr}
  {tn sn : LkName} {td tb sd sb : LkExpr} {tbi sbi : LkBinderInfo} {Q : Post tExpB}
  {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
  (hCl : ∀ {fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m'} ok eq err,
    ObjVecTok A0 F0 d' s' c' cB' ps' A' F' →
    SfFVarStore.Le fvSt0 fvSt' →
    (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
    MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
    dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
    v2FvStSort7 lps v fvSt' →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAddList (rcAdd1 R dyn0.head) ps') A' F' Δ' k m' →
    (ok = true → eq = false) →
    leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
      dyn0.head dyn0.numIdx d' s' Q (ok, eq, err, ()) m')
  (hStep : ∀ {fvSt' dyn' H' d' s' c' cB' A' F' Δ' tbP sbP aP aE m'},
    ObjVecTok A0 F0 d' s' c' cB' (ptrs ++ [aP]) A' F' →
    SfFVarStore.Le fvSt0 fvSt' → SfFVarStore.Le fvSt fvSt' →
    (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
    (∀ id, Δ0.lookupFVar id ≠ none → Δ'.lookupFVar id ≠ none) →
    MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
    dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
    v2FvStSort7 lps v fvSt' → v2CtxCompatCastB bud env cfg.lkenv lps v fvSt' Δ' →
    LkExprListLiveBvr H' (substs ++ [aE]) (ptrs ++ [aP]) →
    (lkExprLC aE ∧ tcNoLitProjMData aE = true) →
    LiveExprIn H' tbP tb →
    RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [aP])) H' tbP →
    LiveExprIn H' sbP sb →
    RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [aP])) H' sbP →
    v2DefEqSortOk lps v
      (tb.instantiatePure 0 (substs ++ [aE]) true)
      (sb.instantiatePure 0 (substs ++ [aE]) true) →
    v2DefEqPre bud env cfg.lkenv lps v Δ'
      (tb.instantiatePure 0 (substs ++ [aE]) true)
      (sb.instantiatePure 0 (substs ++ [aE]) true) →
    (∀ fvStEnd, SfFVarStore.Le fvSt' fvStEnd →
      v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
        (tb.instantiatePure 0 (substs ++ [aE]) true)
        (sb.instantiatePure 0 (substs ++ [aE]) true) →
      v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
        ((if isLam then LkExpr.lam tn td tb tbi else LkExpr.forallE tn td tb tbi).instantiatePure
          0 substs true)
        ((if isLam then LkExpr.lam sn sd sb sbi else LkExpr.forallE sn sd sb sbi).instantiatePure
          0 substs true)) →
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [aP])) A' F' Δ' k m' →
    kNext d' s' c' tbP sbP m')

include G hmE hvPos hcl hLkNi hClean extMono extFramed hCl hStep

private theorem db_bindStep_mkFresh
    {fvSt1} {dyn1 : SfTcDyn} {H2 A F} {Δ : VLCtx} {data sz cap capB s tbP sbP vstF m2 D2 u2}
    (htok : ObjVecTok A0 F0 data sz cap capB ptrs A F)
    (hm2 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H2
      (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vstF) A F Δ k m2)
    (hInv : SfFVarStore.Le fvSt0 fvSt1 ∧ SfFVarStore.Le fvSt fvSt1 ∧
      (∀ id d, fvSt1 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      (∀ id, Δ0.lookupFVar id ≠ none → Δ.lookupFVar id ≠ none) ∧
      LkHeapNoDanglingH H0 ∧
      (∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 ∧
      dyn1.lpP = dyn0.lpP ∧ dyn1.recD = dyn0.recD ∧ dyn1.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt1 ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ ∧
      LkExprListLiveBvr H2 substs ptrs ∧
      (∀ a ∈ substs, lkExprLC a ∧ tcNoLitProjMData a = true) ∧
      (td.structLooseBVarRange ≤ substs.length ∧ tb.structLooseBVarRange ≤ substs.length + 1) ∧
      (sd.structLooseBVarRange ≤ substs.length ∧ sb.structLooseBVarRange ≤ substs.length + 1) ∧
      (tcNoLitProjMData td = true ∧ tcNoLitProjMData tb = true) ∧
      (tcNoLitProjMData sd = true ∧ tcNoLitProjMData sb = true) ∧
      LiveExprIn H2 s (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      RcReachMs cfg.R_env (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vstF) H2 s ∧
      LiveExprIn H2 tbP tb ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H2 tbP ∧
      LiveExprIn H2 sbP sb ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H2 sbP ∧
      LiveExprIn H2 vstF (sd.instantiatePure 0 substs true) ∧
      (v2Sort7Type lps v (td.instantiatePure 0 substs true) ∧
       v2Sort7Type lps v (sd.instantiatePure 0 substs true) ∧
       v2Sort7Type lps v (tb.instantiatePure 1 substs true) ∧
       v2Sort7Type lps v (sb.instantiatePure 1 substs true)) ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ
        (if isLam then .lam tn (td.instantiatePure 0 substs true)
            (tb.instantiatePure 1 substs true) tbi
         else .forallE tn (td.instantiatePure 0 substs true)
            (tb.instantiatePure 1 substs true) tbi)
        (if isLam then .lam sn (sd.instantiatePure 0 substs true)
            (sb.instantiatePure 1 substs true) sbi
         else .forallE sn (sd.instantiatePure 0 substs true)
            (sb.instantiatePure 1 substs true) sbi) ∧
      v2SemDefEqRel bud env cfg.lkenv lps v fvSt1
        (td.instantiatePure 0 substs true) (sd.instantiatePure 0 substs true) ∧
      TrExprS env cfg.lkenv lps Δ (sd.instantiatePure 0 substs true) D2 ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        cfg.lkenv lps v Δ (sd.instantiatePure 0 substs true) D2 ∧
      u2.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx D2 (.sort u2)) :
    let Γc := lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)
    let cl (d s' : BitVec 64) (res : Tup Val tExpB) :=
      leanTcBindClean Γc cfg.rt cfg.tc dyn0.head dyn0.numIdx d s' Q res
    cGet Γc s 0#32 (fun sNm =>
    cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
    cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
      mAdoptExpr Γc cfg.tc fvRaw (fun ec => cDec Γc cfg.rt vstF (cl data sz (false, false, ec, ())))
        (fun fv => mObjVecPushExpr Γc cfg.rt data sz cap fv (fun d' s' c' okP m5 =>
          if okP = 0#32 then
            mTcFailOom Γc cfg.tc (fun ec => cDec Γc cfg.rt vstF (cl d' s' (false, false, ec, ())))
              m5
          else cDec Γc cfg.rt vstF (kNext d' s' c' tbP sbP) m5))))) m2 := by
  rcases hInv with ⟨hLe01, hLe1, hDisj01, hLook0, hNd0, hLive0, hst02, hlp1, hrec1, hmax1,
    hFv1, hCp1, hSubL2, hSubOk, hBvrTP, hBvrSP, hNoTP, hNoSP, hsL2, hRs2,
    htbPL2, hRtb2, hsbPL2, hRsb2, hvstFL, hS7Doms, hPreI, hDomRel1, htrD2, hcbD2, hu2Le, hD2S⟩
  let tdI := td.instantiatePure 0 substs true
  let sdI := sd.instantiatePure 0 substs true
  let tb1 := tb.instantiatePure 1 substs true
  let sb1 := sb.instantiatePure 1 substs true
  have hlcSD : lkExprLC sdI := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
      (fun a ha => (hSubOk a ha).1) (e := sd) (off := 0) (by omega)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoTD : tcNoLitProjMData tdI = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) td 0 hNoTP.1
  have hNoSD : tcNoLitProjMData sdI = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) sd 0 hNoSP.1
  have hNoTB1 : tcNoLitProjMData tb1 = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) tb 1 hNoTP.2
  have hNoSB1 : tcNoLitProjMData sb1 = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) sb 1 hNoSP.2
  have hCtorS1 :
      (∃ n d b bi, (if isLam then LkExpr.lam sn sd sb sbi else .forallE sn sd sb sbi) =
        .lam n d b bi) ∨
      (∃ n d b bi, (if isLam then LkExpr.lam sn sd sb sbi else .forallE sn sd sb sbi) =
        .forallE n d b bi) := by
    cases isLam with
    | false => exact Or.inr ⟨sn, sd, sb, sbi, rfl⟩
    | true => exact Or.inl ⟨sn, sd, sb, sbi, rfl⟩
  have hDecVstCl : ∀ {fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m'} ec,
      ObjVecTok A0 F0 d' s' c' cB' ps' A' F' →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H'
        (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ps') vstF) A' F' Δ' k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt vstF
        (leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx d' s' Q (false, false, ec, ())) m' := by
    intro fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m' ec htok' hLe0' hDisj' hst'
      hlp' hrec' hmax' hFv' hm'
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H3 m3 hst3 hm3 hD3 =>
        hCl false false ec htok' hLe0' hDisj'
          (msStep_trans hNd0 hLive0 hst' (db_msStep_drop_list hst3))
          hlp' hrec' hmax' hFv' (hm3 hD3) fun h => by cases h)
  have hGetS0 : ∀ {p},
      (∀ q, RcReachMs cfg.R_env (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vstF) H2 q →
        LiveNameIn H2 q sn → p q m2) →
      cGet (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) s 0#32 p m2 := by
    intro p hp; dsimp only [cGet]
    cases isLam with
    | true =>
      simp only [↓reduceIte] at hsL2
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 hsL2 hRs2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, sn, sd, sb, sbi, rfl⟩)))))))
          fun q hRq _ _ _ _ _ _ hL0 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q (hRq _ hRs2) (hL0 sn sd sb sbi rfl rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsL2
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm2)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2 hsL2 hRs2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, sn, sd, sb, sbi, rfl⟩))))))))))
          fun q hRq _ _ _ _ _ _ _ _ _ hP0 _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q (hRq _ hRs2) (hP0 sn sd sb sbi rfl rfl)
  dsimp only; refine hGetS0 fun sNm hRsNm hsNmL => ?_
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_binder_info" t1 [i32])
    hClean mext_binderInfo (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_binderInfo_ok hm2 hsL2 hCtorS1 fun sBi => ?_)
  dsimp only; intro _
  refine v2_cCall_clean
    (ex := Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1)
    hClean mext_cdeclFresh (by decide) (by decide) (v2Sem_to_roDisj hm2)
    (v2Sem_lctxMkCdeclFresh_ok hcl hLkNi hm2 extMono extFramed hsNmL hRsNm
      hvstFL db_reach_add1_root hlcSD htrD2 hu2Le hD2S fun fvRaw H3 m3 hst3 hres3 hD3 => ?_)
  dsimp only
  have hst03 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H3 :=
    msStep_trans hNd0 hLive0 hst02 (db_msStep_drop_list (db_msStep_drop_add1 hst3))
  rcases hres3 with ⟨rfl, hm3⟩ | ⟨fid, dyn3, hfvNe, hfvNone, hNotΔ, hfvL,
      _, hlp3, hrec3, hmax3, _, _, hm3⟩
  · exact v2_mAdoptExpr (extInv := extInv) hClean extMono (by rw [ite_eq_left rfl]; exact hm3 hD3)
      (fun ec H4 m4 dyn4 _ hext4 hdy4 hm4 =>
        hDecVstCl ec htok hLe01 hDisj01
          (msStep_trans hNd0 hLive0 hst03 (msStep_of_heapExt hext4))
          (hdy4.2.2.2.1.trans hlp1) (hdy4.2.2.2.2.1.trans hrec1) (hdy4.2.2.2.2.2.1.trans hmax1)
          hFv1 hm4)
      (fun h => absurd rfl h)
  · have hm3' := hm3 hD3
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono
      (by rw [ite_eq_right hfvNe]; exact hm3') (fun _ _ _ _ h => absurd h hfvNe) fun _ hm3'' => ?_
    let fvSt3 : SfFVarStore := fun id => if id = fid then some (.cdecl sdI) else fvSt1 id
    let Δ3 := Δ.pushLam (some fid) D2
    have hLe13 : SfFVarStore.Le fvSt1 fvSt3 := fun id d hd => by
      have hne : id ≠ fid := fun hEq => by subst hEq; rw [hfvNone] at hd; cases hd
      simp [fvSt3, hne, hd]
    have hLe03 : SfFVarStore.Le fvSt0 fvSt3 := fun id d hd => hLe13 id d (hLe01 id d hd)
    have hDisj03 : ∀ id d, fvSt3 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d := by
      intro id d hd hlu0
      have hne : id ≠ fid := fun hEq => by
        subst hEq
        cases h0 : vLCtxLookupFVar Δ.entries id with
        | none => exact hLook0 id hlu0 h0
        | some _ =>
          obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
          exact hNotΔ d0 hd0
      simp only [fvSt3, hne, ↓reduceIte] at hd; exact hDisj01 id d hd hlu0
    have hLook03 : ∀ id, Δ0.lookupFVar id ≠ none → Δ3.lookupFVar id ≠ none := by
      intro id hlu0
      have hlu := hLook0 id hlu0
      simp only [Δ3, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]
      by_cases hEq : (fid == id) = true
      · simp [hEq]
      · rw [ite_eq_right hEq]; cases h0 : vLCtxLookupFVar Δ.entries id with
        | none => exact absurd h0 hlu
        | some _ => simp
    have hFv3 : v2FvStSort7 lps v fvSt3 :=
      ⟨fun id tyE hd => by
        by_cases hEq : id = fid
        · subst hEq; simp only [fvSt3, ↓reduceIte, Option.some.injEq,
            UnivTcCicEnvWpBase.SfFVarDecl.cdecl.injEq] at hd; subst hd
          exact hS7Doms.2.1
        · simp only [fvSt3, hEq, ↓reduceIte] at hd; exact hFv1.1 id tyE hd,
       fun id tyE valE hd => by
        by_cases hEq : id = fid
        · subst hEq; simp only [fvSt3, ↓reduceIte] at hd; cases hd
        · simp only [fvSt3, hEq, ↓reduceIte] at hd; exact hFv1.2 id tyE valE hd⟩
    have hFrFid : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ fid := fun entry hmE' h1 => by
      rcases entry with ⟨o, d⟩; dsimp only at h1; subst h1; exact hNotΔ d hmE'
    have hCp10 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δ := by
      have hFrΔ : ∀ id, Δ.lookupFVar id ≠ none → id ≠ fid := fun id hlu hEq => by
        subst hEq
        cases h0 : vLCtxLookupFVar Δ.entries id with
        | none => exact hlu h0
        | some _ =>
          obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
          exact hNotΔ d0 hd0
      exact ⟨fun id d e' hd hlu => hCp1.1 id d e' (by
          dsimp only [fvSt3] at hd
          rw [ite_eq_right (hFrΔ id (by rw [hlu]; simp))] at hd; exact hd) hlu,
        fun id d e' hd hlu => hCp1.2 id d e' (by
          dsimp only [fvSt3] at hd
          rw [ite_eq_right (hFrΔ id (by rw [hlu]; simp))] at hd; exact hd) hlu⟩
    have hCp3 : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt3 Δ3 :=
      v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hCp10 (by simp [fvSt3]) hlcSD hFrFid
        htrD2 hcbD2 hu2Le hD2S
    refine v2_mObjVecPushExpr (extInv := extInv) hClean extMono extFramed htok hm3''
      (fun H4 m4 hst4 hm4 => by
        rw [ite_eq_left rfl]
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm4
          fun ec H5 m5 dyn5 hext5 hdy5 hm5 =>
            hDecVstCl ec htok hLe03 hDisj03
              (msStep_trans hNd0 hLive0 hst03
                (msStep_trans (v2Sem_to_noDangling hm3'')
                  (fun q hq => db_live_full hm3'' q
                    (db_supp_add1 (db_supp_add1 (db_supp_list hq))))
                  (db_msStep_drop_list (db_msStep_drop_add1 hst4))
                  (msStep_of_heapExt hext5)))
              (hdy5.2.2.2.1.trans (hlp3.trans hlp1))
              (hdy5.2.2.2.2.1.trans (hrec3.trans hrec1))
              (hdy5.2.2.2.2.2.1.trans (hmax3.trans hmax1)) hFv3 hm5)
      fun d' c' capB' A' F' m4 htok' hm4 => ?_
    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRswap : rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vstF) fvRaw =
        rcAdd1 (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [fvRaw])) vstF := by
      rw [rcAddList_snoc]; funext p; unfold rcAdd1; omega
    have hm4s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt3 dyn3 H3
        (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [fvRaw])) vstF) A' F' Δ3 k m4 :=
      hRswap ▸ hm4
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4s)
      (v2Sem_dec_ok (extInv := extInv) hm4s extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hm5' := hm5 hD5
    have hSubL5 : LkExprListLiveBvr H5 (substs ++ [.fvar fid]) (ptrs ++ [fvRaw]) := by
      have hSubL3 : LkExprListLiveBvr H3 (substs ++ [.fvar fid]) (ptrs ++ [fvRaw]) :=
        db_listLive_snoc (db_listLive_mono_on (db_msStep_drop_add1 hst3) (heapClosed_reach H2 _)
          hSubL2 fun p hp => TwoZoneReach.root (by
            have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
            unfold rcSupp rcFull; omega)) hfvL
      refine db_listLive_mono_on hst5 (heapClosed_reach H3 _) hSubL3 fun p hp =>
        TwoZoneReach.root (by
          have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [fvRaw]) p := db_rcAddList_mem hp
          unfold rcSupp rcFull; omega)
    have hSnocT : tb1.instantiatePure 0 [.fvar fid] false =
        tb.instantiatePure 0 (substs ++ [.fvar fid]) true :=
      v2Bind_instPure_snoc (a := .fvar fid) (fun a ha => (hSubOk a ha).1) rfl (e := tb) (off := 0)
    have hSnocS : sb1.instantiatePure 0 [.fvar fid] false =
        sb.instantiatePure 0 (substs ++ [.fvar fid]) true :=
      v2Bind_instPure_snoc (a := .fvar fid) (fun a ha => (hSubOk a ha).1) rfl (e := sb) (off := 0)
    have hSortNext : v2DefEqSortOk lps v (tb.instantiatePure 0 (substs ++ [.fvar fid]) true)
        (sb.instantiatePure 0 (substs ++ [.fvar fid]) true) := by
      rw [← hSnocT, ← hSnocS]
      exact Or.inl ⟨v2Sort7OrBareSort_of_sort7 (v2Sort7Type_instPure [.fvar fid] false
          (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; trivial) 0 hS7Doms.2.2.1),
        v2Sort7OrBareSort_of_sort7 (v2Sort7Type_instPure [.fvar fid] false
          (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; trivial) 0 hS7Doms.2.2.2)⟩
    have hBvrTB1 : tb1.structLooseBVarRange ≤ 1 :=
      lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
        (fun a ha => (hSubOk a ha).1) (e := tb) (off := 1) (by omega)
    have hBvrSB1 : sb1.structLooseBVarRange ≤ 1 :=
      lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
        (fun a ha => (hSubOk a ha).1) (e := sb) (off := 1) (by omega)
    have hPreNext : v2DefEqPre bud env cfg.lkenv lps v Δ3
        (tb.instantiatePure 0 (substs ++ [.fvar fid]) true)
        (sb.instantiatePure 0 (substs ++ [.fvar fid]) true) := by
      rw [← hSnocT, ← hSnocS]
      exact v2DefEqPre_bind_body_fvar G hmE hvPos hcl hLkNi (db_wf hm2) hCp1 hFrFid
        hNoTB1 hNoSB1 hBvrTB1 hBvrSB1 htrD2 hDomRel1 hPreI
    have hInBoth1 : ∀ id,
        (v2LkExprHasFVar id (if isLam then .lam tn tdI tb1 tbi else .forallE tn tdI tb1 tbi) ∨
         v2LkExprHasFVar id (if isLam then .lam sn sdI sb1 sbi else .forallE sn sdI sb1 sbi)) →
        Δ.lookupFVar id ≠ none := fun id hor => by
      rcases hor with h1 | h2
      · rcases v2DefEqPre_to_whnfPre_l hPreI with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
        · exact v2TrExprS_hasFVar_lookup_any htr id h1
        · cases isLam <;> cases hc
      · rcases v2DefEqPre_to_whnfPre_r hPreI with ⟨_, _, htr, _, _⟩ | ⟨_, hc⟩
        · exact v2TrExprS_hasFVar_lookup_any htr id h2
        · cases isLam <;> cases hc
    have hCombine : ∀ fvStEnd, SfFVarStore.Le fvSt3 fvStEnd →
        v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
          (tb.instantiatePure 0 (substs ++ [.fvar fid]) true)
          (sb.instantiatePure 0 (substs ++ [.fvar fid]) true) →
        v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
          ((if isLam then LkExpr.lam tn td tb tbi else LkExpr.forallE tn td tb tbi).instantiatePure
            0 substs true)
          ((if isLam then LkExpr.lam sn sd sb sbi else LkExpr.forallE sn sd sb sbi).instantiatePure
            0 substs true) := by
      intro fvStEnd hLe3E hBodyEnd
      rw [db_inst_bind, db_inst_bind]; rw [← hSnocT, ← hSnocS] at hBodyEnd
      have hLe1E : SfFVarStore.Le fvSt1 fvStEnd := fun id d h => hLe3E id d (hLe13 id d h)
      have hFvFidE : fvStEnd fid = some (.cdecl sdI) := hLe3E fid (.cdecl sdI) (by simp [fvSt3])
      have hNotInΔ : ¬ (Δ.lookupFVar fid ≠ none) := fun hne => by
        cases h0 : vLCtxLookupFVar Δ.entries fid with
        | none => exact hne h0
        | some _ =>
          obtain ⟨d0, hd0⟩ := UnivTcCicEnvWpBase.vLCtxLookupFVar_mem_entries h0
          exact hNotΔ d0 hd0
      cases isLam with
      | true =>
        exact v2SemDefEqRel_lam_step_fvar G hmE hvPos hcl hLkNi
          (by simp only [tcNoLitProjMData, Bool.and_eq_true]; exact ⟨hNoTD, hNoTB1⟩)
          (by simp only [tcNoLitProjMData, Bool.and_eq_true]; exact ⟨hNoSD, hNoSB1⟩)
          hBvrTB1 hBvrSB1 hlcSD hFvFidE
          (fun _ => ⟨fun id => Δ.lookupFVar id ≠ none,
            db_suppClosed_of_ctx hm2 hCp1 hLe1E, hInBoth1, hNotInΔ⟩)
          (v2SemDefEqRel_mono_fvSt hLe1E hDomRel1) hBodyEnd
      | false =>
        exact v2SemDefEqRel_forallE_step_fvar G hmE hvPos hcl hLkNi
          (by simp only [tcNoLitProjMData, Bool.and_eq_true]; exact ⟨hNoTD, hNoTB1⟩)
          (by simp only [tcNoLitProjMData, Bool.and_eq_true]; exact ⟨hNoSD, hNoSB1⟩)
          hBvrTB1 hBvrSB1 hlcSD hFvFidE
          (fun _ => ⟨fun id => Δ.lookupFVar id ≠ none,
            db_suppClosed_of_ctx hm2 hCp1 hLe1E, hInBoth1, hNotInΔ⟩)
          (v2SemDefEqRel_mono_fvSt hLe1E hDomRel1) hBodyEnd
    have hst25 : MsStep cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H2 H5 :=
      msStep_trans (v2Sem_to_noDangling hm2) (fun q hq => db_live_full hm2 q (db_supp_add1 hq))
        (db_msStep_drop_add1 hst3)
        (by rw [rcAddList_snoc] at hst5; exact db_msStep_drop_add1 hst5)
    have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2)
      (fun q hq => db_live_full hm2 q (db_supp_add1 hq))
    have hRtb5 : RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [fvRaw])) H5 tbP := by
      rw [rcAddList_snoc]
      exact db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩ hst25
        (fun _ h => TwoZoneReach.root h) _ hRtb2)
    have hRsb5 : RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [fvRaw])) H5 sbP := by
      rw [rcAddList_snoc]
      exact db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩ hst25
        (fun _ h => TwoZoneReach.root h) _ hRsb2)
    exact hStep htok' hLe03 (fun id d h => hLe13 id d (hLe1 id d h)) hDisj03 hLook03
      (msStep_trans hNd0 hLive0 hst03
        (by rw [rcAddList_snoc] at hst5; exact db_msStep_drop_list (db_msStep_drop_add1 hst5)))
      (hlp3.trans hlp1) (hrec3.trans hrec1) (hmax3.trans hmax1) hFv3 hCp3 hSubL5
      ⟨rfl, rfl⟩ (liveExprIn_mono_on hst25 (heapClosed_reach H2 _) hRtb2 htbPL2) hRtb5
      (liveExprIn_mono_on hst25 (heapClosed_reach H2 _) hRsb2 hsbPL2) hRsb5
      hSortNext hPreNext hCombine hm5'

include hM0

private theorem db_bindStep_afterDom
    {fvSt1} {dyn1 : SfTcDyn} {H1 A F} {Δ : VLCtx} {data sz cap capB t s sdP vst m1 D2 u2}
    {hasVst : Bool}
    (htok : ObjVecTok A0 F0 data sz cap capB ptrs A F)
    (hm1 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H1
      (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vst
       else rcAddList (rcAdd1 R dyn0.head) ptrs) A F Δ k m1)
    (hInv : SfFVarStore.Le fvSt0 fvSt1 ∧ SfFVarStore.Le fvSt fvSt1 ∧
      (∀ id d, fvSt1 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      (∀ id, Δ0.lookupFVar id ≠ none → Δ.lookupFVar id ≠ none) ∧
      LkHeapNoDanglingH H0 ∧
      (∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H1 ∧
      dyn1.lpP = dyn0.lpP ∧ dyn1.recD = dyn0.recD ∧ dyn1.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt1 ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt1 Δ ∧
      LkExprListLiveBvr H1 substs ptrs ∧
      (∀ a ∈ substs, lkExprLC a ∧ tcNoLitProjMData a = true) ∧
      (td.structLooseBVarRange ≤ substs.length ∧ tb.structLooseBVarRange ≤ substs.length + 1) ∧
      (sd.structLooseBVarRange ≤ substs.length ∧ sb.structLooseBVarRange ≤ substs.length + 1) ∧
      (tcNoLitProjMData td = true ∧ tcNoLitProjMData tb = true) ∧
      (tcNoLitProjMData sd = true ∧ tcNoLitProjMData sb = true) ∧
      LiveExprIn H1 t (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H1 t ∧
      LiveExprIn H1 s (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H1 s ∧
      LiveExprIn H1 sdP sd ∧
      (v2Sort7Type lps v (td.instantiatePure 0 substs true) ∧
       v2Sort7Type lps v (sd.instantiatePure 0 substs true) ∧
       v2Sort7Type lps v (tb.instantiatePure 1 substs true) ∧
       v2Sort7Type lps v (sb.instantiatePure 1 substs true)) ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ
        (if isLam then .lam tn (td.instantiatePure 0 substs true)
            (tb.instantiatePure 1 substs true) tbi
         else .forallE tn (td.instantiatePure 0 substs true)
            (tb.instantiatePure 1 substs true) tbi)
        (if isLam then .lam sn (sd.instantiatePure 0 substs true)
            (sb.instantiatePure 1 substs true) sbi
         else .forallE sn (sd.instantiatePure 0 substs true)
            (sb.instantiatePure 1 substs true) sbi) ∧
      v2SemDefEqRel bud env cfg.lkenv lps v fvSt1
        (td.instantiatePure 0 substs true) (sd.instantiatePure 0 substs true) ∧
      TrExprS env cfg.lkenv lps Δ (sd.instantiatePure 0 substs true) D2 ∧
      TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        cfg.lkenv lps v Δ (sd.instantiatePure 0 substs true) D2 ∧
      u2.eval v ≤ 8 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx D2 (.sort u2) ∧
      (hasVst = true → LiveExprIn H1 vst (sd.instantiatePure 0 substs true)) ∧
      (hasVst = false → vst = 1#64)) :
    let Γc := lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)
    let cl (d s' : BitVec 64) (res : Tup Val tExpB) :=
      leanTcBindClean Γc cfg.rt cfg.tc dyn0.head dyn0.numIdx d s' Q res
    cGet Γc t 2#32 (fun tbP => cGet Γc s 2#32 (fun sbP =>
      let pushNext (d' s' c' vst' : BitVec 64) (m3 : Mem 64) : Prop :=
        cDec Γc cfg.rt vst' (kNext d' s' c' tbP sbP) m3
      let doLoose (m3 : Mem 64) : Prop :=
        let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
          cGet Γc s 0#32 (fun sNm =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
            (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
            mAdoptExpr Γc cfg.tc fvRaw
              (fun ec => cDec Γc cfg.rt vstF (cl data sz (false, false, ec, ())))
              (fun fv => mObjVecPushExpr Γc cfg.rt data sz cap fv (fun d' s' c' okP m5 =>
                if okP = 0#32 then
                  mTcFailOom Γc cfg.tc
                    (fun ec => cDec Γc cfg.rt vstF (cl d' s' (false, false, ec, ()))) m5
                else pushNext d' s' c' vstF m5))))) m4
        if hasVst = true then mkFresh vst m3
        else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (cfg.rt, sdP, sz, data, ()) (fun rawV =>
          mAdoptExpr Γc cfg.tc rawV
            (fun ec => cDec Γc cfg.rt vst (cl data sz (false, false, ec, ())))
            (fun vNew => cDec Γc cfg.rt vst (mkFresh vNew))) m3
      cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (tbP, ()) (fun htb m3 =>
        if htb ≠ 0#32 then doLoose m3
        else cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (sbP, ()) (fun hsb m4 =>
          if hsb ≠ 0#32 then doLoose m4
          else cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (cfg.rt, ()) (fun dcRaw =>
            mAdoptExpr Γc cfg.tc dcRaw
              (fun ec => cDec Γc cfg.rt vst (cl data sz (false, false, ec, ())))
              (fun dc => mObjVecPushExpr Γc cfg.rt data sz cap dc (fun d' s' c' okP m5 =>
                if okP = 0#32 then
                  mTcFailOom Γc cfg.tc
                    (fun ec => cDec Γc cfg.rt vst (cl d' s' (false, false, ec, ()))) m5
                else pushNext d' s' c' vst m5))) m4) m3))) m1 := by
  rcases hInv with ⟨hLe01, hLe1, hDisj01, hLook0, hNd0, hLive0, hst01, hlp1, hrec1, hmax1,
    hFv1, hCp1, hSubL1, hSubOk, hBvrTP, hBvrSP, hNoTP, hNoSP, htL1, hRt1Base, hsL1, hRs1Base,
    hsdPL1, hS7Doms, hPreI, hDomRel1, htrD2, hcbD2, hu2Le, hD2S, hvstT, hvstF⟩
  let tdI := td.instantiatePure 0 substs true
  let sdI := sd.instantiatePure 0 substs true
  let tb1 := tb.instantiatePure 1 substs true
  let sb1 := sb.instantiatePure 1 substs true
  have hRt1 : RcReachMs cfg.R_env
      (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vst
       else rcAddList (rcAdd1 R dyn0.head) ptrs) H1 t := by
    cases hasVst with | false => exact hRt1Base | true => exact db_reach_weaken_add1 hRt1Base
  have hRs1 : RcReachMs cfg.R_env
      (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vst
       else rcAddList (rcAdd1 R dyn0.head) ptrs) H1 s := by
    cases hasVst with | false => exact hRs1Base | true => exact db_reach_weaken_add1 hRs1Base
  have hGet2 : ∀ {e p nm d b bi},
      LiveExprIn H1 e (if isLam then .lam nm d b bi else .forallE nm d b bi) →
      RcReachMs cfg.R_env
        (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vst
         else rcAddList (rcAdd1 R dyn0.head) ptrs) H1 e →
      (∀ q, (∀ R', RcReachMs cfg.R_env R' H1 e → RcReachMs cfg.R_env R' H1 q) →
        LiveExprIn H1 q b → p q m1) →
      cGet (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) e 2#32 p m1 := by
    intro e p nm d b bi he hRe hp
    dsimp only [cGet]
    cases isLam with
    | true =>
      simp only [↓reduceIte] at he
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 he hRe
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, nm, d, b, bi, rfl⟩)))))))))
          fun q hRq _ _ _ _ _ _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q hRq (hL2 nm d b bi rfl rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm1 he hRe
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, nm, d, b, bi, rfl⟩))))))))))))
          fun q hRq _ _ _ _ _ _ _ _ _ _ _ hP2 _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q hRq (hP2 nm d b bi rfl rfl)
  dsimp only
  refine hGet2 htL1 hRt1 fun tbP hRtbP htbPL => ?_
  refine hGet2 hsL1 hRs1 fun sbP hRsbP hsbPL => ?_
  have hDecMaybeCl : ∀ {fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m'} ec,
      ObjVecTok A0 F0 d' s' c' cB' ps' A' F' →
      SfFVarStore.Le fvSt0 fvSt' →
      (∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) →
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H' →
      dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H'
        (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ps') vst
         else rcAddList (rcAdd1 R dyn0.head) ps') A' F' Δ' k m' →
      cDec (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt vst
        (leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
          dyn0.head dyn0.numIdx d' s' Q (false, false, ec, ())) m' := by
    intro fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m' ec htok' hLe0' hDisj' hst'
      hlp' hrec' hmax' hFv' hm'
    cases hasVst with
    | true =>
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_ok (extInv := extInv) hm' extMono extFramed fun _ H2 m2 hst2 hm2 hD2 =>
          hCl false false ec htok' hLe0' hDisj'
            (msStep_trans hNd0 hLive0 hst' (db_msStep_drop_list hst2))
            hlp' hrec' hmax' hFv' (hm2 hD2) fun h => by cases h)
    | false =>
      rw [hvstF rfl]; dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm')
        (v2Sem_dec_scalar_ok hm' fun _ _ =>
          hCl false false ec htok' hLe0' hDisj' hst' hlp' hrec' hmax' hFv' hm'
            fun h => by cases h)
  have hfp1 := liveFootprint_reach (v2Sem_to_noDangling hm1) (fun q hq => by
    cases hasVst with
    | false => exact db_live_full hm1 q hq
    | true => exact db_live_full hm1 q (db_supp_add1 hq))
  let Γc := lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)
  let cl (d s' : BitVec 64) (res : Tup Val tExpB) :=
    leanTcBindClean Γc cfg.rt cfg.tc dyn0.head dyn0.numIdx d s' Q res
  let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
    cGet Γc s 0#32 (fun sNm =>
    cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
    cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
      mAdoptExpr Γc cfg.tc fvRaw (fun ec => cDec Γc cfg.rt vstF (cl data sz (false, false, ec, ())))
        (fun fv => mObjVecPushExpr Γc cfg.rt data sz cap fv (fun d' s' c' okP m5 =>
          if okP = 0#32 then
            mTcFailOom Γc cfg.tc (fun ec => cDec Γc cfg.rt vstF (cl d' s' (false, false, ec, ())))
              m5
          else cDec Γc cfg.rt vstF (kNext d' s' c' tbP sbP) m5))))) m4
  have hDoLoose :
      (if hasVst = true then mkFresh vst m1
       else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (cfg.rt, sdP, sz, data, ()) (fun rawV =>
         mAdoptExpr Γc cfg.tc rawV
           (fun ec => cDec Γc cfg.rt vst (cl data sz (false, false, ec, ())))
           (fun vNew => cDec Γc cfg.rt vst (mkFresh vNew))) m1) := by
    cases hasVst with
    | true =>
      exact db_bindStep_mkFresh (extInv := extInv) G hmE hvPos hcl hLkNi hClean extMono extFramed
        hCl hStep htok hm1
        ⟨hLe01, hLe1, hDisj01, hLook0, hNd0, hLive0, hst01, hlp1, hrec1, hmax1, hFv1, hCp1,
         hSubL1, hSubOk, hBvrTP, hBvrSP, hNoTP, hNoSP, hsL1, db_reach_weaken_add1 hRs1Base,
         htbPL, hRtbP _ hRt1Base, hsbPL, hRsbP _ hRs1Base, hvstT rfl, hS7Doms, hPreI, hDomRel1,
         htrD2, hcbD2, hu2Le, hD2S⟩
    | false =>
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 t1)
        hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_instRev_objVec_ok htok hm1 extMono extFramed hM0 hsdPL1 hSubL1
          fun rawV H2 m2 hst2 hm2 hrawV hD2 => ?_)
      dsimp only
      have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
        msStep_trans hNd0 hLive0 hst01 (db_msStep_drop_list hst2)
      refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm2 hD2)
        (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
          hDecMaybeCl ec htok hLe01 hDisj01
            (msStep_trans hNd0 hLive0 hst02 (msStep_of_heapExt hext3))
            (hdy3.2.2.2.1.trans hlp1) (hdy3.2.2.2.2.1.trans hrec1) (hdy3.2.2.2.2.2.1.trans hmax1)
            hFv1 hm3)
        fun hrawVNe hm2' => ?_
      rw [hvstF rfl]; dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2')
        (v2Sem_dec_scalar_ok hm2' fun _ _ => ?_)
      have hSubL2 : LkExprListLiveBvr H2 substs ptrs :=
        db_listLive_mono_on hst2 (heapClosed_reach H1 _) hSubL1 fun p hp =>
          TwoZoneReach.root (by
            have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
            unfold rcSupp rcFull; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      exact db_bindStep_mkFresh (extInv := extInv) G hmE hvPos hcl hLkNi hClean extMono extFramed
        hCl hStep htok hm2'
        ⟨hLe01, hLe1, hDisj01, hLook0, hNd0, hLive0, hst02, hlp1, hrec1, hmax1, hFv1, hCp1,
         hSubL2, hSubOk, hBvrTP, hBvrSP, hNoTP, hNoSP,
         liveExprIn_mono_on hst2 (heapClosed_reach H1 _) hRs1Base hsL1,
         db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst2
           (fun _ h => TwoZoneReach.root h) _ hRs1Base),
         liveExprIn_mono_on hst2 (heapClosed_reach H1 _) (hRtbP _ hRt1Base) htbPL,
         UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst2
           (fun _ h => TwoZoneReach.root h) _ (hRtbP _ hRt1Base),
         liveExprIn_mono_on hst2 (heapClosed_reach H1 _) (hRsbP _ hRs1Base) hsbPL,
         UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst2
           (fun _ h => TwoZoneReach.root h) _ (hRsbP _ hRs1Base),
         hrawV hrawVNe, hS7Doms, hPreI, hDomRel1, htrD2, hcbD2, hu2Le, hD2S⟩
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_loose_bvars" t1 [i32])
    hClean mext_hasLB (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_hasLooseBvars_ok hm1 htbPL fun htb htbIff => ?_)
  dsimp only; intro _
  by_cases htbNe : htb ≠ 0#32
  · rw [ite_eq_left htbNe]; exact hDoLoose
  rw [ite_eq_right htbNe]
  have hlcTB : lkExprLC tb := htbIff (Decidable.byContradiction htbNe)
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_loose_bvars" t1 [i32])
    hClean mext_hasLB (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_hasLooseBvars_ok hm1 hsbPL fun hsb hsbIff => ?_)
  dsimp only; intro _
  by_cases hsbNe : hsb ≠ 0#32
  · rw [ite_eq_left hsbNe]; exact hDoLoose
  rw [ite_eq_right hsbNe]
  have hlcSB : lkExprLC sb := hsbIff (Decidable.byContradiction hsbNe)
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_mk_dont_care" t1 t1)
    hClean mext_mkDontCare (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_mkDontCare_ok hm1 extMono extFramed fun dcRaw H2 m2 hst2 hm2 hdc hD2 => ?_)
  dsimp only
  have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
    msStep_trans hNd0 hLive0 hst01 (by
      cases hasVst with
      | false => exact db_msStep_drop_list hst2
      | true => exact db_msStep_drop_list (db_msStep_drop_add1 hst2))
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm2 hD2)
    (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 =>
      hDecMaybeCl ec htok hLe01 hDisj01
        (msStep_trans hNd0 hLive0 hst02 (msStep_of_heapExt hext3))
        (hdy3.2.2.2.1.trans hlp1) (hdy3.2.2.2.2.1.trans hrec1) (hdy3.2.2.2.2.2.1.trans hmax1)
        hFv1 hm3)
    fun hdcNe hm2' => ?_
  have hdcL := hdc hdcNe
  refine v2_mObjVecPushExpr (extInv := extInv) hClean extMono extFramed htok hm2'
    (fun H3 m3 hst3 hm3 => by
      rw [ite_eq_left rfl]
      exact v2_mTcFailOom (extInv := extInv) hClean extMono hm3
        fun ec H4 m4 dyn4 hext4 hdy4 hm4 =>
          hDecMaybeCl ec htok hLe01 hDisj01
            (msStep_trans hNd0 hLive0 hst02
              (msStep_trans (v2Sem_to_noDangling hm2')
                (fun q hq => by
                  cases hasVst with
                  | false => exact db_live_full hm2' q (db_supp_add1 (db_supp_list hq))
                  | true =>
                    exact db_live_full hm2' q (db_supp_add1 (db_supp_add1 (db_supp_list hq))))
                (by
                  cases hasVst with
                  | false => exact db_msStep_drop_list hst3
                  | true => exact db_msStep_drop_list (db_msStep_drop_add1 hst3))
                (msStep_of_heapExt hext4)))
            (hdy4.2.2.2.1.trans hlp1) (hdy4.2.2.2.2.1.trans hrec1) (hdy4.2.2.2.2.2.1.trans hmax1)
            hFv1 hm4)
    fun d' c' capB' A' F' m3 htok' hm3 => ?_
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hAfterDecVst : ∀ {H4 m4},
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H4 →
      MsStep cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) H2 H4 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H4
        (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) A' F' Δ k m4 →
      kNext d' (sz + 1#64) c' tbP sbP m4 := by
    intro H4 m4 hst04 hst24 hm4
    have htb1Eq : tb1 = tb := v2Bind_instPure_of_bvr_le (by simp [lkExprLC] at hlcTB; omega)
    have hsb1Eq : sb1 = sb := v2Bind_instPure_of_bvr_le (by simp [lkExprLC] at hlcSB; omega)
    have htbSnoc : tb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true = tb :=
      v2Bind_instPure_of_bvr_le (by simp [lkExprLC] at hlcTB; omega)
    have hsbSnoc : sb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true = sb :=
      v2Bind_instPure_of_bvr_le (by simp [lkExprLC] at hlcSB; omega)
    have hSortNext : v2DefEqSortOk lps v (tb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true)
        (sb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true) := by
      rw [htbSnoc, hsbSnoc, ← htb1Eq, ← hsb1Eq]
      exact Or.inl
        ⟨v2Sort7OrBareSort_of_sort7 hS7Doms.2.2.1, v2Sort7OrBareSort_of_sort7 hS7Doms.2.2.2⟩
    have hPreNext : v2DefEqPre bud env cfg.lkenv lps v Δ
        (tb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true)
        (sb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true) := by
      rw [htbSnoc, hsbSnoc]
      exact v2DefEqPre_bind_body_lc G hmE hvPos hLkNi (db_wf hm4) hlcTB hlcSB hNoTP.2 hNoSP.2
        (by simpa [tb1, sb1, htb1Eq, hsb1Eq] using hPreI)
    have hCombine : ∀ fvStEnd, SfFVarStore.Le fvSt1 fvStEnd →
        v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
          (tb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true)
          (sb.instantiatePure 0 (substs ++ [lkDontCareExpr]) true) →
        v2SemDefEqRel bud env cfg.lkenv lps v fvStEnd
          ((if isLam then LkExpr.lam tn td tb tbi else LkExpr.forallE tn td tb tbi).instantiatePure
            0 substs true)
          ((if isLam then LkExpr.lam sn sd sb sbi else LkExpr.forallE sn sd sb sbi).instantiatePure
            0 substs true) := by
      intro fvStEnd hLe1E hBodyEnd
      rw [db_inst_bind, db_inst_bind]; simp only [tb1, sb1, htb1Eq, hsb1Eq]
      rw [htbSnoc, hsbSnoc] at hBodyEnd
      cases isLam with
      | true =>
        exact v2SemDefEqRel_lam_step_lc G hmE hvPos hcl hLkNi hNoSP.2
          (v2SemDefEqRel_mono_fvSt hLe1E hDomRel1) hBodyEnd
      | false =>
        exact v2SemDefEqRel_forallE_step_lc G hmE hvPos hcl hLkNi hNoSP.2
          (v2SemDefEqRel_mono_fvSt hLe1E hDomRel1) hBodyEnd
    have hst12 : MsStep cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H1 H2 := by
      cases hasVst with | false => exact hst2 | true => exact db_msStep_drop_add1 hst2
    have hSubL4 : LkExprListLiveBvr H4 (substs ++ [lkDontCareExpr]) (ptrs ++ [dcRaw]) :=
      db_listLive_mono_on hst24 (heapClosed_reach H2 _)
        (db_listLive_snoc (db_listLive_mono_on hst12 (heapClosed_reach H1 _) hSubL1 fun p hp =>
          TwoZoneReach.root (by
            have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
            unfold rcSupp rcFull; omega)) hdcL)
        fun p hp => TwoZoneReach.root (by
          have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw]) p := db_rcAddList_mem hp
          unfold rcSupp rcFull; omega)
    have hst14 : MsStep cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H1 H4 :=
      msStep_trans (v2Sem_to_noDangling hm1)
        (fun q hq => by
          cases hasVst with
          | false => exact db_live_full hm1 q hq
          | true => exact db_live_full hm1 q (db_supp_add1 hq))
        hst12 (by rw [rcAddList_snoc] at hst24; exact db_msStep_drop_add1 hst24)
    have hRtb4 : RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) H4 tbP := by
      rw [rcAddList_snoc]
      exact db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst14
        (fun _ h => TwoZoneReach.root h) _ (hRtbP _ hRt1Base))
    have hRsb4 : RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) H4 sbP := by
      rw [rcAddList_snoc]
      exact db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst14
        (fun _ h => TwoZoneReach.root h) _ (hRsbP _ hRs1Base))
    exact hStep htok' hLe01 hLe1 hDisj01 hLook0 hst04 hlp1 hrec1 hmax1 hFv1 hCp1 hSubL4
      ⟨rfl, rfl⟩ (liveExprIn_mono_on hst14 (heapClosed_reach H1 _) (hRtbP _ hRt1Base) htbPL) hRtb4
      (liveExprIn_mono_on hst14 (heapClosed_reach H1 _) (hRsbP _ hRs1Base) hsbPL) hRsb4
      hSortNext hPreNext hCombine hm4
  cases hasVst with
  | true =>
    have hRswap : rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) vst) dcRaw =
        rcAdd1 (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) vst := by
      rw [rcAddList_snoc]; funext p; unfold rcAdd1; omega
    have hm3s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H2
        (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) vst) A' F' Δ k m3 :=
      hRswap ▸ hm3
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3s)
      (v2Sem_dec_ok (extInv := extInv) hm3s extMono extFramed fun _ H4 m4 hst4 hm4 hD4 =>
        hAfterDecVst
          (msStep_trans hNd0 hLive0 hst02 (by
            rw [rcAddList_snoc] at hst4; exact db_msStep_drop_list (db_msStep_drop_add1 hst4)))
          hst4 (hm4 hD4))
  | false =>
    rw [hvstF rfl]; dsimp only [cDec]
    have hm3s : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H2
        (rcAddList (rcAdd1 R dyn0.head) (ptrs ++ [dcRaw])) A' F' Δ k m3 := by
      rw [rcAddList_snoc]; exact hm3
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3s)
      (v2Sem_dec_scalar_ok hm3s fun _ _ => hAfterDecVst hst02 (msStep_refl _ _ _) hm3s)

include ih

private theorem db_bindStep_body
    {dyn : SfTcDyn} {H A F} {Δ : VLCtx} {data sz cap capB t s m}
    (hk : k ≤ fl)
    (htok : ObjVecTok A0 F0 data sz cap capB ptrs A F)
    (hInv : SfFVarStore.Le fvSt0 fvSt ∧
      (∀ id d, fvSt id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) ∧
      (∀ id, Δ0.lookupFVar id ≠ none → Δ.lookupFVar id ≠ none) ∧
      LkHeapNoDanglingH H0 ∧
      (∀ q, rcSupp (rcFull cfg.R_env (rcAdd1 R dyn0.head)) q → LkLiveObjAtH H0 q) ∧
      MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H ∧
      dyn.lpP = dyn0.lpP ∧ dyn.recD = dyn0.recD ∧ dyn.maxRecD = dyn0.maxRecD ∧
      v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      LkExprListLiveBvr H substs ptrs ∧
      (∀ a ∈ substs, lkExprLC a ∧ tcNoLitProjMData a = true) ∧
      (if isLam then LkExpr.lam tn td tb tbi else .forallE tn td tb tbi).structLooseBVarRange ≤
        substs.length ∧
      (if isLam then LkExpr.lam sn sd sb sbi else .forallE sn sd sb sbi).structLooseBVarRange ≤
        substs.length ∧
      tcNoLitProjMData (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) = true ∧
      tcNoLitProjMData (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) = true ∧
      LiveExprIn H t (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H t ∧
      LiveExprIn H s (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H s ∧
      v2DefEqSortOk lps v
        ((if isLam then LkExpr.lam tn td tb tbi else LkExpr.forallE tn td tb tbi).instantiatePure
          0 substs true)
        ((if isLam then LkExpr.lam sn sd sb sbi else LkExpr.forallE sn sd sb sbi).instantiatePure
          0 substs true) ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ
        ((if isLam then LkExpr.lam tn td tb tbi else LkExpr.forallE tn td tb tbi).instantiatePure
          0 substs true)
        ((if isLam then LkExpr.lam sn sd sb sbi else LkExpr.forallE sn sd sb sbi).instantiatePure
          0 substs true))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAddList (rcAdd1 R dyn0.head) ptrs) A F Δ k m) :
    leanTcBindBody (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc cfg.st
      dyn0.head dyn0.numIdx data sz cap t s kNext Q m := by
  rcases hInv with ⟨hLe0, hDisj0, hLook0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0, hFv, hCp,
    hSubL, hSubOk, hBvrT, hBvrS, hNoT, hNoS, htL, hRt, hsL, hRs, hSortI, hPreI⟩
  dsimp only [leanTcBindBody, cCall1]
  have hBvrTP : td.structLooseBVarRange ≤ substs.length ∧
      tb.structLooseBVarRange ≤ substs.length + 1 := by
    cases isLam <;>
      (simp only [↓reduceIte, Bool.false_eq_true, LkExpr.structLooseBVarRange, Nat.max_le] at hBvrT
       omega)
  have hBvrSP : sd.structLooseBVarRange ≤ substs.length ∧
      sb.structLooseBVarRange ≤ substs.length + 1 := by
    cases isLam <;>
      (simp only [↓reduceIte, Bool.false_eq_true, LkExpr.structLooseBVarRange, Nat.max_le] at hBvrS
       omega)
  have hNoTP : tcNoLitProjMData td = true ∧ tcNoLitProjMData tb = true := by
    cases isLam <;>
      (simp only [↓reduceIte, Bool.false_eq_true, tcNoLitProjMData, Bool.and_eq_true] at hNoT
       exact hNoT)
  have hNoSP : tcNoLitProjMData sd = true ∧ tcNoLitProjMData sb = true := by
    cases isLam <;>
      (simp only [↓reduceIte, Bool.false_eq_true, tcNoLitProjMData, Bool.and_eq_true] at hNoS
       exact hNoS)
  rw [db_inst_bind, db_inst_bind] at hSortI hPreI
  let tdI := td.instantiatePure 0 substs true
  let sdI := sd.instantiatePure 0 substs true
  let tb1 := tb.instantiatePure 1 substs true
  let sb1 := sb.instantiatePure 1 substs true
  have hlcTD : lkExprLC tdI := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
      (fun a ha => (hSubOk a ha).1) (e := td) (off := 0) (by omega)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hlcSD : lkExprLC sdI := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := substs) (rev := true)
      (fun a ha => (hSubOk a ha).1) (e := sd) (off := 0) (by omega)
    unfold lkExprLC; exact Nat.eq_zero_of_le_zero h0
  have hNoTD : tcNoLitProjMData tdI = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) td 0 hNoTP.1
  have hNoSD : tcNoLitProjMData sdI = true :=
    v2Tc4_noLitProjMData_instPure substs true (fun a ha => (hSubOk a ha).2) sd 0 hNoSP.1
  have hS7Doms : v2Sort7Type lps v tdI ∧ v2Sort7Type lps v sdI ∧
      v2Sort7Type lps v tb1 ∧ v2Sort7Type lps v sb1 := by
    cases isLam with
    | true =>
      simp only [↓reduceIte] at hSortI
      rcases hSortI with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, h1, h2, hd1, hb1, hd2, hb2⟩
      · have h1' : v2Sort7Type lps v (.lam tn tdI tb1 tbi) := by
          rcases h1 with h | ⟨_, hc⟩; exact h; cases hc
        have h2' : v2Sort7Type lps v (.lam sn sdI sb1 sbi) := by
          rcases h2 with h | ⟨_, hc⟩; exact h; cases hc
        exact ⟨v2Sort6Bound_to_sort7Type h1'.1, v2Sort6Bound_to_sort7Type h2'.1,
          v2Sort6Bound_to_sort7Type h1'.2, v2Sort6Bound_to_sort7Type h2'.2⟩
      · injection h1 with _ htd htb _; injection h2 with _ hsd hsb _
        subst htd; subst htb; subst hsd; subst hsb; exact ⟨hd1, hd2, hb1, hb2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hSortI
      rcases hSortI with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, hc, _⟩
      · have h1' : v2Sort7Type lps v (.forallE tn tdI tb1 tbi) := by
          rcases h1 with h | ⟨_, hc⟩; exact h; cases hc
        have h2' : v2Sort7Type lps v (.forallE sn sdI sb1 sbi) := by
          rcases h2 with h | ⟨_, hc⟩; exact h; cases hc
        exact ⟨h1'.1, h2'.1, h1'.2, h2'.2⟩
      · cases hc
  obtain ⟨hPreDom, D2, u2, htrD2, hcbD2, hu2Le, hD2S⟩ :=
    v2DefEqPre_bind_dom G hmE hvPos (db_wf hm) hPreI
  have hStepGet1 : ∀ {e p nm d b bi} (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0
      fvSt dyn H (rcAddList (rcAdd1 R dyn0.head) ptrs) A F Δ k m),
      LiveExprIn H e (if isLam then .lam nm d b bi else .forallE nm d b bi) →
      RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H e →
      (∀ q, RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H q →
        LiveExprIn H q d → p q m) →
      cGet (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) e 1#32 p m := by
    intro e p nm d b bi hm0 he hRe hp
    dsimp only [cGet]
    cases isLam with
    | true =>
      simp only [↓reduceIte] at he
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm0)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm0 he hRe
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, nm, d, b, bi, rfl⟩))))))))
          fun q hRq _ _ _ _ _ _ _ hL1 _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q (hRq _ hRe) (hL1 nm d b bi rfl rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm0)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm0 he hRe
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, nm, d, b, bi, rfl⟩)))))))))))
          fun q hRq _ _ _ _ _ _ _ _ _ _ hP1 _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _; exact hp q (hRq _ hRe) (hP1 nm d b bi rfl rfl)
  refine hStepGet1 hm htL hRt fun tdP hRtdP htdPL => ?_
  refine hStepGet1 hm hsL hRs fun sdP hRsdP hsdPL => ?_
  have hfp0 := liveFootprint_reach (v2Sem_to_noDangling hm) (db_live_full hm)
  refine v2_mTcExprEqv (extInv := extInv) hClean extMono hm htdPL hsdPL
    (fun ec H1 m1 dyn1 hext1 hdy1 hm1 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm1)
        (v2Sem_dec_scalar_ok hm1 fun _ _ =>
          hCl false false ec htok hLe0 hDisj0
            (msStep_trans hNd0 hLive0 hst0 (msStep_of_heapExt hext1))
            (hdy1.2.2.2.1.trans hlp0) (hdy1.2.2.2.2.1.trans hrec0) (hdy1.2.2.2.2.2.1.trans hmax0)
            hFv hm1 fun h => by cases h))
    fun sameD m1 hm1 hSame => ?_
  by_cases hsd : sameD = true
  · rw [ite_eq_left hsd]
    have hEqvI : tdI.eqv sdI = true :=
      v2Bind_eqv_instPure (v2Tc4_noMData_of_noLitProjMData hNoTP.1)
        (v2Tc4_noMData_of_noLitProjMData hNoSP.1) (hSame hsd)
    exact db_bindStep_afterDom (extInv := extInv) (vst := 1#64) (hasVst := false)
      G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed hCl hStep htok hm1
      ⟨hLe0, fun _ _ h => h, hDisj0, hLook0, hNd0, hLive0, hst0, hlp0, hrec0, hmax0,
       hFv, hCp, hSubL, hSubOk, hBvrTP, hBvrSP, hNoTP, hNoSP, htL, hRt, hsL, hRs, hsdPL,
       hS7Doms, hPreI, v2SemDefEqRel_of_eqv hLkNi hEqvI, htrD2, hcbD2, hu2Le, hD2S,
       (fun h => by cases h), (fun _ => rfl)⟩
  · rw [ite_eq_right hsd]
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 t1)
      hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm1)
      (v2Sem_instRev_objVec_ok htok hm1 extMono extFramed hM0 hsdPL hSubL
        fun rawV H2 m2 hst2 hm2 hrawV hD2 => ?_)
    dsimp only
    have hst02 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H2 :=
      msStep_trans hNd0 hLive0 hst0 (db_msStep_drop_list hst2)
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm2 hD2)
      (fun ec H3 m3 dyn3 _ hext3 hdy3 hm3 => by
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm3)
          (v2Sem_dec_scalar_ok hm3 fun _ _ =>
            hCl false false ec htok hLe0 hDisj0
              (msStep_trans hNd0 hLive0 hst02 (msStep_of_heapExt hext3))
              (hdy3.2.2.2.1.trans hlp0) (hdy3.2.2.2.2.1.trans hrec0) (hdy3.2.2.2.2.2.1.trans hmax0)
              hFv hm3 fun h => by cases h))
      fun hrawVNe hm2' => ?_
    have hvstL := hrawV hrawVNe
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_dec_scalar_ok hm2' fun _ _ => ?_)
    have hfp1 := liveFootprint_reach (v2Sem_to_noDangling hm1) (db_live_full hm1)
    have htdPL2 : LiveExprIn H2 tdP td := liveExprIn_mono_on hst2 (heapClosed_reach H _) hRtdP htdPL
    have hRtdP2 : RcReachMs cfg.R_env (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) rawV) H2 tdP :=
      db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ hst2
        (fun _ h => TwoZoneReach.root h) _ hRtdP)
    have hSubL2 : LkExprListLiveBvr H2 substs ptrs :=
      db_listLive_mono_on hst2 (heapClosed_reach H _) hSubL fun p hp =>
        TwoZoneReach.root (by
          have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
          unfold rcSupp rcFull; omega)
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_instantiate_rev" t4 t1)
      hClean mext_instRev (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_instRev_objVec_ok htok hm2' extMono extFramed hM0 htdPL2 hSubL2
        fun rawT H3 m3 hst3 hm3 hrawT hD3 => ?_)
    dsimp only
    have hst03 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H3 :=
      msStep_trans hNd0 hLive0 hst02 (db_msStep_drop_list (db_msStep_drop_add1 hst3))
    refine v2_mAdoptExpr (extInv := extInv) hClean extMono (hm3 hD3)
      (fun ec H4 m4 dyn4 _ hext4 hdy4 hm4 => by
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
          (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 =>
            hCl false false ec htok hLe0 hDisj0
              (msStep_trans hNd0 hLive0 hst03
                (msStep_trans (v2Sem_to_noDangling (hm3 hD3))
                  (fun q hq => db_live_full (hm3 hD3) q (by
                    by_cases h0 : rawT = 0#64
                    · rw [ite_eq_left h0]; exact db_supp_add1 (db_supp_list hq)
                    · rw [ite_eq_right h0]; exact db_supp_add1 (db_supp_add1 (db_supp_list hq))))
                  (msStep_of_heapExt hext4)
                  (db_msStep_drop_list hst5)))
              (hdy4.2.2.2.1.trans hlp0) (hdy4.2.2.2.2.1.trans hrec0) (hdy4.2.2.2.2.2.1.trans hmax0)
              hFv (hm5 hD5) fun h => by cases h))
      fun hrawTNe hm3' => ?_
    have hvttL := hrawT hrawTNe
    have hvstL3 : LiveExprIn H3 rawV sdI :=
      liveExprIn_mono_on hst3 (heapClosed_reach H2 _) db_reach_add1_root hvstL
    have hfp2 := liveFootprint_reach (v2Sem_to_noDangling hm2') (db_live_full hm2')
    have hRvst3 : RcReachMs cfg.R_env
        (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R dyn0.head) ptrs) rawV) rawT) H3 rawV :=
      db_reach_weaken_add1 (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp2.2, hfp2.1⟩ hst3
        (fun _ h => TwoZoneReach.root h) _ db_reach_add1_root)
    have hDeMem : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    refine cCall_fullRec_fn (j := kBudget 0 k 1 0) (by simp [kBudget]) hDeMem
      (v2Rank_isDefEq (extInv := extInv) hClean extMono ih hk hm3' hFv hCp
        (Or.inl ⟨v2Sort7OrBareSort_of_sort7 hS7Doms.1, v2Sort7OrBareSort_of_sort7 hS7Doms.2.1⟩)
        hvttL db_reach_add1_root hvstL3 hRvst3 hlcTD hlcSD hNoTD hNoSD hPreDom
        fun okD eqD errD fvSt4 dyn4 H4 m4 hst4 hFv4 hm4 hokD => ?_)
    dsimp only
    have hLe04 : SfFVarStore.Le fvSt0 fvSt4 := fun id d h => hst4.1 id d (hLe0 id d h)
    have hDisj04 : ∀ id d, fvSt4 id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d :=
      fun id d hd hlu0 => hDisj0 id d (hst4.2.1 id d hd (hLook0 id hlu0)) hlu0
    have hst04 : MsStep cfg.R_env (rcAdd1 R dyn0.head) H0 H4 :=
      msStep_trans hNd0 hLive0 hst03
        (db_msStep_drop_list (db_msStep_drop_add1 (db_msStep_drop_add1 hst4.2.2.1)))
    have hlp4 : dyn4.lpP = dyn0.lpP := hst4.2.2.2.2.2.1.trans hlp0
    have hrec4 : dyn4.recD = dyn0.recD := hst4.2.2.2.2.2.2.1.trans hrec0
    have hmax4 : dyn4.maxRecD = dyn0.maxRecD := hst4.2.2.2.2.2.2.2.trans hmax0
    have hDec2Cl : ∀ okR eqR errR, (okR = true → eqR = false) →
        cDec (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt rawT
          (cDec (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt rawV
            (leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
              dyn0.head dyn0.numIdx data sz Q (okR, eqR, errR, ()))) m4 := by
      intro okR eqR errR hRes
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
        (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
      have hm5' := hm5 hD5
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm5')
        (v2Sem_dec_ok (extInv := extInv) hm5' extMono extFramed fun _ H6 m6 hst6 hm6 hD6 =>
          hCl okR eqR errR htok hLe04 hDisj04
            (msStep_trans hNd0 hLive0 hst04
              (msStep_trans (v2Sem_to_noDangling hm4)
                (fun q hq => db_live_full hm4 q (db_supp_add1 (db_supp_add1 (db_supp_list hq))))
                (db_msStep_drop_list (db_msStep_drop_add1 hst5)) (db_msStep_drop_list hst6)))
            hlp4 hrec4 hmax4 hFv4 (hm6 hD6) hRes)
    cases okD
    · simp only [↓reduceIte]; exact hDec2Cl false false errD fun h => by cases h
    simp only [Bool.true_eq_false, ↓reduceIte]
    cases eqD
    · simp only [↓reduceIte]; exact hDec2Cl true false 0#32 fun _ => rfl
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean mext_dec (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hm5' := hm5 hD5
    have hstH5 : MsStep cfg.R_env (rcAddList (rcAdd1 R dyn0.head) ptrs) H H5 :=
      msStep_trans (v2Sem_to_noDangling hm1) (db_live_full hm1) hst2
        (msStep_trans (v2Sem_to_noDangling hm2') (fun q hq => db_live_full hm2' q (db_supp_add1 hq))
          (db_msStep_drop_add1 hst3)
          (msStep_trans (v2Sem_to_noDangling hm3')
            (fun q hq => db_live_full hm3' q (db_supp_add1 (db_supp_add1 hq)))
            (db_msStep_drop_add1 (db_msStep_drop_add1 hst4.2.2.1)) (db_msStep_drop_add1 hst5)))
    have hvstL5 : LiveExprIn H5 rawV sdI :=
      liveExprIn_mono_on (msStep_trans (v2Sem_to_noDangling hm3')
        (fun q hq => db_live_full hm3' q (db_supp_add1 hq))
        (db_msStep_drop_add1 hst4.2.2.1) hst5)
        (heapClosed_reach H3 _) db_reach_add1_root hvstL3
    have hSubL5 : LkExprListLiveBvr H5 substs ptrs :=
      db_listLive_mono_on hstH5 (heapClosed_reach H _) hSubL fun p hp =>
        TwoZoneReach.root (by
          have hpos : 0 < rcAddList (rcAdd1 R dyn0.head) ptrs p := db_rcAddList_mem hp
          unfold rcSupp rcFull; omega)
    exact db_bindStep_afterDom (extInv := extInv) (vst := rawV) (hasVst := true)
      G hmE hvPos hcl hLkNi hM0 hClean extMono extFramed hCl hStep htok hm5'
      ⟨hLe04, hst4.1, hDisj04, hLook0, hNd0, hLive0,
       msStep_trans hNd0 hLive0 hst04 (db_msStep_drop_list (db_msStep_drop_add1 hst5)),
       hlp4, hrec4, hmax4, hFv4, v2CtxCompatCastB_of_callStep hst4 hCp, hSubL5, hSubOk,
       hBvrTP, hBvrSP, hNoTP, hNoSP,
       liveExprIn_mono_on hstH5 (heapClosed_reach H _) hRt htL,
       UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hstH5
         (fun _ h => TwoZoneReach.root h) _ hRt,
       liveExprIn_mono_on hstH5 (heapClosed_reach H _) hRs hsL,
       UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hstH5
         (fun _ h => TwoZoneReach.root h) _ hRs,
       liveExprIn_mono_on hstH5 (heapClosed_reach H _) hRsdP hsdPL,
       hS7Doms, hPreI, hokD rfl rfl, htrD2, hcbD2, hu2Le, hD2S,
       (fun _ => hvstL5), (fun h => by cases h)⟩

end

end

public section

theorem v2Rank_isDefEqBinding {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hM0 : cfg.M = 0)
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
    {fvSt dyn H R A F Δ k} {isLam : Bool} {tn sn td tb sd sb tbi sbi t s m Q} (hk : k ≤ fl)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hInv : v2FvStSort7 lps v fvSt ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ ∧
      LiveExprIn H t (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) ∧
      RcReachMs cfg.R_env R H t ∧
      LiveExprIn H s (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      RcReachMs cfg.R_env R H s ∧
      lkExprLC (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) ∧
      lkExprLC (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      tcNoLitProjMData (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) = true ∧
      tcNoLitProjMData (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) = true ∧
      v2DefEqSortOk lps v
        (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
        (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi) ∧
      v2DefEqPre bud env cfg.lkenv lps v Δ
        (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
        (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi))
    (hQ : ∀ ok eq err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
      (ok = true → eq = true → v2SemDefEqRel bud env cfg.lkenv lps v fvSt'
        (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi)
        (if isLam then .lam sn sd sb sbi else .forallE sn sd sb sbi)) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 2 0) "lean__tc_is_def_eq_binding" t4 tExpB
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, htL, hRt, hsL, hRs, hlcT, hlcS, hNoT, hNoS, hSort, hPre⟩
  have hFn : lean__tc_is_def_eq_binding ∈ TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns := by
    dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn
  rw [show kBudget 0 k 2 0 = (kBudget 0 k 2 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_defEqExt_intro hFn ?_
  dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtStepEnv, leanTcIsDefEqBindingSpec,
    mRd64, mScopedLctxEnter, cInc, cTag]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, ?_⟩
  obtain ⟨Rlc, hRlc, hhdLive, hSave⟩ := UnivV2Tc4Part2Bind.v2Sem_inv_lctx_save hm
  refine ⟨dyn.head, dyn.numIdx, Rlc, hRlc, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean mext_inc (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_inc_ok hm extMono hhdLive fun H1 m1 hext1 hm1 hD1 => ?_)
  have hm1 := hm1 hD1
  have htL1 := liveExprIn_mono hext1.1 htL
  have hsL1 := liveExprIn_mono hext1.1 hsL
  have hRt1 : RcReachMs cfg.R_env (rcAdd1 R dyn.head) H1 t :=
    db_reach_weaken_add1 (db_reach_of_heapLe hext1.1 hRt)
  have hRs1 : RcReachMs cfg.R_env (rcAdd1 R dyn.head) H1 s :=
    db_reach_weaken_add1 (db_reach_of_heapLe hext1.1 hRs)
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
          _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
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
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm1)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm1 htL1
      fun kTag h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hAll => ?_)
  dsimp only; intro _
  have hkTagEq : kTag = if isLam then 6#32 else 7#32 :=
    db_tag_of_bind isLam rfl h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 hAll
  subst hkTagEq
  have hNd1 := v2Sem_to_noDangling hm1
  have hLive1 := db_live_full hm1
  have hLoop : ∀ (rem : Nat) {fvStL dynL HL data sz cap capB ptrs substs AL FL ΔL tL sL tLE sLE mL}
      (first : Bool),
      db_bindDepth isLam tLE ≤ rem →
      (first = true →
        (∃ n1 d1 b1 bi1, tLE = if isLam then .lam n1 d1 b1 bi1 else .forallE n1 d1 b1 bi1) ∧
        (∃ n2 d2 b2 bi2, sLE = if isLam then .lam n2 d2 b2 bi2 else .forallE n2 d2 b2 bi2)) →
      ObjVecTok A F data sz cap capB ptrs AL FL →
      (SfFVarStore.Le fvSt fvStL ∧
        (∀ id d, fvStL id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) ∧
        (∀ id, Δ.lookupFVar id ≠ none → ΔL.lookupFVar id ≠ none) ∧
        MsStep cfg.R_env (rcAdd1 R dyn.head) H1 HL ∧
        dynL.lpP = dyn.lpP ∧ dynL.recD = dyn.recD ∧ dynL.maxRecD = dyn.maxRecD ∧
        v2FvStSort7 lps v fvStL ∧ v2CtxCompatCastB bud env cfg.lkenv lps v fvStL ΔL ∧
        LkExprListLiveBvr HL substs ptrs ∧
        (∀ a ∈ substs, lkExprLC a ∧ tcNoLitProjMData a = true) ∧
        tLE.structLooseBVarRange ≤ substs.length ∧ sLE.structLooseBVarRange ≤ substs.length ∧
        tcNoLitProjMData tLE = true ∧ tcNoLitProjMData sLE = true ∧
        LiveExprIn HL tL tLE ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn.head) ptrs) HL tL ∧
        LiveExprIn HL sL sLE ∧ RcReachMs cfg.R_env (rcAddList (rcAdd1 R dyn.head) ptrs) HL sL ∧
        v2DefEqSortOk lps v
          (tLE.instantiatePure 0 substs true) (sLE.instantiatePure 0 substs true) ∧
        v2DefEqPre bud env cfg.lkenv lps v ΔL
          (tLE.instantiatePure 0 substs true) (sLE.instantiatePure 0 substs true)) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvStL dynL
        HL (rcAddList (rcAdd1 R dyn.head) ptrs) AL FL ΔL k mL →
      (∀ ok eq err fvSt' dyn' H' m',
        v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H1 H' →
        SfFVarStore.Le fvStL fvSt' →
        v2FvStSort7 lps v fvSt' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k m' →
        (ok = true → eq = true →
          v2SemDefEqRel bud env cfg.lkenv lps v fvSt'
            (tLE.instantiatePure 0 substs true) (sLE.instantiatePure 0 substs true)) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc cfg.st
        dyn.head dyn.numIdx (if isLam then 6#32 else 7#32) Q (rem + 1)
        data sz cap tL sL first mL := by
    intro rem; induction rem with
    | zero =>
      intro fvStL dynL HL data sz cap capB ptrs substs AL FL ΔL tL sL tLE sLE mL first
        hdep hFirst htok hI hmL hQL
      rcases hI with ⟨hLe0, hDisj0, hLook0, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
        hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL⟩
      have hfFalse : first = false := by
        cases first with
        | false => rfl
        | true =>
          obtain ⟨⟨n1, d1, b1, bi1, hEq⟩, _⟩ := hFirst rfl
          rw [hEq] at hdep; cases isLam <;> simp [db_bindDepth] at hdep
      subst hfFalse; dsimp only [leanTcDefEqBindLoop, Bool.false_eq_true, ↓reduceIte, cTag]
      refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
        hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hmL)
        (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL htLL
          fun tt _ _ _ _ _ _ h6t h7t _ _ _ _ _ => ?_)
      dsimp only; intro _
      have hne : tt ≠ (if isLam then 6#32 else 7#32) := fun hEq => by
        cases isLam with
        | true => obtain ⟨_, _, _, _, h⟩ := h6t hEq; rw [h] at hdep; simp [db_bindDepth] at hdep
        | false => obtain ⟨_, _, _, _, h⟩ := h7t hEq; rw [h] at hdep; simp [db_bindDepth] at hdep
      rw [ite_eq_right hne]
      exact db_bindFinish (extInv := extInv) hM0 hClean extMono extFramed ih hk htok
        ⟨hLe0, hDisj0, hLook0, hNd1, hLive1, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
         hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL, hSave1⟩
        hmL hQL
    | succ rem ihR =>
      intro fvStL dynL HL data sz cap capB ptrs substs AL FL ΔL tL sL tLE sLE mL first
        hdep hFirst htok hI hmL hQL
      rcases hI with ⟨hLe0, hDisj0, hLook0, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
        hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL⟩
      have hDoStep : ∀ {n1 d1 b1 bi1 n2 d2 b2 bi2},
          tLE = (if isLam then .lam n1 d1 b1 bi1 else .forallE n1 d1 b1 bi1) →
          sLE = (if isLam then .lam n2 d2 b2 bi2 else .forallE n2 d2 b2 bi2) →
          leanTcBindBody (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc cfg.st
            dyn.head dyn.numIdx data sz cap tL sL
            (fun d' s' c' tb sb => leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1))
              cfg.rt cfg.tc cfg.st dyn.head dyn.numIdx (if isLam then 6#32 else 7#32) Q (rem + 1)
              d' s' c' tb sb false)
            Q mL := by
        intro n1 d1 b1 bi1 n2 d2 b2 bi2 htEq hsEq
        subst htEq; subst hsEq
        have hClS : ∀ {fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m'} ok eq err,
            ObjVecTok A F d' s' c' cB' ps' A' F' →
            SfFVarStore.Le fvSt fvSt' →
            (∀ id d, fvSt' id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) →
            MsStep cfg.R_env (rcAdd1 R dyn.head) H1 H' →
            dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
            v2FvStSort7 lps v fvSt' →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
              H' (rcAddList (rcAdd1 R dyn.head) ps') A' F' Δ' k m' →
            (ok = true → eq = false) →
            leanTcBindClean (lkTcFullStepPrev Γext (kBudget 0 k 2 0 - 1)) cfg.rt cfg.tc
              dyn.head dyn.numIdx d' s' Q (ok, eq, err, ()) m' := by
          intro fvSt' dyn' H' d' s' c' cB' ps' A' F' Δ' m' ok eq err htok' hLe0' hDisj' hst'
            hlp' hrec' hmax' hFv' hm' hRes
          dsimp only [leanTcBindClean, cCall0]
          refine v2_cCall_clean (ex := Extern.mk "lk_tc_obj_vec_free" t3 [])
            hClean mext_objVecFree (by decide) (by decide) (v2Sem_to_roDisj hm')
            (v2Sem_objVecFree_ok (extInv := extInv) htok' hm' extMono extFramed
              fun H2 m2 hst2 hm2 hD2 => ?_)
          have hm2' := hm2 hD2
          have hst02 : MsStep cfg.R_env (rcAdd1 R dyn.head) H1 H2 :=
            msStep_trans hNd1 hLive1 hst' hst2
          have hst02H : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H1 H2 :=
            hst02.anti (heapReach_mono_root fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1 at hq ⊢
              split at hq
              · subst_vars; simp; omega
              · simp at hq; omega)
          refine v2_inferLctxRestore (extInv := extInv) hClean extMono extFramed hm2'
            (hSave1 hLe0' hDisj' hst02H hm2') fun H3 m3 hst3 hm3 =>
              hQ ok eq err fvSt' { dyn' with head := dyn.head, numIdx := dyn.numIdx } H3 m3
                (v2SemCallStep_trans (v2Sem_to_noDangling hm) (db_live_full hm)
                  (db_callStep_of_heapExt hext1)
                  ⟨hLe0', hDisj', msStep_trans hNd1 (fun q hq => hLive1 q (db_supp_add1 hq))
                    (db_msStep_drop_add1 hst02) hst3, rfl, rfl, hlp', hrec', hmax'⟩)
                hFv' hm3 fun h1 h2 => absurd (hRes h1) (by rw [h2]; decide)
        refine db_bindStep_body (extInv := extInv) G hmE hvPos hcl hLkNi hM0 hClean extMono
          extFramed ih hClS
          (fun {fvSt' dyn' H' d' s' c' cB' A' F' Δ' tbP sbP aP aE m'} htok' hLe0' hLeL'
            hDisj' hLook' hst' hlp' hrec' hmax' hFv' hCp' hSubL' haOk htbPL hRtbP hsbPL hRsbP
            hSort' hPre' hComb hm' => ?_) hk htok
          ⟨hLe0, hDisj0, hLook0, hNd1, hLive1, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
           hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL⟩ hmL
        have hBvrB1 : b1.structLooseBVarRange ≤ (substs ++ [aE]).length := by
          cases isLam <;>
            (simp only [↓reduceIte, Bool.false_eq_true, LkExpr.structLooseBVarRange,
              Nat.max_le] at hBvrT; simp; omega)
        have hBvrB2 : b2.structLooseBVarRange ≤ (substs ++ [aE]).length := by
          cases isLam <;>
            (simp only [↓reduceIte, Bool.false_eq_true, LkExpr.structLooseBVarRange,
              Nat.max_le] at hBvrS; simp; omega)
        have hNoB1 : tcNoLitProjMData b1 = true := by
          cases isLam <;>
            (simp only [↓reduceIte, Bool.false_eq_true, tcNoLitProjMData,
              Bool.and_eq_true] at hNoTL; exact hNoTL.2)
        have hNoB2 : tcNoLitProjMData b2 = true := by
          cases isLam <;>
            (simp only [↓reduceIte, Bool.false_eq_true, tcNoLitProjMData,
              Bool.and_eq_true] at hNoSL; exact hNoSL.2)
        refine ihR false (by cases isLam <;> (simp [db_bindDepth] at hdep; omega))
          (fun h => by cases h) htok'
          ⟨hLe0', hDisj', hLook', hst', hlp', hrec', hmax', hFv', hCp', hSubL',
           fun a ha => (List.mem_append.mp ha).elim (hSubOk a)
             (fun h => List.mem_singleton.mp h ▸ haOk),
           hBvrB1, hBvrB2, hNoB1, hNoB2, htbPL, hRtbP, hsbPL, hRsbP, hSort', hPre'⟩ hm'
          fun okE eqE errE fvStE dynE HE mE hstE hLeE hFvE hmE' hResE =>
            hQL okE eqE errE fvStE dynE HE mE hstE
              (fun id d h => hLeE id d (hLeL' id d h)) hFvE hmE'
              fun h1 h2 => hComb fvStE hLeE (hResE h1 h2)
      dsimp only [leanTcDefEqBindLoop]
      cases first with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨⟨n1, d1, b1, bi1, h1⟩, ⟨n2, d2, b2, bi2, h2⟩⟩ := hFirst rfl
        exact hDoStep h1 h2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, cTag]
        refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
          hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hmL)
          (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL htLL
            fun tt _ _ _ _ _ _ h6t h7t _ _ _ _ _ => ?_)
        dsimp only; intro _
        by_cases htt : tt = (if isLam then 6#32 else 7#32)
        · rw [ite_eq_left htt]
          refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
            hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hmL)
            (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hmL hsLL
              fun ts _ _ _ _ _ _ h6s h7s _ _ _ _ _ => ?_)
          dsimp only; intro _
          by_cases hts : ts = (if isLam then 6#32 else 7#32)
          · rw [ite_eq_left hts]
            cases isLam with
            | true =>
              obtain ⟨n1, d1, b1, bi1, h1⟩ := h6t htt
              obtain ⟨n2, d2, b2, bi2, h2⟩ := h6s hts
              exact hDoStep h1 h2
            | false =>
              obtain ⟨n1, d1, b1, bi1, h1⟩ := h7t htt
              obtain ⟨n2, d2, b2, bi2, h2⟩ := h7s hts
              exact hDoStep h1 h2
          · rw [ite_eq_right hts]
            exact db_bindFinish (extInv := extInv) hM0 hClean extMono extFramed ih hk htok
              ⟨hLe0, hDisj0, hLook0, hNd1, hLive1, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
               hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL,
               hSave1⟩ hmL hQL
        · rw [ite_eq_right htt]
          exact db_bindFinish (extInv := extInv) hM0 hClean extMono extFramed ih hk htok
            ⟨hLe0, hDisj0, hLook0, hNd1, hLive1, hst0, hlp0, hrec0, hmax0, hFvL, hCpL,
             hSubL, hSubOk, hBvrT, hBvrS, hNoTL, hNoSL, htLL, hRtL, hsLL, hRsL, hSortL, hPreL,
             hSave1⟩ hmL hQL
  refine ⟨db_bindDepth isLam (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi) + 1,
    hLoop (db_bindDepth isLam (if isLam then .lam tn td tb tbi else .forallE tn td tb tbi))
      (substs := []) true
      (Nat.le_refl _) (fun _ => ⟨⟨tn, td, tb, tbi, rfl⟩, ⟨sn, sd, sb, sbi, rfl⟩⟩)
      (objVecTok_empty A F)
      ⟨fun _ _ h => h, fun _ _ h _ => h, fun _ h => h, msStep_refl _ _ _, rfl, rfl, rfl,
       hFv, hCp, trivial, (fun _ h => by cases h),
       (by simpa [lkExprLC] using hlcT), (by simpa [lkExprLC] using hlcS), hNoT, hNoS,
       htL1, hRt1, hsL1, hRs1,
       (by cases isLam <;> simpa [LkExpr.instantiatePure] using hSort),
       (by cases isLam <;> simpa [LkExpr.instantiatePure] using hPre)⟩
      hm1 fun ok eq err fvSt' dyn' H' m' hst' _ hFv' hm' hRes => ?_⟩
  exact hQ ok eq err fvSt' dyn' H' m'
    (v2SemCallStep_trans (v2Sem_to_noDangling hm) (db_live_full hm)
      (db_callStep_of_heapExt hext1) hst') hFv' hm' fun h1 h2 => by
      have hr := hRes h1 h2
      cases isLam <;> simpa [LkExpr.instantiatePure] using hr

/-! ## 3. Rank 3 (`lean__tc_quick_is_def_eq`) -/

private theorem db_psetContains_tri_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k} {slot : SfPsetSlot} {a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ res m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (res ≠ 0#32 → res ≠ 2#32 →
        ∃ a0 b0 pfx ngIdx,
          ((a0.eqv aE = true ∧ b0.eqv bE = true) ∨ (a0.eqv bE = true ∧ b0.eqv aE = true)) ∧
          (∀ id, UnivV2TcTriadCloseInv.lkNameGenFresh pfx0 ng0 id →
            UnivV2TcTriadCloseInv.lkNameGenFresh pfx ngIdx id) ∧
          v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt ∧
          v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot a0 b0) →
      Q (res, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hEx35 : ⟨"lk_expr_pset_contains", [i64, i64, i64, i64, i64], [i32],
      UnivMpzBoundLeMapRc.lkExprPsetContainsRcLeSpec, false⟩ ∈
      UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs := by
    unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
    iterate 35 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  apply UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra
    (S := UnivMpzBoundLeMapRc.lkExprPsetContainsRcLeSpec) hEx35
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := UnivTcWhnfDeepWpInstBase.allocMapUnion rawBase
    (UnivTcWhnfDeepWpInstBase.allocMapUnion A_ext cs.bufLive)
  have hpsWf : (UnivTcCicEnvWpCacheBase.sfGetPset cs slot).Wf ∧
      UnivTcCicUnifiedWpBase.SfPsetState01 (UnivTcCicEnvWpCacheBase.sfGetPset cs slot).es ∧
      UnivTcCicEnvWpInv.SfPsetSemOk (UnivTcTotalTermBase.SfMemSafePairOk H_real)
        (UnivTcCicEnvWpCacheBase.sfGetPset cs slot).es ∧
      (∀ e ∈ (UnivTcCicEnvWpCacheBase.sfGetPset cs slot).es, e.state ≠ 0#64 →
        HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b) := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      w0, z0, s0, r0, w1, z1, s1, r1, _⟩
    cases slot
    · exact ⟨w0, z0, s0, r0⟩
    · exact ⟨w1, z1, s1, r1⟩
  obtain ⟨hpsW, _, hpsS, hpsR⟩ := hpsWf; let ps := UnivTcCicEnvWpCacheBase.sfGetPset cs slot
  let TcTail : Mem 64 → Prop :=
    UnivMpzBoundLeBase.msTcFixedMem cfg dyn ngPfx ngIdx ⋆
    UnivTcCicEnvWpCacheBase.sfRestPsetMem cs slot cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := UnivTcCicEnvWpCacheBase.sfTcCaches_pset_focus slot
      (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := Runtime.ProofsLeanObjDec.lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0
      (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW0
    unfold UnivTcCicEnvWpInv.SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap.MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (Runtime.Spec.lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      Core.ProofsCoreAlgExprMap.lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      Core.ProofsCoreAlgExprMap.lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : UnivMpzBoundLeMapRc.LkMapHeapRcWfLe cfg.M w0.live
      (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (UnivMpzBoundLePart1Cache.lkExprSubHeap_sub p o hp),
     UnivMpzBoundLePart1Cache.lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) p e
    then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q =>
        (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; unfold UnivTcTotalTermEnv.msLocRc; dsimp only; omega) p hp
  have haRaw : LiveExprIn H_sub a aE := UnivMpzBoundLeReach.liveExprIn_mask_iff.mp (hH ▸ ha)
  have hbRaw : LiveExprIn H_sub b bE := UnivMpzBoundLeReach.liveExprIn_mask_iff.mp (hH ▸ hb)
  refine ⟨cfg.M, UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub, H_real, exprOf, aE, bE,
    w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR,
    hwf0, sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr haRaw,
    UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr hbRaw,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
      have ha' := UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr
        (UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr
        (UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e, LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.a e := ⟨ea', ha'⟩
      have h2 : ∃ e, LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.b e := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩⟩,
    fun res regs' m' _ hm' hret => ?_⟩
  have hmInv' : m'.inter ro.mem = ∅ →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m' := by
    intro hD'
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : Runtime.ProofsLeanObjDec.LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
        (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) 0 := { w0 with regs := regs' }
    have hcore' := Runtime.ProofsLeanObjDec.lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem, w', Ftail] at h1 ⊢
          unfold UnivTcCicEnvWpInv.SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := UnivTcCicEnvWpCacheBase.sfTcCaches_pset_unfocus slot
      (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : UnivTcCicEnvWpCacheBase.sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3, hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  refine hQ res m' hmInv' fun hne0 hne2 => ?_
  rcases hret with rfl | rfl | ⟨_, ent, hmE, hsE, hEqv⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
    obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
    have haSub := UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R
    have hbSub := UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R
    have hEqA : exprOf ent.a = ea' := by
      have hex : ∃ e, LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.a e :=
        ⟨ea', UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr haSub⟩
      have hch :
          LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.a (exprOf ent.a) := by
        dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_func
        (UnivMpzBoundLeBase.lkHeapStrictSub_wf hSub hwf)
        (UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr_rev hch) haSub
    have hEqB : exprOf ent.b = eb' := by
      have hex : ∃ e, LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.b e :=
        ⟨eb', UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr hbSub⟩
      have hch :
          LiveExprIn (UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub) ent.b (exprOf ent.b) := by
        dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_func
        (UnivMpzBoundLeBase.lkHeapStrictSub_wf hSub hwf)
        (UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr_rev hch) hbSub
    rw [hEqA, hEqB] at hEqv
    exact ⟨ea', eb', pfxNm, ngIdx.toNat, hEqv, hsem1, hsem2,
      v2Sem_psetEntryValid_of_cachesValid slot hsem8 hmE hsE
        (UnivMpzBoundLeReach.liveExprIn_mask_iff.mpr haSub)
        (UnivMpzBoundLeReach.liveExprIn_mask_iff.mpr hbSub)⟩

theorem v2Rank_quickIsDefEq {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hM0 : cfg.M = 0)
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
      v2DefEqSortOk lps v tE sE ∧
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
      (ok = true → r = 2#32 → v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 3 0) "lean__tc_quick_is_def_eq" t4 tExpU
      (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨hFv, hCp, hSort, htL, hRt, hsL, hRs, hlcT, hlcS, hNoT, hNoS, hPre⟩
  have hFn : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  rw [show kBudget 0 k 3 0 = (kBudget 0 k 3 0 - 1) + 1 by simp [kBudget]]
  refine lkTcFullRecEnv_core_intro hFn ?_
  change leanTcQuickIsDefEqSpec (lkTcFullStepPrev Γext (kBudget 0 k 3 0 - 1))
    (cfg.rt, cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; subst hts
    have hEq : tE = sE := lkExpr_realizes_det (lkHeapWf_twoZoneWf (v2Sem_to_heapWf hm)) htL hsL
    subst hEq
    exact hQ true 1#32 0#32 fvSt dyn H m (v2SemCallStep_refl _ _ _ _ _ _) hFv hm
      (fun _ _ => v2SemDefEqRel_refl hLkNi) (fun _ h => absurd h (by decide))
  rw [ite_eq_right hts]; dsimp only [mTcStPool, cCall1]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_eqv" t4 [i32])
    hClean mext_exprEqv (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_exprEqv_tri_ok hm htL hsL fun eqv m1 hm1 hEqv hD1 => ?_)
  dsimp only; have hm1' := hm1 hD1
  by_cases he2 : eqv = 2#32
  · rw [ite_eq_left he2]
    exact v2_mTcFailOom (extInv := extInv) hClean extMono hm1' fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
      hQ false 0#32 ec fvSt dyn2 H2 m2
        ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext2,
         hdy2.1, hdy2.2.1, hdy2.2.2.2.1, hdy2.2.2.2.2.1, hdy2.2.2.2.2.2.1⟩ hFv hm2
        (fun h => by cases h) (fun h => by cases h)
  rw [ite_eq_right he2]
  by_cases he0 : eqv ≠ 0#32
  · rw [ite_eq_left he0]
    exact hQ true 1#32 0#32 fvSt dyn H m1 (v2SemCallStep_refl _ _ _ _ _ _) hFv hm1'
      (fun _ _ => v2SemDefEqRel_of_eqv hLkNi (hEqv he0 he2)) (fun _ h => absurd h (by decide))
  rw [ite_eq_right he0]; dsimp only [leanTcQuickAfterEqv, mTcStPool, cCall1]
  obtain ⟨⟨R1', h1'⟩, _, ⟨R3', h3'⟩, _⟩ := v2Sem_inv_ptrs hm1'
  refine ⟨cfg.st, R1', h1', cfg.pool, R3', h3', ?_⟩
  have hS0Addr : cfg.st + 160#64 = SfPsetSlot.defEq.addr cfg.st := rfl
  rw [hS0Addr]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_pset_contains" t5 [i32])
    hClean mext_psetContains (by decide) (by decide) (v2Sem_to_roDisj hm1')
    (db_psetContains_tri_ok (slot := .defEq) hm1' htL hsL fun sc m2 hm2 hhit hD2 => ?_)
  dsimp only; have hm2' := hm2 hD2
  by_cases hsc2 : sc = 2#32
  · rw [ite_eq_left hsc2]
    exact v2_mTcFailOom (extInv := extInv) hClean extMono hm2' fun ec H3 m3 dyn3 hext3 hdy3 hm3 =>
      hQ false 0#32 ec fvSt dyn3 H3 m3
        ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
         hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv hm3
        (fun h => by cases h) (fun h => by cases h)
  rw [ite_eq_right hsc2]
  by_cases hsc0 : sc ≠ 0#32
  · rw [ite_eq_left hsc0]
    obtain ⟨a0, b0, pfx, ngIdx, hEqvHit, _, hwfFv, hVal⟩ := hhit hsc0 hsc2
    have hInT : ∀ id, v2LkExprHasFVar id tE → fvSt id ≠ none := fun id hid => by
      rcases v2DefEqPre_to_whnfPre_l hPre with ⟨_, _, htr, _, _⟩ | ⟨_, rfl⟩
      · exact v2Tc4_lookupFVar_in_store hm2' id (v2TrExprS_hasFVar_lookup hNoT htr id hid)
      · cases hid
    have hInS : ∀ id, v2LkExprHasFVar id sE → fvSt id ≠ none := fun id hid => by
      rcases v2DefEqPre_to_whnfPre_r hPre with ⟨_, _, htr, _, _⟩ | ⟨_, rfl⟩
      · exact v2Tc4_lookupFVar_in_store hm2' id (v2TrExprS_hasFVar_lookup hNoS htr id hid)
      · cases hid
    exact hQ true 1#32 0#32 fvSt dyn H m2 (v2SemCallStep_refl _ _ _ _ _ _) hFv hm2'
      (fun _ _ => v2SemDefEqRel_of_pset_hit hNoT hNoS
        (db_fvarsFresh_of_inStore hwfFv hNoT hInT).2
        (db_fvarsFresh_of_inStore hwfFv hNoS hInS).2 hEqvHit hVal)
      (fun _ h => absurd h (by decide))
  rw [ite_eq_right hsc0]; dsimp only [cTag]
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm2' htL
      fun tk h0t h1t h2t h3t h4t h5t h6t h7t _ h9t h10t h11t hAllt => ?_)
  dsimp only; intro _
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean mext_tag (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm2' hsL
      fun sk h0s h1s h2s h3s h4s h5s h6s h7s _ h9s h10s h11s hAlls => ?_)
  dsimp only; intro _
  have hNotBothLam : ¬ (tk = 6#32 ∧ sk = 6#32) →
      v2Sort7OrBareSort lps v tE ∧ v2Sort7OrBareSort lps v sE := by
    intro hN
    rcases hSort with h | ⟨n1, d1, b1, bi1, n2, d2, b2, bi2, htE, hsE, _, _, _, _⟩
    · exact h
    · exact False.elim (hN
        ⟨db_tag_of_bind true htE h0t h1t h2t h3t h4t h5t h6t h7t h9t h10t h11t hAllt,
         db_tag_of_bind true hsE h0s h1s h2s h3s h4s h5s h6s h7s h9s h10s h11s hAlls⟩)
  by_cases htksk : tk = sk
  · rw [ite_eq_left htksk]
    by_cases h67 : tk = 6#32 ∨ tk = 7#32
    · rw [ite_eq_left h67]
      have hBindMem : lean__tc_is_def_eq_binding ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_defEqExt
          (by dsimp only [TypeChecker.EngineWpDefEq3.lkTcDefEqExtFns]; mfn)
      have hRunBind : ∀ (isLam : Bool) {n1 d1 b1 bi1 n2 d2 b2 bi2},
          tE = (if isLam then .lam n1 d1 b1 bi1 else .forallE n1 d1 b1 bi1) →
          sE = (if isLam then .lam n2 d2 b2 bi2 else .forallE n2 d2 b2 bi2) →
          cCall (lkTcFullStepPrev Γext (kBudget 0 k 3 0 - 1)) "lean__tc_is_def_eq_binding"
            t4 tExpB (cfg.rt, cfg.tc, t, s, ())
            (fun (ok, eq, err, ()) m3 =>
              if ok = false then Q (false, 0#32, err, ()) m3
              else Q (true, if eq = true then 1#32 else 0#32, 0#32, ()) m3) m2 := by
        intro isLam n1 d1 b1 bi1 n2 d2 b2 bi2 hte hse; subst hte; subst hse
        refine cCall_fullRec_fn (j := kBudget 0 k 2 0) (by simp [kBudget]) hBindMem
          (v2Rank_isDefEqBinding (extInv := extInv) (isLam := isLam) G hmE hvPos hcl hLkNi hM0
            hClean extMono extFramed ih hk hm2'
            ⟨hFv, hCp, htL, hRt, hsL, hRs, hlcT, hlcS, hNoT, hNoS, hSort, hPre⟩
            fun okB eqB errB fvSt3 dyn3 H3 m3 hst3 hFv3 hm3 hokB => ?_)
        dsimp only; cases okB
        · simp only [↓reduceIte]
          exact hQ false 0#32 errB fvSt3 dyn3 H3 m3 hst3 hFv3 hm3
            (fun h => by cases h) (fun h => by cases h)
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eqB
          · exact hQ true 0#32 0#32 fvSt3 dyn3 H3 m3 hst3 hFv3 hm3
              (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
          · exact hQ true 1#32 0#32 fvSt3 dyn3 H3 m3 hst3 hFv3 hm3
              (fun _ _ => hokB rfl rfl) (fun _ h => absurd h (by decide))
      rcases h67 with h6 | h7
      · obtain ⟨_, _, _, _, h1⟩ := h6t h6; obtain ⟨_, _, _, _, h2⟩ := h6s (htksk ▸ h6)
        exact hRunBind true h1 h2
      · obtain ⟨_, _, _, _, h1⟩ := h7t h7; obtain ⟨_, _, _, _, h2⟩ := h7s (htksk ▸ h7)
        exact hRunBind false h1 h2
    rw [ite_eq_right h67]
    by_cases h3 : tk = 3#32
    · rw [ite_eq_left h3]
      obtain ⟨u1, rfl⟩ := h3t h3; obtain ⟨u2, rfl⟩ := h3s (htksk ▸ h3)
      dsimp only [mTcStPool, cGet, cCall1]
      obtain ⟨⟨R1'', h1''⟩, _, ⟨R3'', h3''⟩, _⟩ := v2Sem_inv_ptrs hm2'
      refine ⟨cfg.st, R1'', h1'', cfg.pool, R3'', h3'', ?_⟩
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm2')
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2' htL hRt
          (Or.inl ⟨rfl, u1, rfl⟩) fun u1P _ hS1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean mext_get (by decide) (by decide) (v2Sem_to_roDisj hm2')
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2' hsL hRs
          (Or.inl ⟨rfl, u2, rfl⟩) fun u2P _ hS2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      refine v2_cCall_clean (ex := Extern.mk "lk_level_is_equivalent" t4 [i32])
        hClean mext_lvlEquiv (by decide) (by decide) (v2Sem_to_roDisj hm2')
        (v2Sem_levelEquiv_ok hm2' extMono extFramed (hS1 u1 rfl rfl) (hS2 u2 rfl rfl)
          fun r H3 m3 hst3 hm3 hEqL hD3 => ?_)
      dsimp only; have hm3' := hm3 hD3
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2]
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm3'
          fun ec H4 m4 dyn4 hext4 hdy4 hm4 =>
          hQ false 0#32 ec fvSt dyn4 H4 m4
            ⟨fun _ _ h => h, fun _ _ h _ => h,
             msStep_trans (v2Sem_to_noDangling hm2') (db_live_full hm2') hst3
               (msStep_of_heapExt hext4),
             hdy4.1, hdy4.2.1, hdy4.2.2.2.1, hdy4.2.2.2.2.1, hdy4.2.2.2.2.2.1⟩ hFv hm4
            (fun h => by cases h) (fun h => by cases h)
      · rw [ite_eq_right hr2]
        by_cases hr0 : r ≠ 0#32
        · rw [ite_eq_left hr0]
          exact hQ true 1#32 0#32 fvSt dyn H3 m3 (db_callStep_of_msStep hst3) hFv hm3'
            (fun _ _ => v2SemDefEqRel_of_sort_equiv G hvPos (hEqL hr2 hr0))
            (fun _ h => absurd h (by decide))
        · rw [ite_eq_right hr0]
          exact hQ true 0#32 0#32 fvSt dyn H3 m3 (db_callStep_of_msStep hst3) hFv hm3'
            (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    rw [ite_eq_right h3]
    have hne10 : tk ≠ 10#32 := fun h => by
      obtain ⟨_, _, hEq⟩ := h10t h; rw [hEq] at hNoT; simp [tcNoLitProjMData] at hNoT
    have hne9 : tk ≠ 9#32 := fun h => by
      obtain ⟨_, hEq⟩ := h9t h; rw [hEq] at hNoT; simp [tcNoLitProjMData] at hNoT
    rw [ite_eq_right hne10, ite_eq_right hne9]
    exact hQ true 2#32 0#32 fvSt dyn H m2 (v2SemCallStep_refl _ _ _ _ _ _) hFv hm2'
      (fun _ h => absurd h (by decide)) (fun _ _ => hNotBothLam fun ⟨h6, _⟩ => h67 (Or.inl h6))
  · rw [ite_eq_right htksk]
    exact hQ true 2#32 0#32 fvSt dyn H m2 (v2SemCallStep_refl _ _ _ _ _ _) hFv hm2'
      (fun _ h => absurd h (by decide))
      (fun _ _ => hNotBothLam fun ⟨h1, h2⟩ => htksk (h1.trans h2.symm))

end

#assert_std3 v2_mObjVecPushExpr
#assert_std3 v2Rank_isDefEqBinding
#assert_std3 v2Rank_quickIsDefEq

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqBind
