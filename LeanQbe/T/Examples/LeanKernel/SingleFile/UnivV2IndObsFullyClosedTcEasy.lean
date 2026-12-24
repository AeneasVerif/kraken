/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedLctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Fully Closed — Easy-Tag TC Fast-Path & Pass-5/Stage-1 Value Discharges
(`SingleFile/UnivV2IndObsFullyClosedTcEasy`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges ALL remaining easy-tag TC & Lctx/Expr value specs directly inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO** semantic TC hypotheses:
1. `v2Obs_whnfEasy_of_canon`: real compiled `lk_v2_ind_tc_whnf` → `v2ObsWhnfEasySpec rt pool`
   (2-step `api.hstep` on `lk_tc_whnf_wp` → `lean__tc_whnf_wp` easy-tag fast path for
   `.sort`/`.forallE`, conjoined with `lkV2IndTcWhnfSpec rt pool`!).
2. `v2Obs_ensureSortEasy_of_canon`: real compiled `lk_v2_ind_tc_ensure_sort` →
   `v2ObsEnsureSortEasySpec rt pool` (3-step `api.hstep` on `lk_tc_ensure_sort_wp` →
   `lean__tc_ensure_sort_wp` → `lean__tc_ensure_sort_core_wp` easy-tag fast path for `.sort`,
   conjoined with `lkV2IndTcEnsureSortSpec rt pool`!).
3. `v2Obs_pass5Whnf_of_canon`: real compiled `lk_v2_ind_tc_whnf` → `v2ObsPass5WhnfSpec`
   (direct specialization of `v2Obs_whnfEasy_of_canon`!).
4. `v2Obs_mkLocalForVal_of_canon`: real compiled `lk_v2_ind_mk_local_for` →
   `v2ObsMkLocalForValSpec`.
5. `v2Obs_lctxMkCdeclVal_of_canon`: real compiled `lk_lctx_mk_cdecl_fresh` →
   `v2ObsLctxMkCdeclValSpec`.
6. `v2Obs_lctxMkPiVal_of_canon`: real compiled `lk_lctx_mk_pi` → `v2ObsLctxMkPiValSpec`.
7. `v2Obs_inferImplicit_of_canon`: real compiled `lk_expr_infer_implicit` →
   `v2ObsInferImplicitSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.Engine TypeChecker.Whnf TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpState
open Spec Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (sfCanonΓL1_has_dec_ext_core)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfLiveTree sfCheckDisj5 sfBudSccCovers_b)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2IndObsBase UnivV2IndObsDischargePass5Base UnivV2IndObsFullyClosedLctx
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFullyClosedTcEasy leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Environment-Lifting & Easy-Tag Helpers -/

private theorem te_l1_to_base {ro : RoState} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) : (sfV2IndL1L2Base ro).Has nm S := by
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact Or.inl hBoth

private theorem te_lift_l1_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
      (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (te_l1_to_base hHas xs m Q X hs))

private theorem te_l1_to_Γ1b (ro : RoState) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hnin : nm ∉ lkSfAccHookMod.fns.map Fn.name)
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns).Has nm S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hnin]
  have h0 := hHas xs m Q X hs
  unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h0

private def te_preFnNames : List Sym :=
  ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
   "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str", "lk_v2_ind_mk_short_name",
   "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams", "lk_v2_ind_check_no_mvar_fvar",
   "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
   "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
   "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq",
   "lk_v2_ind_mk_local_for", "lk_v2_ind_is_valid_app",
   "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
   "lk_v2_ind_destroy", "lk_v2_ind_add_const",
   "lk_v2_ind_check_type", "lk_v2_ind_check_flags_and_elim",
   "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors",
   "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
   "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"]

private theorem te_preFns_map_name : sfV2IndPreFns.map Fn.name = te_preFnNames := rfl

private theorem te_preFns_ne_nil : sfV2IndPreFns ≠ [] := fun h => by
  have h1 := congrArg (List.map Fn.name) h; rw [te_preFns_map_name] at h1; cases h1

private theorem te_coreFn_mem {fn : Fn} (h : fn ∈ lkTcCoreRecFns) :
    fn ∈ lkSfTcEngineSccMod.fns :=
  lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod fn (lkTcFullRecMod_mem_core h)

private theorem te_not_in_l2_of_live {s : Sym} (hs : sfLiveTree.mem s = true) :
    s ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun hm => by
  have hD := sfBudSccCovers_b.2
  simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.mp hD.1.1.2 s hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [hs] at h1; cases h1.1

private theorem te_not_in_1b_of_live {s : Sym} (hs : sfLiveTree.mem s = true) :
    s ∉ lkSfAccHookMod.fns.map Fn.name := fun hm => by
  have hD := sfBudSccCovers_b.2
  simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.mp hD.1.1.1.2 s hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [hs] at h1; cases h1.1

private theorem te_l2_ext_sigs :
    ("lk_obj_tag", [i64], [i32]) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
    "lk_obj_tag" ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧
    "lk_obj_tag" ∉ lkSfAccHookMod.fns.map Fn.name ∧
    ("lk_inc", [i64], []) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
    "lk_inc" ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧
    "lk_inc" ∉ lkSfAccHookMod.fns.map Fn.name ∧
    ("lk_dec", [i64, i64], [i32]) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
    "lk_dec" ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧
    "lk_dec" ∉ lkSfAccHookMod.fns.map Fn.name :=
  ⟨List.contains_iff_mem.mp
    (by change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide),
   te_not_in_l2_of_live (by decide), te_not_in_1b_of_live (by decide),
   List.contains_iff_mem.mp
    (by change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide),
   te_not_in_l2_of_live (by decide), te_not_in_1b_of_live (by decide),
   List.contains_iff_mem.mp
    (by change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide),
   te_not_in_l2_of_live (by decide), te_not_in_1b_of_live (by decide)⟩

private theorem te_isPiSort_ctor_hdr {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) (hpi : v2ObsIsPiSort eE = true) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ eo : LkHeapObj, H e = some eo ∧
      (eo.hdr.tag.setWidth 32 = 3#32 ∨ eo.hdr.tag.setWidth 32 = 7#32) := by
  cases eE with
  | sort u =>
    rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inl ?_⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | forallE un dom bd bi =>
    rcases he with ⟨_, _, _, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inr ?_⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _
  | lit _ | mdata _ _ | proj _ _ _ =>
    simp [v2ObsIsPiSort] at hpi

private theorem te_sort_ctor_hdr {H : LkHeapMap} {e : BitVec 64} {uE : LkLevel}
    (he : LiveExprIn H e (.sort uE)) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ eo : LkHeapObj, H e = some eo ∧ eo.hdr.tag.setWidth 32 = 3#32 := by
  rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
  · refine ⟨h0, hns, eo, heo, ?_⟩
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
  · cases hp

private theorem te_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem te_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, te_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem te_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem te_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (te_ext_prev hxf h hnot.1) hnot.2

private theorem te_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
    (fs : List Fn) (g : Sym) (as rs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hne : fs ≠ []) :
    foldFnEnv ro Ψ Γ fs g as rs xs m Q X =
      (fs.foldl (extendFnEnv ro Ψ) Γ) g as rs xs m Q X := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    suffices ∀ (G : Env) (l : List Fn), EnvXFree G →
        foldFnEnv ro Ψ G l g as rs xs m Q X = (l.foldl (extendFnEnv ro Ψ) G) g as rs xs m Q X by
      exact this (extendFnEnv ro Ψ Γ f) rest (extendFnEnv_xFree ro Ψ Γ f)
    intro G l hxf
    induction l generalizing G with
    | nil =>
      dsimp only [foldFnEnv, List.foldl]
      exact propext ⟨fun h => hxf _ _ _ _ _ _ _ _ h, fun h => hxf _ _ _ _ _ _ _ _ h⟩
    | cons a as' ih =>
      exact ih (extendFnEnv ro Ψ G a) (extendFnEnv_xFree ro Ψ G a)

/-! ## 1. Easy-Tag L2 Fast-Path Discharges (`lk_tc_whnf` & `lk_tc_ensure_sort`) -/

private def te_lkTcWhnfEasySpec : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (rt stRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE : LkExpr)
      (R1 R2 R3 F_all : Mem 64 → Prop),
      (cell64 tc stRaw ⋆ R1) m ∧
      (cell64 stRaw rt ⋆ R2) m ∧
      (cell (t := i32) (tc + 72#64) 0#32 ⋆ R3) m ∧
      v2HeapInv H R ∧ LiveExprIn H e eE ∧ v2ObsIsPiSort eE = true ∧
      HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F_all) m ∧
      ∀ m',
        v2HeapInv (H.incAtN e 1) (rcAdd1 R e) →
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m' →
        Q (e, ()) m'

private def te_lkTcEnsureSortEasySpec : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, _s, ()) m Q _ =>
    ∃ (rt stRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (uE : LkLevel)
      (R1 R2 F_all : Mem 64 → Prop),
      (cell64 tc stRaw ⋆ R1) m ∧
      (cell64 stRaw rt ⋆ R2) m ∧
      v2HeapInv H R ∧ LiveExprIn H e (.sort uE) ∧
      HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F_all) m ∧
      ∀ m',
        v2HeapInv (H.incAtN e 1) (rcAdd1 R e) →
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m' →
        Q (e, ()) m'

private theorem te_canon_has_lkTcWhnfEasy
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_tc_whnf" te_lkTcWhnfEasySpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hSigs := te_l2_ext_sigs
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let k1 := minFloor + stepCost
  let k2 := minFloor + 2 * stepCost
  have hk2Le : k2 ≤ maxB := by
    have h3 : 2 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hTag0 : (semAt Γ1b minFloor).Has "lk_obj_tag" lkObjTagSpec :=
    api.has_ext hSigs.1 hSigs.2.1 (te_l1_to_Γ1b ro hSigs.2.2.1
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd))
  have hInc0 : (semAt Γ1b minFloor).Has "lk_inc" lkIncSpec :=
    api.has_ext hSigs.2.2.2.1 hSigs.2.2.2.2.1 (te_l1_to_Γ1b ro hSigs.2.2.2.2.2.1
      (sfCanonΓL1_has_inc ro hnd))
  have hDec1 : (semAt Γ1b k1).Has "lk_dec" lkDecExtCoreSpec :=
    api.has_ext hSigs.2.2.2.2.2.2.1 hSigs.2.2.2.2.2.2.2.1 (te_l1_to_Γ1b ro hSigs.2.2.2.2.2.2.2.2
      (sfCanonΓL1_has_dec_ext_core ro hnd))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns :=
    te_coreFn_mem (by dsimp only [lkTcCoreRecFns]
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; exact List.mem_cons_self)
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns :=
    te_coreFn_mem (by dsimp only [lkTcCoreRecFns]
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; exact List.mem_cons_self)
  have hSem : (semL2Plain Γ1b).Has "lk_tc_whnf" te_lkTcWhnfEasySpec := by
    rintro ⟨tc, e, ⟨⟩⟩ m Q X
      ⟨rt, stRaw, H, ext, R, eE, R1, R2, R3, F_all, h1, h2, h3, hInv, he, hpi, heR, hm, hQ⟩
    obtain ⟨he0, hens, eo, heo, htg⟩ := te_isPiSort_ctor_hdr he hpi
    refine api.hsem Γ1b _ _ _ _ _ _ _
      (api.hbmono Γ1b k2 maxB hk2Le _ _ _ _ _ _ _
        (api.step (k := k2) hMemLk (by omega) (by omega) hk2Le ?_))
    rw [show k2 - stepCost = k1 by omega]
    refine lk_tc_whnf_wp (semAt Γ1b k1) (semAt Γ1b k1) (fun _ _ _ _ _ _ _ h => h) _ m Q X ?_
    refine ⟨stRaw, R1, h1, rt, R2, h2, ?_⟩
    refine ⟨fun r m' => r = (true, e, 0#32, ()) ∧
        v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m', ?_, ?_⟩
    · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
      rw [show k1 - stepCost = minFloor by omega]
      refine lean__tc_whnf_wp (semAt Γ1b minFloor) (semAt Γ1b minFloor)
        (fun _ _ _ _ _ _ _ h => h) _ m _ _ ?_
      refine ⟨0#32, R3, h3, ?_⟩
      dsimp only
      rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
      have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
      obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh heo
      refine ⟨fun r m1 => r = (eo.hdr.tag.setWidth 32, ()) ∧ m1 = m,
        hTag0 (e, ()) m _ _ (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hens]; decide)]
          exact ⟨eo.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, ⟨rfl, rfl⟩⟩),
        ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m1 ⟨htgEq, hm1Eq⟩
      injection htgEq with htgV; subst htgV; cases hm1Eq
      have heasy : eo.hdr.tag.setWidth 32 = 0#32 ∨ eo.hdr.tag.setWidth 32 = 3#32 ∨
          eo.hdr.tag.setWidth 32 = 2#32 ∨ eo.hdr.tag.setWidth 32 = 7#32 ∨
          eo.hdr.tag.setWidth 32 = 9#32 := by
        rcases htg with h3' | h7'
        · exact Or.inr (Or.inl h3')
        · exact Or.inr (Or.inr (Or.inr (Or.inl h7')))
      rw [ite_eq_left heasy]
      refine ⟨fun _ m' => v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
          (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m',
        hInc0 (e, ()) m _ _ (v2HeapInv_inc hInv (Or.inr (Or.inr ⟨eo, heo⟩))
          (Or.inr (Or.inr heR)) hm fun m' _ hInv' hm' => ⟨hInv', hm'⟩),
        fun _ m' ⟨hInv', hm'⟩ => ⟨rfl, hInv', hm'⟩⟩
    · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨hrEq, hInv', hm'⟩
      injection hrEq with hok hrest; injection hrest with hv _; subst hok; subst hv
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m'' => m'' = m',
        hDec1 (rt, 1#64, ()) m' _ _
          (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
        fun _ m'' hEq => hEq ▸ hQ m' hInv' hm'⟩
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hInLk : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map_of_mem (f := Fn.name) hMemLk
  have hG0 : G0.Has "lk_tc_whnf" te_lkTcWhnfEasySpec := fun xs m Q X hs => by
    dsimp only [G0, extendSemEnv]
    rw [ite_eq_left hInLk]
    exact hSem xs m Q (fun _ _ _ _ => False) hs
  have hPre : (sfV2IndPreEnv ro sfBotCodeSpec G0).Has "lk_tc_whnf" te_lkTcWhnfEasySpec := by
    intro xs m Q X hs
    unfold sfV2IndPreEnv
    rw [te_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _ te_preFns_ne_nil]
    exact te_ext_fn_many (fun _ _ _ _ _ h => h) hG0
      (by rw [te_preFns_map_name]; decide) xs m Q X hs
  exact fun xs m Q X hs =>
    v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le _ _ _ xs m Q X (hPre xs m Q X hs)

private theorem te_canon_has_lkTcEnsureSortEasy
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_ensure_sort" te_lkTcEnsureSortEasySpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hSigs := te_l2_ext_sigs
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let k1 := minFloor + stepCost
  let k2 := minFloor + 2 * stepCost
  let k3 := minFloor + 3 * stepCost
  have hk3Le : k3 ≤ maxB := by
    have h3 : 3 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hTag0 : (semAt Γ1b minFloor).Has "lk_obj_tag" lkObjTagSpec :=
    api.has_ext hSigs.1 hSigs.2.1 (te_l1_to_Γ1b ro hSigs.2.2.1
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd))
  have hInc0 : (semAt Γ1b minFloor).Has "lk_inc" lkIncSpec :=
    api.has_ext hSigs.2.2.2.1 hSigs.2.2.2.2.1 (te_l1_to_Γ1b ro hSigs.2.2.2.2.2.1
      (sfCanonΓL1_has_inc ro hnd))
  have hDec2 : (semAt Γ1b k2).Has "lk_dec" lkDecExtCoreSpec :=
    api.has_ext hSigs.2.2.2.2.2.2.1 hSigs.2.2.2.2.2.2.2.1 (te_l1_to_Γ1b ro hSigs.2.2.2.2.2.2.2.2
      (sfCanonΓL1_has_dec_ext_core ro hnd))
  have hMemCore : lean__tc_ensure_sort_core ∈ lkSfTcEngineSccMod.fns :=
    te_coreFn_mem (by dsimp only [lkTcCoreRecFns]; exact List.mem_cons_self)
  have hMemLean : lean__tc_ensure_sort ∈ lkSfTcEngineSccMod.fns :=
    te_coreFn_mem (by dsimp only [lkTcCoreRecFns]
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      exact List.mem_cons_self)
  have hMemLk : lk_tc_ensure_sort ∈ lkSfTcEngineSccMod.fns :=
    te_coreFn_mem (by dsimp only [lkTcCoreRecFns]
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                      exact List.mem_cons_self)
  have hSem : (semL2Plain Γ1b).Has "lk_tc_ensure_sort" te_lkTcEnsureSortEasySpec := by
    rintro ⟨tc, e, s, ⟨⟩⟩ m Q X
      ⟨rt, stRaw, H, ext, R, uE, R1, R2, F_all, h1, h2, hInv, he, heR, hm, hQ⟩
    obtain ⟨he0, hens, eo, heo, htg3⟩ := te_sort_ctor_hdr he
    refine api.hsem Γ1b _ _ _ _ _ _ _
      (api.hbmono Γ1b k3 maxB hk3Le _ _ _ _ _ _ _
        (api.step (k := k3) hMemLk (by omega) (by omega) hk3Le ?_))
    rw [show k3 - stepCost = k2 by omega]
    refine lk_tc_ensure_sort_wp (semAt Γ1b k2) (semAt Γ1b k2) (fun _ _ _ _ _ _ _ h => h) _ m Q X ?_
    refine ⟨stRaw, R1, h1, rt, R2, h2, ?_⟩
    let Qmid : Post tExpE := fun r m' => r = (true, e, 0#32, ()) ∧
      v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
      (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m'
    refine ⟨Qmid, ?_, ?_⟩
    · refine api.step (k := k2) hMemLean (by omega) (by omega) (by omega) ?_
      rw [show k2 - stepCost = k1 by omega]
      refine lean__tc_ensure_sort_wp (semAt Γ1b k1) (semAt Γ1b k1)
        (fun _ _ _ _ _ _ _ h => h) _ m Qmid _ ?_
      refine ⟨Qmid, ?_, fun _ _ h => h⟩
      refine api.step (k := k1) hMemCore (by omega) (by omega) (by omega) ?_
      rw [show k1 - stepCost = minFloor by omega]
      refine lean__tc_ensure_sort_core_wp (semAt Γ1b minFloor) (semAt Γ1b minFloor)
        (fun _ _ _ _ _ _ _ h => h) _ m Qmid _ ?_
      have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
      obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh heo
      refine ⟨fun r m1 => r = (3#32, ()) ∧ m1 = m,
        hTag0 (e, ()) m _ _ (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hens]; decide)]
          exact ⟨eo.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo,
            ⟨by rw [htg3], rfl⟩⟩),
        ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m1 ⟨htgEq, hm1Eq⟩
      injection htgEq with htgV; subst htgV; cases hm1Eq
      dsimp only; rw [ite_eq_left rfl]
      refine ⟨fun _ m' => v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
          (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m',
        hInc0 (e, ()) m _ _ (v2HeapInv_inc hInv (Or.inr (Or.inr ⟨eo, heo⟩))
          (Or.inr (Or.inr heR)) hm fun m' _ hInv' hm' => ⟨hInv', hm'⟩),
        fun _ m' ⟨hInv', hm'⟩ => ⟨rfl, hInv', hm'⟩⟩
    · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨hrEq, hInv', hm'⟩
      injection hrEq with hok hrest; injection hrest with hv _; subst hok; subst hv
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m'' => m'' = m',
        hDec2 (rt, 1#64, ()) m' _ _
          (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
        fun _ m'' hEq => hEq ▸ hQ m' hInv' hm'⟩
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hInLk : "lk_tc_ensure_sort" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map_of_mem (f := Fn.name) hMemLk
  have hG0 : G0.Has "lk_tc_ensure_sort" te_lkTcEnsureSortEasySpec := fun xs m Q X hs => by
    dsimp only [G0, extendSemEnv]
    rw [ite_eq_left hInLk]
    exact hSem xs m Q (fun _ _ _ _ => False) hs
  have hPre : (sfV2IndPreEnv ro sfBotCodeSpec G0).Has
      "lk_tc_ensure_sort" te_lkTcEnsureSortEasySpec := by
    intro xs m Q X hs
    unfold sfV2IndPreEnv
    rw [te_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _ te_preFns_ne_nil]
    exact te_ext_fn_many (fun _ _ _ _ _ h => h) hG0
      (by rw [te_preFns_map_name]; decide) xs m Q X hs
  exact fun xs m Q X hs =>
    v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le _ _ _ xs m Q X (hPre xs m Q X hs)

/-! ## 2. Shared Easy-Return Adapter Step (`alloc_tc` → easy TC → `free_tc`) -/

private theorem te_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hQ _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩

private theorem te_syncCtxEnv_mono :
    Env.QuotProofs.SpecMono (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
  lkSfSyncCtxEnvSpec_mono te_clearCaches_mono

private theorem te_malloc_mono : Env.QuotProofs.SpecMono c0MheapMallocSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨regs, live, R, h1, h2⟩ hQ =>
    ⟨regs, live, R, h1, fun p m' hp => hQ _ _ (h2 p m' hp)⟩

private theorem te_tcInit_mono : Env.QuotProofs.SpecMono sfTcInitSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem te_inc_mono : Env.QuotProofs.SpecMono lkIncSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q1 Q2 _ _ h hQ; dsimp only [lkIncSpec] at h ⊢
  by_cases hs : x = 0#64 ∨ isTaggedScalar x = true
  · rw [ite_eq_left hs] at h ⊢; exact hQ _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem te_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F,
    h1, h2, h3, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F, h1, h2, h3,
      fun H' m' x1 x2 x3 x4 => hQ _ _ (hk H' m' x1 x2 x3 x4)⟩

private theorem te_free_mono : Env.QuotProofs.SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, h1⟩ hQ; refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact ⟨h1.1, fun m' hm' => hQ _ _ (h1.2 m' hm')⟩
  · rw [ite_eq_right hp] at h1 ⊢; rcases h1 with ⟨cap, hlive, hreg, hk⟩
    exact ⟨cap, hlive, hreg, fun regs' m' h3 h4 => hQ _ _ (hk regs' m' h3 h4)⟩

private theorem te_alloc_free_of_l12 {ro : RoState} {G0 : Env}
    (hExt : v2SimpleIndL12ExternsOk G0) :
    (sfV2IndPreEnv ro sfBotCodeSpec G0).Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) ∧
    (sfV2IndPreEnv ro sfBotCodeSpec G0).Has "lk_sf_v2_free_tc"
      (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) := by
  let e := extendFnEnv ro sfBotCodeSpec
  let G1 := e G0 lk_sf_v2_tc_err_to_ad_err
  let G2 := e G1 lk_sf_v2_sync_ctx_env
  let G3 := e G2 lk_sf_v2_alloc_tc
  let G4 := e G3 lk_sf_v2_free_tc
  let suf4 : List Fn :=
    [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
     lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
     lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
     lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
     lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
     lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
     lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
     lk_v2_ind_destroy, lk_v2_ind_add_const,
     lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
     lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
     lk_v2_ind_build_minor, lk_v2_ind_build_rule,
     lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hFnsEq : sfV2IndPreFns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] ++
      suf4 := rfl
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    te_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_sync_ctx_env_wp G1 te_clearCaches_mono
        (te_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.1 (by decide)) a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    te_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_alloc_tc_wp G2 te_syncCtxEnv_mono te_malloc_mono
        te_tcInit_mono te_inc_mono hF2
        (te_ext_prev (fun _ _ _ _ _ h => h)
          (te_ext_prev (fun _ _ _ _ _ h => h) hExt.1.1 (by decide)) (by decide))
        (te_ext_prev (fun _ _ _ _ _ h => h)
          (te_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.2.1 (by decide)) (by decide))
        (te_ext_prev (fun _ _ _ _ _ h => h)
          (te_ext_prev (fun _ _ _ _ _ h => h) hExt.1.2.2.2.2.2.1 (by decide)) (by decide))
        a b c _ h)
  have hF4 : G4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) :=
    te_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_free_tc_wp G3 te_tcDest_mono te_free_mono
        (te_ext_prev (fun _ _ _ _ _ h => h)
          (te_ext_prev (fun _ _ _ _ _ h => h)
            (te_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.2.2 (by decide)) (by decide))
          (by decide))
        (te_ext_prev (fun _ _ _ _ _ h => h)
          (te_ext_prev (fun _ _ _ _ _ h => h)
            (te_ext_prev (fun _ _ _ _ _ h => h) hExt.1.2.1 (by decide)) (by decide))
          (by decide)) a b c _ h)
  have lift4 : ∀ {g as bs} {S : Spec as bs}, S.XFree → G4.Has g S →
      (suf4.map Fn.name).contains g = false →
      (sfV2IndPreEnv ro sfBotCodeSpec G0).Has g S := by
    intro g as bs S hxf hG hnot xs m Q X hs
    unfold sfV2IndPreEnv
    rw [te_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _ te_preFns_ne_nil,
      hFnsEq, List.foldl_append]
    exact te_ext_fn_many hxf hG hnot xs m Q X hs
  have hSuf4Names : suf4.map Fn.name = te_preFnNames.drop 4 := rfl
  exact ⟨lift4 (fun _ _ _ _ _ h => h) (te_ext_prev (fun _ _ _ _ _ h => h) hF3 (by decide))
      (by rw [hSuf4Names]; decide),
    lift4 (fun _ _ _ _ _ h => h) hF4 (by rw [hSuf4Names]; decide)⟩

private theorem te_canon_has_alloc_free_tc
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) ∧
    Γc.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hExt : v2SimpleIndL12ExternsOk G0 :=
    v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  obtain ⟨hA, hF⟩ := te_alloc_free_of_l12 (ro := ro) hExt
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  exact ⟨fun xs m Q X hs => hLe _ _ _ xs m Q X (hA xs m Q X hs),
    fun xs m Q X hs => hLe _ _ _ xs m Q X (hF xs m Q X hs)⟩

private theorem te_cell64_mem_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := cell64_mem_base hm

private theorem te_v2IndTcExprWrap_easy_ret {Γc : Env} {as : List Ty}
    {tcFn : Sym} {mkArgs : BitVec 64 → Tup Val as} {errFallback : BitVec 32}
    {st rt pool envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γc.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hFree : Γc.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (he0 : e ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hTcStep : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      let R1 := bagAdd (v2BagOfOptPtr lh)
        (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
      let F_all := sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
      v2HeapInv H1 R1 →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ F_all) m1 →
      v2Call1 Γc tcFn as i64 (mkArgs tcRaw)
        (fun r m2 => r = e ∧ v2HeapInv (H1.incAtN e 1) (rcAdd1 R1 e) ∧
          (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty ext1 ⋆ F_all) m2) m1) :
    v2IndTcExprWrapSpec Γc (as := as) tcFn mkArgs errFallback st
      (fun r _ => r.1 ≠ 0#64 → r.1 = e) m := by
  rcases hPre with ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, _, _, hLctx, hInv, _, hFr, hm⟩
  refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, fun m0 hm0 => ?_⟩
  have hm0' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext ed td F) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0
  have hFr0 : LkExtFramed ext
      (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext ed td F) := by
    intro q c hq mx hmx
    have h1 : LkExtFramed ext (cell (t := i32) (st + 164#64) tmpErr ⋆
        (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F)) :=
      fun p cp hp m1 hm1 => hFr p cp hp m1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm1)
    exact v2_extFramed_cell32_upd (v2 := 0#32) h1 q c hq mx
      (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmx; fperm hmx)
  refine ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0'; fperm hm0', ?_⟩
  let Qalloc : Post [i64] := fun tc m1 =>
    (tc.1 = 0#64 → ∃ old R, (cell (t := i32) (st + 164#64) old ⋆ R) m1) ∧
    (tc.1 ≠ 0#64 → ∃ (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      let ext1 := AllocMap.insert ext tc.1 tcCap
      let R1 := bagAdd (v2BagOfOptPtr lh)
        (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
      let F_all := sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
        region (tc.1 + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F
      120 ≤ tcCap ∧ tc.1.toNat + tcCap < 2 ^ 64 ∧ ext tc.1 = none ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 ∧
      v2HeapInv H1 R1 ∧
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ F_all) m1)
  refine ⟨Qalloc, hAlloc _ m0 _ _ ?_, ?_⟩
  · dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
    refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm0'; fperm hm0', ?_⟩
    rw [ite_eq_right hTc.1]
    have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ Re) m0 := by
      obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by
        unfold v2IndTcSliceMem at hm0'
        fperm hm0' : (td.mem (H, ext) stRaw rt pool envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ _)) m0)
      obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hEm
        have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
          sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
        unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
      · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
        have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
          sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
        unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    obtain ⟨Re, hRe⟩ := hEnvSep
    have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
        v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) →
        LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
        ∃ (rt0 : BitVec 64) (Rrt : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ Rrt) m1 ∧
        c0MheapMallocSpec (rt0, 120#64, ()) m1 (fun r_tc m2 =>
          if r_tc.1 = 0#64 then Qalloc (0#64, ()) m2
          else
            ∃ (h0 mrd0 fuel0 : BitVec 64) (Rc : Mem 64 → Prop),
              (cell64 (st + 4912#64 + 8#64) h0 ⋆ cell64 (st + 4912#64 + 16#64) mrd0 ⋆
               cell64 (st + 4912#64 + 24#64) fuel0 ⋆ Rc) m2 ∧
              sfTcInitSpec (r_tc.1, stRaw, 1#32, v2ClampMaxRd mrd0, v2ClampFuel fuel0, h0, ()) m2
                (fun _ m3 =>
                  if st + 168#64 = 0#64 then Qalloc (r_tc.1, ()) m3
                  else
                    ∃ (lh0 ln0 lp0 dlh dln dlp : BitVec 64) (Rl : Mem 64 → Prop),
                      (sfLocalCtxMem (st + 168#64) lh0 ln0 lp0 ⋆
                       sfLocalCtxMem (r_tc.1 + 8#64) dlh dln dlp ⋆ Rl) m3 ∧
                      lkIncSpec (lh0, ()) m3 (fun _ m4 =>
                        ∃ (lh1 ln1 lp1 dlh1 dln1 dlp1 : BitVec 64) (Rl1 : Mem 64 → Prop),
                          (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                           sfLocalCtxMem (r_tc.1 + 8#64) dlh1 dln1 dlp1 ⋆ Rl1) m4 ∧
                          ∀ m5, (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                                 sfLocalCtxMem (r_tc.1 + 8#64) lh1 ln1 lp1 ⋆ Rl1) m5 →
                            Qalloc (r_tc.1, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := by
      intro H1 td1 m1 hle1 hInv1 hFr1 hm1
      refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
      refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
      rcases hres with ⟨rfl, hm2⟩ |
        ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
      · dsimp only; rw [ite_eq_left rfl]
        exact ⟨fun _ => ⟨0#32,
          LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F,
          by unfold v2IndTcOuterMem at hm2; fperm hm2⟩,
          fun h => absurd rfl h⟩
      · dsimp only; rw [ite_eq_right htcNe]
        have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
        refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
        rw [show v2ClampMaxRd 64#64 = 64#64 by decide, show v2ClampFuel 128#64 = 128#64 by decide]
        rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)] at hm2
        obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
          de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
          sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
        refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
          de10, de20, dnm0, hooks0, nms0, pool, _,
          by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
        dsimp only; rw [ite_eq_right hLctxNe]
        refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
          by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
        have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := by
          cases hLctx with
          | nil => exact LiveLctxChainMemSafe.nil
          | cons hnot hc hent hrest =>
            refine UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hle1 (heapClosed_reach H _)
              (TwoZoneReach.root ?_) (.cons hnot hc hent hrest)
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
            simp only [↓reduceIte]; omega
        have hLhLive : LkLiveObjAtH H1 lh := by
          cases hLctx1 with
          | nil => exact Or.inr (Or.inl (by decide))
          | cons _ hc _ _ =>
            rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
            · exact Or.inr (Or.inr ⟨o, ho⟩)
            · cases hp
        have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
            HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) rest)))) lh := by
          cases hLctx1 with
          | nil => exact Or.inr (Or.inl (by decide))
          | cons _ hc _ _ =>
            right; right; refine TwoZoneReach.root ?_
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
            simp only [↓reduceIte]; omega
        refine v2HeapInv_inc hInv1 hLhLive hLhReach (by fperm hm3) fun m4 hleInc hInv4 hm4 => ?_
        refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
          by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
        refine ⟨fun h => absurd h htcNe, fun _ => ?_⟩
        have hBagEq4 : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lh =
            bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
              (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) := by
          have hne0 : lh ≠ 0#64 := by
            cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
          funext q; unfold rcAdd1 bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hne0]
          split <;> omega
        have hTdMono : ∀ {HA HB : LkHeapMap} {m' : Mem 64},
            td1.mem (HA, ext) stRaw rt pool envRaw m' →
            td1.mem (HB, ext) stRaw rt pool envRaw m' := by
          intro HA HB m' h
          have hMap : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
              d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
            intro d p mx hm'; unfold LkDecodeExprMapData.mem at hm' ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hm' ⊢; exact hm'
            · rw [ite_eq_right hes] at hm' ⊢
              cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
          have hPset : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
              d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
            intro d p mx hm'; unfold LkDecodeExprPsetData.mem at hm' ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hm' ⊢; exact hm'
            · rw [ite_eq_right hes] at hm' ⊢
              cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
          unfold LkDecodeTcStateData.mem at h ⊢
          have smB : ∀ {A A' B B' : Mem 64 → Prop} {mx},
              (∀ my, A my → A' my) → (∀ my, B my → B' my) → (A ⋆ B) mx → (A' ⋆ B') mx :=
            fun f g hx => by
              obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hx
              exact sep_iff.mpr ⟨m1, m2, hu, hd, f m1 h1, g m2 h2⟩
          exact smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ =>
            smB (fun _ => smB (fun _ => smB (fun _ => id) (fun _ => hMap)) (fun _ => hMap))
              (fun _ => hMap)) (fun _ => hMap)) (fun _ => hMap)) (fun _ => hPset))
            (fun _ => hPset)) (fun _ => id) h
        have hFr4 : LkExtFramed ext (td1.mem (H1.incAtN lh 1, ext) stRaw rt pool envRaw ⋆
            ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
          fun q c hq mx hmx => hFr1 q c hq mx (by
            have h1 := sep_mono (fun _ h => hTdMono (HA := H1.incAtN lh 1) (HB := H1) h)
              (by fperm hmx)
            fperm h1)
        refine ⟨tcCap, H1.incAtN lh 1, td1, hcap120, htcFit, hextNone,
          lkHeapLeOn_reach_trans hle1 (hleInc.anti fun _ _ => trivial), hBagEq4 ▸ hInv4, hFr4, ?_⟩
        have hm5a : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty
            (AllocMap.insert ext tcRaw tcCap) ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m5 := by
          unfold sfTcMem sfLocalCtxMem at hm5 ⊢
          unfold v2IndTcOuterMem LkDecodeTcStateData.mem sfLocalCtxMem
          fperm hm5
        have hm5b := sep_mono (fun _ => hTdMono (HA := H1) (HB := H1.incAtN lh 1)) (by fperm hm5a)
        fperm hm5b
    refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
    dsimp only; rw [show lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver from rfl,
      ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
    by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
    · rw [ite_eq_left hv]
      refine ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
        ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
        hTc, hInv,
        fun q c hq mx hmx => hFr0 q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
        by unfold v2IndTcSliceMem at hm0'; fperm hm0',
        fun H1 td1 m1 hle1 _ _ _ _ ⟨_, hInv1, hFr1⟩ hm1 =>
          ⟨td1.envVer,
            LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
            TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
            td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
            td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
            td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
            td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H, ext) envRaw ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
            by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 =>
            let td1' : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
            have hFr1' : LkExtFramed ext (td1'.mem (H1, ext) stRaw rt pool envRaw ⋆
                ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
              intro q c hq mx hmx
              have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
                  (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                   TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                   td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
                   td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
                   td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
                   td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H, ext) envRaw ⋆
                   v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) :=
                fun p cp hp my hmy => hFr1 p cp hp my (by unfold LkDecodeTcStateData.mem; fperm hmy)
              exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw ed.ver) h1 q c hq mx
                (by unfold td1' LkDecodeTcStateData.mem at hmx; fperm hmx)
            hSyncCont H1 td1' m2 hle1 hInv1 hFr1'
              (by unfold td1' LkDecodeTcStateData.mem; fperm hm2)⟩⟩
    · rw [ite_eq_right hv]
      exact hSyncCont H td m0 (LkHeapLeOn.refl _ H) hInv
        (fun q c hq mx hmx => hFr0 q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
        (by unfold v2IndTcSliceMem at hm0'; fperm hm0')
  · rintro ⟨tcRaw, ⟨⟩⟩ m1 ⟨hNull, hNonNull⟩
    by_cases htc0 : tcRaw = 0#64
    · rw [ite_eq_left htc0]
      obtain ⟨old, R, hmOld⟩ := hNull htc0
      exact ⟨old, R, hmOld, fun _ _ h => absurd rfl h⟩
    · rw [ite_eq_right htc0]
      obtain ⟨tcCap, H1, td1, hcap120, htcFit, hextNone, hle01, hInv1, hFr1, hm1⟩ := hNonNull htc0
      refine v2Call1_mono (hTcStep tcRaw tcCap H1 td1 m1 hle01 hInv1 hm1)
        fun r m2 ⟨hrEq, hInv2, hm2⟩ => ?_
      cases hrEq
      refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
      refine ⟨fun _ _ => True, hFree (tcRaw, ()) m2 _ _ ?_, fun _ _ _ => ?_⟩
      · dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htc0]
        refine ⟨stRaw, rt, _, by unfold sfTcMem LkDecodeTcStateData.mem at hm2; fperm hm2, ?_⟩
        let ext1 := AllocMap.insert ext tcRaw tcCap
        let R2 := bagAdd (v2BagOfOptPtr e)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        have hBagSwap : rcAdd1 (bagAdd (v2BagOfOptPtr lh)
            (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e =
            bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64) R2 := by
          funext q; simp only [R2, rcAdd1, v2BagOfTcTmp, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte,
            bagSingle, bagEmpty]
          split <;> split <;> omega
        have hFrD : LkExtFramed ext1
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
               0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆ cell64 stRaw rt ⋆
             (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
              TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
              td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
              td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
              td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
              td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td1.envVer ⋆
              ed.mem (H, ext) envRaw ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := by
          intro q c hq mx hmx
          by_cases hqt : q = tcRaw
          · subst hqt
            exact sep_mem_of_left (P := cell64 q stRaw)
              (by unfold sfTcMem at hmx; fperm hmx) fun _ => te_cell64_mem_base
          · simp only [ext1, AllocMap.insert, hqt, ↓reduceIte] at hq
            have hSl : ((td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ⋆
                (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                region (tcRaw + 120#64) (tcCap - 120))) mx := by
              unfold LkDecodeTcStateData.mem; fperm hmx
            obtain ⟨mS, mO, hu, _, hmS, _⟩ := sep_iff.mp hSl
            rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
            exact Or.inl (hFr1 q c hq mS hmS)
        refine ⟨rt, stRaw, lh, ln, pool, 1#32, 0#32, 0#64, 0#64, 64#64, 128#64, 0#32, 0#32,
          0#64, 0#64, 0#64, 0#64, 128#64 * 1024#64 * 1024#64, H1.incAtN e 1, ext1, R2, _,
          hBagSwap ▸ hInv2, hFrD, by unfold LkDecodeTcStateData.mem at hm2; fperm hm2,
          fun H3 m3 _ _ _ hm3 => ?_⟩
        have hExt1Erase : ext1.erase tcRaw = ext := by
          funext q; by_cases hqt : q = tcRaw
          · subst hqt; simp [ext1, AllocMap.erase, hextNone]
          · simp [ext1, AllocMap.erase, hqt]
        have hm3' : (sfTcMem tcRaw stRaw 1#64 0#64 pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
             td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
          unfold LkDecodeTcStateData.mem; fperm hm3
        have hReg1 := sf_tc_to_region120 hm3'
        have hReg2 : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
             td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by fperm hReg1
        rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at hReg2
        have hFrE : LkExtFramed (ext1.erase tcRaw)
            (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
          rw [hExt1Erase]; exact hFr1
        exact lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext tcRaw tcCap)
          hFrE (by fperm hReg2) fun _ _ => trivial
      · dsimp only [v2IndTcExprTail]
        rw [ite_eq_right (by intro h; rcases h with h | h; exact he0 h; exact h rfl)]
        exact fun _ => rfl

/-! ## 3. Public Discharges on `sfV2IndCanonPreEnv` (`0` Semantic TC Hyps!) -/

public section

/-- **Compiled `lk_v2_ind_tc_whnf` Easy-Tag Fast-Path Discharge (`v2Obs_whnfEasy_of_canon`):**
discharges `v2ObsWhnfEasySpec rt pool` directly inside `sfV2IndCanonPreEnv` (`0` semantic hyps!)
by conjoining `lkV2IndTcWhnfSpec rt pool` with the 2-step compiled `lk_tc_whnf` → `lean__tc_whnf`
easy-tag fast path! -/
theorem v2Obs_whnfEasy_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfEasySpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hMono : v2ObsEnvPostMono Γc :=
    sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  obtain ⟨_, _, _, _, hWhnfS, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨hWhnfC, _⟩ := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  obtain ⟨hAlloc, hFree⟩ := te_canon_has_alloc_free_tc deps api hL2Sub ro hL1Le hB128
  have hEasyL2 := te_canon_has_lkTcWhnfEasy deps api hL2Sub ro hL1Le hB128
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F, hPre, he, hpi, heR, hQ⟩
  obtain ⟨he0, _⟩ := te_isPiSort_ctor_hdr he hpi
  have hSafe : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧ (r.1 ≠ 0#64 → tmpErr' = 0#32)) (fun _ _ _ _ => False) :=
    hWhnfS (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F, hPre, he, heR,
        fun r tmpErr' H' ext' td' m' hp h0 hne =>
          ⟨tmpErr', H', ext', td', hp, h0, fun hr => (hne hr).1⟩⟩
  have hRet : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r _ => r.1 ≠ 0#64 → r.1 = e) (fun _ _ _ _ => False) := by
    refine hWhnfC (st, e, ()) m _ _ ?_
    refine te_v2IndTcExprWrap_easy_ret hAlloc hFree he0 hPre
      fun tcRaw tcCap H1 td1 m1 hle01 hInv1 hm1 => ?_
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have heR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))) e := by
      have h1 := heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
        (fun _ hq => TwoZoneReach.root hq) e heR
      exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h1
    refine ⟨fun r m2 => r = (e, ()) ∧ v2HeapInv (H1.incAtN e 1)
        (rcAdd1 (bagAdd (v2BagOfOptPtr lh)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
          (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2,
      hEasyL2 (tcRaw, e, ()) m1 _ _ ⟨rt, stRaw, H1, AllocMap.insert ext tcRaw tcCap, _, eE,
        _, _, _, _,
        by unfold sfTcMem at hm1; fperm hm1,
        by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
        by unfold sfTcMem sfKernelDiagMem at hm1; fperm hm1,
        hInv1, he1, hpi, heR1, hm1, fun m2 hInv2 hm2 => ⟨rfl, hInv2, hm2⟩⟩,
      fun r m2 ⟨hrEq, hInv2, hm2⟩ => ⟨congrArg Prod.fst hrEq, hInv2, hm2⟩⟩
  refine hMono _ _ _ _ _ _ _ _ (fun r m' ⟨⟨tmpErr', H', ext', td', hp, h0, hne⟩, hEq⟩ => ?_)
    (hConj hSafe hRet)
  exact hQ r.1 tmpErr' H' ext' td' m' hp h0 fun hr0 =>
    let hre := hEq hr0
    ⟨hne hr0, hre, hre ▸ liveExprIn_mono_on hp.1.2 (heapClosed_reach H _) heR he⟩

/-- **Compiled `lk_v2_ind_tc_ensure_sort` Easy-Tag Fast-Path Discharge
(`v2Obs_ensureSortEasy_of_canon`):**
discharges `v2ObsEnsureSortEasySpec rt pool` directly inside `sfV2IndCanonPreEnv`
(`0` semantic hyps!) by conjoining `lkV2IndTcEnsureSortSpec rt pool` with the 3-step compiled
`lk_tc_ensure_sort` → `lean__tc_ensure_sort` → `lean__tc_ensure_sort_core` easy-tag fast path! -/
theorem v2Obs_ensureSortEasy_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_ensure_sort"
      (v2ObsEnsureSortEasySpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hMono : v2ObsEnvPostMono Γc :=
    sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  obtain ⟨_, _, _, _, _, _, _, hEsS, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨_, _, _, hEsC, _⟩ := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  obtain ⟨hAlloc, hFree⟩ := te_canon_has_alloc_free_tc deps api hL2Sub ro hL1Le hB128
  have hEasyL2 := te_canon_has_lkTcEnsureSortEasy deps api hL2Sub ro hL1Le hB128
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, uE, F, hPre, he, heR, hQ⟩
  obtain ⟨he0, _⟩ := te_sort_ctor_hdr he
  have hSafe : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧ (r.1 ≠ 0#64 → tmpErr' = 0#32)) (fun _ _ _ _ => False) :=
    hEsS (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, .sort uE, F, hPre, he, heR,
        fun r tmpErr' H' ext' td' m' hp h0 hne =>
          ⟨tmpErr', H', ext', td', hp, h0, fun hr => (hne hr).1⟩⟩
  have hRet : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, e, ()) m
      (fun r _ => r.1 ≠ 0#64 → r.1 = e) (fun _ _ _ _ => False) := by
    refine hEsC (st, e, ()) m _ _ ?_
    refine te_v2IndTcExprWrap_easy_ret hAlloc hFree he0 hPre
      fun tcRaw tcCap H1 td1 m1 hle01 hInv1 hm1 => ?_
    have he1 : LiveExprIn H1 e (.sort uE) := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have heR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))) e := by
      have h1 := heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
        (fun _ hq => TwoZoneReach.root hq) e heR
      exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h1
    refine ⟨fun r m2 => r = (e, ()) ∧ v2HeapInv (H1.incAtN e 1)
        (rcAdd1 (bagAdd (v2BagOfOptPtr lh)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
          (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2,
      hEasyL2 (tcRaw, e, e, ()) m1 _ _ ⟨rt, stRaw, H1, AllocMap.insert ext tcRaw tcCap, _, uE,
        _, _, _,
        by unfold sfTcMem at hm1; fperm hm1,
        by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
        hInv1, he1, heR1, hm1, fun m2 hInv2 hm2 => ⟨rfl, hInv2, hm2⟩⟩,
      fun r m2 ⟨hrEq, hInv2, hm2⟩ => ⟨congrArg Prod.fst hrEq, hInv2, hm2⟩⟩
  refine hMono _ _ _ _ _ _ _ _ (fun r m' ⟨⟨tmpErr', H', ext', td', hp, h0, hne⟩, hEq⟩ => ?_)
    (hConj hSafe hRet)
  exact hQ r.1 tmpErr' H' ext' td' m' hp h0 fun hr0 =>
    let hre := hEq hr0
    ⟨hne hr0, hre, hre ▸ liveExprIn_mono_on hp.1.2 (heapClosed_reach H _) heR he⟩

/-- **Compiled Pass-5 `lk_v2_ind_tc_whnf` Discharge (`v2Obs_pass5Whnf_of_canon`):**
discharges `v2ObsPass5WhnfSpec` directly inside `sfV2IndCanonPreEnv` (`0` semantic hyps!) from
`v2Obs_whnfEasy_of_canon`! -/
theorem v2Obs_pass5Whnf_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64} :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsPass5WhnfSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) := by
  have hEasy := v2Obs_whnfEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, lkenv4, lpsRec, Δ, eE, eV, F,
      hPre, he, hpi, hbv0, heR, hTr, hQ⟩
  exact hEasy (st, e, ()) m Q X
    ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F, hPre, he, hpi, heR,
      fun r tmpErr' H' ext' td' m' hp h0 hne =>
        hQ r tmpErr' H' ext' td' m' hp h0 fun hr0 =>
          let ⟨ht0, _, hrL⟩ := hne hr0
          ⟨ht0, eE, hrL, hpi, hbv0, hTr⟩⟩

end

private theorem te_mkLocalForVal_of_l12 {ro : RoState} {G : Env} (hxG : EnvXFree G)
    (hGet : G.Has "lk_ctor_get" lkCtorGetSpec)
    (hBi : G.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMG : G.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec) :
    (sfV2IndPreEnv ro sfBotCodeSpec G).Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec := by
  let p17 : List Fn :=
    [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
     lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
     lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
     lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
     lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
     lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq]
  let suf17 : List Fn :=
    [lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
     lk_v2_ind_destroy, lk_v2_ind_add_const,
     lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
     lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
     lk_v2_ind_build_minor, lk_v2_ind_build_rule,
     lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hFnsEq : sfV2IndPreFns = p17 ++ lk_v2_ind_mk_local_for :: suf17 := rfl
  have hP17Names : p17.map Fn.name = te_preFnNames.take 17 := rfl
  have hSuf17Names : suf17.map Fn.name = te_preFnNames.drop 18 := rfl
  have hnp : lk_v2_ind_mk_local_for.name ∉ suf17.map Fn.name := by
    rw [hSuf17Names]; decide
  have hLift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      G.Has nm S → nm ∉ p17.map Fn.name →
      (foldFnEnv ro sfBotCodeSpec G p17).Has nm S := by
    intro nm as bs S hG hnin xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxG _ _ _ xs m Q X (fun _ _ _ _ => False) (hG xs m Q X hs)
  unfold sfV2IndPreEnv; rw [hFnsEq]
  exact foldFnEnv_has_of_funcWp_split (f := lk_v2_ind_mk_local_for) hxG hnp
    (v2Obs_mkLocalForVal_wp _
      (hLift hGet (by rw [hP17Names]; decide))
      (hLift hBi (by rw [hP17Names]; decide))
      (hLift hMG (by rw [hP17Names]; decide)))
    (fun _ _ _ _ _ h => h)

public section

/-- **Compiled `lk_v2_ind_mk_local_for` Value Discharge (`v2Obs_mkLocalForVal_of_canon`):**
discharges `v2ObsMkLocalForValSpec` directly inside `sfV2IndCanonPreEnv` (`0` extra hyps!). -/
theorem v2Obs_mkLocalForVal_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hExt : v2SimpleIndL12ExternsOk G0 :=
    v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  have hMkCdG0 : G0.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec := by
    intro xs m Q X hs
    dsimp only [G0, extendSemEnv]
    rw [ite_eq_right (te_not_in_l2_of_live (by decide))]
    exact te_l1_to_Γ1b ro (te_not_in_1b_of_live (by decide))
      (sfCanonΓL1_has_v2Obs_lctxMkCdeclVal ro hnd) xs m Q _ hs
  have hxG0 : EnvXFree G0 := by
    dsimp only [G0]; exact extendSemEnv_xFree _ _ _
  have hPre := te_mkLocalForVal_of_l12 (ro := ro) hxG0
    hExt.1.2.2.2.2.1 hExt.2.1.2.2.2.2.2.2.2.2.2.1 hMkCdG0
  exact fun xs m Q X hs =>
    v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le _ _ _ xs m Q X (hPre xs m Q X hs)

/-- **Compiled `lk_lctx_mk_cdecl_fresh` Value Discharge (`v2Obs_lctxMkCdeclVal_of_canon`):**
lifts `sfCanonΓL1_has_v2Obs_lctxMkCdeclVal` directly into `sfV2IndCanonPreEnv` (`0` extra hyps!). -/
theorem v2Obs_lctxMkCdeclVal_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec :=
  te_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128
    (sfCanonΓL1_has_v2Obs_lctxMkCdeclVal ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)

/-- **Compiled `lk_lctx_mk_pi` Value Discharge (`v2Obs_lctxMkPiVal_of_canon`):**
lifts `sfCanonΓL1_has_v2Obs_lctxMkPiVal` directly into `sfV2IndCanonPreEnv` (`0` extra hyps!). -/
theorem v2Obs_lctxMkPiVal_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec :=
  te_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128 (sfCanonΓL1_has_v2Obs_lctxMkPiVal ro)

/-- **Compiled `lk_expr_infer_implicit` Value Discharge (`v2Obs_inferImplicit_of_canon`):**
lifts `sfCanonΓL1_has_v2Obs_inferImplicit` directly into `sfV2IndCanonPreEnv` (`0` extra hyps!). -/
theorem v2Obs_inferImplicit_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_infer_implicit" v2ObsInferImplicitSpec :=
  te_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128
    (sfCanonΓL1_has_v2Obs_inferImplicit ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)

end

#assert_std3 v2Obs_whnfEasy_of_canon
#assert_std3 v2Obs_ensureSortEasy_of_canon
#assert_std3 v2Obs_pass5Whnf_of_canon
#assert_std3 v2Obs_mkLocalForVal_of_canon
#assert_std3 v2Obs_lctxMkCdeclVal_of_canon
#assert_std3 v2Obs_lctxMkPiVal_of_canon
#assert_std3 v2Obs_inferImplicit_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
