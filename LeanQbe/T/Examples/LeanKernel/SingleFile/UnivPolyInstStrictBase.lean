/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Polymorphic `instantiate_lparams`: Foundation, `LkHeapPin` Level Ops & Membership
(`SingleFile/UnivPolyInstStrictBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundation for Wave-E6 Worker
`SF-E6-PolyInstLParams`:

1. **Exact `lkSfFullMod.fns` & `sfMasterTcCbMod.fns` Membership (`t_kernel_rfl`, Zero Mocks):**
   - `lk_level_lookup_param`, `lk_level_mk_max`, `lk_level_mk_imax`, `lk_level_instantiate`,
     `lk_level_list_instantiate`, `lk_expr_instantiate_lparams`, `lk_tc_unfold_definition_core`,
     `lk_sf_tc_unfold_app_spine` are ALL literally `∈ lkSfFullMod.fns` and `∈ sfMasterTcCbMod.fns`.
2. **Pure `LkLevel.substParams` & `LkExpr.instantiateLParamsPure` Lemmas:**
   - Short-circuit, constructor recursion, `lkLookupParam_mem`, `lkLevelDfsWork`, `lkMDataDepth`,
     `LkExprEmptyMData`, `BVarRangeBounded`, and `lkExprLevelsReduced` projections.
3. **`LkHeapPin`-Preserving Exact-RC Level & Expr Helper Specs (`0` `LkBaseWorld`!):**
   - `lkLevelMkMaxPinRcSpec` / `lk_level_mk_max_pin_wp` and `lkLevelMkIMaxPinRcSpec` /
     `lk_level_mk_imax_pin_wp` (upgrading `UnivAlgExprWpCtors` to expose `LkHeapPin H H'`!),
   - `lkAlgRc_level_lookup_param`, `lkAlgRc_level_mk_succ_db`, `lkAlgRc_level_has_param`,
     `lkAlgRc_expr_has_level_param`, `lkAlgRc_is_likely_unshared`,
   - 3-word and 4-word `C0MultiHeap` DFS stack arithmetic,
   - `lkHeapExt_of_allStuck_pin` & `borrowStepH_of_allStuck_pin` (`LkAllStuck H` + `LkHeapPin`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Abstract (lkCoreFullMod)
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName (lkNameEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
  (lkLevelEqSpec lkLevelSubsumesSpec lkNameMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base (lkLevelMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (LkExprEmptyMData liveExprIn_heap_some lkLiveHeapInv_extract_expr_data
   lkHeapObjsMem_to_natPairCompat lkHeapObjsMem_to_nameMemAt lkHeapObjsMem_to_levelMemAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH BorrowStepH borrowStepH_of_heapExt LiveLevelsIn liveLevelsIn_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivPolyInstStrictBase leaked arch imports: {arch.toList}"

/-! ## 1. Exact `lkSfFullMod.fns` Membership Proofs (`t_kernel_rfl`, Zero Mocks) -/

private theorem mem_lkSfFullMod_l1_p {f : Fn} (hpool : f ∈ lkSfRtCoreEnv_fns)
    (hlive : lkSfRtLiveNames.contains f.name = true) : f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLive_fns]
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hpool, hlive⟩))))

private theorem mem_l1_of_level_p {f : Fn} (hf : f ∈ lkLevelMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  simp only [lkSfRtCoreEnv_fns, lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    Core.Expr.lkExprMod, List.mem_append, hf, true_or]

private theorem mem_l1_of_inst_p {f : Fn} (hf : f ∈ lkInstantiate_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  simp only [lkSfRtCoreEnv_fns, lkCoreFullMod, List.mem_append, hf, true_or, or_true]

public section

theorem lk_level_lookup_param_mem_lkSfFullMod : lk_level_lookup_param ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_level_p (by simp [lkLevelMod, lkLevel_fns, lkLevelNormGeq_fns]))
    (by t_kernel_rfl)

theorem lk_level_mk_max_mem_lkSfFullMod : lk_level_mk_max ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_level_p (by simp [lkLevelMod, lkLevel_fns, lkLevelAlg_fns]))
    (by t_kernel_rfl)

theorem lk_level_mk_imax_mem_lkSfFullMod : lk_level_mk_imax ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_level_p (by simp [lkLevelMod, lkLevel_fns, lkLevelAlg_fns]))
    (by t_kernel_rfl)

theorem lk_level_instantiate_mem_lkSfFullMod : lk_level_instantiate ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_level_p (by simp [lkLevelMod, lkLevel_fns, lkLevelNormGeq_fns]))
    (by t_kernel_rfl)

theorem lk_level_list_instantiate_mem_lkSfFullMod : lk_level_list_instantiate ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_level_p (by simp [lkLevelMod, lkLevel_fns, lkLevelNormGeq_fns]))
    (by t_kernel_rfl)

theorem lk_expr_instantiate_lparams_mem_lkSfFullMod :
    lk_expr_instantiate_lparams ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_l1_p (mem_l1_of_inst_p (by
    simp [lkInstantiate_fns, lkInstantiateCore_fns])) (by t_kernel_rfl)

theorem lk_tc_unfold_definition_core_mem_lkSfFullMod :
    lk_tc_unfold_definition_core ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfTcEngine_fns]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_unfold_definition_core, ?_, by rfl⟩)
  refine List.mem_filter.mpr ⟨?_, by decide⟩
  dsimp only [lkTcEngineOwn_fns]; simp [lkTcState_fns, lkTcStateSrc_fns]

theorem lk_sf_tc_unfold_app_spine_mem_lkSfFullMod :
    lk_sf_tc_unfold_app_spine ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfTcEngine_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

/-! ## 2. Pure `LkLevel.substParams` & `LkExpr.instantiateLParamsPure` Lemmas -/

theorem lkLookupParam_mem_p :
    ∀ {ps : List LkName} {vs : List LkLevel} {n : LkName} {v : LkLevel},
      lkLookupParam ps vs n = some v → v ∈ vs
  | p :: ps, u :: us, n, v, h => by
    unfold lkLookupParam at h; split at h
    · injection h with h'; subst h'; exact List.mem_cons_self
    · exact List.mem_cons_of_mem u (lkLookupParam_mem_p h)
  | [], _, _, _, h => by simp [lkLookupParam] at h
  | _ :: _, [], _, _, h => by simp [lkLookupParam] at h

theorem lkLevel_substParams_eq_self_p (u : LkLevel) (ps : List LkName) (vs : List LkLevel)
    (h : u.structHasParam = false ∨ ps = [] ∨ vs = []) : u.substParams ps vs = u := by
  unfold LkLevel.substParams; rcases h with h1 | h1 | h1 <;> simp [h1]

theorem lkLevel_substParams_ctors_p {ps : List LkName} {vs : List LkLevel}
    (hps : ps ≠ []) (hvs : vs ≠ []) :
    (∀ n, (LkLevel.param n).substParams ps vs = (lkLookupParam ps vs n).getD (.param n)) ∧
    (∀ v, v.structHasParam = true →
      (LkLevel.succ v).substParams ps vs = .succ (v.substParams ps vs)) ∧
    (∀ a b, (a.structHasParam || b.structHasParam) = true →
      (LkLevel.max a b).substParams ps vs =
        LkLevel.mkMax (a.substParams ps vs) (b.substParams ps vs)) ∧
    (∀ a b, (a.structHasParam || b.structHasParam) = true →
      (LkLevel.imax a b).substParams ps vs =
        LkLevel.mkIMax (a.substParams ps vs) (b.substParams ps vs)) := by
  have hp : ps.isEmpty = false := List.isEmpty_eq_false_iff.mpr hps
  have hv : vs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvs
  refine ⟨fun n => by
      conv => lhs; unfold LkLevel.substParams; simp [LkLevel.structHasParam, hp, hv],
    fun v h => by conv => lhs; unfold LkLevel.substParams; simp [LkLevel.structHasParam, h, hp, hv],
    fun a b h => by
      conv => lhs; unfold LkLevel.substParams; simp [LkLevel.structHasParam, h, hp, hv],
    fun a b h => by
      conv => lhs; unfold LkLevel.substParams; simp [LkLevel.structHasParam, h, hp, hv]⟩

theorem lkLevel_depthBounded_sub_p :
    (∀ u, (LkLevel.succ u).DepthBounded → u.DepthBounded) ∧
    (∀ a b, (LkLevel.max a b).DepthBounded → a.DepthBounded ∧ b.DepthBounded) ∧
    (∀ a b, (LkLevel.imax a b).DepthBounded → a.DepthBounded ∧ b.DepthBounded) := by
  refine ⟨fun u h => by
      simp only [LkLevel.DepthBounded, LkLevel.structDepth] at h ⊢; omega,
    fun a b h => by
      simp only [LkLevel.DepthBounded, LkLevel.structDepth, Nat.max_def] at h ⊢
      split at h <;> exact ⟨by omega, by omega⟩,
    fun a b h => by
      simp only [LkLevel.DepthBounded, LkLevel.structDepth, Nat.max_def] at h ⊢
      split at h <;> exact ⟨by omega, by omega⟩⟩

/-- Termination work measure for `lk_level_instantiate`'s 3-word iterative DFS. -/
@[expose] def lkLevelDfsWorkP : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 2
  | .succ u => 2 + lkLevelDfsWorkP u
  | .max u v => 3 + lkLevelDfsWorkP u + lkLevelDfsWorkP v
  | .imax u v => 3 + lkLevelDfsWorkP u + lkLevelDfsWorkP v

theorem lkLevelDfsWorkP_ge2 (u : LkLevel) : 2 ≤ lkLevelDfsWorkP u := by
  cases u <;> simp [lkLevelDfsWorkP] <;> omega

@[expose] def lkLevelFrameWorkP : LkLevel → Nat → Nat
  | .max _ v, 1 => 2 + lkLevelDfsWorkP v
  | .imax _ v, 1 => 2 + lkLevelDfsWorkP v
  | _, _ => 1

@[expose] def lkLevelStackWorkP : List (LkLevel × Nat) → Nat
  | [] => 0
  | (u, st) :: rest => lkLevelFrameWorkP u st + lkLevelStackWorkP rest

theorem lkExpr_instLP_eq_self_p (e : LkExpr) (lps : List LkName) (lvs : List LkLevel)
    (h : e.structHasLevelParam = false ∨ lps = [] ∨ lvs = []) :
    e.instantiateLParamsPure lps lvs = e := by
  rcases h with hhp | rfl | rfl
  · induction e with
    | bvar _ | fvar _ | mvar _ | lit _ =>
      unfold LkExpr.instantiateLParamsPure; split <;> rfl
    | sort u =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam] at hhp
        dsimp only; rw [lkLevel_substParams_eq_self_p u lps lvs (Or.inl hhp)]
    | const nm us =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam] at hhp
        have hmap : us.map (fun u => u.substParams lps lvs) = us := by
          induction us with
          | nil => rfl
          | cons u tl ih =>
            simp only [List.any_cons, Bool.or_eq_false_iff] at hhp
            simp only [List.map_cons, lkLevel_substParams_eq_self_p u lps lvs (Or.inl hhp.1),
              ih hhp.2]
        dsimp only; rw [hmap]
    | app f a ihf iha =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hhp
        dsimp only; rw [ihf hhp.1, iha hhp.2]
    | lam nm t b bi iht ihb =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hhp
        dsimp only; rw [iht hhp.1, ihb hhp.2]
    | forallE nm t b bi iht ihb =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hhp
        dsimp only; rw [iht hhp.1, ihb hhp.2]
    | letE nm t v b nd iht ihv ihb =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hhp
        dsimp only; rw [iht hhp.1.1, ihv hhp.1.2, ihb hhp.2]
    | mdata md e' ih =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam] at hhp; dsimp only; rw [ih hhp]
    | proj sn i e' ih =>
      unfold LkExpr.instantiateLParamsPure; split
      · rfl
      · simp only [LkExpr.structHasLevelParam] at hhp; dsimp only; rw [ih hhp]
  · unfold LkExpr.instantiateLParamsPure; simp
  · unfold LkExpr.instantiateLParamsPure; simp

theorem lkExpr_instLP_ctors_p {lps : List LkName} {lvs : List LkLevel}
    (hps : lps ≠ []) (hvs : lvs ≠ []) :
    (∀ u, (LkExpr.sort u).instantiateLParamsPure lps lvs = .sort (u.substParams lps lvs)) ∧
    (∀ nm us, (LkExpr.const nm us).instantiateLParamsPure lps lvs =
      .const nm (us.map (fun u => u.substParams lps lvs))) ∧
    (∀ fn a, (LkExpr.app fn a).instantiateLParamsPure lps lvs =
      .app (fn.instantiateLParamsPure lps lvs) (a.instantiateLParamsPure lps lvs)) ∧
    (∀ nm t b bi, (LkExpr.lam nm t b bi).instantiateLParamsPure lps lvs =
      .lam nm (t.instantiateLParamsPure lps lvs) (b.instantiateLParamsPure lps lvs) bi) ∧
    (∀ nm t b bi, (LkExpr.forallE nm t b bi).instantiateLParamsPure lps lvs =
      .forallE nm (t.instantiateLParamsPure lps lvs) (b.instantiateLParamsPure lps lvs) bi) ∧
    (∀ nm t v b nd, (LkExpr.letE nm t v b nd).instantiateLParamsPure lps lvs =
      .letE nm (t.instantiateLParamsPure lps lvs) (v.instantiateLParamsPure lps lvs)
        (b.instantiateLParamsPure lps lvs) nd) ∧
    (∀ md e', (LkExpr.mdata md e').instantiateLParamsPure lps lvs =
      .mdata md (e'.instantiateLParamsPure lps lvs)) ∧
    (∀ sn i e', (LkExpr.proj sn i e').instantiateLParamsPure lps lvs =
      .proj sn i (e'.instantiateLParamsPure lps lvs)) := by
  have hpv : ¬ (lps.isEmpty = true ∨ lvs.isEmpty = true) := by
    rintro (h | h)
    · exact hps (List.isEmpty_iff.mp h)
    · exact hvs (List.isEmpty_iff.mp h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (conv => lhs; unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv])

theorem lkExpr_instLP_mdataDepth_p (e : LkExpr) (lps : List LkName) (lvs : List LkLevel) :
    lkMDataDepth (e.instantiateLParamsPure lps lvs) = lkMDataDepth e := by
  induction e with
  | mdata md e' ih =>
    unfold LkExpr.instantiateLParamsPure; split
    · rfl
    · simp only [lkMDataDepth, ih]
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | proj _ _ _ =>
    unfold LkExpr.instantiateLParamsPure; split <;> rfl

theorem lkExpr_instLP_emptyMData_p (e : LkExpr) (lps : List LkName) (lvs : List LkLevel) :
    LkExprEmptyMData (e.instantiateLParamsPure lps lvs) ↔ LkExprEmptyMData e := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.instantiateLParamsPure; split <;> simp [LkExprEmptyMData]
  | app f a ihf iha =>
    unfold LkExpr.instantiateLParamsPure; split
    · exact Iff.rfl
    · simp only [LkExprEmptyMData, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    unfold LkExpr.instantiateLParamsPure; split
    · exact Iff.rfl
    · simp only [LkExprEmptyMData, iht, ihb]
  | letE _ t v b _ iht ihv ihb =>
    unfold LkExpr.instantiateLParamsPure; split
    · exact Iff.rfl
    · simp only [LkExprEmptyMData, iht, ihv, ihb]
  | mdata md e' ih =>
    unfold LkExpr.instantiateLParamsPure; split
    · exact Iff.rfl
    · simp only [LkExprEmptyMData, ih]
  | proj _ _ e' ih =>
    unfold LkExpr.instantiateLParamsPure; split
    · exact Iff.rfl
    · simp only [LkExprEmptyMData, ih]

/-- Termination work measure for `lk_expr_instantiate_lparams`'s 4-word iterative DFS. -/
@[expose] def lkExprInstLPWorkP : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .lit _ | .sort _ | .const _ _ => 2
  | .app f a | .lam _ f a _ | .forallE _ f a _ => 3 + lkExprInstLPWorkP f + lkExprInstLPWorkP a
  | .letE _ t v b _ => 4 + lkExprInstLPWorkP t + lkExprInstLPWorkP v + lkExprInstLPWorkP b
  | .mdata _ e | .proj _ _ e => 2 + lkExprInstLPWorkP e

theorem lkExprInstLPWorkP_ge2 (e : LkExpr) : 2 ≤ lkExprInstLPWorkP e := by
  cases e <;> simp [lkExprInstLPWorkP] <;> omega

@[expose] def lkExprInstLPFrameWorkP : LkExpr → Nat → Nat
  | .app _ a, 0 => 2 + lkExprInstLPWorkP a
  | .lam _ _ b _, 0 | .forallE _ _ b _, 0 => 2 + lkExprInstLPWorkP b
  | .letE _ _ v b _, 0 => 3 + lkExprInstLPWorkP v + lkExprInstLPWorkP b
  | .letE _ _ _ b _, 1 => 2 + lkExprInstLPWorkP b
  | _, _ => 1

@[expose] def lkExprInstLPStackWorkP : List (LkExpr × Nat) → Nat
  | [] => 0
  | (e, st) :: rest => lkExprInstLPFrameWorkP e st + lkExprInstLPStackWorkP rest

/-! ## 3. `LkHeapPin`-Preserving Exact-RC Level Smart Constructors & Read Helpers -/

/-- `LkHeapPin`-preserving exact-RC spec for `lk_level_mk_max` (`0` `LkBaseWorld`!). -/
@[expose] def lkLevelMkMaxPinRcSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkMax lu lv) ∧
          (LkLevel.mkMax lu lv).DepthBounded) → Q (r, ()) m'

/-- `LkHeapPin`-preserving exact-RC spec for `lk_level_mk_imax` (`0` `LkBaseWorld`!). -/
@[expose] def lkLevelMkIMaxPinRcSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax lu lv) ∧
          (LkLevel.mkIMax lu lv).DepthBounded) → Q (r, ()) m'

end

private theorem liveLevel_zero_iff_p {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : (p = 1#64 ↔ u = .zero) ∧ (isTaggedScalar p = true ↔ u = .zero) := by
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, hc, _⟩
    refine ⟨⟨fun h => ?_, fun h => by cases h⟩, ⟨fun h => ?_, fun h => by cases h⟩⟩
    · rw [h] at hc; exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · rw [hc.2.1] at h; cases h
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, hc, _⟩
    refine ⟨⟨fun h => ?_, fun h => by cases h⟩, ⟨fun h => ?_, fun h => by cases h⟩⟩
    · rw [h] at hc; exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · rw [hc.2.1] at h; cases h

private theorem liveLevel_depthBounded_offset_lt_p {u : LkLevel} (h : u.DepthBounded) :
    u.getOffset < 2 ^ 64 := by
  have hle : ∀ l : LkLevel, l.getOffset ≤ l.structDepth := fun l => by
    induction l with
    | succ v ih => simp only [LkLevel.getOffset, LkLevel.structDepth]; exact Nat.succ_le_succ ih
    | zero | max _ _ | imax _ _ | param _ | mvar _ =>
      simp [LkLevel.getOffset, LkLevel.structDepth]
  have hu := hle u
  unfold LkLevel.DepthBounded lkLevelMaxDepth at h; omega

private theorem lkHeapObjsMem_extract_p {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64},
      p ∈ addrs → H p = some o → (lkHeapObjsMem H addrs ⋆ F) m →
      ∃ F', (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆ F') m
  | [], _, _, _, _, hmem, _, _ => absurd hmem (List.not_mem_nil)
  | a :: rest, p, o, F, m, hmem, ho, hm => by
    simp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [ho] at hm; dsimp only [LkHeapObj.atPtr] at hm
      exact ⟨lkHeapObjsMem H rest ⋆ F, by fperm hm⟩
    · exact lkHeapObjsMem_extract_p htl ho (by fperm hm)

private theorem liveLevelIn_to_levelDataAt_p {rt : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {u : LkLevel}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u) :
    lkLevelDataAt p u.data m := by
  obtain ⟨addrs, F0, _, hdom, _, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    unfold lkLevelDataAt; rw [ite_eq_left (by decide)]; rfl
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨w1, hc, _⟩
    obtain ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp', _⟩ := hc.2.2
    · obtain ⟨F1, hObj⟩ := lkHeapObjsMem_extract_p ((hdom p).mp ⟨o, ho⟩) ho hObjs
      rw [hpay] at hObj; dsimp only [LkObjPayload.atPtr] at hObj
      rw [array64_cons, array64_nil, sep_emp] at hObj
      simp only [List.length_cons, List.length_nil, scalarToBytes_length] at hObj
      have hsc : ∀ (a v : BitVec 64),
          (bytes a (scalarToBytes i64 v) : Mem 64 → Prop) = cell64 a v :=
        fun _ _ => rfl
      rw [hsc] at hObj
      unfold lkLevelDataAt; rw [ite_eq_right (by rw [hc.2.1]; decide)]
      have hoth8 : o.hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
      refine ⟨o.hdr, cell64 (p + 8#64) w1 ⋆
        region (p + BitVec.ofNat 64 (8 + (0 + 1) * 8 + i64.bytes))
          (o.cap - (8 + (0 + 1) * 8 + i64.bytes)) ⋆ F1, ?_⟩
      rw [show p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) = p + BitVec.ofNat 64 (8 + (0 + 1) * 8) by
        rw [hoth8, BitVec.add_assoc]; rfl]
      fperm hObj
    · cases hp'
  | max _ _ | imax _ _ =>
    rcases hu with ⟨w1, w2, hc, _⟩
    obtain ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp', _⟩ := hc.2.2
    · obtain ⟨F1, hObj⟩ := lkHeapObjsMem_extract_p ((hdom p).mp ⟨o, ho⟩) ho hObjs
      rw [hpay] at hObj; dsimp only [LkObjPayload.atPtr] at hObj
      rw [array64_cons, array64_cons, array64_nil, sep_emp] at hObj
      simp only [List.length_cons, List.length_nil, scalarToBytes_length] at hObj
      have hsc : ∀ (a v : BitVec 64),
          (bytes a (scalarToBytes i64 v) : Mem 64 → Prop) = cell64 a v :=
        fun _ _ => rfl
      rw [hsc] at hObj
      unfold lkLevelDataAt; rw [ite_eq_right (by rw [hc.2.1]; decide)]
      have hoth8 : o.hdr.other = 2#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
      refine ⟨o.hdr, cell64 (p + 8#64) w1 ⋆ cell64 (p + 8#64 + 8#64) w2 ⋆
        region (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8 + i64.bytes))
          (o.cap - (8 + (0 + 1 + 1) * 8 + i64.bytes)) ⋆ F1, ?_⟩
      rw [show p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
        p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) by rw [hoth8, BitVec.add_assoc]; rfl]
      fperm hObj
    · cases hp'

private theorem liveLevel_liveObjAt_p {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem level_pin_bool_branch_wp {Γ : Env} {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {r : BitVec 32} {b : Bool} {lout : LkLevel}
    {onT onF : Expr Val Cont [i64]}
    (hSt : LkAlgRcState M H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hr : r = (if b then 1#32 else 0#32) ∨ r = 2#32)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m')
    (hT : b = true → wp Γ Q X onT m) (hF : b = false → wp Γ Q X onF m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var r, .imm 2, ())) fun c1 =>
       .jnz (.var c1.1) (.ret (.imm 0, ()))
         (.let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var r, .imm 0, ())) fun c2 =>
          .jnz (.var c2.1) onT onF)) m := by
  rcases hr with rfl | rfl
  · cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => hF hb⟩⟩
    · simp only [↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hT hb, fun h => absurd h (by decide)⟩⟩
  · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ =>
      FC.Head.head_wp_ret rfl (hQ 0#64 H m (lkHeapPin_refl H)
        (by rw [ite_eq_left rfl]; exact hSt) hm fun h => absurd rfl h),
      fun h => absurd h (by decide)⟩

private theorem level_pin_inc_ret_wp {Γ : Env} {M : Nat} {rt p : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {l1 l2 : LkLevel}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSt : LkAlgRcState M H R)
    (hp : LiveLevelIn H p l1) (hdb : l1.DepthBounded) (heq : l2 = l1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res l2 ∧ l2.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ())
      fun _ => .ret (.var p, ())) m := by
  subst heq
  have hpNe : p ≠ 0#64 := by
    cases l2 with
    | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hp; rw [hp]; decide
    | succ _ | param _ | mvar _ => rcases hp with ⟨_, ⟨h0, _⟩, _⟩; exact h0
    | max _ _ | imax _ _ => rcases hp with ⟨_, _, ⟨h0, _⟩, _⟩; exact h0
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt (liveLevel_liveObjAt_p hp) hm fun m1 hle hSt1 hm1 =>
    FC.Head.head_wp_ret rfl (hQ p _ m1 (lkHeapPin_incAtN p (lkHeapPin_refl H))
      (by rw [ite_eq_right hpNe]; exact hSt1) hm1 fun _ => ⟨liveLevelIn_mono hle hp, hdb⟩)

private theorem level_pin_inc2_bin_wp {Γ : Env} {M : Nat} {rt u v : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {lu lv lout : LkLevel} (isIMax : Bool)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMk : Γ.Has (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
      (lkLevelMkBinExtSpec (if isIMax then 3 else 2) (if isIMax then 2267#64 else 2251#64)))
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H R) (hSt : LkAlgRcState M H R)
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hdbU : lu.DepthBounded) (hdbV : lv.DepthBounded)
    (heq : lout = if isIMax then .imax lu lv else .max lu lv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var u, ()) fun _ =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var v, ()) fun _ =>
      .call (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
        (as := [i64, i64, i64]) (bs := [i64]) (.var rt, .var u, .var v, ()) fun r =>
        .ret (.var r.1, ())) m := by
  subst heq
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt (liveLevel_liveObjAt_p hu) hm fun m1 hle1 hSt1 hm1 => ?_
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt1 (liveLevel_liveObjAt_p (liveLevelIn_mono hle1 hv)) hm1
    fun m2 hle2 hSt2 hm2 => ?_
  have h12 := hle1.trans hle2
  have hPin2 : LkHeapPin H ((H.incAtN u 1).incAtN v 1) :=
    lkHeapPin_incAtN v (lkHeapPin_incAtN u (lkHeapPin_refl H))
  apply wp_call_of_spec; apply hMk; dsimp only [vals, Arg.val]
  refine lkAlgRc_level_mk_bin_raw isIMax hFr hPinBase hPin2 (fun _ => Nat.le_refl _) hSt2
    (liveLevelIn_mono h12 hu) (liveLevelIn_mono h12 hv) hdbU hdbV hm2
    fun r H3 m3 hPin3 _ hSt3 hm3 hr => ?_
  exact FC.Head.head_wp_ret rfl (hQ r H3 m3 hPin3 hSt3 hm3 fun hr0 =>
    let ⟨_, hrl, hdb⟩ := hr hr0; ⟨hrl, hdb⟩)

public section

/-- Real compiled C0 WP for `lk_level_mk_max.body` exposing `LkHeapPin H H'`! -/
theorem lk_level_mk_max_pin_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64)) :
    ∀ xs m Q X, lkLevelMkMaxPinRcSpec xs m Q X → Func.wp Γ lk_level_mk_max.body xs m Q X := by
  dsimp [lk_level_mk_max]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algRc hSt0
  have hQ0 : ∀ res H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkMax lu lv) ∧
        (LkLevel.mkMax lu lv).DepthBounded) → Q (res, ()) m' := fun res H' m' hPin hSt' hm' hRes =>
    hQ0' res H' m' hPin (lkAlgRcState_weaken_R (fun q => by
      by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_max_body
  have hfu := liveLevel_depthBounded_offset_lt_p hdbU
  have hfv := liveLevel_depthBounded_offset_lt_p hdbV
  have callEq : ∀ {a b : BitVec 64} {la lb : LkLevel} {m : Mem 64} {Q' : Post [i32]},
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      LiveLevelIn H a la → LiveLevelIn H b lb →
      (∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if la == lb then 1#32 else 0#32) ∨ res = 2#32) → Q' (res, ()) m') →
      lkLevelEqSpec (rt, pool, a, b, ()) m Q' X := by
    intro a b la lb m Q' hm ha hb hK
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkAlgRc_split_multiHeap hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hSt.1 hwfO hSt.2.2.1.1 hR
    exact ⟨LiveNatIn H, la, lb, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR ha, lkHeapObjsMem_to_levelMemAt hdom hwfO hR hb,
      fun res regs' m' _ hm' hr => hK res m' (hRep regs' m' hm') hr⟩
  have callSub : ∀ {a b : BitVec 64} {la lb : LkLevel} {m : Mem 64} {Q' : Post [i32]},
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      LiveLevelIn H a la → LiveLevelIn H b lb → la.getOffset < 2 ^ 64 → lb.getOffset < 2 ^ 64 →
      (∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if la.subsumes lb then 1#32 else 0#32) ∨ res = 2#32) → Q' (res, ()) m') →
      lkLevelSubsumesSpec (rt, pool, a, b, ()) m Q' X := by
    intro a b la lb m Q' hm ha hb hfa hfb hK
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkAlgRc_split_multiHeap hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hSt.1 hwfO hSt.2.2.1.1 hR
    exact ⟨LiveNatIn H, la, lb, regs, live, mR, hfa, hfb, hLift, hNC,
      lkLevelMemDet_of_nat_det hNC.2, lkHeapObjsMem_to_levelMemAt hdom hwfO hR ha,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR hb,
      fun res regs' m' _ hm' hr => hK res m' (hRep regs' m' hm') hr⟩
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
  apply callEq hm0 hu hv; intro r0 m1 hm1 heq
  refine level_pin_bool_branch_wp hSt hm1 heq hQ0
      (fun h1 => level_pin_inc_ret_wp hInc hSt hu hdbU (by unfold LkLevel.mkMax; simp [h1]) hm1 hQ0)
      fun h1 => ?_
  by_cases huZ : u = 1#64
  · have hluZ := (liveLevel_zero_iff_p hu).1.mp huZ; subst huZ
    exact FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun _ =>
        level_pin_inc_ret_wp hInc hSt hv hdbV (by unfold LkLevel.mkMax; simp [hluZ]) hm1 hQ0,
       fun h => absurd h (by decide)⟩
  · have hluNZ : (lu == .zero) = false :=
      beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_p hu).1.mpr h)
    have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
    refine FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
    by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_p hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => level_pin_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [hluNZ, hlvZ]) hm1 hQ0,
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_p hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      apply callSub hm1 hu hv hfu hfv; intro r1 m2 hm2 hs1r
      refine level_pin_bool_branch_wp hSt hm2 hs1r hQ0
          (fun hs1 => level_pin_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1]) hm2 hQ0) fun hs1 => ?_
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      apply callSub hm2 hv hu hfv hfu; intro r2 m3 hm3 hs2r
      refine level_pin_bool_branch_wp hSt hm3 hs2r hQ0
          (fun hs2 => level_pin_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2]) hm3 hQ0) fun hs2 => ?_
      have hinv3 := lkTwoZoneExt_to_liveHeapInv hm3 hSt.2.2.2.2.2.1
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lu, hinv3, hu, fun bu hbu => ?_⟩
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lv, hinv3, hv, fun bv hbv => ?_⟩
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
      apply callEq hm3 hbu hbv; intro r3 m4 hm4 hbeq
      refine level_pin_bool_branch_wp hSt hm4 hbeq hQ0 (fun hb => ?_) fun hb =>
          level_pin_inc2_bin_wp false hInc hMkMax hFr hPinBase hSt hu hv hdbU hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb]) hm4 hQ0
      obtain ⟨addrs4, F4, _, hdom4, hwfO4, hObjs4⟩ := lkTwoZoneExt_objs_mem hm4
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lu, hfu, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hu, ?_⟩
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lv, hfv, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hv, ?_⟩
      by_cases hge : lv.getOffset ≤ lu.getOffset
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = true := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_true hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun _ => level_pin_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0,
           fun h => absurd (hule.symm.trans h) (by decide)⟩
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = false := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_false hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun h => absurd (h.symm.trans hule) (by decide),
           fun _ => level_pin_inc_ret_wp hInc hSt hv hdbV
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0⟩

/-- Real compiled C0 WP for `lk_level_mk_imax.body` exposing `LkHeapPin H H'`! -/
theorem lk_level_mk_imax_pin_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxPinRcSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64)) :
    ∀ xs m Q X, lkLevelMkIMaxPinRcSpec xs m Q X → Func.wp Γ lk_level_mk_imax.body xs m Q X := by
  dsimp [lk_level_mk_imax]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algRc hSt0
  have hQ0 : ∀ res H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkIMax lu lv) ∧
        (LkLevel.mkIMax lu lv).DepthBounded) → Q (res, ()) m' := fun res H' m' hPin hSt' hm' hRes =>
    hQ0' res H' m' hPin (lkAlgRcState_weaken_R (fun q => by
      by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_imax_body
  obtain ⟨regs0, live0, addrs0, mR0, F0, _, hdom0, hwfO0, hLift0, hR0, hRep0⟩ :=
    lkAlgRc_split_multiHeap hm0
  apply wp_call_of_spec; apply hNZ; dsimp only [vals, Arg.val, lkLevelIsNeverZeroSpec]
  refine ⟨LiveNatIn H, lv, regs0, live0, mR0, hLift0,
    lkHeapObjsMem_to_levelMemAt hdom0 hwfO0 hR0 hv, fun res regs1 m1 _ hm1 hnz => ?_⟩
  have hm1TZ := hRep0 regs1 m1 hm1
  refine level_pin_bool_branch_wp hSt hm1TZ hnz hQ0 (fun hnzv => ?_) fun hnzv => ?_
  · apply wp_call_of_spec; apply hMkMax; dsimp only [vals, Arg.val, lkLevelMkMaxPinRcSpec]
    exact ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hm1TZ,
      (by unfold LkLevel.mkIMax; simp [hnzv] : LkLevel.mkIMax lu lv = LkLevel.mkMax lu lv) ▸ hQ0⟩
  · by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_p hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => FC.Head.head_wp_ret rfl
            (((by rw [hlvZ]; unfold LkLevel.mkIMax; simp [LkLevel.isNeverZero] :
                LkLevel.mkIMax lu lv = LkLevel.zero) ▸ hQ0) 1#64 H m1 (lkHeapPin_refl H)
              (by rw [ite_eq_right (by decide)]
                  exact lkAlgRcState_add_scalar (Or.inr (by decide)) hSt)
              hm1TZ fun _ => ⟨rfl, Nat.zero_le _⟩),
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_p hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      refine wp_join_state0 (α := Unit)
        (fun _ m' => m' = m1 ∧ (lu == .zero || lu == .succ .zero) = true)
        (fun _ _ _ ⟨hmEq, hu01⟩ => by
          subst hmEq
          exact level_pin_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hu01]) hm1TZ hQ0)
        fun Jret hJret => ?_
      by_cases huZ : u = 1#64
      · have hluZ := (liveLevel_zero_iff_p hu).1.mp huZ; subst huZ
        exact FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [hluZ]⟩),
           fun h => absurd h (by decide)⟩
      · have hluNZ : (lu == .zero) = false :=
          beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_p hu).1.mpr h)
        have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
        refine FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
        obtain ⟨addrs1, F1, _, hdom1, hwfO1, hObjs1⟩ := lkTwoZoneExt_objs_mem hm1TZ
        apply wp_call_of_spec; apply hIsOne; dsimp only [vals, Arg.val, lkLevelIsOneSpec]
        refine ⟨LiveNatIn H, lu, lkHeapObjsMem_to_levelMemAt hdom1 hwfO1 hObjs1 hu, ?_⟩
        cases h1u : (lu == .succ .zero) with
        | true =>
          simp only [↓reduceIte]
          exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [h1u]⟩),
             fun h => absurd h (by decide)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          obtain ⟨regs1', live1', addrs1', mR1', F1', hnd1', hdom1', hwfO1', hLift1', hR1',
            hRep1'⟩ := lkAlgRc_split_multiHeap hm1TZ
          have hNC1 := lkHeapObjsMem_to_natPairCompat hnd1' hdom1' hSt.1 hwfO1' hSt.2.2.1.1 hR1'
          apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
          refine ⟨LiveNatIn H, lu, lv, regs1', live1', mR1', hLift1', hNC1,
            lkLevelMemDet_of_nat_det hNC1.2, lkHeapObjsMem_to_levelMemAt hdom1' hwfO1' hR1' hu,
            lkHeapObjsMem_to_levelMemAt hdom1' hwfO1' hR1' hv, fun res regs2 m2 _ hm2 heq => ?_⟩
          have hm2TZ := hRep1' regs2 m2 hm2
          exact level_pin_bool_branch_wp hSt hm2TZ heq hQ0
            (fun h1 => level_pin_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2TZ hQ0)
            fun h1 => level_pin_inc2_bin_wp true hInc hMkIMax hFr hPinBase hSt hu hv hdbU hdbV
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2TZ hQ0

end

public section

/-- Exact tracked-`LkHeapMap` WP spec for `lk_level_lookup_param(pool, ps, vs, target)` returning
`LiveLevelIn H r v` directly (needed for `lk_inc(found)` in `lk_level_instantiate`!). -/
@[expose] def lkLevelLookupParamLiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, ps, vs, target, ()) m Q _ =>
    ∃ (rt : BitVec 64) (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (F : Mem 64 → Prop) (lps : List LkName) (lvs : List LkLevel) (tn : LkName),
      LkAlgRcState M H R ∧
      LiveLpsIn H ps lps ∧ LiveLevelsIn H vs lvs ∧ LiveNameIn H target tn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      match lkLookupParam lps lvs tn with
      | none => Q (0#64, ()) m
      | some v => ∀ vp, vp ≠ 0#64 → LiveLevelIn H vp v → Q (vp, ()) m

/-- Real compiled C0 WP for `lk_level_lookup_param.body` on `LkTwoZoneExtInv` + `LkAlgRcState`! -/
theorem lk_level_lookup_param_live_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLevelLookupParamLiveSpec xs m Q X →
      Func.wp Γ lk_level_lookup_param.body xs m Q X := by
  dsimp [lk_level_lookup_param]
  rintro ⟨pool, ps0, vs0, target, ⟨⟩⟩ m Q X
    ⟨rt, M, H, R, ext, F, lps0, lvs0, tn, hSt, hps0, hvs0, htn, hm, hQ0⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨addrs, F0, hndA, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have hNC := lkHeapObjsMem_to_natPairCompat hndA hdom hSt.1 hwfO hSt.2.2.1.1 hObjs
  have htnMem := lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs htn
  unfold Func.wp lk_level_lookup_param_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkName × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s =>
      LiveLpsIn H s.1 s.2.2.1 ∧ LiveLevelsIn H s.2.1 s.2.2.2 ∧
      lkLookupParam s.2.2.1 s.2.2.2 tn = lkLookupParam lps0 lvs0 tn)
    (fun _ => Eq m) emp
    (fun _L hL => hL (ps0, vs0, lps0, lvs0) m ⟨hps0, hvs0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨ps, vs, lps, lvs⟩ m1 ⟨hps, hvs, hlk⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hps hvs hlk ⊢
  cases lps with
  | nil =>
    dsimp only [LiveLpsIn, LkListRealizes] at hps; subst hps
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [lkLookupParam] at hlk; rw [← hlk] at hQ0; dsimp only at hQ0; clear ih
    sym => fsteps
  | cons p lps' =>
    rcases hps with ⟨hpp, tpp, hcP, hpLive, htpLive⟩
    have handP := (isTaggedScalar_false_iff_and1_eq ps).mp hcP.2.1
    cases lvs with
    | nil =>
      dsimp only [LiveLevelsIn, LkListRealizes] at hvs; subst hvs
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [lkLookupParam] at hlk; rw [← hlk] at hQ0; dsimp only at hQ0; clear ih
      sym => fsteps
    | cons v lvs' =>
      rcases hvs with ⟨hvp, tvp, hcV, hvLive, htvLive⟩
      have handV := (isTaggedScalar_false_iff_and1_eq vs).mp hcV.2.1
      have hpMem := lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs hpLive
      obtain ⟨FP0, hFP0⟩ := liveCtor_field_cell64 hinv hcP (i := 0) (by simp)
      obtain ⟨FP1, hFP1⟩ := liveCtor_field_cell64 hinv hcP (i := 1) (by simp)
      obtain ⟨FV0, hFV0⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
      obtain ⟨FV1, hFV1⟩ := liveCtor_field_cell64 hinv hcV (i := 1) (by simp)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨hpp, FP0, by rw [show ps + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
          ps + BitVec.ofNat 64 (8 + 0 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFP0, ?_⟩
        apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
        refine ⟨LiveNatIn H, p, tn, hNC, lkNameMemDet_of_nat_det hNC.2, hpMem, htnMem, ?_⟩
        cases hpeq : (p == tn) with
        | true =>
          simp only [↓reduceIte]
          have hlk' : lkLookupParam lps0 lvs0 tn = some v := by
            rw [← hlk]; simp [lkLookupParam, hpeq]
          rw [hlk'] at hQ0; dsimp only at hQ0
          have hvNe : hvp ≠ 0#64 := by
            cases v with
            | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hvLive; rw [hvLive]; decide
            | succ _ | param _ | mvar _ => rcases hvLive with ⟨_, ⟨h0, _⟩, _⟩; exact h0
            | max _ _ | imax _ _ => rcases hvLive with ⟨_, _, ⟨h0, _⟩, _⟩; exact h0
          clear ih; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨hvp, FV0, by rw [show vs + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
              vs + BitVec.ofNat 64 (8 + 0 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFV0, ?_⟩
            exact FC.Head.head_wp_ret rfl (hQ0 hvp hvNe hvLive)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlk' : lkLookupParam lps' lvs' tn = lkLookupParam lps0 lvs0 tn := by
            rw [← hlk]; simp [lkLookupParam, hpeq]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨tpp, FP1, by rw [show ps + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
              ps + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFP1, ?_⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨tvp, FV1, by rw [show vs + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
              vs + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]; exact hFV1, ?_⟩
            sym => fsteps; tactic =>
              exact ih (tpp, tvp, lps', lvs') m (by simp) ⟨htpLive, htvLive, hlk'⟩ (by rw [sep_emp])

/-- `lk_level_mk_succ` exact-RC wrapper exposing BOTH `LkHeapPin` AND `(.succ uE).DepthBounded`! -/
theorem lkAlgRc_level_mk_succ_db {M : Nat} {rt u : BitVec 64} {uE : LkLevel} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R u)) (hu : LiveLevelIn H u uE) (hdbU : uE.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  by_cases hdbS : (LkLevel.succ uE).DepthBounded
  · exact lkAlgRc_level_mk_succ hFr hPinBase hPin hRge hSt hu hm
      fun r H' m' hPin' hle' hSt' hm' hr =>
        hQ r H' m' hPin' hle' hSt' hm' fun hr0 =>
          let ⟨hle, hlv⟩ := hr hr0; ⟨hle, hlv, hdbS⟩
  · have hgt : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1 := by
      have hdeq : lkLvlDataDepth uE.data = uE.structDepth :=
        (lkLevel_data_invariant uE hdbU).2.2
      rw [hdeq]; unfold LkLevel.DepthBounded LkLevel.structDepth at hdbS; omega
    refine ⟨uE.data, liveLevelIn_to_levelDataAt_p hm hu, ?_⟩
    rw [ite_eq_left hgt]
    exact lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm fun _ H' m' hPin' hle' hSt' hm' =>
      hQ 0#64 H' m' hPin' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h

/-- Exact-RC `lk_level_has_param` helper on `LkTwoZoneExtInv`. -/
theorem lkAlgRc_level_has_param {rt p : BitVec 64} {u : LkLevel}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hu : LiveLevelIn H p u) (hdb : u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if u.structHasParam then 1#32 else 0#32, ()) m) :
    lkLevelHasParamSpec (p, ()) m Q X := by
  dsimp only [lkLevelHasParamSpec, lkLevelDataSpec]
  have hAt := liveLevelIn_to_levelDataAt_p hm hu
  rw [← (lkLevel_data_invariant u hdb).2.1] at hQ
  unfold lkLevelDataAt at hAt
  by_cases hsc : isTaggedScalar p = true
  · rw [ite_eq_left hsc] at hAt; rw [ite_eq_left hsc, ← hAt]; exact hQ
  · rw [ite_eq_right hsc] at hAt; rw [ite_eq_right hsc]
    rcases hAt with ⟨hdr, R0, hm0⟩; exact ⟨hdr, u.data, R0, hm0, hQ⟩

/-- Exact-RC `lk_expr_has_level_param` helper on `LkTwoZoneExtInv`. -/
theorem lkAlgRc_expr_has_level_param {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e) (hbvr : e.BVarRangeBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasLevelParam then 1#32 else 0#32, ()) m) :
    lkExprHasLevelParamSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmD⟩ := lkLiveHeapInv_extract_expr_data hinv he
  dsimp only [lkExprHasLevelParamSpec, lkExprDataSpec]
  refine ⟨hdr, e.data, R0, hmD, ?_⟩
  rw [(lkExpr_data_invariant e hbvr).2.2.2.2.1]; exact hQ

/-- Exact-RC `lk_is_likely_unshared` helper on `LkTwoZoneExtInv`. -/
theorem lkAlgRc_is_likely_unshared {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m) :
    lkIsLikelyUnsharedSpec (p, ()) m Q X := by
  have ⟨hp0, hns, o, ho⟩ := liveExprIn_heap_some he
  obtain ⟨addrs, F0, _, hdom, _, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  obtain ⟨F1, hObj⟩ := lkHeapObjsMem_extract_p ((hdom p).mp ⟨o, ho⟩) ho hObjs
  dsimp only [lkIsLikelyUnsharedSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨o.hdr, _, by fperm hObj, ?_⟩
  by_cases hrc : o.hdr.rc = 1#32 ∨ o.hdr.rc = 4294967295#32
  · rw [ite_eq_left hrc]; exact hQ 1#32 (Or.inr rfl)
  · rw [ite_eq_right hrc]; exact hQ 0#32 (Or.inl rfl)

/-! ## 4. 3-Word & 4-Word Stack Arithmetic & `LkAllStuck` + `LkHeapPin` Bridges -/

theorem bv64_word3_off_p (stk k : BitVec 64) (j : Nat) :
    stk + (((k * (3 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (3 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  omega

theorem bv64_word3_off0_p (stk k : BitVec 64) :
    stk + ((k * (3 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (3 * k.toNat)) := by simpa using bv64_word3_off_p stk k 0

theorem bv64_stk3_realloc_p {cap : BitVec 64}
    (hpos : 0 < cap.toNat) (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (24 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (24 : BitVec 64).toNat = 24 from rfl,
      Nat.mul_comm _ 24, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩

theorem bv64_word4_off_p (stk k : BitVec 64) (j : Nat) :
    stk + (((k <<< (2 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (4 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq']
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.shiftLeft_eq]
  omega

theorem bv64_word4_off0_p (stk k : BitVec 64) :
    stk + ((k <<< (2 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (4 * k.toNat)) := by simpa using bv64_word4_off_p stk k 0

theorem bv64_stk4_realloc_p {cap : BitVec 64}
    (hpos : 0 < cap.toNat) (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (32 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mul_comm _ 32, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩

/-- Under `LkAllStuck H`, ANY `LkHeapPin H H'` immediately strengthens to `LkHeapExt H H'`! -/
theorem lkHeapExt_of_allStuck_pin {H H' : LkHeapMap}
    (hStuck : LkAllStuck H) (hPin : LkHeapPin H H') : LkHeapExt H H' :=
  ⟨hPin.1, fun p o o' _ hp hp' _ => Or.inr (hPin.2 p o o' hp hp' (hStuck p o trivial hp))⟩

/-- Under `LkAllStuck H`, ANY `LkHeapPin H H'` immediately yields `BorrowStepH S H H'`! -/
theorem borrowStepH_of_allStuck_pin {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hStuck : LkAllStuck H) (hPin : LkHeapPin H H') : BorrowStepH S H H' :=
  borrowStepH_of_heapExt (lkHeapExt_of_allStuck_pin hStuck hPin)

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_level_lookup_param_mem_lkSfFullMod
#assert_std3 lk_level_mk_max_mem_lkSfFullMod
#assert_std3 lk_level_mk_imax_mem_lkSfFullMod
#assert_std3 lk_level_instantiate_mem_lkSfFullMod
#assert_std3 lk_level_list_instantiate_mem_lkSfFullMod
#assert_std3 lk_expr_instantiate_lparams_mem_lkSfFullMod
#assert_std3 lk_tc_unfold_definition_core_mem_lkSfFullMod
#assert_std3 lk_sf_tc_unfold_app_spine_mem_lkSfFullMod
#assert_std3 lkLookupParam_mem_p
#assert_std3 lkLevel_substParams_eq_self_p
#assert_std3 lkLevel_substParams_ctors_p
#assert_std3 lkLevel_depthBounded_sub_p
#assert_std3 lkLevelDfsWorkP
#assert_std3 lkLevelDfsWorkP_ge2
#assert_std3 lkLevelFrameWorkP
#assert_std3 lkLevelStackWorkP
#assert_std3 lkExpr_instLP_eq_self_p
#assert_std3 lkExpr_instLP_ctors_p
#assert_std3 lkExpr_instLP_mdataDepth_p
#assert_std3 lkExpr_instLP_emptyMData_p
#assert_std3 lkExprInstLPWorkP
#assert_std3 lkExprInstLPWorkP_ge2
#assert_std3 lkExprInstLPFrameWorkP
#assert_std3 lkExprInstLPStackWorkP
#assert_std3 lkLevelMkMaxPinRcSpec
#assert_std3 lkLevelMkIMaxPinRcSpec
#assert_std3 lk_level_mk_max_pin_wp
#assert_std3 lk_level_mk_imax_pin_wp
#assert_std3 lkLevelLookupParamLiveSpec
#assert_std3 lk_level_lookup_param_live_wp
#assert_std3 lkAlgRc_level_mk_succ_db
#assert_std3 lkAlgRc_level_has_param
#assert_std3 lkAlgRc_expr_has_level_param
#assert_std3 lkAlgRc_is_likely_unshared
#assert_std3 bv64_word3_off_p
#assert_std3 bv64_word3_off0_p
#assert_std3 bv64_stk3_realloc_p
#assert_std3 bv64_word4_off_p
#assert_std3 bv64_word4_off0_p
#assert_std3 bv64_stk4_realloc_p
#assert_std3 lkHeapExt_of_allStuck_pin
#assert_std3 borrowStepH_of_allStuck_pin

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
