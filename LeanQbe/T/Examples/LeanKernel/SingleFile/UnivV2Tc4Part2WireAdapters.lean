/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BridgeB
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Wiring Shard 1: 19-Rule `CastB` Mode-V 4-Adapter Bridges
(`SingleFile/UnivV2Tc4Part2WireAdapters`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Downward Valuation Transport (`tcOkValPos3 → tcOkVal3` / `∀ v ≤ 3`):**
   - `v2Part2_isDefEqB_down_val`: downward transport on 13-rule `IsDefEqB`.
   - `v2Part2_trExprCastB_down_val`: downward transport on 19-rule `TrExprCastB`.
   - `v2Part2_tcOkValPos3_down_hasTypeB`: upgrades `tcOkValPos3`-quantified `HasTypeCastB` to full
     `tcOkVal3`-quantified 13-rule `HasTypeB` (for `v2ni_addAx`, `v2ni_addDefn`, `v2ni_addThm`!).
   - `v2Part2_tcOkValPos3_down_trExprCastB`: upgrades `tcOkValPos3`-quantified `TrExprCastB` to
     `∀ v : Nat → Nat, (∀ i, v i ≤ 3) → TrExprCastB ...` (for `v2TrEnvCastB`!).
2. **`v2ModeVTcInvHLeB` / `v2ModeVTcCacheSoundB` Lifecycle Bridges:**
   - `v2Part2_allocTc_enterInvLeB`, `v2Part2_freeTc_step_presB`, `v2Part2_transfer_run_cachesB`.
3. **ALL 4 Fused Mode-V Adapters over `v2Tc4CastBEntrySoundLe ro Γ2`:**
   - `v2Part2_adCheck_cic_sound`, `v2Part2_adEnsureSort_cic_sound`,
     `v2Part2_adIsProp_cic_sound`, `v2Part2_adIsDefEq_cic_sound`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireAdapters

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag LkExprMapSlot LkExprPsetSlot lkExprMapMem
  lkExprPsetMem)
open TypeChecker.EngineWpCore (t1 t2 t3)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 KissatWitness FullWpCanon FullWpL2Api NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData lkExprMapSlotsMem lkExprPsetSlotsMem)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
  lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcFullCicBase UnivTcFullCicSound
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCacheExitBase (lkTcStateClearCachesExt2Spec v2_exprMap_clear_step v2_exprPset_clear_step)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcClearErrExtCoreSpec
  sfV2AdBridge_tcMem_to_region120)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfTcTmp v2BagOfOptPtr)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split v2_extFramed_cell32_upd)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_cell64_base dl_region_split dl_reg_join)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2GfNonIndCloseWalk (gfNi_run_liveHeapInv)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open UnivV2Tc4DischargeTop (v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2BridgeB
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2WireAdapters leaked arch imports: {arch.toList}"

/-! ## 1. Downward Valuation Transport (`IsDefEqB`, `TrExprCastB`, `tcOkValPos3 → tcOkVal3`) -/

public section

theorem v2Part2_isDefEqB_down_val {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v1 v2 : Nat → Nat} (hBud : SfBudDownClosed bud) (hle : ∀ i, v1 i ≤ v2 i)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB (fun k => k ≤ 8) bud env U v2 Γ e1 e2 T) :
    IsDefEqB (fun k => k ≤ 8) bud env U v1 Γ e1 e2 T := by
  have hMapLe : ∀ (ls : List VLevel) (i : Nat),
      (ls.map (VLevel.eval v1)).getD i 0 ≤ (ls.map (VLevel.eval v2)).getD i 0 := by
    intro ls i; simp only [List.getD, List.getElem?_map]
    cases ls[i]? with
    | none => exact Nat.le_refl 0
    | some l => exact vLevel_eval_mono hle l
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | @sortDF _ l1 l2 hw1 hw2 heq hB =>
    exact .sortDF hw1 hw2 heq (Nat.le_trans (Nat.succ_le_succ (vLevel_eval_mono hle l1)) hB)
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    exact .constDF hc hl1 hl2 hw1 hw2 heq (hBud.1 c _ _ (by simp) (hMapLe ls1) hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | @lamDF _ _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .lamDF (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ ih1 ih2 =>
    exact .forallEDF (Nat.le_trans (vLevel_eval_mono hle u) hBu)
      (Nat.le_trans (vLevel_eval_mono hle w) hBw) ih1 ih2
  | @defeq _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .defeq (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @beta _ _ _ _ _ u hBu _ _ _ ih1 ih2 ih3 =>
    exact .beta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2 ih3
  | @eta _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .eta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | @extra _ df ls hdf hl hw hok =>
    exact .extra hdf hl hw (hBud.2 df _ _ (by simp) (hMapLe ls) hok)
theorem v2Part2_trExprCastB_down_val {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v1 v2 : Nat → Nat} (hBud : SfBudDownClosed bud) (hle : ∀ i, v1 i ≤ v2 i)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (h : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v2 Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v1 Δ e e' := by
  induction h with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | @letE _ _ _ _ _ _ _ _ _ u _ _ hBu htyS hvalT _ ih1 ih2 ih3 =>
    exact .letE ih1 ih2 (Nat.le_trans (vLevel_eval_mono hle u) hBu)
      (isDefEqCastB_down_val hBud hle htyS) (isDefEqCastB_down_val hBud hle hvalT) ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ _ hpr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hpr
    exact False.elim (hLkNi _ _ hInd)
theorem v2Part2_tcOkValPos3_down_hasTypeB {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {e T : VExpr} (hSt : V2NonIndGEnvState boundedHierarchy8 bud env) (hDown : SfBudDownClosed bud)
    (hT : ∀ us, us.length = U → tcOkValPos3 us →
      ∃ u : VLevel, u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
          (fun i => us.getD i 0) [] T (.sort u))
    (hPos : ∀ us, us.length = U → tcOkValPos3 us →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) [] e T) :
    ∀ us, us.length = U → tcOkVal3 us →
      HasTypeB (fun k => k ≤ 8) bud env U (fun i => us.getD i 0) [] e T := by
  intro us hlen h3
  let us2 := us.map (Nat.max 1)
  have hlen2 : us2.length = U := by simp [us2, hlen]
  have hpos2 : tcOkValPos3 us2 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.le_max_left 1 x, Nat.max_le.mpr ⟨by decide, h3 x hx⟩⟩
  have hle : ∀ i, us.getD i 0 ≤ us2.getD i 0 := fun i => by
    simp only [List.getD, us2, List.getElem?_map]
    cases us[i]? with
    | none => exact Nat.le_refl 0
    | some x => exact Nat.le_max_right 1 x
  obtain ⟨u, hBu, hT2⟩ := hT us2 hlen2 hpos2
  have hB2 := v2ni_hasTypeCastB_to_hasTypeB boundedHierarchy8 hSt
    (hlen2 ▸ tcOkValPos3_hvPos hpos2) .nil hBu hT2 (hPos us2 hlen2 hpos2)
  exact v2Part2_isDefEqB_down_val hDown hle hB2
theorem v2Part2_tcOkValPos3_down_hasTypeB_sort {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {ty : VExpr} (hSt : V2NonIndGEnvState boundedHierarchy8 bud env) (hDown : SfBudDownClosed bud)
    (hPos : ∀ us, us.length = U → tcOkValPos3 us →
      ∃ u : VLevel, u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
          (fun i => us.getD i 0) [] ty (.sort u)) :
    ∀ us, us.length = U → tcOkVal3 us →
      ∃ u : VLevel, u.WF U ∧ u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeB (fun k => k ≤ 8) bud env U (fun i => us.getD i 0) [] ty (.sort u) := by
  intro us hlen h3
  let us2 := us.map (Nat.max 1)
  have hlen2 : us2.length = U := by simp [us2, hlen]
  have hpos2 : tcOkValPos3 us2 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.le_max_left 1 x, Nat.max_le.mpr ⟨by decide, h3 x hx⟩⟩
  have hle : ∀ i, us.getD i 0 ≤ us2.getD i 0 := fun i => by
    simp only [List.getD, us2, List.getElem?_map]
    cases us[i]? with
    | none => exact Nat.le_refl 0
    | some x => exact Nat.le_max_right 1 x
  obtain ⟨u, hBu, hPos2⟩ := hPos us2 hlen2 hpos2
  have hvP : ∀ i < U, 1 ≤ us2.getD i 0 := hlen2 ▸ tcOkValPos3_hvPos hpos2
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hSt U _ hvP
  have ht := (v2ni_castB_to_topB boundedHierarchy8 hSt hvP hM .nil hPos2).to_tyEqGen_sort hSt.1
  obtain ⟨u', hu'wf, heq', hB2⟩ := ht.hasType_l
  exact ⟨u', hu'wf,
    Nat.le_trans (vLevel_eval_mono hle u') (by rw [← heq' _]; exact hBu),
    v2Part2_isDefEqB_down_val hDown hle hB2⟩
theorem v2Part2_tcOkValPos3_down_trExprCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {e : LkExpr} {e' : VExpr}
    (hDown : SfBudDownClosed bud) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hPos : ∀ us, us.length = lps.length → tcOkValPos3 us →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => us.getD i 0) .empty e e') :
    ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty e e' := by
  intro v hv3
  let us2 : List Nat := (List.range lps.length).map (fun i => max 1 (v i))
  have hlen2 : us2.length = lps.length := by simp [us2]
  have hpos2 : tcOkValPos3 us2 := fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.le_max_left 1 _, Nat.max_le.mpr ⟨by decide, hv3 i⟩⟩
  have hTr2 := hPos us2 hlen2 hpos2
  have hTr1 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
      (fun i => if i < lps.length then v i else 0) .empty e e' :=
    v2Part2_trExprCastB_down_val hDown (fun i => by
      by_cases hi : i < lps.length
      · simp only [hi, ↓reduceIte, us2, List.getD, List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.getD_some]
        exact Nat.le_max_right 1 _
      · simp [hi]) hLkNi hTr2
  have hTyLwf : ∀ {U} {v0 : Nat → Nat} {Γ a b T},
      (∀ A ∈ Γ, A.LevelWF U) →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v0 Γ a b T →
      T.LevelWF U := by
    intro U v0 Γ a b T hΓ h; induction h with
    | bvar hl =>
      have hAux : ∀ {xs : List VExpr} {i : Nat} {A : VExpr},
          (∀ B ∈ xs, B.LevelWF U) → Spec.VLookup xs i A → A.LevelWF U := by
        intro xs i A hxs hl'; induction hl' with
        | zero => exact VExpr.levelWF_liftN (hxs _ List.mem_cons_self)
        | succ _ ih =>
          exact VExpr.levelWF_liftN (ih fun B hB => hxs B (List.mem_cons_of_mem _ hB))
      exact hAux hΓ hl
    | symm _ ih => exact ih hΓ
    | trans _ _ ih1 _ => exact ih1 hΓ
    | sortDF hw1 _ _ _ => exact hw1
    | constDF _ _ _ hw1 _ _ _ => exact VExpr.levelWF_instL _ hw1
    | appDF _ ha ih1 _ =>
      exact VExpr.levelWF_inst (ih1 hΓ).2 (isDefEqCastB_levelWF ha).1
    | lamDF _ hA _ _ ih2 =>
      exact ⟨(isDefEqCastB_levelWF hA).1,
        ih2 (List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩)⟩
    | forallEDF _ _ hA _ ih1 ih2 =>
      exact ⟨ih1 hΓ, ih2 (List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩)⟩
    | defeq _ hAB _ _ _ => exact (isDefEqCastB_levelWF hAB).2
    | beta _ hA _ ha _ ih2 _ =>
      exact VExpr.levelWF_inst
        (ih2 (List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩))
        (isDefEqCastB_levelWF ha).1
    | eta _ _ _ ih1 _ => exact ih1 hΓ
    | proofIrrel _ _ _ _ ih2 _ => exact ih2 hΓ
    | extra _ _ hw _ => exact VExpr.levelWF_instL _ hw
    | defeq_cast _ _ _ ih2 => exact ih2 hΓ
    | ctx_conv _ hA _ _ ih2 =>
      have hA1 := (isDefEqCastB_levelWF hA).1
      refine ih2 fun B hB => ?_
      rcases List.mem_append.mp hB with hPre | hCons
      · exact hΓ B (List.mem_append.mpr (Or.inl hPre))
      · rcases List.mem_cons.mp hCons with rfl | hTl
        · exact hA1
        · exact hΓ B (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hTl)))
    | lam_congr_dom _ _ _ _ ih2 => exact ih2 hΓ
    | proj_coherence_prop h1c => exact False.elim h1c
    | proj_coherence_sort h1c => exact False.elim h1c
    | proj_coherence_eqTy h1c => exact False.elim h1c
  have hEqV : ∀ {U} {v1 v2 : Nat → Nat}, (∀ i < U, v1 i = v2 i) →
      ∀ {Γ a b T}, (∀ A ∈ Γ, A.LevelWF U) →
        IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v1 Γ a b T →
        IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v2 Γ a b T := by
    intro U v1 v2 heq
    have hL : ∀ l : VLevel, l.WF U → l.eval v1 = l.eval v2 := fun l hw => by
      induction l with
      | zero => rfl
      | succ a ih => simp [VLevel.eval, ih hw]
      | max a b iha ihb => simp [VLevel.eval, iha hw.1, ihb hw.2]
      | imax a b iha ihb => simp [VLevel.eval, iha hw.1, ihb hw.2]
      | param i => exact heq i hw
    have hLs : ∀ ls : List VLevel, (∀ l ∈ ls, l.WF U) →
        ls.map (VLevel.eval v1) = ls.map (VLevel.eval v2) := fun ls hw =>
      List.map_congr_left fun l hl => hL l (hw l hl)
    intro Γ a b T hΓ h; induction h with
    | bvar hl => exact .bvar hl
    | symm _ ih => exact .symm (ih hΓ)
    | trans _ _ ih1 ih2 => exact .trans (ih1 hΓ) (ih2 hΓ)
    | @sortDF _ l1 l2 hw1 hw2 hq hB => exact .sortDF hw1 hw2 hq (hL l1 hw1 ▸ hB)
    | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 hq hok =>
      exact .constDF hc hl1 hl2 hw1 hw2 hq (hLs ls1 hw1 ▸ hok)
    | appDF _ _ ih1 ih2 => exact .appDF (ih1 hΓ) (ih2 hΓ)
    | @lamDF _ _ _ _ _ _ u hBu hA _ ih1 ih2 =>
      have hwu : u.WF U := hTyLwf hΓ hA
      exact .lamDF (hL u hwu ▸ hBu) (ih1 hΓ)
        (ih2 (List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩))
    | @forallEDF _ _ _ _ _ u w hBu hBw hA hB ih1 ih2 =>
      have hwu : u.WF U := hTyLwf hΓ hA
      have hΓ' := List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩
      have hww : w.WF U := hTyLwf hΓ' hB
      exact .forallEDF (hL u hwu ▸ hBu) (hL w hww ▸ hBw) (ih1 hΓ) (ih2 hΓ')
    | @defeq _ _ _ _ _ u hBu hAB _ ih1 ih2 =>
      have hwu : u.WF U := hTyLwf hΓ hAB
      exact .defeq (hL u hwu ▸ hBu) (ih1 hΓ) (ih2 hΓ)
    | @beta _ _ _ _ _ u hBu hA _ _ ih1 ih2 ih3 =>
      have hwu : u.WF U := hTyLwf hΓ hA
      exact .beta (hL u hwu ▸ hBu) (ih1 hΓ)
        (ih2 (List.forall_mem_cons.mpr ⟨(isDefEqCastB_levelWF hA).1, hΓ⟩)) (ih3 hΓ)
    | @eta _ _ _ _ u hBu _ hA ih1 ih2 =>
      have hwu : u.WF U := hTyLwf hΓ hA
      exact .eta (hL u hwu ▸ hBu) (ih1 hΓ) (ih2 hΓ)
    | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel (ih1 hΓ) (ih2 hΓ) (ih3 hΓ)
    | @extra _ df ls hdf hl hw hok => exact .extra hdf hl hw (hLs ls hw ▸ hok)
    | defeq_cast _ _ ih1 ih2 => exact .defeq_cast (ih1 hΓ) (ih2 hΓ)
    | @ctx_conv pre0 Γ0 A1 _ _ _ _ u hBu hA _ ih1 ih2 =>
      have hΓ0 : ∀ B ∈ Γ0, B.LevelWF U := fun B hB =>
        hΓ B (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hB)))
      have hwu : u.WF U := hTyLwf hΓ0 hA
      have hA1 := (isDefEqCastB_levelWF hA).1
      have hΓ1 : ∀ B ∈ pre0 ++ A1 :: Γ0, B.LevelWF U := fun B hB => by
        rcases List.mem_append.mp hB with hPre | hCons
        · exact hΓ B (List.mem_append.mpr (Or.inl hPre))
        · rcases List.mem_cons.mp hCons with rfl | hTl
          · exact hA1
          · exact hΓ B (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hTl)))
      exact .ctx_conv (hL u hwu ▸ hBu) (ih1 hΓ0) (ih2 hΓ1)
    | @lam_congr_dom _ _ _ _ _ u hBu hA _ ih1 ih2 =>
      have hwu : u.WF U := hTyLwf hΓ hA
      exact .lam_congr_dom (hL u hwu ▸ hBu) (ih1 hΓ) (ih2 hΓ)
    | proj_coherence_prop h1c => exact False.elim h1c
    | proj_coherence_sort h1c => exact False.elim h1c
    | proj_coherence_eqTy h1c => exact False.elim h1c
  have hL : ∀ l : VLevel, l.WF lps.length →
      l.eval (fun i => if i < lps.length then v i else 0) = l.eval v := fun l hw => by
    induction l with
    | zero => rfl
    | succ a ih => simp [VLevel.eval, ih hw]
    | max a b iha ihb => simp [VLevel.eval, iha hw.1, ihb hw.2]
    | imax a b iha ihb => simp [VLevel.eval, iha hw.1, ihb hw.2]
    | param i => have hi : i < lps.length := hw; dsimp only [VLevel.eval]; rw [ite_eq_left hi]
  have hPushLamB : ∀ {Δ : VLCtx} {ty' : VExpr},
      (∀ i e0, Δ.lookupBVar i = some e0 → e0.LevelWF lps.length) →
      ∀ i e0, (Δ.pushLam none ty').lookupBVar i = some e0 → e0.LevelWF lps.length := by
    intro Δ ty' hB i e0 h
    cases i with
    | zero =>
      simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h
      subst h; trivial
    | succ j =>
      simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at h
      cases h0 : vLCtxLookupBVar Δ.entries j with
      | none => rw [h0] at h; cases h
      | some e1 =>
        rw [h0] at h; injection h with hEq; subst hEq
        exact VExpr.levelWF_liftN (hB j e1 h0)
  have hPushLamF : ∀ {Δ : VLCtx} {ty' : VExpr},
      (∀ id e0, Δ.lookupFVar id = some e0 → e0.LevelWF lps.length) →
      ∀ id e0, (Δ.pushLam none ty').lookupFVar id = some e0 → e0.LevelWF lps.length := by
    intro Δ ty' hF id e0 h
    simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at h
    cases h0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [h0] at h; cases h
    | some e1 =>
      rw [h0] at h; injection h with hEq; subst hEq
      exact VExpr.levelWF_liftN (hF id e1 h0)
  have hPushLetB : ∀ {Δ : VLCtx} {ty' val' : VExpr},
      (∀ i e0, Δ.lookupBVar i = some e0 → e0.LevelWF lps.length) →
      val'.LevelWF lps.length →
      ∀ i e0, (Δ.pushLet none ty' val').lookupBVar i = some e0 → e0.LevelWF lps.length := by
    intro Δ ty' val' hB hvalW i e0 h
    cases i with
    | zero =>
      simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h
      subst h; exact hvalW
    | succ j =>
      simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar] at h; exact hB j e0 h
  have hPushLetF : ∀ {Δ : VLCtx} {ty' val' : VExpr},
      (∀ id e0, Δ.lookupFVar id = some e0 → e0.LevelWF lps.length) →
      ∀ id e0, (Δ.pushLet none ty' val').lookupFVar id = some e0 → e0.LevelWF lps.length := by
    intro Δ ty' val' hF id e0 h
    simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at h; exact hF id e0 h
  have hTrLwf : ∀ {Δ : VLCtx} {x x'},
      (∀ i e0, Δ.lookupBVar i = some e0 → e0.LevelWF lps.length) →
      (∀ id e0, Δ.lookupFVar id = some e0 → e0.LevelWF lps.length) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => if i < lps.length then v i else 0) Δ x x' →
      x'.LevelWF lps.length := by
    intro Δ x x' hB hF h; induction h with
    | bvar h => exact hB _ _ h
    | fvar h => exact hF _ _ h
    | sort h => exact lkLevelToVLevel_wf h
    | const h => exact (lkLevelsToVLevels_wf h).2
    | app _ _ ih1 ih2 => exact ⟨ih1 hB hF, ih2 hB hF⟩
    | lam _ _ ih1 ih2 => exact ⟨ih1 hB hF, ih2 (hPushLamB hB) (hPushLamF hF)⟩
    | forallE _ _ ih1 ih2 => exact ⟨ih1 hB hF, ih2 (hPushLamB hB) (hPushLamF hF)⟩
    | letE _ _ _ _ _ _ ih1 ih2 ih3 => exact ih3 (hPushLetB hB (ih2 hB hF)) (hPushLetF hF)
    | @lit _ l =>
      cases l with
      | natVal n => exact (trNatLit_wf lps.length 0 n).1
      | strVal bs => exact (trStrLit_wf lps.length 0 bs).1
    | mdata _ ih => exact ih hB hF
    | proj _ _ hpr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hpr
      exact False.elim (hLkNi _ _ hInd)
  have hTrEq : ∀ {Δ x x'},
      (∀ i e0, Δ.lookupBVar i = some e0 → e0.LevelWF lps.length) →
      (∀ id e0, Δ.lookupFVar id = some e0 → e0.LevelWF lps.length) →
      (∀ A ∈ Δ.toVCtx, A.LevelWF lps.length) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => if i < lps.length then v i else 0) Δ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ x x' := by
    intro Δ x x' hB hF hG h; induction h with
    | bvar h => exact .bvar h
    | fvar h => exact .fvar h
    | sort h => exact .sort h
    | const h => exact .const h
    | app _ _ ih1 ih2 => exact .app (ih1 hB hF hG) (ih2 hB hF hG)
    | lam hty _ ih1 ih2 =>
      have htyW := hTrLwf hB hF hty
      exact .lam (ih1 hB hF hG) (ih2 (hPushLamB hB) (hPushLamF hF) fun A hA => by
        simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, List.mem_cons] at hA
        rcases hA with rfl | hTl; · exact htyW
        · exact hG A hTl)
    | forallE hty _ ih1 ih2 =>
      have htyW := hTrLwf hB hF hty
      exact .forallE (ih1 hB hF hG) (ih2 (hPushLamB hB) (hPushLamF hF) fun A hA => by
        simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, List.mem_cons] at hA
        rcases hA with rfl | hTl; · exact htyW
        · exact hG A hTl)
    | @letE _ _ _ _ _ _ _ _ _ u _ hval hBu htyS hvalT _ ih1 ih2 ih3 =>
      have hwu : u.WF lps.length := hTyLwf hG htyS
      have hvalW := hTrLwf hB hF hval
      exact .letE (ih1 hB hF hG) (ih2 hB hF hG) (hL u hwu ▸ hBu)
        (hEqV (fun i hi => by simp [hi]) hG htyS)
        (hEqV (fun i hi => by simp [hi]) hG hvalT)
        (ih3 (hPushLetB hB hvalW) (hPushLetF hF) fun A hA => by
          simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] at hA; exact hG A hA)
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih hB hF hG)
    | proj _ _ hpr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hpr
      exact False.elim (hLkNi _ _ hInd)
  exact hTrEq (fun _ _ h => by simp [VLCtx.empty, VLCtx.lookupBVar, vLCtxLookupBVar] at h)
    (fun _ _ h => by simp [VLCtx.empty, VLCtx.lookupFVar, vLCtxLookupFVar] at h)
    (fun _ h => by simp [VLCtx.empty, VLCtx.toVCtx, vLCtxToVCtx] at h) hTr1
end
/-! ## 2. Private Helpers for `v2ModeVTcInvHLeB` / `v2ModeVTcCacheSoundB` -/
private theorem wa_cell64_upd_disj {roMem m1 m2 mR : Mem 64} {a v1 v2 : BitVec 64}
    (hd : m1.inter roMem = ∅) (hm1 : (cell64 a v1 ⋆ Eq mR) m1) (hm2 : (cell64 a v2 ⋆ Eq mR) m2) :
    m2.inter roMem = ∅ := by
  obtain ⟨mc1, mr1, rfl, _, hc1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨mc2, mr2, rfl, _, hc2, hr2⟩ := sep_iff.mp hm2
  cases hr1; cases hr2
  apply ExtHashMap.ext_getElem?; intro k
  have h0 := congrArg (·[k]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr] at h0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hkm2 => ?_
    have hkm1 : k ∈ mc1.union mR := by
      rcases ExtHashMap.mem_union_iff.mp hkm2 with hkc | hkr2
      · refine ExtHashMap.mem_union_iff.mpr (Or.inl ?_)
        have h1 : mc1 = (Int.toBytes 8 v1.toInt).At a := hc1.symm
        have h2 : mc2 = (Int.toBytes 8 v2.toInt).At a := hc2.symm
        rw [h2, mem_At_iff, Int.toBytes_length] at hkc
        rw [h1, mem_At_iff, Int.toBytes_length]; exact hkc
      · exact ExtHashMap.mem_union_iff.mpr (Or.inr hkr2)
    rw [ExtHashMap.getElem?_eq_some_getElem hkm1] at h0; cases h0
  · rw [ite_eq_right hkr]
private theorem wa_ed_ver {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hm : ed.mem (H, ext) envRaw m) :
    ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases h0 : ed.es = 0#64
  · rw [ite_eq_left h0] at hm; exact ⟨_, by unfold lkEnvFullMem at hm; fperm hm.2.2⟩
  · rw [ite_eq_right h0] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by unfold lkEnvFullMem at hm; fperm hm.2.2⟩
private theorem wa_tcState_sameMem_eq
    {rt stRaw env1 env2 : BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw env1 td1) (hTc2 : sfSafeTcInv (H2, ext2) stRaw env2 td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt 0#64 env1 ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt 0#64 env2 ⋆ R2) m) :
    env1 = env2 ∧ td1.ngPfx = td2.ngPfx ∧ td1.ngIdx = td2.ngIdx ∧ td1.envVer = td2.envVer ∧
    td1.c0.slots = td2.c0.slots ∧ td1.c1.slots = td2.c1.slots ∧ td1.c2.slots = td2.c2.slots ∧
    td1.c3.slots = td2.c3.slots ∧ td1.c4.slots = td2.c4.slots ∧
    td1.s0.slots = td2.s0.slots ∧ td1.s1.slots = td2.s1.slots := by
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  have hMapEq : ∀ (mp1 mp2 : LkDecodeExprMapData) (off : BitVec 64) (P1 P2 : Mem 64 → Prop),
      sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
      (mp1.mem (H1, ext1) off ⋆ P1) m → (mp2.mem (H2, ext2) off ⋆ P2) m →
      mp1.slots = mp2.slots := by
    intro mp1 mp2 off P1 P2 h1 h2 ha hb
    have hdr : ∀ (H0 : LkHeapMap) (e0 : AllocMap) (mp : LkDecodeExprMapData) (P : Mem 64 → Prop),
        (mp.mem (H0, e0) off ⋆ P) m →
        ∃ P', (lkExprMapMem off mp.es mp.cap mp.len ⋆
          (if mp.es = 0#64 then emp else lkExprMapSlotsMem mp.es mp.slots) ⋆ P') m := by
      intro H0 e0 mp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
      unfold LkDecodeExprMapData.mem at hA; by_cases hes : mp.es = 0#64
      · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
        exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
      · rw [ite_eq_right hes] at hA ⊢; cases htk : mp.tokEs with
        | none => rw [htk] at hA; exact False.elim hA
        | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                    exact ⟨_, by fperm t⟩
    obtain ⟨P1', h1'⟩ := hdr H1 ext1 mp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr H2 ext2 mp2 P2 hb
    unfold lkExprMapMem at h1' h2'
    have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
    have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
    by_cases hes : mp1.es = 0#64
    · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
    · have hes2 : mp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
      rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
      have hLen : mp1.slots.length = mp2.slots.length := by
        rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
      have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
          s1.length = s2.length → (lkExprMapSlotsMem base s1 ⋆ Q1) m →
          (lkExprMapSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 Q1 Q2 hl hx hy; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            unfold lkExprMapSlotsMem at hx hy; rcases a with ⟨a0, a1, a2, a3⟩
            rcases b with ⟨b0, b1, b2, b3⟩; unfold LkExprMapSlot.atPtr at hx hy; dsimp only at hx hy
            have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
            have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
            have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
            have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
            subst e0 e1 e2 e3; exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
      exact aux hLen (by fperm h1') (by fperm h2')
  have hPsetEq : ∀ (sp1 sp2 : LkDecodeExprPsetData) (off : BitVec 64) (P1 P2 : Mem 64 → Prop),
      sfSafeExprPsetInv (H1, ext1) sp1 → sfSafeExprPsetInv (H2, ext2) sp2 →
      (sp1.mem (H1, ext1) off ⋆ P1) m → (sp2.mem (H2, ext2) off ⋆ P2) m →
      sp1.slots = sp2.slots := by
    intro sp1 sp2 off P1 P2 h1 h2 ha hb
    have hdr : ∀ (H0 : LkHeapMap) (e0 : AllocMap) (sp : LkDecodeExprPsetData) (P : Mem 64 → Prop),
        (sp.mem (H0, e0) off ⋆ P) m →
        ∃ P', (lkExprPsetMem off sp.es sp.cap sp.len ⋆
          (if sp.es = 0#64 then emp else lkExprPsetSlotsMem sp.es sp.slots) ⋆ P') m := by
      intro H0 e0 sp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
      unfold LkDecodeExprPsetData.mem at hA; by_cases hes : sp.es = 0#64
      · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
        exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
      · rw [ite_eq_right hes] at hA ⊢; cases htk : sp.tokEs with
        | none => rw [htk] at hA; exact False.elim hA
        | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                    exact ⟨_, by fperm t⟩
    obtain ⟨P1', h1'⟩ := hdr H1 ext1 sp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr H2 ext2 sp2 P2 hb
    unfold lkExprPsetMem at h1' h2'
    have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
    have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
    by_cases hes : sp1.es = 0#64
    · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
    · have hes2 : sp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
      rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
      have hLen : sp1.slots.length = sp2.slots.length := by
        rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
      have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
          s1.length = s2.length → (lkExprPsetSlotsMem base s1 ⋆ Q1) m →
          (lkExprPsetSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 Q1 Q2 hl hx hy; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            unfold lkExprPsetSlotsMem at hx hy; rcases a with ⟨a0, a1, a2, a3, a4⟩
            rcases b with ⟨b0, b1, b2, b3, b4⟩; unfold LkExprPsetSlot.atPtr at hx hy;
            dsimp only at hx hy
            have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
            have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
            have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
            have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
            have e4 := eq64 (a := base + 24#64) (by fperm hx) (by fperm hy)
            subst e0 e1 e2 e3 e4
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
      exact aux hLen (by fperm h1') (by fperm h2')
  unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm1 hm2
  refine ⟨eq64 (a := stRaw + 16#64) (by fperm hm1) (by fperm hm2),
    eq64 (a := stRaw + 24#64) (by fperm hm1) (by fperm hm2),
    eq64 (a := stRaw + 24#64 + 8#64) (by fperm hm1) (by fperm hm2),
    eq64 (a := stRaw + 208#64) (by fperm hm1) (by fperm hm2),
    hMapEq _ _ _ _ _ hTc1.2.2.2.1 hTc2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq _ _ _ _ _ hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq _ _ _ _ _ hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq _ _ _ _ _ hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq _ _ _ _ _ hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq _ _ _ _ _ hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq _ _ _ _ _ hTc1.2.2.2.2.2.2.2.2.2 hTc2.2.2.2.2.2.2.2.2.2 (by fperm hm1) (by fperm hm2)⟩
private theorem wa_exprMap_bag_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < UnivArenaTotalSafetyWpBase.bagOfExprMapSlots ss s.key ∧
    0 < UnivArenaTotalSafetyWpBase.bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold UnivArenaTotalSafetyWpBase.bagOfExprMapSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#32
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩
private theorem wa_exprPset_bag_pos {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hs : s ∈ ss) (hst : s.st = 1#64) :
    0 < UnivArenaTotalSafetyWpBase.bagOfExprPsetSlots ss s.a ∧
    0 < UnivArenaTotalSafetyWpBase.bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold UnivArenaTotalSafetyWpBase.bagOfExprPsetSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#64
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩
private theorem wa_sameMem_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := UnivV2SoundStepLeafCloseDet.lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := UnivV2SoundStepLeafCloseDet.lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'; obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := UnivV2SoundStepLeafCloseDet.lkLiveHeapInvCoreAt_split_mObj
    hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := UnivV2SoundStepLeafCloseDet.lkLiveHeapInvCoreAt_split_mObj
    hm2At
  exact UnivV2SoundStepLeafCloseDet.sameMem_name_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2)
    hn1 hn2
private theorem wa_cachesValidB_mono_on {bud env lkenv lps v pfxNm H H' ext stRaw envRaw td}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H')
    (hV : v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H td) :
    v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H' td := by
  have hMapOne : ∀ {mp : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) mp →
      (∀ q, 0 < mp.bag q → 0 < td.bag q) →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp).es, e.state ≠ 0#32 →
        (∀ kE, LiveExprIn H' e.key kE → LiveExprIn H e.key kE) ∧
        (∀ vE, LiveExprIn H' e.val vE → LiveExprIn H e.val vE) ∧
        (∀ vE, LiveExprIn H e.val vE → LiveExprIn H' e.val vE) := by
    intro mp hM hSub e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes : mp.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#32 := ((hM.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hpos := wa_exprMap_bag_pos hs hs1
    have hRk : HeapReach H (rcSupp td.bag) s.key := TwoZoneReach.root (hSub s.key hpos.1)
    have hRv : HeapReach H (rcSupp td.bag) s.val := TwoZoneReach.root (hSub s.val hpos.2)
    have hk0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRk hk0
    have hv0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv0
    exact ⟨fun kE hk' => (liveExprIn_func hwf' hk' hk0') ▸ hk0,
      fun vE hv' => (liveExprIn_func hwf' hv' hv0') ▸ hv0,
      fun vE hv => liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv⟩
  have hPsetOne : ∀ {sp : LkDecodeExprPsetData}, sfSafeExprPsetInv (H, ext) sp →
      (∀ q, 0 < sp.bag q → 0 < td.bag q) →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp).es, e.state ≠ 0#64 →
        (∀ aE, LiveExprIn H' e.a aE → LiveExprIn H e.a aE) ∧
        (∀ bE, LiveExprIn H' e.b bE → LiveExprIn H e.b bE) := by
    intro sp hP hSub e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes : sp.es ≠ 0#64 := fun h0 => by rw [(hP.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#64 := ((hP.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hpos := wa_exprPset_bag_pos hs hs1
    have hRa : HeapReach H (rcSupp td.bag) s.a := TwoZoneReach.root (hSub s.a hpos.1)
    have hRb : HeapReach H (rcSupp td.bag) s.b := TwoZoneReach.root (hSub s.b hpos.2)
    have ha0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRa ha0
    have hb0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRb hb0
    exact ⟨fun aE ha' => (liveExprIn_func hwf' ha' ha0') ▸ ha0,
      fun bE hb' => (liveExprIn_func hwf' hb' hb0') ▸ hb0⟩
  refine v2ModeVTcCachesValidB_transfer (fun e he hst => ?_) (fun e he hst => ?_) hV
  · simp only [lkDecodeTcToSfCaches, List.mem_append] at he
    rcases he with (((h | h) | h) | h) | h
    · exact hMapOne hTc.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · exact hMapOne hTc.2.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · exact hMapOne hTc.2.2.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · exact hMapOne hTc.2.2.2.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · exact hMapOne hTc.2.2.2.2.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
  · simp only [lkDecodeTcToSfCaches, List.mem_append] at he
    rcases he with h | h
    · exact hPsetOne hTc.2.2.2.2.2.2.2.2.1 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · exact hPsetOne hTc.2.2.2.2.2.2.2.2.2 (fun q hq => by
        unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
private theorem wa_sameMem_cachesValidB_transfer
    {rt stRaw env1 env2 : BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hInv1 : LkLiveHeapInv rt H1 m) (hInv2 : LkLiveHeapInv rt H2 m)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw env1 td1) (hTc2 : sfSafeTcInv (H2, ext2) stRaw env2 td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt 0#64 env1 ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt 0#64 env2 ⋆ R2) m)
    {bud env lkenv lps v pfxNm}
    (hPfx1 : LiveNameIn H1 td1.ngPfx pfxNm)
    (hV1 : v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H1 td1) :
    td1.envVer = td2.envVer ∧ LiveNameIn H2 td2.ngPfx pfxNm ∧
    v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H2 td2 := by
  obtain ⟨_, hPfxEq, hIdxEq, hVerEq, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
    wa_tcState_sameMem_eq hTc1 hTc2 hm1 hm2
  obtain ⟨pfx2, _, hPfx2⟩ := hTc2.2.2.1
  have hPfxEqNm : pfxNm = pfx2 :=
    wa_sameMem_name_det hInv1 hInv2 hPfx1 (hPfxEq ▸ hPfx2)
  subst hPfxEqNm
  refine ⟨hVerEq, hPfx2, ?_⟩
  have hMapPair : ∀ {mp1 mp2 : LkDecodeExprMapData}, mp1.slots = mp2.slots →
      sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp2).es, e.state ≠ 0#32 →
        (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
        (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
        (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE) := by
    intro mp1 mp2 hEq hM1 hM2 e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes2 : mp2.es ≠ 0#64 := fun h0 => by rw [(hM2.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#32 := ((hM2.2 hes2).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    have hs1' : s ∈ mp1.slots := hEq.symm ▸ hs
    have hes1 : mp1.es ≠ 0#64 := fun h0 => by rw [(hM1.1 h0).2.2.1] at hs1'; cases hs1'
    obtain ⟨⟨k1, hk1⟩, ⟨v1, hv1⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hs1
    obtain ⟨⟨k2, hk2⟩, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs hs1
    exact ⟨fun kE hkE => (v2Obs_liveHeapInv_expr_det hInv1 hInv2 hk1 hkE) ▸ hk1,
      fun vE hvE => (v2Obs_liveHeapInv_expr_det hInv1 hInv2 hv1 hvE) ▸ hv1,
      fun vE hvE => (v2Obs_liveHeapInv_expr_det hInv1 hInv2 hvE hv2) ▸ hv2⟩
  have hPsetPair : ∀ {sp1 sp2 : LkDecodeExprPsetData}, sp1.slots = sp2.slots →
      sfSafeExprPsetInv (H1, ext1) sp1 → sfSafeExprPsetInv (H2, ext2) sp2 →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp2).es, e.state ≠ 0#64 →
        (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
        (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE) := by
    intro sp1 sp2 hEq hP1 hP2 e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes2 : sp2.es ≠ 0#64 := fun h0 => by rw [(hP2.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#64 := ((hP2.2 hes2).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    have hs1' : s ∈ sp1.slots := hEq.symm ▸ hs
    have hes1 : sp1.es ≠ 0#64 := fun h0 => by rw [(hP1.1 h0).2.2.1] at hs1'; cases hs1'
    obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := (hP1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hs1
    exact ⟨fun aE haE => (v2Obs_liveHeapInv_expr_det hInv1 hInv2 ha1 haE) ▸ ha1,
      fun bE hbE => (v2Obs_liveHeapInv_expr_det hInv1 hInv2 hb1 hbE) ▸ hb1⟩
  have hV1' : v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H1 td2 := by
    unfold v2ModeVTcCachesValidB at hV1 ⊢
    dsimp only [lkDecodeTcToSfCaches, UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap,
      UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset] at hV1 ⊢
    rw [← hIdxEq, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1]; exact hV1
  refine v2ModeVTcCachesValidB_transfer (fun e he hst => ?_) (fun e he hst => ?_) hV1'
  · simp only [lkDecodeTcToSfCaches, List.mem_append] at he
    rcases he with (((h | h) | h) | h) | h
    · exact hMapPair hc0 hTc1.2.2.2.1 hTc2.2.2.2.1 e h hst
    · exact hMapPair hc1 hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 e h hst
    · exact hMapPair hc2 hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 e h hst
    · exact hMapPair hc3 hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 e h hst
    · exact hMapPair hc4 hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 e h hst
  · simp only [lkDecodeTcToSfCaches, List.mem_append] at he
    rcases he with h | h
    · exact hPsetPair hs0 hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1 e h hst
    · exact hPsetPair hs1 hTc1.2.2.2.2.2.2.2.2.2 hTc2.2.2.2.2.2.2.2.2.2 e h hst
private theorem wa_clearCaches_empty_bufs {rt stRaw envRaw : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {td : LkDecodeTcStateData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hInv : v2HeapInv H (bagAdd td.bag R))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
      v2TcCacheBufs td' = v2TcCacheBufs td →
      sfSafeTcInv (H', ext) stRaw envRaw td' → v2ModeVTcCacheEmpty td' →
      v2HeapInv H' (bagAdd td'.bag R) →
      LkExtFramed ext (td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) m' → Q () m') :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hTc with ⟨hstNe, hngNe, ⟨pfxNm, _, hng⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hBagSp : bagAdd td.bag R =
      bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) R))))))) := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd; omega
  rw [hBagSp] at hInv
  have hMapMemEq : ∀ (d : LkDecodeExprMapData) (HA HB : LkHeapMap) (mp : BitVec 64),
      d.mem (HA, ext) mp = d.mem (HB, ext) mp := fun _ _ _ _ => by
    funext mx; simp only [LkDecodeExprMapData.mem, lkDecodeModel, lkDecodeRawLive]
  have hPsetMemEq : ∀ (d : LkDecodeExprPsetData) (HA HB : LkHeapMap) (sp : BitVec 64),
      d.mem (HA, ext) sp = d.mem (HB, ext) sp := fun _ _ _ _ => by
    funext mx; simp only [LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  have hMapMono : ∀ {HA HB : LkHeapMap} {R1 : Bag} {d : LkDecodeExprMapData},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprMapInv (HA, ext) d → sfSafeExprMapInv (HB, ext) d := fun hSub hle hM =>
    UnivDeclStepTotalSafeBase.sfSafeExprMapInv_preserve (KeepRaw := fun _ => False) hM
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hPsetMono : ∀ {HA HB : LkHeapMap} {R1 : Bag} {d : LkDecodeExprPsetData},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprPsetInv (HA, ext) d → sfSafeExprPsetInv (HB, ext) d := fun hSub hle hP =>
    UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_preserve (KeepRaw := fun _ => False) hP
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hMapClrAny : ∀ {HA HB : LkHeapMap} {d : LkDecodeExprMapData},
      (∀ s ∈ d.slots, s.st ≠ 1#32) → sfSafeExprMapInv (HA, ext) d →
      sfSafeExprMapInv (HB, ext) d := fun h0 h =>
    ⟨h.1, fun hes => let ⟨a, b, c, d1, e, f, g, h1, i, j, _⟩ := h.2 hes
      ⟨a, b, c, d1, e, f, g, h1, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hPsetClrAny : ∀ {HA HB : LkHeapMap} {d : LkDecodeExprPsetData},
      (∀ s ∈ d.slots, s.st ≠ 1#64) → sfSafeExprPsetInv (HA, ext) d →
      sfSafeExprPsetInv (HB, ext) d := fun h0 h =>
    ⟨h.1, fun hes => let ⟨a, b, c, d1, e, f, g, h1, i, j, _⟩ := h.2 hes
      ⟨a, b, c, d1, e, f, g, h1, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hMapEmptyOf : ∀ (d : LkDecodeExprMapData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s), s.st ≠ 1#32 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#32) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hPsetEmptyOf : ∀ (d : LkDecodeExprPsetData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s), s.st ≠ 1#64 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#64) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hNg : ∀ {HA HB : LkHeapMap} {R1 : Bag}, 0 < R1 td.ngPfx →
      LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      LiveNameIn HA td.ngPfx pfxNm → LiveNameIn HB td.ngPfx pfxNm := fun hpos hle h =>
    liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos) h
  let clrM (d : LkDecodeExprMapData) : LkDecodeExprMapData :=
    { d with len := 0#64, slots := d.slots.map fun s => if s.st = 1#32 then .empty else s }
  let clrP (d : LkDecodeExprPsetData) : LkDecodeExprPsetData :=
    { d with len := 0#64, slots := d.slots.map fun s => if s.st = 1#64 then .empty else s }
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let Fhdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆ F
  refine v2_exprMap_clear_step
    (F := td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc0 hInv
    (fun q c hqc mx hmx => hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [Fhdr] at hmx; fperm hmx))
    (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fhdr]; fperm hm)
    fun H1 m1 hle1 _ ⟨hc0', hb0', hInv1, hFr1, hm1⟩ => ?_
  have hc1_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc1
  have hc2_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc2
  have hc3_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc3
  have hc4_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hs1
  have hng_1 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle1 hng
  simp only [hMapMemEq _ H H1, hPsetMemEq _ H H1] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H1, ext) (stRaw + 40#64) ⋆ td.c2.mem (H1, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H1, ext) (stRaw + 112#64) ⋆ td.c4.mem (H1, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H1, ext) (stRaw + 160#64) ⋆ td.s1.mem (H1, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc1_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm1) fun H2 m2 hle2 _ ⟨hc1', hb1', hInv2, hFr2, hm2⟩ => ?_
  have hc2_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc2_1
  have hc3_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc3_1
  have hc4_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc4_1
  have hs0_2 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hng_2 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle2 hng_1
  simp only [hMapMemEq _ H1 H2, hPsetMemEq _ H1 H2] at hFr2 hm2
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H2, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H2, ext) (stRaw + 64#64) ⋆
      td.c3.mem (H2, ext) (stRaw + 112#64) ⋆ td.c4.mem (H2, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H2, ext) (stRaw + 160#64) ⋆ td.s1.mem (H2, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc2_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm2) fun H3 m3 hle3 _ ⟨hc2', hb2', hInv3, hFr3, hm3⟩ => ?_
  have hc3_3 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hc3_2
  have hc4_3 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hc4_2
  have hs0_3 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hs0_2
  have hs1_3 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hng_3 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle3 hng_2
  simp only [hMapMemEq _ H2 H3, hPsetMemEq _ H2 H3] at hFr3 hm3
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H3, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H3, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H3, ext) (stRaw + 88#64) ⋆ td.c4.mem (H3, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H3, ext) (stRaw + 160#64) ⋆ td.s1.mem (H3, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc3_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm3) fun H4 m4 hle4 _ ⟨hc3', hb3', hInv4, hFr4, hm4⟩ => ?_
  have hc4_4 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hc4_3
  have hs0_4 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hs0_3
  have hs1_4 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hs1_3
  have hng_4 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle4 hng_3
  simp only [hMapMemEq _ H3 H4, hPsetMemEq _ H3 H4] at hFr4 hm4
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H4, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H4, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H4, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H4, ext) (stRaw + 112#64) ⋆
      td.s0.mem (H4, ext) (stRaw + 160#64) ⋆ td.s1.mem (H4, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc4_4 hInv4
    (fun q c hqc mx hmx => hFr4 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm4) fun H5 m5 hle5 _ ⟨hc4', hb4', hInv5, hFr5, hm5⟩ => ?_
  have hs0_5 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle5 hs0_4
  have hs1_5 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle5 hs1_4
  have hng_5 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle5 hng_4
  simp only [hMapMemEq _ H4 H5, hPsetMemEq _ H4 H5] at hFr5 hm5
  refine v2_exprPset_clear_step
    (F := (clrM td.c0).mem (H5, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H5, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H5, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H5, ext) (stRaw + 112#64) ⋆
      (clrM td.c4).mem (H5, ext) (stRaw + 136#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆ Fhdr)
    hs0_5 hInv5
    (fun q c hqc mx hmx => hFr5 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm5) fun H6 m6 hle6 _ ⟨hs0', hsb0', hInv6, hFr6, hm6⟩ => ?_
  have hs1_6 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle6 hs1_5
  have hng_6 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle6 hng_5
  simp only [hMapMemEq _ H5 H6, hPsetMemEq _ H5 H6] at hFr6 hm6
  refine v2_exprPset_clear_step
    (F := (clrM td.c0).mem (H6, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H6, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H6, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H6, ext) (stRaw + 112#64) ⋆
      (clrM td.c4).mem (H6, ext) (stRaw + 136#64) ⋆ (clrP td.s0).mem (H6, ext) (stRaw + 160#64) ⋆
      Fhdr)
    hs1_6 hInv6
    (fun q c hqc mx hmx => hFr6 q c hqc mx (by dsimp only [clrP] at hmx; fperm hmx))
    (by dsimp only [clrP]; fperm hm6) fun H7 m7 hle7 _ ⟨hs1', hsb1', hInv7, hFr7, hm7⟩ => ?_
  have hng_7 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle7 hng_6
  simp only [hMapMemEq _ H6 H7, hPsetMemEq _ H6 H7] at hFr7 hm7
  let td' : LkDecodeTcStateData :=
    { td with c0 := clrM td.c0, c1 := clrM td.c1, c2 := clrM td.c2, c3 := clrM td.c3,
              c4 := clrM td.c4, s0 := clrP td.s0, s1 := clrP td.s1 }
  have hEmp' : v2ModeVTcCacheEmpty td' :=
    ⟨hMapEmptyOf td.c0, hMapEmptyOf td.c1, hMapEmptyOf td.c2, hMapEmptyOf td.c3, hMapEmptyOf td.c4,
     hPsetEmptyOf td.s0, hPsetEmptyOf td.s1⟩
  have hTc' : sfSafeTcInv (H7, ext) stRaw envRaw td' :=
    ⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng_7⟩, hMapClrAny hEmp'.1 hc0', hMapClrAny hEmp'.2.1 hc1',
     hMapClrAny hEmp'.2.2.1 hc2', hMapClrAny hEmp'.2.2.2.1 hc3', hMapClrAny hEmp'.2.2.2.2.1 hc4',
     hPsetClrAny hEmp'.2.2.2.2.2.1 hs0', hPsetClrAny hEmp'.2.2.2.2.2.2 hs1'⟩
  have hTd'Bag : td'.bag = bagSingle td.ngPfx := by
    unfold LkDecodeTcStateData.bag; dsimp only [td', clrM, clrP]
    rw [hb0', hb1', hb2', hb3', hb4', hsb0', hsb1']; funext q; simp [bagAdd, bagEmpty]
  have hle07 : LkHeapLeOn (HeapReach H (rcSupp R)) H H7 := by
    have w : ∀ {HA HB : LkHeapMap} {R1 : Bag}, (∀ q, 0 < R q → 0 < R1 q) →
        LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
        LkHeapLeOn (HeapReach HA (rcSupp R)) HA HB :=
      fun hsub hle => hle.anti fun _ => heapReach_mono_roots hsub
    exact lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
      (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle1)
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle2))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle3))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle4))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle5))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle6))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle7)
  exact hQ H7 td' m7 hle07 rfl rfl rfl hTc' hEmp' (hTd'Bag ▸ hInv7)
    (fun q c hqc mx hmx => hFr7 q c hqc mx
      (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td', Fhdr] at hmx ⊢; fperm hmx))
    (by unfold LkDecodeTcStateData.mem; dsimp only [td', Fhdr] at hm7 ⊢; fperm hm7)
private theorem wa_run_split {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m) :
    ∃ mH, HookInv (H, ext) hBag mH ∧ ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧
      opsRaw + 48#64 ≠ 0#64 ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))) ∧
      v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
        (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m := by
  rcases hRun with ⟨_, hCtxNe, _, hOps48, hEnv, hTc, hV2, mH, hHk, hSp, hm⟩
  have hSplit : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) := by
    intro q c hq
    rcases hSp q c hq with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBuf))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (Eq mH ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 fun _ he => he ▸ hInH))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (cell64 q stRaw ⋆ R) mx :=
          ⟨_, by unfold lkSfCtxMem at hmx; fperm hmx⟩
        exact sep_mem_of_left h0 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (cell64 q pChk ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (F_out ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 hInF))))
  exact ⟨mH, hHk, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2, hSplit,
    by unfold lkAddDeclTcOpsMem at hm; fperm hm⟩
/-! ## 3. `v2ModeVTcInvHLeB` Lifecycle Bridges (`allocTc`, `freeTc`, `transfer_run_caches`) -/
private theorem wa_freeTc_step_presB {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r_out : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H_tc : LkHeapMap} {m2 : Mem 64} {Q : Mem 64 → Prop}
    (htc0 : tc ≠ 0#64) (houtNe : opsRaw + 48#64 ≠ 0#64)
    (hInv : v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
      lkenv lps v false R_keep F_out0 H_tc r_out m2)
    (errFn : BitVec 32 → BitVec 32)
    (hQ : ∀ (H_end : LkHeapMap) (ext0 : AllocMap) (td : LkDecodeTcStateData)
        (ed : LkDecodeEnvData) (m4 : Mem 64),
      LkLiveHeapInv rt H_end m4 →
      (r_out ≠ 0#64 → ∀ rE, LiveExprIn H_tc r_out rE → LiveExprIn H_end r_out rE) →
      sfSafeTcInv (H_end, ext0) stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw ed.ver →
      (∃ pfxNm, LiveNameIn H_end td.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H_end td) →
      (∃ R1, (td.mem (H_end, ext0) stRaw rt 0#64 envRaw ⋆ R1) m4) →
      (∃ R2, (cell64 (envRaw + 40#64) ed.ver ⋆ R2) m4) →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt ed H_end ext0 m4 →
      Q m4) :
    ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
      sfWriteOptU32 (opsRaw + 48#64) (errFn te) m2 fun m3 =>
        TypeChecker.EngineWpState.lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec)
          (tc, ()) (fun () m4 => Q m4) m3 := by
  rcases hInv with ⟨fl, d1, d2, dn, er, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfit, hextNone, _, _, _, hTc, hVer, ⟨pfxNm, hPfx, hCVal⟩, _, _, _, _, _, _,
    hMv, hMvC, _, _, hV2, hSplit, hm2⟩
  have hFr : LkExtFramed ext0 (td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H_tc, ext0) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) := by
    have h0 := v2ExtFramed_of_split (H := H_tc) (rt := rt) (pool := 0#64) hSplit
    intro q c hq mx hmx; exact h0 q c hq mx (by fperm hmx)
  let errOut := errFn te
  refine ⟨te, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
  dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
  refine ⟨err0, _, by fperm hm2, fun m3 hm3 => ?_⟩
  let F_rest : Mem 64 → Prop :=
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
    (ed.mem (H_tc, ext0) envRaw ⋆ Eq mH0 ⋆
     cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
     cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
     cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)
  have hFrW : LkExtFramed ext0 (td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest) := by
    have h1 := v2_extFramed_cell32_upd (a := opsRaw + 48#64) (v1 := err0) (v2 := errOut)
      (F := td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ F_rest)
      (fun q c hqc mx hmx => hFr q c hqc mx (by dsimp only [F_rest] at hmx; fperm hmx))
    exact fun q c hqc mx hmx => h1 q c hqc mx (by fperm hmx)
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htc0]
  refine ⟨stRaw, rt, _, by unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3; fperm hm3, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
  refine ⟨stRaw, rt, te, pad, d1, d2, dn, _,
    by unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3; fperm hm3, fun m3a hm3a => ?_⟩
  let F_tcClr : Mem 64 → Prop :=
    lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 er 0#64 0#64 64#64 fl 0#32 pad 0#64 0#64 0#64
      (blk + 400#64) 134217728#64 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
    td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest
  have hm3a' : (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m3a :=
    by dsimp only [F_tcClr, F_rest]; unfold lkTypeCheckerMem LkDecodeTcStateData.mem; fperm hm3a
  have hFr1 : LkExtFramed (ext0.insert tc tcCap) F_tcClr := by
    intro q c hqc mx hmx
    by_cases hqt : q = tc
    · subst hqt
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        (lkTypeCheckerMem q stRaw 1#64 0#64 0#64 1#32 er 0#64 0#64 64#64 fl 0#32 pad 0#64 0#64
          0#64 (blk + 400#64) 134217728#64 ⋆ _) mx)
        fun _ hTcM => region_mem_base (by decide) (sfV2AdBridge_tcMem_to_region120 hTcM)
    · rw [AllocMap.insert_ne _ hqt] at hqc
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        ((td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆
          F_rest) ⋆ _) mx) fun _ hR => hFrW q c hqc _ hR
  have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
      (K0 : Mem 64 → Prop),
      LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m0 →
      (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 → LkAlgHeapInvLe 0 H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m1 → K0 m1) →
      (if x ≠ 0#64 then TypeChecker.EngineWpState.lkCps
        UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 hSt0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
        funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
      exact UnivMpzBoundLePin.lkAlgLe_dec hFr1 (hEqR ▸ hSt0) hm0 fun _ H1 m1 hle _ hSt1 hm1 =>
        hk0 H1 m1 hle hSt1 hm1
    · rw [ite_eq_right hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
        funext p; simp [hx]
      exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (hEqR ▸ hSt0) hm0
  let R_base : BitVec 64 → Nat := bagAdd (v2BagOfOptPtr r_out) (bagAdd td.bag (bagAdd hBag0 R_keep))
  have hAlg0 : LkAlgHeapInvLe 0 H_tc (fun p =>
      ((R_base p + (if dn ≠ 0#64 ∧ p = dn then 1 else 0)) +
        (if d2 ≠ 0#64 ∧ p = d2 then 1 else 0)) +
      (if d1 ≠ 0#64 ∧ p = d1 then 1 else 0)) := by
    refine (v2HeapInv_weaken (fun p => ?_) hV2).1
    dsimp only [R_base, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty]
    have hOpt : ∀ (x : BitVec 64), (if x ≠ 0#64 ∧ p = x then 1 else 0) =
        (if x = 0#64 then bagEmpty else bagSingle x) p := fun x => by
      by_cases hx : x = 0#64 <;> by_cases hpx : p = x <;> simp [hx, hpx, bagEmpty, bagSingle]
    rw [hOpt dn, hOpt d2, hOpt d1]; omega
  refine hDecOpt d1 H_tc _ m3a _ hAlg0 hm3a' fun H1 m3b hle1 hAlg1 hm3b => ?_
  refine hDecOpt d2 H1 _ m3b _ hAlg1 hm3b fun H2 m3c hle2 hAlg2 hm3c => ?_
  refine hDecOpt dn H2 R_base m3c _ hAlg2 hm3c fun H3 m3d hle3 hAlg3 hm3d => ?_
  have hle03 : LkHeapLeOn (HeapReach H_tc (rcSupp R_base)) H_tc H3 :=
    lkHeapLeOn_reach_trans
      (lkHeapLeOn_reach_trans
        (hle1.anti fun _ hr => heapReach_mono_root
          (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) _ hr)
        (hle2.anti fun _ hr => heapReach_mono_root
          (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) _ hr))
      hle3
  refine ⟨stRaw, rt, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3d
       fperm hm3d, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
  refine ⟨1#64, 0#64, 0#64, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d,
    fun m3e hm3e => ?_⟩
  refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨0#64, blk + 400#64, _, by fperm hm3e, fun m3f hm3f => ?_⟩
  have hReg120 : (region tc 120 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest) m3f := by
    have hTcM : (lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 er 0#64 0#64 64#64 fl 0#32 pad
        0#64 0#64 0#64 0#64 134217728#64 ⋆
        (region (tc + 120#64) (tcCap - 120) ⋆
         LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
         cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest)) m3f := by
      unfold lkTypeCheckerMem; fperm hm3f
    have h1 := sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) hTcM; fperm h1
  have hRegCap :=
    dl_reg_join (a := tc) (n1 := 120) (n2 := tcCap - 120) (by omega) (by fperm hReg120)
  rw [show 120 + (tcCap - 120) = tcCap by omega] at hRegCap
  have hEraseEq : (ext0.insert tc tcCap).erase tc = ext0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqt : q = tc; · subst hqt; simp [hextNone]
    · simp [hqt]
  refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext0 tc tcCap)
    (by rw [hEraseEq]; exact hFrW) (by fperm hRegCap) fun m4 hm4 => ?_
  rw [hEraseEq] at hm4
  have hInv4 : LkLiveHeapInv rt H3 m4 := lkTwoZoneExt_to_liveHeapInv hm4 hAlg3.2.2.2.2.2.1
  have hleTd : LkHeapLeOn (HeapReach H_tc (rcSupp td.bag)) H_tc H3 :=
    hle03.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_base, bagAdd] at hq ⊢; omega) _ hr
  have hTc3 : sfSafeTcInv (H3, ext0) stRaw envRaw td :=
    (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleTd hTc).1
  have hPfx3 : LiveNameIn H3 td.ngPfx pfxNm := liveNameIn_mono_on hleTd (heapClosed_reach _ _)
    (TwoZoneReach.root (by unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp; omega))
    hPfx
  have hCVal3 := wa_cachesValidB_mono_on hTc.1 hAlg3.1 hleTd hCVal
  have hTdMemEq : td.mem (H_tc, ext0) stRaw rt 0#64 envRaw =
      td.mem (H3, ext0) stRaw rt 0#64 envRaw := by
    funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
      LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  have hmEd4 : ∃ R_ed, (ed.mem (H_tc, ext0) envRaw ⋆ R_ed) m4 :=
    ⟨_, by dsimp only [F_rest] at hm4; fperm hm4⟩
  obtain ⟨R_ed, hmEd4⟩ := hmEd4
  obtain ⟨mE, mR, huE, hdE, hE, _⟩ := sep_iff.mp hmEd4
  obtain ⟨Rv, hRv⟩ := wa_ed_ver hE
  have hVerCell : ∃ R2, (cell64 (envRaw + 40#64) ed.ver ⋆ R2) m4 :=
    ⟨Rv ⋆ Eq mR, by have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hRv, rfl⟩; fperm t⟩
  have hleHb : LkHeapLeOn (HeapReach H_tc (rcSupp hBag0)) H_tc H3 :=
    hle03.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_base, bagAdd] at hq ⊢; omega) _ hr
  have hMvC3 : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt ed
      H3 ext0 m4 := by
    obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
      ext_out0, mOut0, _, _, _, _, _, _, _, hBlk0⟩ := hMv
    rcases hBlk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv0, mvTc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, hMvTc0, hmH0⟩
    obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hmH1, hS1⟩ := hMvC
    obtain ⟨hEnvEq, hPfxEq, hIdxEq, hVerEq, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
      wa_tcState_sameMem_eq hTc1 hMvTc0.1 hmH1 (by fperm hmH0)
    have hleMv : LkHeapLeOn (HeapReach H_tc (rcSupp mvTc0.bag)) H_tc H3 :=
      hleHb.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hMvTc3 : sfSafeTcInv (H3, ext0) blk mvEnv0 mvTc0 :=
      (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc0).1
    have hMemEq : mvTc0.mem (H_tc, ext0) blk rt 0#64 mvEnv0 =
        mvTc0.mem (H3, ext0) blk rt 0#64 mvEnv0 := by
      funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
        LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
    have hm4Mv : ∃ Rmv4, (mvTc0.mem (H3, ext0) blk rt 0#64 mvEnv0 ⋆ Rmv4) m4 := by
      have h0 := sep_mono (P := Eq mH0) (fun _ he => he ▸ hmH0)
        (by dsimp only [F_rest] at hm4; fperm hm4 : (Eq mH0 ⋆ _) m4)
      exact ⟨_, by rw [← hMemEq]; fperm h0⟩
    obtain ⟨Rmv4, hm4Mv⟩ := hm4Mv
    refine ⟨mvEnv0, mvTc0, Rmv4, hMvTc3, hm4Mv, ?_⟩
    rcases hS1 with hNe | hSt | ⟨hVeq, mvPfx, hPfx, hVal⟩
    · exact Or.inl (hEnvEq ▸ hNe)
    · right; left
      rcases hSt with hE | ⟨v0, hv0, hEq⟩
      · exact Or.inl ⟨hc0 ▸ hE.1, hc1 ▸ hE.2.1, hc2 ▸ hE.2.2.1, hc3 ▸ hE.2.2.2.1,
          hc4 ▸ hE.2.2.2.2.1, hs0 ▸ hE.2.2.2.2.2.1, hs1 ▸ hE.2.2.2.2.2.2⟩
      · exact Or.inr ⟨v0, hv0, hVerEq.symm.trans hEq⟩
    · right; right
      have hPfx' : LiveNameIn H3 mvTc0.ngPfx mvPfx := liveNameIn_mono_on hleMv (heapClosed_reach _
        _)
        (TwoZoneReach.root (by
          unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega))
        (hPfxEq ▸ hPfx)
      have hVal0 : v2ModeVTcCachesValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v mvPfx H_tc
          mvTc0 := by
        unfold v2ModeVTcCachesValid v2ModeVTcWhnfMapValid at hVal ⊢
        rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1, ← hIdxEq]; exact hVal
      exact ⟨hVerEq.symm.trans hVeq, mvPfx, hPfx',
        tc_cachesValid_mono_on hMvTc0.1 hAlg3.1 hleMv hVal0⟩
  exact hQ H3 ext0 td ed m4 hInv4
    (fun hr0 rE hrL => liveExprIn_mono_on hle03 (heapClosed_reach _ _)
      (TwoZoneReach.root (by
        dsimp only [rcSupp, R_base, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle, ↓reduceIte]; omega)) hrL)
    hTc3 hVer ⟨pfxNm, hPfx3, hCVal3⟩ ⟨_, by rw [← hTdMemEq]; fperm hm4⟩ hVerCell hMvC3
private theorem wa_transfer_run_cachesB {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {H' H_end : LkHeapMap} {ext' ext_end : AllocMap} {ex' hBag' : Bag}
    {ed' ed_end : LkDecodeEnvData} {td' td_end : LkDecodeTcStateData}
    {le errOut : BitVec 32} {m' : Mem 64}
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hRun' : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H' ext' ex' hBag' ed' td' le errOut m')
    (hInvEnd : LkLiveHeapInv rt H_end m')
    (hTcEnd : sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end)
    (hVerEnd : td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver)
    (hValEnd : ∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
      v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H_end td_end)
    (hmTdEnd : ∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m')
    (hmVerEnd : ∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m')
    (hMvEnd : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed_end H_end ext_end m') :
    td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
    v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed' H' td' ∧
    v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt ed' H' ext' m' := by
  have hInv' := gfNi_run_liveHeapInv hRun'
  have hEdVerEq : ed_end.ver = ed'.ver := by
    obtain ⟨R2, hR2⟩ := hmVerEnd
    have hEdM' : ∃ R_ed, (ed'.mem (H', ext') envRaw ⋆ R_ed) m' := by
      rcases hRun' with ⟨_, _, _, _, _, _, _, _, _, _, hm'⟩; exact ⟨_, by fperm hm'⟩
    obtain ⟨R_ed, hEdM'⟩ := hEdM'
    obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEdM'
    obtain ⟨Rv, hRv⟩ := wa_ed_ver hE
    exact Option.some.inj ((loadVal_cell64 hR2).symm.trans
      (loadVal_cell64 (by have t := sep_iff.mpr ⟨mE, mR, hu, hd, hRv, rfl⟩; fperm t :
        (cell64 (envRaw + 40#64) ed'.ver ⋆ _) m')))
  obtain ⟨R1, hR1⟩ := hmTdEnd
  have hmTd' : ∃ Rtd, (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Rtd) m' := by
    rcases hRun' with ⟨_, _, _, _, _, _, _, _, _, _, hm'⟩; exact ⟨_, by fperm hm'⟩
  obtain ⟨Rtd, hmTd'⟩ := hmTd'
  obtain ⟨pfxNm, hPfxEnd, hCValEnd⟩ := hValEnd
  obtain ⟨hTdVerEq, hPfx', hCVal'⟩ :=
    wa_sameMem_cachesValidB_transfer hInvEnd hInv' hTcEnd hRun'.2.2.2.2.2.1.1 hR1 hmTd'
      hPfxEnd hCValEnd
  have hMvEx : ∃ mvEnv' mvTc' Rmv', sfSafeTcInv (H', ext') blk mvEnv' mvTc' ∧
      (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ Rmv') m' := by
    rcases hRun' with ⟨_, _, _, _, _, _, _, mH', hHk', _, hm'⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBlk'⟩ :=
      hHkMv _ _ _ hHk'
    rcases hBlk' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv', mvTc', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hMvTc', hmH'⟩
    have hmH_m : (Eq mH' ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H',
      ext') envRaw ⋆
        td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errOut 0#32 ⋆
          F_out)) m' := by fperm hm'
    have hmM := sep_mono (P := Eq mH') (fun _ he => he ▸ hmH') hmH_m
    exact ⟨mvEnv', mvTc', _, hMvTc'.1, by fperm hmM⟩
  obtain ⟨mvEnv', mvTc', Rmv', hMvTc', hmMv'⟩ := hMvEx
  exact ⟨by rw [← hTdVerEq, hVerEnd, hEdVerEq],
    Or.inr ⟨pfxNm, hPfx', hCVal'⟩,
    tc_sameMem_mvBlkCacheAt_transfer hInvEnd hInv' hEdVerEq hMvTc' hmMv' hMvEnd⟩
private theorem wa_allocTc_enterInvLeB {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q_fail : Mem 64 → Prop} {Q_ok : BitVec 64 → Mem 64 → Prop}
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hDisj : m.inter ro.mem = ∅)
    (hTdCache : v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed H td)
    (hMvCache : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt ed
      H ext m)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hFail : ∀ m2, Q_fail m2)
    (hOk : ∀ (tc : BitVec 64) (H1 : LkHeapMap) (m1 : Mem 64),
      tc ≠ 0#64 → tc + 8#64 ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) H H1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) →
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
        lkenv lps v true (bagAdd ex (bagAdd ed.bag rest)) F_out H1 0#64 m1 →
      Q_ok tc m1) :
    lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
      (ctxRaw, envRaw, 0#64, 1#32, ()) m
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail else Q_ok tc m1)
      (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hEnvAl0 := hRun.2.2.2.2.1
  have hNgBound : td.ngIdx.toNat ≤ 0xFFFFFFFF := hRun.2.2.2.2.2.1.2
  obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hSplit0, hmS⟩ := wa_run_split hRun
  have hMvC0 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext mH := by
    have ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut,
      _, _, _, _, _, _, _, hBlk⟩ := hHkMv _ _ _ hHk
    exact tc_mvBlkCacheAt_to_mH (gfNi_run_liveHeapInv hRun) (by fperm hmS)
      ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut, hBlk⟩
      hMvCache
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  let F_rest := ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold lkSfCtxMem at hmS; fperm hmS, ?_⟩
  rw [ite_eq_right hStNe]
  have hAfter : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      m1.inter ro.mem = ∅ →
      LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 →
      v2AlignTcInv (H1, ext) stRaw envRaw td1 → td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2TcCacheBufs td1 = v2TcCacheBufs td →
      (∃ pfxNm, LiveNameIn H1 td1.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H1 td1) →
      v2HeapInv H1 (bagAdd td1.bag R_keep) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m1 →
      ∃ (rt0 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ R1) m1 ∧
      TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
        (rt0, 120#64, ()) (fun (raw, ()) m2 =>
        if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m2 Q_fail
        else ∃ (hk mrd fl : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (ctxRaw + 8#64) hk ⋆ cell64 (ctxRaw + 16#64) mrd ⋆
           cell64 (ctxRaw + 24#64) fl ⋆ R2) m2 ∧
          TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
            (raw, stRaw, 1#32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fl, hk, ())
            (fun () m3 =>
              if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m3 Q_fail
              else Q_ok raw m3) m2) m1 := by
    intro H1 td1 m1 hd1 hle1 hTc1 hVer1 hBuf1 hVal1 hV21 hm1
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, hd1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres hd2 => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
      exact ⟨errSlot, _, by fperm hm2, fun m3 _ => hFail m3⟩
    · dsimp only; rw [ite_eq_right htc0]
      have h120 : 120 ≤ tcCap := by simpa using h120le
      have htc8 : tcRaw + 8#64 ≠ 0#64 := fun h => by
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
      have hsp := dl_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
        (by omega) (by omega) (by fperm hm2 : (region tcRaw tcCap ⋆ _) m2)
      refine ⟨blk + 400#64, 64#64, 128#64, _, by unfold lkSfCtxMem at hsp; fperm hsp, hd2, ?_⟩
      rw [show lkSfV2ClampMrd 64#64 = 64#64 by decide,
        show lkSfV2ClampFuel 128#64 = 128#64 by decide]
      dsimp only [TypeChecker.EngineWpState.lkCps, lkTcInitSpec]
      refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hsp; fperm hsp, fun m3 hm3 hd3 => ?_⟩
      rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
        ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
      rw [ite_eq_right htc0]
      have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td1
          (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
           cell (t := i32) (opsRaw + 48#64) errSlot ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) := by
        intro q c hq; rw [hBuf1]; exact hSplit0 q c hq
      have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
      have hleHb : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
      have hEnvAl1 : v2AlignEnvInv (H1, ext) envRaw ed :=
        UnivV2LoopInvAlignState.v2AlignEnvInv_mono hEnvAl0 hV21.1.1 hleEd
      have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ := UnivV2GfNonIndCloseWalk.gfNi_ed_reflect_mono
        (rest := bagEmpty) hV21.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        (hleEd.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hRef hQi hTl hSnd0 hCmp0
      obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
        ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk0⟩ := hHkMv _ _ _ hHk
      have hBlk1 := UnivV2LoopAlignDriverLoopStepBase.dl_mvBlkMem_mono hleHb (fun _ _ _ h =>
        h) hBlk0
      have hMvC1 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H1 ext mH := by
        rcases hBlk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          mvEnv0, mvTc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, rfl, hMvTc0, hmH00⟩
        obtain ⟨mvEnv1, mvTc1, Rmv1, hTcM1, hmM1, hSM1⟩ := hMvC0
        have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc0.bag)) H H1 :=
          hleHb.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega
        have hInvH : LkLiveHeapInv rt H m := gfNi_run_liveHeapInv hRun
        obtain ⟨_, hHmS⟩ : ∃ R_mH, (Eq mH ⋆ R_mH) m := ⟨_, by fperm hmS⟩
        obtain ⟨hE, hVer, hEmpTr, hValTr⟩ := tc_sameMem_tcState_transfer
          hInvH hInvH hTcM1 hMvTc0.1
          (by have h1 := sep_mono (P := Eq mH) (fun _ hx => hx ▸ hmM1) hHmS; fperm h1)
          (by have h1 := sep_mono (P := Eq mH) (fun _ hx => hx ▸ hmH00) hHmS; fperm h1)
        have hMvTc1 : sfSafeTcInv (H1, ext) blk mvEnv0 mvTc0 :=
          (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc0).1
        have hMemEq : mvTc0.mem (H, ext) blk rt 0#64 mvEnv0 =
            mvTc0.mem (H1, ext) blk rt 0#64 mvEnv0 := by
          funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
            LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
        refine ⟨mvEnv0, mvTc0, _, hMvTc1, by rw [← hMemEq]; fperm hmH00, ?_⟩
        rcases hSM1 with hNe | hSt | ⟨hVe, pfx, hpfx, hval⟩
        · exact Or.inl (hE ▸ hNe)
        · exact Or.inr (Or.inl (hSt.imp hEmpTr fun ⟨v0, hv0, heq⟩ => ⟨v0, hv0, hVer ▸ heq⟩))
        · obtain ⟨hpfx2, hval2⟩ := hValTr bud env oc lkenv lps v pfx hpfx hval
          have hPfx1 : LiveNameIn H1 mvTc0.ngPfx pfx := liveNameIn_mono_on hleMv
            (heapClosed_reach _ _) (TwoZoneReach.root (by
              unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle
              simp only [↓reduceIte]; omega)) hpfx2
          exact Or.inr (Or.inr ⟨hVer ▸ hVe, pfx, hPfx1,
            tc_cachesValid_mono_on hMvTc0.1 hV21.1.1 hleMv hval2⟩)
      have hEdEq : ed.mem (H, ext) envRaw = ed.mem (H1, ext) envRaw := by
        funext mx; unfold LkDecodeEnvData.mem; split
        · rfl
        · cases ed.tokEs <;> rfl
      have hInvLe : v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          tcRaw bud env lkenv lps v true (bagAdd ex (bagAdd ed.bag rest)) F_out H1 0#64 m3 :=
        ⟨128#64, 0#64, 0#64, 0#64, 0#32, 0#32, 0#32, le, errSlot, tcCap, ext, td1, ed, hBag, mH,
          h120, hfitTc, hextNone, Nat.le_refl 128, (fun _ => ⟨rfl, rfl, rfl⟩),
          (fun _ => ⟨rfl, rfl, rfl⟩), hTc1, hVer1, hVal1, hEnvAl1, hRef1, hQi1, hTl1, hSnd1,
          hCmp1, ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
            ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk1⟩,
          hMvC1, (fun q => by dsimp only [bagAdd]; omega), hd3,
          v2HeapInv_weaken (fun q => by
              simp only [R_keep, rcAdd1, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty,
                show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
              split <;> omega)
            (UnivV2SimpleIndSafeState.v2HeapInv_add_scalar (s := 1#64) hV21 (Or.inr (by decide))),
          hSplit1, by dsimp only [F_rest] at hm3; rw [hEdEq] at hm3
                      unfold LkDecodeTcStateData.mem; fperm hm3⟩
      have hleUser : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) H H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
      have hfpUser : LiveFootprint H1 (HeapReach H1 (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) :=
        UnivTcDefEqDeltaWpBase.liveFootprint_reach hV21.1.2.1 fun q hq =>
          hV21.1.2.2.2.2.2.2.2 q (by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
      exact hOk tcRaw H1 m3 htc0 htc8 hOps48 hleUser hfpUser hInvLe
  obtain ⟨Rv, hRv⟩ := sep_ex_l.mp (sep_mono (P := F_rest)
    (P' := fun mx => ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mx) (fun mx hF => by
    obtain ⟨mE, mR, huE, hdE, hmE, _⟩ := sep_iff.mp (by dsimp only [F_rest] at hF; fperm hF :
      (ed.mem (H, ext) envRaw ⋆ _) mx)
    obtain ⟨R1, hR1⟩ := wa_ed_ver hmE
    exact ⟨R1 ⋆ Eq mR, by have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hR1, rfl⟩; fperm t⟩)
    (by fperm hmS))
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envRaw, td.envVer, ed.ver, _,
    by rw [ite_eq_right henvNe]; unfold LkDecodeTcStateData.mem at hRv; fperm hRv, ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hTagEq : lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver := rfl
  by_cases hveq : td.envVer = lkSfMixEnvVer envRaw ed.ver
  · rw [ite_eq_right (Classical.not_not.mpr hveq)]
    have hVal0 : ∃ pfxNm, LiveNameIn H td.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H td :=
      hTdCache.elim (fun hne => absurd (hveq.trans hTagEq) hne) id
    exact hAfter H td m hDisj (LkHeapLeOn.refl _ H) ⟨hTc, hNgBound⟩ (hveq.trans hTagEq) rfl hVal0
      hV2k hmS
  · rw [ite_eq_left hveq]
    have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)) := by
      have h0 := v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit0
      intro q c hq mx hmx; exact h0 q c hq mx (by dsimp only [F_rest] at hmx; fperm hmx)
    refine ⟨hDisj, wa_clearCaches_empty_bufs hTc hV2k hFr0 (by fperm hmS)
      fun H1 td1 m1 hle1 hNg1 _ hBuf1 hTc1 hEmp1 hV21 _ hm1 hd1 => ?_⟩
    obtain ⟨mC, mRest, huC, hdC, hC, hRest⟩ := sep_iff.mp (by
      unfold LkDecodeTcStateData.mem at hm1; fperm hm1 :
      (cell64 (stRaw + 208#64) td1.envVer ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
         td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
         td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
         td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
         td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
         lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)) m1)
    refine ⟨td1.envVer, Eq mRest, sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, rfl⟩, fun m2 hm2 => ?_⟩
    have hd2 : m2.inter ro.mem = ∅ :=
      wa_cell64_upd_disj hd1 (sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, rfl⟩) hm2
    have hm2Full := sep_mono_r (fun _ he => he ▸ hRest) hm2
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkSfMixEnvVer envRaw ed.ver }
    obtain ⟨pfxNm, _, hPfx1⟩ := hTc1.2.2.1
    exact hAfter H1 td2 m2 hd2 hle1 ⟨hTc1, hNg1 ▸ hNgBound⟩ hTagEq hBuf1
      ⟨pfxNm, hPfx1, v2ModeVTcCacheEmpty_to_cachesValidB (envRaw := envRaw) hTc1 hEmp1⟩ hV21
      (by dsimp only [td2]; unfold LkDecodeTcStateData.mem; fperm hm2Full)
/-! ## 4. ALL 4 Fused Mode-V Adapters over `v2Tc4CastBEntrySoundLe` (`tcOkValPos3`) -/
public section
/-- **Fused Mode-V Adapter 1/4 (`lk_sf_v2_ad_check`) over 19-rule `v2Tc4CastBEntrySoundLe`!** -/
theorem v2Part2_adCheck_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrB : v2TrEnvCastB budSub bud env lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hBud3C : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hBud3D : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (fun q => 0 < rest q) lp) (hNd : lps.Nodup)
    (heB8 : tcBound8Expr eE = true) (hLcE : lkExprLC eE)
    (hLvlB : ∀ us, us.length = lps.length → tcOkValPos3 us →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∃ rE e' ty',
          LiveExprIn H' r rE ∧ tcNoLitProjMData rE = true ∧ lkExprNoMData rE = true ∧
          lkExprLC rE ∧ TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          e'.WF lps.length 0 ∧ e'.hasConst (fun n => (env.constants n).isNone) = false ∧
          ∀ us, us.length = lps.length → tcOkValPos3 us →
            ∃ u : VLevel,
              v2Sort7Type lps (fun i => us.getD i 0) rE ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
                (fun i => us.getD i 0) .empty eE e' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
                (fun i => us.getD i 0) .empty rE ty' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) [] e' ty' ∧
              u.WF lps.length ∧ u.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) [] ty' (.sort u)) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hReK : HeapReach H (rcSupp R_keep) e :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRe
  have hRlpK : HeapReach H (rcSupp R_keep) lp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRlp
  let Q_val : (us : List Nat) → Post [i64] := fun us (raw, ()) m4 => raw ≠ 0#64 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      LiveExprIn H_end raw rE ∧ tcNoLitProjMData rE = true ∧ lkExprNoMData rE = true ∧
      lkExprLC rE ∧ v2Sort7Type lps (fun i => us.getD i 0) rE ∧
      TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE e' ∧
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ty' ∧
      u.WF lps.length ∧ u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u)
  have hOneVal : ∀ us : List Nat, us.length = lps.length → tcOkValPos3 us →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Q_val us) (fun _ _ _ _ => False) := by
    intro us hus hok; apply hΨAd; refine hAd4.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
    refine wa_allocTc_enterInvLeB hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRe1 : HeapReach H1 (rcSupp R_keep) e :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) e hReK
    have hRlp1 : HeapReach H1 (rcSupp R_keep) lp :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) lp hRlpK
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hReK he
    have hlp1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach _ _) hRlpK hlp
    have hChk := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrB hmE hConst hNi hDown hBudAr hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok))).1 (hus ▸ tcOkValPos3_hvPos hok)
      hInv1 hfp1 hRe1 he1 hRlp1 hlp1 hNd heB8 hLcE (hLvlB us hus hok)
    refine hMonoL2 "lk_tc_check" t3 t1 _ _ _ _ _ hChk fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    exact wa_freeTc_step_presB htc0 hOps48 hInv2
      (fun te0 => let e0 := lkSfTcErrToAdErr te0; if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0)
      fun H_end ext_end td_end ed_end m4 hInvEnd hLiveEnd hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
        hMvEnd hr0 =>
        let ⟨rE, e', ty', u, hdr, hNoR, _, hlcR, hNoMd, hS7R, htrE, htrR, hcbE, hcbR,
          huWf, hBu, hT, hTyS⟩ := hPostR hr0
        ⟨H_end, ext_end, td_end, ed_end, rE, e', ty', u, hInvEnd, hTcEnd, hVerEnd, hValEnd,
          hmTdEnd, hmVerEnd, hMvEnd, hLiveEnd hr0 rE hdr, hNoR, hNoMd, hlcR, hS7R, htrE, htrR,
          hcbE, hcbR, huWf, hBu, hT, hTyS⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ tcOkValPos3 us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, rE0, e0', ty0', u0, hInv0, hTc0, hVer0, hVal0,
    hmTd0, hmVer0, hMv0, hrE0, hNoR0, hNoMd0, hlc0, _, htrE0, htrR0, _, _, _, _, hT0, _⟩ :=
    hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨rE', hrE'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have hrEq : rE0 = rE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hrE0 hrE'
  subst hrEq
  have hVer' := (wa_transfer_run_cachesB hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1
  have hwfE0 := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have huseE0 := IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0
  refine ⟨hVer',
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    rE0, e0', ty0', hrE', hNoR0, hNoMd0, hlc0, htrE0, htrR0, hwfE0, huseE0.1, fun us hus hok => ?_⟩
  obtain ⟨H_end1, _, _, _, rE1, e1', ty1', u1, hInv1, _, _, _, _, _, _, hrE1, _, _, _, hS7R1,
    htrE1, htrR1, hcbE1, hcbR1, huWf1, hBu1, hT1, hTyS1⟩ := hall (some ⟨us, hus, hok⟩) hr0
  have hrEq1 : rE1 = rE0 := v2Obs_liveHeapInv_expr_det hInv1 hInv' hrE1 hrE'
  subst hrEq1
  have hNoE := tc_bound8Expr_noLitProjMData heB8
  have hEqE := hmE.metaCast.tr_defeq_noProj (p := 0#64) trivial (tc_noLitProjMData_noProj hNoE)
    htrE1 htrE0 hT1
  have hEqR := hmE.metaCast.tr_defeq_noProj (p := 0#64) trivial (tc_noLitProjMData_noProj hNoR0)
    htrR1 htrR0 hTyS1
  have hTrE0 : TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty
      eE e0' := by
    have hEq := trExprS_eq_of_noProj (tc_noLitProjMData_noProj hNoE) htrE1 htrE0
    exact hEq ▸ hcbE1
  have hTrR0 : TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty
      rE1 ty0' := by
    have hEq := trExprS_eq_of_noProj (tc_noLitProjMData_noProj hNoR0) htrR1 htrR0
    exact hEq ▸ hcbR1
  exact ⟨u1, hS7R1, hTrE0, hTrR0, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), huWf1, hBu1,
    IsDefEqCastB.refl_r hEqR⟩
/-- **Fused Mode-V Adapter 2/4 (`lk_sf_v2_ad_ensure_sort`) over `v2Tc4CastBEntrySoundLe`!** -/
theorem v2Part2_adEnsureSort_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr} {lps : List LkName}
    {x' sortE' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrB : v2TrEnvCastB budSub bud env lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hBud3C : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hBud3D : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (hRs : HeapReach H (fun q => 0 < rest q) sortEPtr)
    (hTyPtr : tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H tyPtr tyE) ∧
      HeapReach H (fun q => 0 < rest q) tyPtr)
    (hsE : LiveExprIn H sortEPtr sE) (hNoS : tcNoLitProjMData sE = true) (hLcS : lkExprLC sE)
    (hNd : lps.Nodup) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hTys : ∀ us, us.length = lps.length → tcOkValPos3 us →
      ∃ w : VLevel,
        v2Sort7Type lps (fun i => us.getD i 0) sE ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE sortE' ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] x' sortE' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] sortE' (.sort w))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧
          ∀ us, us.length = lps.length → tcOkValPos3 us →
            u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
              (fun i => us.getD i 0) [] x' (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRsK : HeapReach H (rcSupp R_keep) sortEPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRs
  let Q_val : (us : List Nat) → Post [i64] := fun us (raw, ()) m4 => raw ≠ 0#64 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (uE : LkLevel) (u' : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      u'.WF lps.length ∧ LiveExprIn H_end raw (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
      u'.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' (.sort u')
  have hOneVal : ∀ us : List Nat, us.length = lps.length → tcOkValPos3 us →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m (Q_val us)
        (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨w, hS7S, hcbS, hBw, hxS, hSw⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
    refine wa_allocTc_enterInvLeB hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRs1 : HeapReach H1 (rcSupp R_keep) sortEPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sortEPtr hRsK
    have hs1 : LiveExprIn H1 sortEPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hsE
    have hTy1 : tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr := hTyPtr.imp id fun ⟨⟨tyE, htyE⟩, hRty⟩ =>
      have hRtyK : HeapReach H (rcSupp R_keep) tyPtr :=
        heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRty
      ⟨⟨tyE, liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtyK htyE⟩,
       UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
         (fun _ hq => TwoZoneReach.root hq) tyPtr hRtyK⟩
    have hES := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrB hmE hConst hNi hDown hBudAr hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok))).2.1 (hus ▸ tcOkValPos3_hvPos hok)
      hInv1 hfp1 hRs1 hTy1 hs1 hNoS hLcS hS7S hNd htrS hcbS hBw hxS hSw
    refine hMonoL2 "lk_tc_ensure_sort" t3 t1 _ _ _ _ _ hES
      fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    exact wa_freeTc_step_presB htc0 hOps48 hInv2
      (fun te0 => let e0 := lkSfTcErrToAdErr te0; if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0)
      fun H_end ext_end td_end ed_end m4 hInvEnd hLiveEnd hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
        hMvEnd hr0 =>
        let ⟨uE, u', huwf, hdu, huL, hBu, hxU⟩ := hPostR hr0
        ⟨H_end, ext_end, td_end, ed_end, uE, u', hInvEnd, hTcEnd, hVerEnd, hValEnd,
          hmTdEnd, hmVerEnd, hMvEnd, huwf, hLiveEnd hr0 (.sort uE) hdu, huL, hBu, hxU⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ tcOkValPos3 us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, uE0, u0', hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0,
    hMv0, huwf0, hdu0, huL0, _, _⟩ := hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨rE', hrE'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have hrEq : LkExpr.sort uE0 = rE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hdu0 hrE'
  subst hrEq
  exact ⟨(wa_transfer_run_cachesB hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    uE0, u0', huwf0, hrE', huL0, fun us hus hok => by
      obtain ⟨H_end1, _, _, _, uE1, u1', hInv1, _, _, _, _, _, _, _, hdu1, huL1, hBu1, hx1⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      have hEq := LkExpr.sort.inj (v2Obs_liveHeapInv_expr_det hInv1 hInv' hdu1 hrE')
      subst hEq; rw [huL0] at huL1; injection huL1 with hEqU; subst hEqU; exact ⟨hBu1, hx1⟩⟩
/-- **Fused Mode-V Adapter 3/4 (`lk_sf_v2_ad_is_prop`) over 19-rule `v2Tc4CastBEntrySoundLe`!** -/
theorem v2Part2_adIsProp_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {tyPtr : BitVec 64} {tyE : LkExpr} {lps : List LkName} {ty' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrB : v2TrEnvCastB budSub bud env lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hBud3C : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hBud3D : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (hty : LiveExprIn H tyPtr tyE) (hRty : HeapReach H (fun q => 0 < rest q) tyPtr)
    (hTyB8 : tcBound8Expr tyE = true) (hNoMdTy : lkExprNoMData tyE = true) (hLcTy : lkExprLC tyE)
    (hNd : lps.Nodup) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hTys : ∀ us, us.length = lps.length → tcOkValPos3 us →
      ∃ u : VLevel,
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tyE ty' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] ty' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∀ us, us.length = lps.length → tcOkValPos3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
            (fun i => us.getD i 0) [] ty' (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRtyK : HeapReach H (rcSupp R_keep) tyPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRty
  let Q_val : (us : List Nat) → Post [i32] := fun us (r, ()) m4 => r ≠ 0#32 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i =>
        us.getD i 0) [] ty' (.sort .zero)
  have hOneVal : ∀ us : List Nat, us.length = lps.length → tcOkValPos3 us →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m (Q_val us) (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨u, hcbTy, htyU⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.2.1 _ m _ _ ?_; dsimp only [lkSfAdIsPropSpec]
    refine wa_allocTc_enterInvLeB hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRty1 : HeapReach H1 (rcSupp R_keep) tyPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tyPtr hRtyK
    have hty1 : LiveExprIn H1 tyPtr tyE :=
      liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtyK hty
    have hIp := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrB hmE hConst hNi hDown hBudAr hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok))).2.2.1 (hus ▸ tcOkValPos3_hvPos hok)
      hInv1 hfp1 hRty1 hty1 hTyB8 hNoMdTy hLcTy hNd htrTy hcbTy htyU
    refine hMonoL2 "lk_tc_is_prop" t2 [i32] _ _ _ _ _ hIp
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      exact wa_freeTc_step_presB htc0 hOps48 hInv2
        (fun te0 => let e0 := lkSfTcErrToAdErr te0; if e0 = 0#32 then 13#32 else e0)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := wa_freeTc_step_presB
        (Q := fun m4 => Q_val us (if res = 1#32 then 1#32 else 0#32, ()) m4)
        htc0 hOps48 hInv2 (fun _ => 0#32)
        fun H_end ext_end td_end ed_end m4 hInvEnd _ hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
          hMvEnd hne => by
          by_cases h1 : res = 1#32
          · exact ⟨H_end, ext_end, td_end, ed_end, hInvEnd, hTcEnd, hVerEnd, hValEnd,
              hmTdEnd, hmVerEnd, hMvEnd, hPostR h1⟩
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ tcOkValPos3 us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  refine hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hne => ?_
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0, hMv0, _⟩ :=
    hall (some ⟨us0, hus0, hok0⟩) hne
  exact ⟨(wa_transfer_run_cachesB hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ := hall (some ⟨us, hus, hok⟩) hne
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ := hall (some ⟨us, hus, hok⟩) hne
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, _, _, _, hPr⟩ := hall (some ⟨us, hus, hok⟩) hne; hPr⟩

/-- **Fused Mode-V Adapter 4/4 (`lk_sf_v2_ad_is_def_eq`) over 19-rule `v2Tc4CastBEntrySoundLe`!** -/
theorem v2Part2_adIsDefEq_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {tPtr sPtr : BitVec 64} {tE sE : LkExpr} {lps : List LkName} {t' s' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrB : v2TrEnvCastB budSub bud env lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hBud3C : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hBud3D : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (ht : LiveExprIn H tPtr tE) (hRt : HeapReach H (fun q => 0 < rest q) tPtr)
    (hs : LiveExprIn H sPtr sE) (hRs : HeapReach H (fun q => 0 < rest q) sPtr)
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE) (hNd : lps.Nodup)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hTys : ∀ us, us.length = lps.length → tcOkValPos3 us →
      ∃ w u : VLevel,
        v2Sort7Type lps (fun i => us.getD i 0) tE ∧
        v2Sort7Type lps (fun i => us.getD i 0) sE ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tE t' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE s' ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] t' (.sort w) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] s' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → tcOkValPos3 us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∀ us, us.length = lps.length → tcOkValPos3 us →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
              (fun i => us.getD i 0) [] t' s' (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRtK : HeapReach H (rcSupp R_keep) tPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRt
  have hRsK : HeapReach H (rcSupp R_keep) sPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRs
  let Q_val : (us : List Nat) → Post [i32] := fun us (r, ()) m4 => r ≠ 0#32 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (u' : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValidB bud env lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      u'.eval (fun i => us.getD i 0) ≤ 8 ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s' (.sort u')
  have hOneVal : ∀ us : List Nat, us.length = lps.length → tcOkValPos3 us →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m (Q_val us)
        (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨w, u, hS7T, hS7S, hcbT, hcbS, hBw, htW, hsU⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.2.2 _ m _ _ ?_; dsimp only [lkSfAdIsDefEqSpec]
    refine wa_allocTc_enterInvLeB hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRt1 : HeapReach H1 (rcSupp R_keep) tPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tPtr hRtK
    have hRs1 : HeapReach H1 (rcSupp R_keep) sPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sPtr hRsK
    have ht1 : LiveExprIn H1 tPtr tE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtK ht
    have hs1 : LiveExprIn H1 sPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hs
    have hDeq := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrB hmE hConst hNi hDown hBudAr hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok))).2.2.2 (hus ▸ tcOkValPos3_hvPos hok)
      hInv1 hfp1 hRt1 hRs1 ht1 hs1 hNoT hNoS hlcT hlcS hS7T hS7S hNd htrT htrS hcbT hcbS
      hBw htW hsU
    refine hMonoL2 "lk_tc_is_def_eq" t3 [i32] _ _ _ _ _ hDeq
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      exact wa_freeTc_step_presB htc0 hOps48 hInv2
        (fun te0 => let e0 := lkSfTcErrToAdErr te0; if e0 = 0#32 then 13#32 else e0)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := wa_freeTc_step_presB
        (Q := fun m4 => Q_val us (if res = 1#32 then 1#32 else 0#32, ()) m4)
        htc0 hOps48 hInv2 (fun _ => 0#32)
        fun H_end ext_end td_end ed_end m4 hInvEnd _ hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
          hMvEnd hne => by
          by_cases h1 : res = 1#32
          · exact ⟨H_end, ext_end, td_end, ed_end, w, hInvEnd, hTcEnd, hVerEnd, hValEnd,
              hmTdEnd, hmVerEnd, hMvEnd, hBw, hPostR h1⟩
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ tcOkValPos3 us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  refine hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hne => ?_
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, _, hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0,
    hMv0, _, _⟩ := hall (some ⟨us0, hus0, hok0⟩) hne
  exact ⟨(wa_transfer_run_cachesB hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hne
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hne
      (wa_transfer_run_cachesB hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    fun us hus hok =>
      let ⟨_, _, _, _, u', _, _, _, _, _, _, _, hBu, hDeq⟩ := hall (some ⟨us, hus, hok⟩) hne
      ⟨u', hBu, hDeq⟩⟩

end

#assert_std3 v2Part2_isDefEqB_down_val
#assert_std3 v2Part2_trExprCastB_down_val
#assert_std3 v2Part2_tcOkValPos3_down_hasTypeB
#assert_std3 v2Part2_tcOkValPos3_down_hasTypeB_sort
#assert_std3 v2Part2_tcOkValPos3_down_trExprCastB
#assert_std3 v2Part2_adCheck_cic_sound
#assert_std3 v2Part2_adEnsureSort_cic_sound
#assert_std3 v2Part2_adIsProp_cic_sound
#assert_std3 v2Part2_adIsDefEq_cic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireAdapters
