/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Unconditional `quotInit = false` `.quotDecl` Soundness on Aligned Two-Zone State
(`SingleFile/UnivV2KissatMvNonIndQuotInit`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Closes the `quotInit = false` first-time `.quotDecl` initialization branch directly on the
concrete aligned two-zone state (`LkTwoZoneExtInv rt H LkPersistMap.empty ext` + `v2HeapInv` +
`v2AlignEnvInv` + `v2EnvExtSplit` + `SfDeclLoopInvCastB`) for **ARBITRARY `ext : AllocMap`**
(superseding the legacy `sfEnvAddQuot0Spec` whose inner `lkQuotMk*Spec` OOM branches hardcoded
`lkDecCoreSpec` / `ext = AllocMap.empty`, with **ZERO `hQuotInitFalse`** and **ZERO
`¬ MultiMayOom`** assumptions!):

1. **`sfV2Align_envAddQuot_sound_initFalse` & `sfV2Align_envAddQuot_sound_uncond`:**
   executes REAL compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` across BOTH
   `quotInit = false` (full `lean__check_eq_type` + 4 freshness checks + exact `Quot`/`Quot.mk`/
   `Quot.lift`/`Quot.ind` AST construction + 4 `lk_env_add_const` installations +
   `lk_env_mark_quot_init` + clean-bit update + full OOM/error rollback) AND `quotInit = true`
   (idempotent), proving `rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧ ...`!
2. **`sfV2Align_addDecl_quot_sound_uncond`:**
   discharges real compiled `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on
   `decl = .quotDecl` (`declPtr = 9#64`) for BOTH `quotInit = false` AND `quotInit = true`,
   delivering `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `env.LE`, `LkEnvContainsDecl`,
   `VEnvContainsDecl`, `LkHeapLeOn`, `SfScratchOwned`, `SfLiveEnvCore`, AND `Q3`!
3. **`sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp` &
   `sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp_std3`:**
   eliminates `hQuotInitFalse` completely from MR 195's `sfV2Plain_hAdSound_nonInd_discharged`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Spec
open Env.Environment Env.ProofsEnv Env.ProofsDecl Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps
  lkExpectedEqType lkExpectedEqReflType lkQuotType lkQuotMkType lkQuotLiftType lkQuotIndType
  lkQuotVal lkQuotMkVal lkQuotLiftVal lkQuotIndVal lkQuotCheckEqTypePure lkEnvAddQuotPure)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpCore (t1 t2 t3)
open Kernel KernelV2 Wp Wp2
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec sfCanonΓL1_has_quot_err_of_env_rc)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivAddDeclCoreWpTable (lkEnvFindSlot_ne_none_of_probeWf lkEnvRehashFold_props
  lkEnvFindInsertSlot_set_props)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpClean (sfEnvIsEntryCleanLiveRoSpec sfCanonΓL1_has_env_is_entry_clean_liveRo)
open UnivArenaSnapWpZone (sfOpsLkHeapDenFramedZone)
open UnivArenaSnapWpZoneOps (sfEnvAddConst0Spec)
open UnivProofGateCoreSafeBase (sfCanonΓL1_has_expr_eqv_heap_safe)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init sfCanonΓL1_has_env_mark_quot_init
  sfCanonΓL1_has_cinfo_is_induct sfCanonΓL1_has_cinfo_val sfCanonΓL1_has_induct_val_ctors
  sfCanonΓL1_has_list_length)
open UnivLeafQuotSafeBuild (lkQuotBytes LkQuotNameSpecOk)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvFindSlot_some_props)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelSoundBase UnivV2AccelSoundTop
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll
  v2ObsEnvConj)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_preDeclHooks_has_all5)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_inc v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2EnvExtSplit_of_add v2EnvExtSplit_to_extFramed
  v2EnvEraseSpec v2LevelMkParamSpec v2ListConsSpec)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1
open UnivV2LoopAlignPostLeavesQuotCheck
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundPlainAddDecl
open UnivV2QuotAndNonIndSoundPlain
open UnivV2KissatMvNonIndQuotBuild UnivV2KissatMvNonIndQuotCheck
open UnivV2KissatMvNonIndQuotInitCore
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndQuotInit leaked arch imports: {arch.toList}"

private theorem qi_preDeclHooks_has_addDecl_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hBotM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hObjTagM : SpecMono lkObjTagSpec := fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi
  have hIndM : SpecMono (lkTcAddInductiveSpec Ψ) := by
    rintro ⟨rt, ops, env, decl, safety, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkTcAddInductiveSpec] at h ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hops] at h ⊢; rcases h with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono hObjTagM h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64
      · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right h9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono (fun ⟨_, rc0, ⟨⟩⟩ _ _ _ _ _ hx hxi => by
          dsimp only [lkExpectOkRcSpec] at hx ⊢
          by_cases hrc : rc0 ≠ 0#32
          · rw [ite_eq_left hrc] at hx ⊢; exact hxi _ _ hx
          · rw [ite_eq_right hrc] at hx ⊢; exact hxi _ _ hx) h2 hi
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32; · rw [ite_eq_left h2k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢; exact hIndM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let pre10 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]
  let mid8 : List Fn :=
    [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
     lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns =
      pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8 ++
      [lean__add_decl] ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let Γ10 := foldFnEnv ro Ψ Γ0 pre10
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  let Γ20 := foldFnEnv ro Ψ Γ12 mid8
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h; dsimp only [Γ11, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _
      (hIndM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ12, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ h⟩
  have hNotMemOf (s : Sym) (fs : List Fn)
      (h : (fs.map Fn.name).contains s = false) : s ∉ fs.map Fn.name := fun hm => by
    have ht : (fs.map Fn.name).contains s = true := List.contains_iff_mem.mpr hm
    rw [h] at ht; cases ht
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h
    have hEq : Γ20 = foldFnEnv ro Ψ Γ11 (lean__expect_ok_rc :: mid8) := rfl
    rw [hEq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ10 lean__add_decl_tc_add_inductive _ _ _ _ _ _ _ _
      (hInd11 xs m Q X h)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ20]
    rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ11 lean__expect_ok_rc _ _ _ _ _ _ _ _ (hOk12 xs m Q X h)
  have hPre20Eq : Γ20 = foldFnEnv ro Ψ Γ0
      (pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8) := by
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]; rfl
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has (sfCanonΓL1_has_decl_kind RoState.empty hndRt) xs m Q X h)
  have hQuot20 : Γ20.Has "lk_env_add_quot" S_quot := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has hQuot xs m Q X h)
  have hLd21 : Γ21.Has "lean__add_decl" (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    intro xs m Q X h; dsimp only [Γ21, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl,
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hBotM hBotM hBotM hBotM hBotM
      hKind20 hOk20 hQuot20 (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) hInd20 xs m Q _ (hLDM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_append ro Ψ hxb, ← hPre20Eq]
    have hEq21 : foldFnEnv ro Ψ Γ20 [lean__add_decl] = Γ21 := rfl
    rw [hEq21]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl"
        (lkLeanAddDeclSpec Ψ S_quot
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
      intro xs m Q X h
      rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
      exact extendFnEnv_xFree ro Ψ Γ20 lean__add_decl _ _ _ _ _ _ _ _ (hLd21 xs m Q X h)
    intro xs m Q X h
    dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ h⟩
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  have hNotInTail : "lk_env_add_decl" ∉
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name :=
    hNotMemOf _ _ (by t_kernel_rfl)
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem hNotInTail]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _ (hAdIn xs m Q X h)

private theorem qi_preDeclHooks_has_addDecl_ext (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec
        lkEnvAddQuotSafeSpec) := by
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  have hNotInTail : "lk_env_add_decl" ∉
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name := fun hm => by
    have ht := List.contains_iff_mem.mpr hm
    rw [show ((lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
      lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name).contains "lk_env_add_decl" = false
      by t_kernel_rfl] at ht
    cases ht
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem hNotInTail]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _
    (UnivV2DriverBodyCloseChain.v2AdPost_has_env_add_decl_ext ro Ψ hxb hL1 xs m Q X h)

public section

/-- **Unconditional `.quotDecl` `lk_env_add_decl` Soundness + Declaration Containment
(`sfV2Align_addDecl_quot_sound_uncond`, BOTH `quotInit = false` AND `true`, ARBITRARY `hooks`!):**
works for BOTH Plain (`hooks = 0#64`) AND Live Mode-V (`hooks = blk + 400#64 ≠ 0#64`)! -/
theorem sfV2Align_addDecl_quot_sound_uncond (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks ctxRaw opsRaw declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {ext : AllocMap}
    {rest : Bag} {ed : LkDecodeEnvData}
    {Roots : BitVec 64 → Prop} {RoFrame F_ctx : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hrtNe : rt ≠ 0#64)
    (hGate : LkDeclStd3GateOk H2 ed .quotDecl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr .quotDecl)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hEnv : v2AlignEnvInv (H2, ext) envPtr ed)
    (hV2 : v2HeapInv H2 (bagAdd ed.bag rest))
    (hSp : v2EnvExtSplit ext envPtr ed F_ctx)
    (hExtCtx : ext ctxRaw = some (allocCap 40))
    (hExtSt : ext stRaw = some (allocCap 216))
    (hCtxInF : ∀ mF, F_ctx mF → ctxRaw ∈ mF)
    (hStInF : ∀ mF, F_ctx mF → stRaw ∈ mF)
    (hFctxToExt : ∀ mF, F_ctx mF → ∃ F4,
      (region opsRaw 56 ⋆
       SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
         RoFrame ⋆ F4) mF)
    (hm3 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ F_ctx) m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' .quotDecl ∧
            VEnvContainsDecl env' .quotDecl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hqPtr : declPtr = 9#64 := hDecl2; subst hqPtr
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ_ad hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hQ3Wp := qi_preDeclHooks_has_addDecl_ext ro Ψ_ad hxb hL1
    (rt, 0#64, envPtr, 9#64, 1#32, opsRaw, ()) m3 Q3 (fun _ _ _ _ => False) hPre3
  have hPol : Std3DeclPolicy env lkenv .quotDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  have hSoundWp : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, 9#64, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' .quotDecl ∧
            VEnvContainsDecl env' .quotDecl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
    let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
      xs = (rt, 0#64, envPtr, ()) ∧ mx = m3 ∧
      ∀ (rc : BitVec 32) m'',
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            lkEnvAddQuotPure lkenv = .ok lkenv' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m'' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m'') →
        Px (rc, ()) m''
    have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
      ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
    have hSqL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_q := by
      rintro _ _ Px Xx ⟨rfl, rfl, hk⟩
      have hCall := sfV2Align_envAddQuot_sound_uncond RoState.empty hndRt hrtNe hEnv hRef hV2 hSp
        hInv3 hm3 fun rc H4 ext4 ed4 m4 hle hFk _ _ _ _ hOk hm4 => hk rc m4 fun hrc0 => by
          obtain ⟨lkenv', F_sl, hPure, hCore⟩ := hOk hrc0
          have hOwn4 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 := by
            intro bp hbp
            rcases List.mem_cons.mp hbp with rfl | hbp1
            · exact qi_twoZoneExt_to_scratchOwn (hFk ctxRaw _ hCtxInF hExtCtx) (by fperm hm4)
            · rcases List.mem_singleton.mp hbp1 with rfl
              exact qi_twoZoneExt_to_scratchOwn (hFk stRaw _ hStInF hExtSt) (by fperm hm4)
          obtain ⟨F4, hCore4⟩ := sep_ex_l.mp (sep_mono (P := F_ctx) hFctxToExt (by fperm hCore))
          exact ⟨lkenv', H4, F4 ⋆ F_sl, hPure,
            hle.anti fun _ hr => heapReach_mono_roots (fun q hq => hRootsSub q hq) hr,
            hOwn4, by fperm hCore4⟩
      have hXFree : ∀ (mod : Module), EnvXFree (sfCanonΓL1 mod RoState.empty) := fun mod => by
        unfold sfCanonΓL1
        exact foldFnEnv_xFree RoState.empty sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) mod.fns
      exact hXFree lkSfRtLiveMod _ _ _ _ _ _ _ Xx hCall
    refine qi_preDeclHooks_has_addDecl_quot ro Ψ_ad hxb hΨm hL1 hSqM hSqL1 _ m3 _
      (fun _ _ _ _ => False) ?_
    dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, by decide⟩⟩)]
    dsimp only [lkObjTagSpec]
    simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
      show (lkUnbox 9#64).setWidth 32 = 4#32 by decide]
    refine ⟨rfl, rfl, fun rc m4 hRes => ?_⟩
    dsimp only [lkExpectOkRcSpec, lkCps]
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
    rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    intro _
    obtain ⟨lkenv', H4, F4, hqOk, hLe24, hOwn4, hCore4⟩ := hRes rfl
    have htr := hInv3.2.1
    have hal := hInv3.2.2.1
    cases hqi : lkenv.quotInit with
    | true =>
      have hEq : lkenv' = lkenv := by
        unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
        exact hqOk.symm
      rw [hEq] at hCore4
      have hVCont : VEnvContainsDecl env .quotDecl := vEnvContainsDecl_quot_of_quotInit htr hqi
      have hLkCont : LkEnvContainsDecl lkenv .quotDecl := vEnvContainsDecl_to_lkEnv hal hVCont
      exact ⟨budSub, bud, oc, lkenv, env, H4, F4, htr.wf_cast, htr, hal,
        Spec.VEnv.le_refl _, hLkCont, hVCont, hLe24, hOwn4, hCore4⟩
    | false =>
      have hFr : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
          env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
        unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
        cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
        by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
            lkenv.contains (lkStrName2 "Quot" "mk") ||
            lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
        · simp [hdup] at hqOk
        have hdupF := Bool.eq_false_iff.mpr hdup
        simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hdupF
        exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
               by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
               by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
               by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
      obtain ⟨_, hAddQ, _, htr', hle⟩ :=
        lkEnvAddQuotPure_sound_trEnvCastB htr hqi hPol hFr hqOk
      have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
        vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOk)
      have hLkCont : LkEnvContainsDecl lkenv' .quotDecl :=
        vEnvContainsDecl_to_lkEnv (envFreshAligned_addQuot hal hAddQ) hVCont
      exact ⟨_, _, _, lkenv', env.addQuot, H4, F4, htr'.wf_cast, htr',
        envFreshAligned_addQuot hal hAddQ, hle, hLkCont, hVCont, hLe24, hOwn4, hCore4⟩
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hQ3Wp hSoundWp)

end

private theorem qi_scratchOwn_to_ext {rt p sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hZone : (UnivArenaSnapWpZone.SfZoneCore rt H ext ⋆ F) m) (hOwn : sfScratchOwn rt sz p m)
    (hpInF : ∀ mF, F mF → p ∈ mF) : ext p = some (allocCap sz.toNat) := by
  obtain ⟨mZ, mF, hu0, hd0, ⟨w, hwmem⟩, hF⟩ := sep_iff.mp hZone
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn
  have hMhW : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mF)) m := by
    have t : (w.mem ⋆ Eq mF) m := sep_iff.mpr ⟨mZ, mF, hu0, hd0, hwmem, rfl⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  obtain ⟨_, hMhW0, _⟩ := UnivAddDeclCoreWpBase.sep_tighten_r hMhW
  obtain ⟨_, hMhA0, _⟩ := UnivAddDeclCoreWpBase.sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := UnivAddDeclCoreWpBase.multiHeapInv_det_split hMhW0 hMhA0
  have hlvW : w.live p = some (allocCap sz.toNat) := by rwa [hlvEq]
  obtain ⟨mMh, hmMh⟩ : ∃ mMh, MultiHeapInv rt w.regs w.live mMh := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hMhW; exact ⟨m1, h1⟩
  have hNotInZ : p ∉ mZ := fun hIn => by
    have hInter := mem_inter_iff.mpr ⟨hIn, hpInF mF hF⟩
    rw [← inter_eq, hd0] at hInter; exact Std.ExtHashMap.not_mem_empty hInter
  have hInExt : ∃ c, ext p = some c := by
    rcases (w.liveDom p).mp ⟨allocCap sz.toNat, hlvW⟩ with
      hInA | hInQ | ⟨hCapPos, hEqDs⟩ | hInRaw | ⟨_, hPop⟩ | ⟨q, o, lcap, hqo, hmb⟩
    · exfalso; obtain ⟨o, ho⟩ := (w.domH p).mpr hInA
      unfold LkDecodeZoneData.mem at hwmem
      exact hNotInZ (sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
        fun _ hO => by
          rw [lkHeapObjsMem_split_mem H w.nd hInA ho] at hO
          exact sep_mem_of_left hO fun _ ha => by
            obtain ⟨_, hFh⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep (F := emp)
              (by rwa [sep_emp])
            exact sep_mem_of_left hFh fun _ h => cell64_mem_base h)
    · cases hInQ
    · exfalso; subst hEqDs
      obtain ⟨_, _, _, _, hLenEq⟩ := w.capPos hCapPos
      simp only [List.length_nil, Nat.zero_add] at hLenEq
      unfold LkDecodeZoneData.mem at hwmem
      exact hNotInZ (sep_mem_of_left (by fperm hwmem :
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ _) mZ) fun _ hD => by
          unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
          simp only [List.nil_append] at hD
          exact sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
    · exact hInRaw
    · cases hPop
    · exfalso; rcases hqo with hqH | hqQ
      · have hqA := (w.domH q).mp ⟨o, hqH⟩
        have hwfO := w.objWf q o (Or.inl hqH)
        have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
        unfold LkDecodeZoneData.mem at hwmem
        exact hNotInZ (sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
          fun _ hO => by
            rw [lkHeapObjsMem_split_mem H w.nd hqA hqH] at hO
            exact sep_mem_of_left hO fun _ ha => by
              cases hp : o.pay with
              | mpz ma ms md ls lc =>
                rw [hp] at hmb hwfO; dsimp only [LkObjPayload.mpzBuf?] at hmb
                by_cases hmd : md = 0#64
                · rw [ite_eq_left hmd] at hmb; cases hmb
                · rw [ite_eq_right hmd] at hmb; injection hmb with hEq; injection hEq with h1 h2
                  subst h1 h2
                  dsimp only [LkHeapObj.atPtr] at ha; rw [hp] at ha
                  dsimp only [LkObjPayload.atPtr] at ha; rw [ite_eq_right hmd] at ha
                  have hfit := hwfO.2.2.2.2.2.1.2.2.2.2 hmd
                  have h1 := sep_mono (P := array64 md ls) (P' := region md (ls.length * 8))
                    (fun _ h => by have := array64_to_region (by omega : 8 * ls.length ≤ 2 ^ 64) h
                                   rwa [Nat.mul_comm] at this) (by fperm ha)
                  have h2 := FullWpBadHdr.sf_region_merge (a := md) (n₁ := ls.length * 8)
                    (n₂ := lc - ls.length * 8) (by omega) (by fperm h1)
                  rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2
                  exact sep_mem_of_left (by fperm h2 : (region md lc ⋆ _) _) fun _ hr =>
                    region_mem_base (by omega) hr
              | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _
              | task _ _ | ref _ | external _ _ | promise _ => rw [hp] at hmb; cases hmb)
      · cases hqQ
  obtain ⟨c, hc⟩ := hInExt
  have hcEq : c = allocCap sz.toNat := Option.some.inj ((w.rawInLive p c hc).symm.trans hlvW)
  exact hcEq ▸ hc

public section

/-- **Unconditional Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` Closure — ZERO
`hQuotInitFalse` (`sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp`):**
eliminates `hQuotInitFalse` completely from MR 195's `sfV2Plain_hAdSound_nonInd_discharged`,
handling ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl`
for BOTH `quotInit = false` AND `quotInit = true`!) with declaration containment! -/
theorem sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨTcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨTcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain sfBotCodeSpec ro))
    (hB_cic : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_safe : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hCheckCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" t3 t1 (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hEnsureSortCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" t3 t1 (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hIsPropCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" t2 [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False))
    (hIsDefEqCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" t3 [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  cases hD : decl with
  | axDecl _ | defnDecl _ | thmDecl _ =>
    rw [← hD]
    exact sfV2Plain_hAdSound_nonInd_discharged deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm
      hL1 hL1Ro hShortNm hGd hΨM hΨA hM0 hA0 hΨTcM hΨTcLe hB_cic hB_safe addrs hAddrs hAdRo hΨAd
      hopsNe hNotInd hGate hRef hSup hDecl2 hRootDecl hDeclR hRun hMpzCl hInv3 hOwn3 hmE hNonEmpty
      hAxOk hLvlB hDet hCfgOf hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb
      (fun hq _ => by rw [hD] at hq; cases hq) hPre3
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np tys isU => exact absurd hD (hNotInd lps np tys isU)
  | quotDecl =>
    subst hD
    let F_ctx : Mem 64 → Prop :=
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
    have hSpCtx : v2EnvExtSplit ext envPtr ed F_ctx := by
      intro q c hqc
      rcases hRun.2.2.2.2.2.2.1 q c hqc with ⟨h0, _⟩ | rfl | rfl | hEs | hBuf | hInF
      · exact absurd rfl h0
      · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left
          (by dsimp only [F_ctx] at hmF; fperm hmF :
            (td.mem (H2, ext) q rt 0#64 envPtr ⋆
              (lkSfCtxMem ctxRaw q 0#64 64#64 128#64 0#32 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
               sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
          fun _ hT => td.mem_base hT)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hEs)
      · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left
          (by dsimp only [F_ctx] at hmF; fperm hmF :
            (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
              (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
               sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
          fun _ hT => by
            obtain ⟨hCsWf, hBufEq, _, hmCs⟩ :=
              UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hRun.2.2.2.2.1.1 hT
            have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
              rw [hBufEq]; exact hBuf
            exact sep_mem_of_left (by fperm hmCs :
              ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) _)
              fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c
                hq' _ hC)
      · exact Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
            ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
              (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) ⋆
              td.mem (H2, ext) stRaw rt 0#64 envPtr) _)
            hInF)
    have hV2Full : v2HeapInv H2 (bagAdd ed.bag (bagAdd ex (bagAdd td.bag rest))) :=
      v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hRun.2.2.2.2.2.1
    have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ F_ctx)
        m3 := by
      have hm := hRun.2.2.2.2.2.2.2; dsimp only [F_ctx]; fperm hm
    have hZoneC := UnivV2QuotAndNonIndSoundPlainZone.sfV2Plain_twoZoneExt_to_zoneCore
      (by fperm hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ (ed.mem (H2, ext) envPtr ⋆
        F_ctx)) m3) (v2EnvExtSplit_to_extFramed hSpCtx) hV2Full hMpzCl
    have hCtxInF : ∀ mF, F_ctx mF → ctxRaw ∈ mF := fun _ hmF =>
      sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
        fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
    have hStInF : ∀ mF, F_ctx mF → stRaw ∈ mF := fun _ hmF =>
      sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
        (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
        fun _ hT => td.mem_base hT
    have hExtCtx : ext ctxRaw = some (allocCap 40) :=
      qi_scratchOwn_to_ext hZoneC (hOwn3 (40#64,
        ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ hM => sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _) hCtxInF
    have hExtSt : ext stRaw = some (allocCap 216) :=
      qi_scratchOwn_to_ext hZoneC
        (hOwn3 (216#64, stRaw) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        fun _ hM => sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _) hStInF
    have hFctxToExt : ∀ mF, F_ctx mF → ∃ F4,
        (region opsRaw 56 ⋆
         SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
           RoFrame ⋆ F4) mF := by
      intro mF hmF
      have hEm : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {mx : Mem 64},
          d.mem (H2, ext) mp mx →
          ∃ Fm, (TypeChecker.EngineWpState.lkExprMapMem mp d.es d.cap d.len ⋆ Fm) mx := by
        intro d mp mx h; unfold LkDecodeExprMapData.mem at h
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
        · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
          | none => rw [htk] at h; exact False.elim h
          | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
      have hEp : ∀ {d : LkDecodeExprPsetData} {sp : BitVec 64} {mx : Mem 64},
          d.mem (H2, ext) sp mx →
          ∃ Fm, (TypeChecker.EngineWpState.lkExprPsetMem sp d.es d.cap d.len ⋆ Fm) mx := by
        intro d sp mx h; unfold LkDecodeExprPsetData.mem at h
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
        · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
          | none => rw [htk] at h; exact False.elim h
          | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
      have hTcInit : ∀ mT, td.mem (H2, ext) stRaw rt 0#64 envPtr mT →
          ∃ Ftc, (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ Ftc) mT := by
        intro mT hmT; unfold LkDecodeTcStateData.mem at hmT
        obtain ⟨F0, hm0⟩ := sep_ex_l.mp (sep_mono (P := td.c0.mem (H2, ext) (stRaw + 40#64))
          (fun _ => hEm) (by fperm hmT))
        obtain ⟨F1, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.c1.mem (H2, ext) (stRaw + 64#64))
          (fun _ => hEm) (by fperm hm0))
        obtain ⟨F2, hm2⟩ := sep_ex_l.mp (sep_mono (P := td.c2.mem (H2, ext) (stRaw + 88#64))
          (fun _ => hEm) (by fperm hm1))
        obtain ⟨F3, hm3t⟩ := sep_ex_l.mp (sep_mono (P := td.c3.mem (H2,
          ext) (stRaw + 112#64)) (fun _ => hEm) (by fperm hm2))
        obtain ⟨F4, hm4⟩ := sep_ex_l.mp (sep_mono (P := td.c4.mem (H2, ext) (stRaw + 136#64))
          (fun _ => hEm) (by fperm hm3t))
        obtain ⟨F5, hm5⟩ := sep_ex_l.mp (sep_mono (P := td.s0.mem (H2, ext) (stRaw + 160#64))
          (fun _ => hEp) (by fperm hm4))
        obtain ⟨F6, hm6⟩ := sep_ex_l.mp (sep_mono (P := td.s1.mem (H2, ext) (stRaw + 184#64))
          (fun _ => hEp) (by fperm hm5))
        refine ⟨F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6, ?_⟩
        have hTc : (TypeChecker.EngineWpState.lkTcStateMem stRaw rt 0#64 envPtr td.ngPfx td.ngIdx
            td.c0.es td.c0.cap td.c0.len td.c1.es td.c1.cap td.c1.len
            td.c2.es td.c2.cap td.c2.len td.c3.es td.c3.cap td.c3.len
            td.c4.es td.c4.cap td.c4.len td.s0.es td.s0.cap td.s0.len
            td.s1.es td.s1.cap td.s1.len td.envVer ⋆
            (F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6)) mT := by
          unfold TypeChecker.EngineWpState.lkTcStateMem; fperm hm6
        exact sep_mono (fun _ hm' => ⟨td.ngPfx, td.ngIdx, td.c0.es, td.c0.cap, td.c0.len,
          td.c1.es, td.c1.cap, td.c1.len, td.c2.es, td.c2.cap, td.c2.len,
          td.c3.es, td.c3.cap, td.c3.len, td.c4.es, td.c4.cap, td.c4.len,
          td.s0.es, td.s0.cap, td.s0.len, td.s1.es, td.s1.cap, td.s1.len, td.envVer,
          LkHeapMap.empty, [], List.nodup_nil,
          (fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩),
          (fun _ _ h => nomatch h), by simp only [lkHeapObjsMem, sep_emp]; exact hm'⟩) hTc
      obtain ⟨Ftc, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
        hTcInit (by dsimp only [F_ctx] at hmF; fperm hmF))
      have hm2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
        (fun _ => lkAddDeclTcOpsMem_to_region) (by fperm hm1)
      have hm3f := sep_mono (P := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32)
        (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw 0#64 mR fu lE pC mx)
        (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hm2)
      exact ⟨Ftc ⋆ F_extra, by dsimp only [SfDeclStepExtFrame]; fperm hm3f⟩
    exact sfV2Align_addDecl_quot_sound_uncond ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
      hRun.1 hGate hRef hDecl2
      (fun q hq => by dsimp only [bagAdd]; have := hRootsSub q hq; omega)
      hRun.2.2.2.1 hV2Full hSpCtx hExtCtx hExtSt hCtxInF hStInF hFctxToExt hm3' hInv3 hPre3

end

#assert_std3 sfV2Align_addDecl_quot_sound_uncond
#assert_std3 sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
