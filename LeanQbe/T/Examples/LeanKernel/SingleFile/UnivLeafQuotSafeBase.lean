/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Base for Real-C0 `lk_env_add_quot` Total Safety (`SingleFile/UnivLeafQuotSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 base
shard supporting real-C0 total-safety discharge of `lk_env_add_quot` (Second Half of
`SfAddDeclLeafUpdQuotSlot`) directly inside `sfCanonΓL1 lkSfRtLiveMod ro`:

1. **Layer-1 `sfCanonΓL1` Lifters (`0` mocks, `0` `Env.override`):**
   - `sfCanonΓL1_has_env_{is_quot_init,mark_quot_init,find_rt_local}`;
   - `sfCanonΓL1_has_env_{clean_valid_q,find_entry_state_q,is_entry_clean_q,set_entry_clean_q,
     mark_quot_clean4}`;
   - `sfCanonΓL1_has_{cinfo_is_induct,cinfo_val,induct_val_ctors,list_length}`;
   - `sfCanonΓL1_has_{is_exclusive,pset_init,pset_destroy,pset_contains,pset_insert,name_eq_alg,
     level_eq,level_list_eq}`.
2. **`lkDecodeModel.inv` + `LkDecodePreservesReach` & `sfSafeEnvInv` Step Lemmas:**
   - `lkDecodeInv_inc_reach`, `sfSafeEnv_{isQuotInit,markQuotInit,findRt,isEntryClean,
     setEntryClean,markQuotClean4}_step`;
   - Read-only `LiveCInfoIn` / `LiveListIn` extractors for `lean__check_eq_type`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.RbMap Runtime.Spec Runtime.Cert
open Runtime.ProofsLeanObj Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Decl Env.Environment Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Quot Env.Spec
open Env.ProofsDecl Env.ProofsDeclExtra Env.ProofsEnv Env.ProofsEnvMut
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open FullWpL1Clean
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivTcCicEnvWpBase UnivTcCicEnvWpLvlChk
open UnivArenaTotalSafetyWpBase UnivAddDeclOwned
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivAddDeclLeafTotalSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeBase leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Layer-1 `sfCanonΓL1` Lifters for `LkEnv`, `Decl`, `Std3CleanCache`, & `LevelEq` -/

theorem sfCanonΓL1_has_env_is_quot_init (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec := by
  have hEnv : List.Sublist [{ lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_is_quot_init") rfl
  have hSub : List.Sublist [{ lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }]
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hEnv
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [])
    (f := { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }) hSub
    (by t_kernel_rfl) lk_sf_env_is_quot_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_sf_env_is_quot_init_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_env_mark_quot_init (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec := by
  have hEnv : List.Sublist [lk_env_mark_quot_init] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_mark_quot_init") rfl
  have hSub : List.Sublist [lk_env_mark_quot_init] lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hEnv
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_mark_quot_init) hSub
    (by t_kernel_rfl) lk_env_mark_quot_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_mark_quot_init_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_env_find_rt_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec := by
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_sf_env_find_local") rfl
  have hRt : List.Sublist [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }]
      lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_find_rt") rfl
  have hSub : List.Sublist ([lk_sf_env_find_local] ++
      [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hEnv hRt
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_sf_env_find_local])
    (f := { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }) hSub
    (by t_kernel_rfl) lk_sf_env_find_rt_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_find_rt_local_wp _
      (UnivArenaDriverWpModeV.sfCanonΓL1_has_sf_env_find_local ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_clean_valid_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_clean_valid" lkEnvCleanValidSpec := by
  have hSc : List.Sublist [lk_env_clean_valid] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_clean_valid") rfl
  have hSub : List.Sublist [lk_env_clean_valid] lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_clean_valid) hSub
    (by t_kernel_rfl) lk_env_clean_valid_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_clean_valid_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_env_find_entry_state_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_entry_state" lkEnvFindEntryStateSpec := by
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hSc : List.Sublist [lk_env_find_entry_state] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_find_entry_state") rfl
  have hSub : List.Sublist ([lk_name_hash, lk_name_eq] ++ [lk_env_find_entry_state])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_env_find_entry_state) hSub (by t_kernel_rfl) lk_env_find_entry_state_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_find_entry_state_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_is_entry_clean_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec := by
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_entry_state" || f.name == "lk_env_is_entry_clean") rfl
  have hSub : List.Sublist ([lk_env_clean_valid, lk_env_find_entry_state] ++
      [lk_env_is_entry_clean]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_clean_valid, lk_env_find_entry_state])
    (f := lk_env_is_entry_clean) hSub (by t_kernel_rfl) lk_env_is_entry_clean_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_is_entry_clean_wp _ (sfCanonΓL1_has_env_clean_valid_q ro hnd)
      (sfCanonΓL1_has_env_find_entry_state_q ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_set_entry_clean_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_set_entry_clean" lkEnvSetEntryCleanSpec := by
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") rfl
  have hSub : List.Sublist ([lk_name_hash, lk_name_eq, lk_env_clean_valid] ++
      [lk_env_set_entry_clean]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid])
    (f := lk_env_set_entry_clean) hSub (by t_kernel_rfl) lk_env_set_entry_clean_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_set_entry_clean_wp _ (sfCanonΓL1_has_env_clean_valid_q ro hnd)
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_mark_quot_clean4 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec := by
  have hSc : List.Sublist [lk_env_set_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_set_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hSub : List.Sublist ([lk_env_set_entry_clean] ++ [lk_env_mark_quot_clean4])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_set_entry_clean])
    (f := lk_env_mark_quot_clean4) hSub (by t_kernel_rfl) lk_env_mark_quot_clean4_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_mark_quot_clean4_wp _ (sfCanonΓL1_has_env_set_entry_clean_q ro hnd)
      xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_is_induct (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32) := by
  have hO : List.Sublist [lk_obj_tag] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_obj_tag") rfl
  have hCore : List.Sublist [lk_obj_tag] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_cinfo_is_induct] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_cinfo_is_induct") rfl
  have hSub : List.Sublist ([lk_obj_tag] ++ [lk_cinfo_is_induct]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag]) (f := lk_cinfo_is_induct) hSub
    (by t_kernel_rfl) lk_cinfo_is_induct_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_is_induct_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_val (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_val" lkCinfoValSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_cinfo_val] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_cinfo_val") rfl
  have hSub : List.Sublist ([lk_ctor_get] ++ [lk_cinfo_val]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_cinfo_val) hSub
    (by t_kernel_rfl) lk_cinfo_val_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_val_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_induct_val_ctors (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_ctors" (lkFieldGetSpec 4) := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_induct_val_ctors] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_induct_val_ctors") rfl
  have hSub : List.Sublist ([lk_ctor_get] ++ [lk_induct_val_ctors]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_induct_val_ctors) hSub
    (by t_kernel_rfl) lk_induct_val_ctors_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_induct_val_ctors_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_list_length (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_length" lkListLengthSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_list_length] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_length") rfl
  have hSub : List.Sublist ([lk_ctor_get] ++ [lk_list_length]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_list_length) hSub
    (by t_kernel_rfl) lk_list_length_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_list_length_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_is_exclusive (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_is_exclusive" lkIsExclusiveSpec := by
  have hO : List.Sublist [lk_is_exclusive] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_is_exclusive") rfl
  have hCore : List.Sublist [lk_is_exclusive] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_is_exclusive)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_is_exclusive_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_is_exclusive_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_pset_init (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_pset_init)
    (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_pset_destroy (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_destroy" lkPsetDestroySpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_pset_destroy)
    (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_pset_contains (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_contains" lkPsetContainsSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_pset_contains)
    (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_pset_insert (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_pset_insert" lkPsetInsertSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_pset_insert)
    (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

theorem sfCanonΓL1_has_name_eq_alg (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_string_eq, lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_string_eq" || f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have h1 : List.Sublist ([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (List.nil_sublist c0MultiHeapMod.fns).append (List.nil_sublist lkMpzLimbPrims)
    simpa only [List.nil_append] using (hL.append hO).append hMpz
  have hNameMod : List.Sublist lkNameMod.fns lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact (List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))
  have hCore : List.Sublist
      ([lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash] ++ [lk_name_eq])
      lkCoreFullMod.fns := by
    have h2 : List.Sublist
        (([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) ++ [lk_string_eq, lk_name_hash, lk_name_eq])
        lkNameMod.fns := h1.append hNm
    simpa only [List.cons_append, List.nil_append] using h2.trans hNameMod
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash])
    (f := lk_name_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_name_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => Core.ProofsCoreAlgName.lk_name_eq_wp _
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_string_eq ro hnd)
      (sfCanonΓL1_has_nat_beq ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_level_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_eq" lkLevelEqSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_data, lk_level_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_level_data" || f.name == "lk_level_eq") rfl
  have hCore : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get, lk_name_eq, lk_level_data] ++ [lk_level_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hO hN hL (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_name_eq, lk_level_data]) (f := lk_level_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_eq_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_level_data ro hnd) (sfCanonΓL1_has_name_eq_alg ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_level_list_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_list_eq" lkLevelListEqSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_ctor_get") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_level_eq] ++ [lk_level_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_level_eq]) (f := lk_level_list_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_list_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_list_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_level_eq ro hnd) xs m Q _ hs)

/-! ## 2. `lkDecodeModel.inv` + `LkDecodePreservesReach` & `sfSafeEnvInv` Step Lemmas -/

theorem lkDecodeInv_inc_reach {rt o : BitVec 64} {st : DecodeSt} {roots : Bag}
    {KeepRaw : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hlive : LkDecodeLiveAt st.1 o)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hk : ∀ (st' : DecodeSt) (m' : Mem 64),
      LkDecodePreservesReach st st' roots KeepRaw →
      (st.1 ⊆_heap st'.1) →
      (∀ ptr sz tok, lkDecodeModel.rawLive st ptr sz tok →
        lkDecodeModel.rawLive st' ptr sz tok) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle o) roots) ⋆ R) m' → Q () m') :
    lkIncSpec (o, ()) m Q X :=
  lkDecodeInv_inc_live hlive hm fun st' m' hpr _ hle hm' =>
    hk st' m' ⟨⟨hpr.1, fun ptr sz tok _ hrl => hpr.2 ptr sz tok hrl⟩,
      fun p o' _ ho => hle p o' trivial ho⟩ hle hpr.2 hm'

theorem sfSafeEnv_isQuotInit_step {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ qi : BitVec 32, (qi = 0#32 ∨ qi = 1#32) → Q (qi, ()) m) :
    lkSfEnvIsQuotInitSpec (envRaw, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvIsQuotInitSpec]
  rw [ite_eq_right hEnv.1]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
    by_cases hb : (d.qi &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hb]; exact hQ 1#32 (Or.inr rfl)
    · rw [ite_eq_right hb]; exact hQ 0#32 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    rw [(hEnv.2.2 hes).2.2.2.2.2.1] at hEm
    have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (lkEnvSlots d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
         Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; framecalc using t
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
    by_cases hb : (d.qi &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hb]; exact hQ 1#32 (Or.inr rfl)
    · rw [ite_eq_right hb]; exact hQ 0#32 (Or.inl rfl)

theorem sfSafeEnv_markQuotInit_step {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv st envRaw d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ (d' : LkDecodeEnvData) (m' : Mem 64),
      sfSafeEnvInv st envRaw d' → d'.bag = d.bag →
      (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ d'.mem st envRaw ⋆ R) m' → Q () m') :
    lkEnvMarkQuotInitSpec (envRaw, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkEnvMarkQuotInitSpec]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  let d' : LkDecodeEnvData := { d with qi := d.qi ||| 1#32, ver := d.ver + 1#64 }
  have hEnv' : sfSafeEnvInv st envRaw d' := hEnv
  have hBag' : d'.bag = d.bag := rfl
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨d.qi, d.ver, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM,
      fun m' hm' => ?_⟩
    have hM' : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs (d.qi ||| 1#32) d.tl (d.ver + 1#64)
        0#64 d.upGen ⋆ Eq mRest) m' := by
      unfold lkEnvFullMem lkEnvStructMem; framecalc using hm'
    obtain ⟨m1', m2', hu', hd', h1', rfl⟩ := sep_iff.mp hM'
    have hEm' : d'.mem st envRaw m1' := by
      unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_left hes]
      exact ⟨hEm.1, hEm.2.1, h1'⟩
    exact hQ d' m' hEnv' hBag' (by
      have t : (d'.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ R)) m' :=
        sep_iff.mpr ⟨m1', mRest, hu', hd', hEm', hRest⟩
      framecalc using t)
  · rw [ite_eq_right hes] at hEm
    have htok := (hEnv.2.2 hes).2.2.2.2.2.1
    rw [htok] at hEm
    have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (lkEnvSlots d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
         Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; framecalc using t
    refine ⟨d.qi, d.ver, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM,
      fun m' hm' => ?_⟩
    have hM' : ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs (d.qi ||| 1#32) d.tl (d.ver + 1#64)
        0#64 d.upGen ⋆ lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
        Eq mRest) m' := by
      unfold lkEnvFullMem lkEnvStructMem; framecalc using hm'
    obtain ⟨m1', m2', hu', hd', h1', rfl⟩ := sep_iff.mp hM'
    have hEm' : d'.mem st envRaw m1' := by
      unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
      exact ⟨hEm.1, hEm.2.1, h1'⟩
    exact hQ d' m' hEnv' hBag' (by
      have t : (d'.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ R)) m' :=
        sep_iff.mpr ⟨m1', mRest, hu', hd', hEm', hRest⟩
      framecalc using t)

theorem sfSafeEnv_findRt_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn st.1 ci ciV) → Q (ci, ()) m) :
    lkSfEnvFindRtLocalSpec (rt, pool, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec]
  have hup := lkDecodeInv_liveName_to_upNameAt (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta (by framecalc using hm :
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by framecalc using hAll, hup, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none => dsimp only; exact hQ 0#64 (Or.inl rfl)
    | some j =>
      dsimp only
      have hj := UnivAddDeclCoreWpTable.lkEnvFindSlot_some_props hpr
      have hjlt : j < d.slots.length := hj.1
      have hget : d.slots[j]! = d.slots[j]'hjlt := getElem!_pos d.slots j hjlt
      rw [hget]
      obtain ⟨_, ciV, _, _, hCi, _⟩ := hliveS _ (List.getElem_mem hjlt) hj.2.1
      exact hQ _ (Or.inr ⟨ciV, hCi⟩)

theorem sfSafeEnv_isEntryClean_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) → Q (rc, ()) m) :
    lkEnvIsEntryCleanSpec (pool, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkEnvIsEntryCleanSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right hEnv.1]
  have hup := lkDecodeInv_liveName_to_upNameAt (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hNm
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    by_cases hcv : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hcv, ite_eq_right (by decide)]
      dsimp only [lkEnvFindEntryStateSpec]
      rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
      rw [ite_eq_left (Or.inl rfl)]
      exact hQ 0#32 (Or.inl rfl)
    · rw [ite_eq_right hcv, ite_eq_left rfl]; exact hQ 0#32 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta (by framecalc using hm :
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    by_cases hcv : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hcv, ite_eq_right (by decide)]
      dsimp only [lkEnvFindEntryStateSpec]
      rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll,
        ?_⟩
      rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
      refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by framecalc using hAll, hup, hMeta, ?_⟩
      cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
          (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
      | none => dsimp only; exact hQ 0#32 (Or.inl rfl)
      | some j =>
        dsimp only
        by_cases hbit : ((d.slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64
        · rw [ite_eq_left hbit]; exact hQ 1#32 (Or.inr rfl)
        · rw [ite_eq_right hbit]; exact hQ 0#32 (Or.inl rfl)
    · rw [ite_eq_right hcv, ite_eq_left rfl]; exact hQ 0#32 (Or.inl rfl)

private theorem bv_or_clean_and3 (s : BitVec 64) :
    ((s ||| 0x0000000100000000#64) &&& 3#64) = (s &&& 3#64) := by
  rw [BitVec.and_or_distrib_right,
    show (0x0000000100000000#64 &&& 3#64) = 0#64 by decide, BitVec.or_zero]

private theorem countP_set_eq {α : Type _} (p : α → Bool) :
    ∀ (xs : List α) (j : Nat) (hj : j < xs.length) (v : α),
      p v = p (xs[j]'hj) → (xs.set j v).countP p = xs.countP p
  | [], _, hj, _, _ => by cases hj
  | x :: xs, 0, _, v, hv => by simp [List.set, List.countP_cons, hv]
  | x :: xs, j + 1, hj, v, hv => by
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at hv ⊢
    rw [countP_set_eq p xs j (Nat.lt_of_succ_lt_succ hj) v hv]

private theorem bagOfEnvSlots_set_clean :
    ∀ (xs : List LkEnvSlot) (j : Nat) (hj : j < xs.length),
      let s := xs[j]'hj
      bagOfEnvSlots (xs.set j { s with state := s.state ||| 0x0000000100000000#64 }) =
        bagOfEnvSlots xs
  | [], _, hj => by cases hj
  | x :: xs, 0, _ => by
    dsimp only [List.set, List.getElem_cons_zero, bagOfEnvSlots]
    rw [bv_or_clean_and3]
  | x :: xs, j + 1, hj => by
    dsimp only [List.set_cons_succ, List.getElem_cons_succ, bagOfEnvSlots]
    rw [bagOfEnvSlots_set_clean xs j (Nat.lt_of_succ_lt_succ hj)]

private theorem sfSafeEnvInv_set_clean {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    (hEnv : sfSafeEnvInv st envRaw d) (hes : d.es ≠ 0#64) {j : Nat} (hj : j < d.slots.length) :
    let s := d.slots[j]'hj
    let d' : LkDecodeEnvData :=
      { d with slots := d.slots.set j { s with state := s.state ||| 0x0000000100000000#64 } }
    sfSafeEnvInv st envRaw d' ∧ d'.bag = d.bag := by
  intro s d'
  have hBag : d'.bag = d.bag := bagOfEnvSlots_set_clean d.slots j hj
  refine ⟨⟨hEnv.1, fun h => absurd h hes, fun _ => ?_⟩, hBag⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hEnv.2.2 hes
  have hlen : d'.slots.length = d.slots.length := List.length_set
  have hElem : ∀ (i : Nat) (hi : i < d.slots.length),
      ((d'.slots[i]'(hlen ▸ hi)).state &&& 3#64) = ((d.slots[i]'hi).state &&& 3#64) ∧
      (d'.slots[i]'(hlen ▸ hi)).name = (d.slots[i]'hi).name ∧
      (d'.slots[i]'(hlen ▸ hi)).cinfo = (d.slots[i]'hi).cinfo ∧
      (d'.slots[i]'(hlen ▸ hi)).hash = (d.slots[i]'hi).hash := by
    intro i hi
    by_cases hij : i = j
    · subst hij; simp [d', s, bv_or_clean_and3]
    · simp [d', List.getElem_set_ne (Ne.symm hij)]
  have hUsed : lkEnvCountUsed d'.slots = d.len.toNat := by
    rw [← h8]; exact countP_set_eq (fun x => (x.state &&& 3#64) == 1#64) d.slots j hj
      { s with state := s.state ||| 0x0000000100000000#64 }
      (by dsimp only; rw [bv_or_clean_and3])
  have hTombs : lkEnvCountTombs d'.slots = d.tombs.toNat := by
    rw [← h9]; exact countP_set_eq (fun x => (x.state &&& 3#64) == 2#64) d.slots j hj
      { s with state := s.state ||| 0x0000000100000000#64 }
      (by dsimp only; rw [bv_or_clean_and3])
  have hProbe : LkEnvProbeWf d'.slots := by
    intro k hk hku
    dsimp only
    intro d0 hd0
    have hk0 : k < d.slots.length := hlen ▸ hk
    have hke := hElem k hk0
    have hku0 : ((d.slots[k]'hk0).state &&& 3#64) = 1#64 := hke.1.symm.trans hku
    have hidx : ((d'.slots[k]'hk).hash.toNat % d'.slots.length + d0) % d'.slots.length =
        ((d.slots[k]'hk0).hash.toNat % d.slots.length + d0) % d.slots.length := by
      rw [hke.2.2.2, hlen]
    have hlt0 : ((d.slots[k]'hk0).hash.toNat % d.slots.length + d0) % d.slots.length <
        d.slots.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk0)
    have hlt0' : ((d.slots[k]'hk0).hash.toNat % d.slots.length + d0) % d.slots.length <
        d'.slots.length := by rw [hlen]; exact hlt0
    have hBase := h10 k hk0 hku0 d0 (by simpa only [hlen, hke.2.2.2] using hd0)
    have hSt := (hElem _ hlt0).1
    have hNe : ((d'.slots[(d.slots[k].hash.toNat % d.slots.length + d0) %
        d.slots.length]'hlt0').state &&& 3#64) ≠ 0#64 :=
      fun h => hBase (hSt.symm.trans h)
    simpa only [hidx] using hNe
  refine ⟨h1, h2, h3, h4, h5, h6, hlen.trans h7, hUsed, hTombs, hProbe, ?_, ?_, ?_⟩
  · intro x hx hxu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi0 : i < d.slots.length := hlen ▸ hi
    have he := hElem i hi0
    obtain ⟨nm, ci, hNm, hh, hCi, heq⟩ := h11 _ (List.getElem_mem hi0) (he.1.symm.trans hxu)
    exact ⟨nm, ci, he.2.1.symm ▸ hNm, he.2.2.2.trans hh, he.2.2.1.symm ▸ hCi, heq⟩
  · intro x hx hxu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi0 : i < d.slots.length := hlen ▸ hi
    have he := hElem i hi0
    exact he.2.1.trans (h12 _ (List.getElem_mem hi0) fun h => hxu (he.1.trans h))
  · intro i k hi hk hui huk nm hni hnk
    have hi0 : i < d.slots.length := hlen ▸ hi
    have hk0 : k < d.slots.length := hlen ▸ hk
    have hei := hElem i hi0
    have hek := hElem k hk0
    exact h13 i k hi0 hk0 (hei.1.symm.trans hui) (hek.1.symm.trans huk) nm
      (hei.2.1 ▸ hni) (hek.2.1 ▸ hnk)

theorem sfSafeEnv_setEntryClean_step {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ (rc : BitVec 32) (d' : LkDecodeEnvData) (m' : Mem 64),
      sfSafeEnvInv st envRaw d' → d'.bag = d.bag →
      (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ d'.mem st envRaw ⋆ R) m' → Q (rc, ()) m') :
    lkEnvSetEntryCleanSpec (pool, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkEnvSetEntryCleanSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right hEnv.1]
  have hup := lkDecodeInv_liveName_to_upNameAt (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hNm
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    by_cases hcv : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hcv, ite_eq_right (not_or.mpr ⟨by decide, hup.ne_zero⟩)]
      refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
      rw [ite_eq_left (Or.inl rfl)]
      exact hQ 0#32 d m hEnv rfl hm
    · rw [ite_eq_right hcv, ite_eq_left (Or.inl rfl)]
      exact hQ 0#32 d m hEnv rfl hm
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨hrawEs, hszEs, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta (by framecalc using hm :
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    by_cases hcv : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hcv, ite_eq_right (not_or.mpr ⟨by decide, hup.ne_zero⟩)]
      refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll,
        ?_⟩
      rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
      refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by framecalc using hAll, hup, hMeta, ?_⟩
      cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
          (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
      | none => exact hQ 0#32 d m hEnv rfl hm
      | some j =>
        intro m2 hm2
        have hjlt : j < d.slots.length := (UnivAddDeclCoreWpTable.lkEnvFindSlot_some_props hpr).1
        have hget : d.slots[j]! = d.slots[j]'hjlt := getElem!_pos d.slots j hjlt
        rw [hget] at hm2
        obtain ⟨hEnv', hBag'⟩ := sfSafeEnvInv_set_clean hEnv hes hjlt
        let s := d.slots[j]'hjlt
        let d' : LkDecodeEnvData :=
          { d with slots := d.slots.set j { s with state := s.state ||| 0x0000000100000000#64 } }
        have hM2 : ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            lkEnvSlots d.es d'.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
            Eq mRest) m2 := by framecalc using hm2
        obtain ⟨m1', _, hu', hd', h1', rfl⟩ := sep_iff.mp hM2
        have hEm' : d'.mem st envRaw m1' := by
          unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
          exact ⟨List.length_set.trans hrawEs, hszEs, h1'⟩
        exact hQ 1#32 d' m2 hEnv' hBag' (by
          have t : (d'.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ R)) m2 :=
            sep_iff.mpr ⟨m1', mRest, hu', hd', hEm', hBag'.symm ▸ hRest⟩
          framecalc using t)
    · rw [ite_eq_right hcv, ite_eq_left (Or.inl rfl)]
      exact hQ 0#32 d m hEnv rfl hm

theorem sfSafeEnv_markQuotClean4_step {rt pool envRaw nmQ nmMk nmL nmI : BitVec 64}
    {vQ vMk vL vI : LkName} {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv st envRaw d)
    (hQ1 : LiveNameIn st.1 nmQ vQ) (hMk : LiveNameIn st.1 nmMk vMk)
    (hL : LiveNameIn st.1 nmL vL) (hI : LiveNameIn st.1 nmI vI)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hK : ∀ (d' : LkDecodeEnvData) (m' : Mem 64),
      sfSafeEnvInv st envRaw d' → d'.bag = d.bag →
      (lkDecodeModel.inv rt st (bagAdd d'.bag roots) ⋆ d'.mem st envRaw ⋆ R) m' → Q () m') :
    lkEnvMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvMarkQuotClean4Spec, scCps]
  exact sfSafeEnv_setEntryClean_step hEnv hQ1 hm fun _ d1 m1 hE1 hB1 hm1 =>
    sfSafeEnv_setEntryClean_step hE1 hMk hm1 fun _ d2 m2 hE2 hB2 hm2 =>
    sfSafeEnv_setEntryClean_step hE2 hL hm2 fun _ d3 m3 hE3 hB3 hm3 =>
    sfSafeEnv_setEntryClean_step hE3 hI hm3 fun _ d4 m4 hE4 hB4 hm4 =>
      hK d4 m4 hE4 (hB4.trans (hB3.trans (hB2.trans hB1))) hm4

/-! ## 3. Read-Only `LiveCInfoIn` & `LiveListIn` Extractors for `lean__check_eq_type` -/

private theorem twoZoneCtor_heap {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ o : LkHeapObj, H p = some o ∧ o.hdr.tag.toNat = tag ∧
      o.hdr.other.toNat = objs.length ∧ o.pay = .ctor objs sc := by
  rcases hc.2.2 with h | ⟨_, hp, _⟩
  · exact h
  · cases hp

theorem liveList_to_chain {α : Type _} {P : BitVec 64 → α → Prop} {rt : BitVec 64}
    {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes st.1 LkPersistMap.empty (fun v q => P q v) xs p →
      lkListChainAt xs.length p m
  | [], p, h => by rw [h]; dsimp only [List.length, lkListChainAt]; decide
  | _ :: tl, p, h => by
    rcases h with ⟨hdP, tlP, hc, _, htl⟩
    obtain ⟨o, ho, _, _, hpay⟩ := twoZoneCtor_heap hc
    obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_lt hm ho
    obtain ⟨F1, htlC⟩ := lkHeapObj_ctor_field_sep hpay hF 1 (by simp)
    refine ⟨hc.2.1, tlP, F1, ?_, liveList_to_chain hm htl⟩
    simpa only [show (8#64 + BitVec.ofNat 64 (1 * 8) : BitVec 64) = 16#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using htlC

theorem sfList_length_step {α : Type _} {P : BitVec 64 → α → Prop} {rt p : BitVec 64}
    {xs : List α} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hL : LkListRealizes st.1 LkPersistMap.empty (fun v q => P q v) xs p)
    (hQ : Q (BitVec.ofNat 64 xs.length, ()) m) :
    lkListLengthSpec (p, ()) m Q (fun _ _ _ _ => False) :=
  ⟨xs.length, liveList_to_chain hm hL, hQ⟩

theorem sfList_head_step {α : Type _} {P : BitVec 64 → α → Prop} {rt p : BitVec 64}
    {x : α} {xs : List α} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hL : LkListRealizes st.1 LkPersistMap.empty (fun v q => P q v) (x :: xs) p)
    (hQ : ∀ hd : BitVec 64, P hd x → Q (hd, ()) m) :
    lkListHeadSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  rcases hL with ⟨hdP, tlP, hc, hx, _⟩
  obtain ⟨o, ho, _, _, hpay⟩ := twoZoneCtor_heap hc
  obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_lt hm ho
  obtain ⟨F0, hhdC⟩ := lkHeapObj_ctor_field_sep hpay hF 0 (by simp)
  dsimp only [lkListHeadSpec]
  refine ⟨hdP, F0, ?_, hQ hdP hx⟩
  simpa only [show (8#64 + BitVec.ofNat 64 (0 * 8) : BitVec 64) = 8#64 from rfl,
    BitVec.add_assoc, List.getElem_cons_zero] using hhdC

theorem sfCinfo_isInduct_step {rt p : BitVec 64} {ci : LkConstInfo} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p ci)
    (hQ : ∀ rc : BitVec 32,
      (rc = 0#32 ∨ (rc = 1#32 ∧ ∃ iv : LkInductiveVal, ci = .inductInfo iv)) → Q (rc, ()) m) :
    lkCinfoIsKindSpec 5#32 (p, ()) m Q (fun _ _ _ _ => False) := by
  have hExt : ∃ (tag : Nat) (vp : BitVec 64),
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag [vp] [] ∧
      (tag = 5 ↔ ∃ iv, ci = .inductInfo iv) := by
    cases ci with
    | axInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨0, vp, hc, by simp⟩
    | defnInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨1, vp, hc, by simp⟩
    | thmInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨2, vp, hc, by simp⟩
    | opaqueInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨3, vp, hc, by simp⟩
    | quotInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨4, vp, hc, by simp⟩
    | inductInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨5, vp, hc, by simp⟩
    | ctorInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨6, vp, hc, by simp⟩
    | recInfo v => rcases hCi with ⟨vp, hc, _⟩; exact ⟨7, vp, hc, by simp⟩
  obtain ⟨tag, vp, hc, hiff⟩ := hExt
  obtain ⟨o, ho, htag, _, _⟩ := twoZoneCtor_heap hc
  obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_lt hm ho
  obtain ⟨F', hHdr⟩ := lkHeapObj_hdr_sep hF
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  rw [ite_eq_right (by rw [hc.2.1]; decide)]
  refine ⟨o.hdr, F', hHdr, ?_⟩
  by_cases h5 : o.hdr.tag.setWidth 32 = 5#32
  · have hb5 : (o.hdr.tag.setWidth 32 == 5#32) = true := beq_iff_eq.mpr h5
    rw [ite_eq_left hb5]
    have ht5 : tag = 5 := by
      have h1 := congrArg BitVec.toNat h5
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      have hlt : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
      omega
    exact hQ 1#32 (Or.inr ⟨rfl, hiff.mp ht5⟩)
  · have hb5 : ¬ ((o.hdr.tag.setWidth 32 == 5#32) = true) := fun h => h5 (beq_iff_eq.mp h)
    rw [ite_eq_right hb5]; exact hQ 0#32 (Or.inl rfl)

theorem sfCinfo_cval_extract {rt p : BitVec 64} {ci : LkConstInfo} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p ci) :
    ∃ (vp cv nmP lpsP tyP : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop),
      (cell64 (p + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧
      (cell64 (cv + 16#64) lpsP ⋆ R3) m ∧ (cell64 (cv + 24#64) tyP ⋆ R4) m ∧
      LiveNameIn st.1 nmP ci.name ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
        ci.levelParams lpsP ∧
      LiveExprIn st.1 tyP ci.type := by
  have hCv : ∃ (vp cv : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (p + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧
      ci.toConstantVal.Realizes st.1 LkPersistMap.empty cv := by
    have get0 : ∀ {q v0 : BitVec 64} {t : Nat} {os : List (BitVec 64)} {sc : List UInt8},
        LkTwoZoneCtor st.1 LkPersistMap.empty q t (v0 :: os) sc →
        ∃ R0, (cell64 (q + 8#64) v0 ⋆ R0) m := by
      intro q v0 t os sc hc
      obtain ⟨o, ho, _, _, hpay⟩ := twoZoneCtor_heap hc
      obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_lt hm ho
      obtain ⟨F0, hC⟩ := lkHeapObj_ctor_field_sep hpay hF 0 (by simp)
      exact ⟨F0, by simpa only [show (8#64 + BitVec.ofNat 64 (0 * 8) : BitVec 64) = 8#64 from rfl,
        BitVec.add_assoc, List.getElem_cons_zero] using hC⟩
    cases ci with
    | axInfo v =>
      rcases hCi with ⟨vp, hc1, cv, hc2, hcv⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | defnInfo v =>
      rcases hCi with ⟨vp, hc1, cv, _, _, _, hc2, hcv, _, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | thmInfo v =>
      rcases hCi with ⟨vp, hc1, cv, _, _, hc2, hcv, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | opaqueInfo v =>
      rcases hCi with ⟨vp, hc1, cv, _, _, hc2, hcv, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | quotInfo v =>
      rcases hCi with ⟨vp, hc1, cv, hc2, hcv⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | inductInfo v =>
      rcases hCi with ⟨vp, hc1, _, cv, _, _, _, _, _, hc2, hcv, _, _, _, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | ctorInfo v =>
      rcases hCi with ⟨vp, hc1, cv, _, _, _, _, hc2, hcv, _, _, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
    | recInfo v =>
      rcases hCi with ⟨vp, hc1, cv, _, _, _, _, _, _, hc2, hcv, _, _, _, _, _, _⟩
      obtain ⟨R1, h1⟩ := get0 hc1; obtain ⟨R2, h2⟩ := get0 hc2
      exact ⟨vp, cv, R1, R2, h1, h2, hcv⟩
  obtain ⟨vp, cv, R1, R2, h1, h2, hcv⟩ := hCv
  rcases hcv with ⟨nmP, lpsP, tyP, hccv, hNm, hLps, hTy⟩
  obtain ⟨o, ho, _, _, hpay⟩ := twoZoneCtor_heap hccv
  obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_lt hm ho
  obtain ⟨R3, h3⟩ := lkHeapObj_ctor_field_sep hpay hF 1 (by simp)
  obtain ⟨R4, h4⟩ := lkHeapObj_ctor_field_sep hpay hF 2 (by simp)
  exact ⟨vp, cv, nmP, lpsP, tyP, R1, R2, R3, R4, h1, h2,
    by simpa only [show (8#64 + BitVec.ofNat 64 (1 * 8) : BitVec 64) = 16#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using h3,
    by simpa only [show (8#64 + BitVec.ofNat 64 (2 * 8) : BitVec 64) = 24#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using h4,
    hNm, hLps, hTy⟩

theorem sfCinfo_lparams_step {rt p : BitVec 64} {ci : LkConstInfo} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p ci)
    (hQ : ∀ lpsP : BitVec 64,
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
        ci.levelParams lpsP → Q (lpsP, ()) m) :
    lkCinfoCValFieldSpec 1 (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨vp, cv, _, lpsP, _, R1, R2, R3, _, h1, h2, h3, _, _, hLps, _⟩ :=
    sfCinfo_cval_extract hm hCi
  exact ⟨vp, cv, lpsP, R1, R2, R3, h1, h2, h3, hQ lpsP hLps⟩

theorem sfCinfo_type_step {rt p : BitVec 64} {ci : LkConstInfo} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p ci)
    (hQ : ∀ tyP : BitVec 64, LiveExprIn st.1 tyP ci.type → Q (tyP, ()) m) :
    lkCinfoCValFieldSpec 2 (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨vp, cv, _, _, tyP, R1, R2, _, R4, h1, h2, _, h4, _, _, hTy⟩ :=
    sfCinfo_cval_extract hm hCi
  exact ⟨vp, cv, tyP, R1, R2, R4, h1, h2, h4, hQ tyP hTy⟩

theorem sfCinfo_inductVal_ctors_extract {rt p : BitVec 64} {iv : LkInductiveVal} {st : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p (.inductInfo iv)) :
    ∃ (vp ctP : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (p + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 40#64) ctP ⋆ R2) m ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
        iv.ctors ctP := by
  rcases hCi with ⟨vp, hc1, _, _, _, _, _, ctP, _, hc2, _, _, _, _, hCt, _⟩
  obtain ⟨o1, ho1, _, _, hp1⟩ := twoZoneCtor_heap hc1
  obtain ⟨F1, hF1⟩ := lkDecodeInv_obj_sep_lt hm ho1
  obtain ⟨R1, h1⟩ := lkHeapObj_ctor_field_sep hp1 hF1 0 (by simp)
  obtain ⟨o2, ho2, _, _, hp2⟩ := twoZoneCtor_heap hc2
  obtain ⟨F2, hF2⟩ := lkDecodeInv_obj_sep_lt hm ho2
  obtain ⟨R2, h2⟩ := lkHeapObj_ctor_field_sep hp2 hF2 4 (by simp)
  exact ⟨vp, ctP, R1, R2,
    by simpa only [show (8#64 + BitVec.ofNat 64 (0 * 8) : BitVec 64) = 8#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_zero] using h1,
    by simpa only [show (8#64 + BitVec.ofNat 64 (4 * 8) : BitVec 64) = 40#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using h2,
    hCt⟩

end

#assert_std3 sfCanonΓL1_has_env_is_quot_init
#assert_std3 sfCanonΓL1_has_env_mark_quot_init
#assert_std3 sfCanonΓL1_has_env_find_rt_local
#assert_std3 sfCanonΓL1_has_env_clean_valid_q
#assert_std3 sfCanonΓL1_has_env_find_entry_state_q
#assert_std3 sfCanonΓL1_has_env_is_entry_clean_q
#assert_std3 sfCanonΓL1_has_env_set_entry_clean_q
#assert_std3 sfCanonΓL1_has_env_mark_quot_clean4
#assert_std3 sfCanonΓL1_has_cinfo_is_induct
#assert_std3 sfCanonΓL1_has_cinfo_val
#assert_std3 sfCanonΓL1_has_induct_val_ctors
#assert_std3 sfCanonΓL1_has_list_length
#assert_std3 sfCanonΓL1_has_is_exclusive
#assert_std3 sfCanonΓL1_has_pset_init
#assert_std3 sfCanonΓL1_has_pset_destroy
#assert_std3 sfCanonΓL1_has_pset_contains
#assert_std3 sfCanonΓL1_has_pset_insert
#assert_std3 sfCanonΓL1_has_name_eq_alg
#assert_std3 sfCanonΓL1_has_level_eq
#assert_std3 sfCanonΓL1_has_level_list_eq
#assert_std3 lkDecodeInv_inc_reach
#assert_std3 sfSafeEnv_isQuotInit_step
#assert_std3 sfSafeEnv_markQuotInit_step
#assert_std3 sfSafeEnv_findRt_step
#assert_std3 sfSafeEnv_isEntryClean_step
#assert_std3 sfSafeEnv_setEntryClean_step
#assert_std3 sfSafeEnv_markQuotClean4_step
#assert_std3 liveList_to_chain
#assert_std3 sfList_length_step
#assert_std3 sfList_head_step
#assert_std3 sfCinfo_isInduct_step
#assert_std3 sfCinfo_cval_extract
#assert_std3 sfCinfo_lparams_step
#assert_std3 sfCinfo_type_step
#assert_std3 sfCinfo_inductVal_ctors_extract

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
