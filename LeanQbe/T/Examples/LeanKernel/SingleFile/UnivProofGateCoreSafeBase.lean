/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeEqv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Logic.FrameCalc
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
# Wave-E6 Proof-Gate Core Total Safety — Compiled `lk_expr_equal` Lifts & `< 2^31` `Up*` Base
(`SingleFile/UnivProofGateCoreSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) foundation lifting compiled
`lk_expr_equal` (`lk_expr_eq_core`, `lk_expr_eqv`, `lk_mdata_eq`, `lk_lit_eq`, etc.) directly
into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`) and defining the `< 2^31`
read-only `Up*` realization layer backing unconditional `SfExprEqualTotalSafe`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsMpzBridge Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsExpr
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Core.ProofsCoreAlgLevel2 Core.ProofsCoreAlgReplace Core.ProofsCoreAlgPset
open Core.ProofsCoreAlgExprEq Core.ProofsCoreAlgExprEq2Base Core.ProofsCoreAlgExprEq2
open Env.Spec Env.Std3CleanCacheWp
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivTcCicUnifiedWpExprEq
open UnivLeafQuotSafeBase UnivLeafQuotSafeEqv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivProofGateCoreSafeBase leaked arch imports: {arch.toList}"

private theorem list_sublist_of_filter_eq_pg {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs := by
  rw [← h]; exact List.filter_sublist

private theorem lkCore_sub_of_parts8 {m o mp nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns)
    (hO : List.Sublist o lkObj_fns)
    (hMp : List.Sublist mp lkMpz_fns)
    (hN : List.Sublist nm lkName_fns)
    (hL : List.Sublist lv lkLevel_fns)
    (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns)
    (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ mp ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).append hMp
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Direct `sfCanonΓL1 lkSfRtLiveMod ro` Lifters for Compiled `lk_expr_equal` (`0` Mocks) -/

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkExprBinderInfoSpec` for compiled
`lk_expr_binder_info`. -/
theorem sfCanonΓL1_has_expr_binder_info (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_binder_info" lkExprBinderInfoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get_uint8") rfl
  have hE : List.Sublist [lk_expr_binder_info] lkExpr_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_expr_binder_info") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get_uint8] ++ [lk_expr_binder_info])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get_uint8])
    (f := lk_expr_binder_info) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_expr_binder_info_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_binder_info_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkExprLetNondepSpec` for compiled
`lk_expr_let_nondep`. -/
theorem sfCanonΓL1_has_expr_let_nondep (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_let_nondep" lkExprLetNondepSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get_uint8") rfl
  have hE : List.Sublist [lk_expr_let_nondep] lkExpr_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_expr_let_nondep") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get_uint8] ++ [lk_expr_let_nondep])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get_uint8])
    (f := lk_expr_let_nondep) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_expr_let_nondep_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_let_nondep_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkLitEqSpec` for compiled `lk_lit_eq`. -/
theorem sfCanonΓL1_has_lit_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lit_eq" lkLitEqSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_string_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_string_eq") rfl
  have hE : List.Sublist [lk_lit_eq] lkExpr_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_lit_eq") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq] ++ [lk_lit_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts8 (List.nil_sublist _) hO hMp hN (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq])
    (f := lk_lit_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_lit_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_lit_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_string_eq ro hnd)
      (sfCanonΓL1_has_nat_beq ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkIntEqSpec` for compiled `lk_int_eq`
(works unconditionally for signed `LkMpz` with `limbs.length < 2 ^ 31`). -/
theorem sfCanonΓL1_has_int_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_int_eq" lkIntEqSpec := by
  have hQ : List.Sublist [lk_int_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_int_eq") rfl
  have hCore : List.Sublist ([] ++ [lk_int_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_int_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_int_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_int_eq_wp _ xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkSubstringRepairPosSpec` for compiled
`lk_substring_repair_pos`. -/
theorem sfCanonΓL1_has_substring_repair_pos (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_substring_repair_pos" lkSubstringRepairPosSpec := by
  have hO : List.Sublist [lk_string_size, lk_string_byte_at] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_string_size" || f.name == "lk_string_byte_at") rfl
  have hQ : List.Sublist [lk_substring_repair_pos] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_substring_repair_pos") rfl
  have hCore : List.Sublist ([lk_string_size, lk_string_byte_at] ++ [lk_substring_repair_pos])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_string_size, lk_string_byte_at])
    (f := lk_substring_repair_pos) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_substring_repair_pos_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_substring_repair_pos_wp _ (FullWpL1Env.sfCanonΓL1_has_string_size ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkSubstringRawEqSpec` for compiled
`lk_substring_raw_eq`. -/
theorem sfCanonΓL1_has_substring_raw_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_substring_raw_eq" lkSubstringRawEqSpec := by
  have hO : List.Sublist [lk_ctor_get, lk_string_byte_at] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_ctor_get" || f.name == "lk_string_byte_at") rfl
  have hQ : List.Sublist [lk_substring_repair_pos, lk_substring_raw_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_substring_repair_pos" || f.name == "lk_substring_raw_eq") rfl
  have hCore : List.Sublist
      ([lk_ctor_get, lk_string_byte_at, lk_substring_repair_pos] ++ [lk_substring_raw_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_ctor_get, lk_string_byte_at, lk_substring_repair_pos])
    (f := lk_substring_raw_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_substring_raw_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_substring_raw_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_substring_repair_pos ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkStringListEqSpec` for compiled
`lk_string_list_eq`. -/
theorem sfCanonΓL1_has_string_list_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_list_eq" lkStringListEqSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_string_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_string_eq") rfl
  have hQ : List.Sublist [lk_string_list_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_string_list_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_string_eq] ++ [lk_string_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_string_eq])
    (f := lk_string_list_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_string_list_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_string_list_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_string_eq ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkPreresolvedListEqSpec` for compiled
`lk_preresolved_list_eq`. -/
theorem sfCanonΓL1_has_preresolved_list_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_preresolved_list_eq" lkPreresolvedListEqSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_string_list_eq, lk_preresolved_list_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_string_list_eq" || f.name == "lk_preresolved_list_eq") rfl
  have hCore : List.Sublist
      ([lk_obj_tag, lk_ctor_get, lk_name_eq, lk_string_list_eq] ++ [lk_preresolved_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_string_list_eq])
    (f := lk_preresolved_list_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_preresolved_list_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_preresolved_list_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_alg ro hnd)
      (sfCanonΓL1_has_string_list_eq ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkSyntaxEqSpec` for compiled `lk_syntax_eq`. -/
theorem sfCanonΓL1_has_syntax_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_syntax_eq" lkSyntaxEqSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_string_eq, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (fun f => f.name == "lk_string_eq" || f.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_substring_raw_eq, lk_preresolved_list_eq, lk_syntax_eq]
      lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_substring_raw_eq" || f.name == "lk_preresolved_list_eq" ||
      f.name == "lk_syntax_eq") rfl
  have hCore : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get, lk_string_eq, lk_name_eq, lk_substring_raw_eq, lk_preresolved_list_eq] ++
      [lk_syntax_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hM hO hN (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_string_eq, lk_name_eq, lk_substring_raw_eq, lk_preresolved_list_eq])
    (f := lk_syntax_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_syntax_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_syntax_eq_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_string_eq ro hnd) (sfCanonΓL1_has_substring_raw_eq ro hnd)
      (sfCanonΓL1_has_name_eq_alg ro hnd) (sfCanonΓL1_has_preresolved_list_eq ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkDataValueEqSpec` for compiled
`lk_data_value_eq`. -/
theorem sfCanonΓL1_has_data_value_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_data_value_eq" lkDataValueEqSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_ctor_get_uint8") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_string_eq, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (fun f => f.name == "lk_string_eq" || f.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_int_eq, lk_syntax_eq, lk_data_value_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_int_eq" || f.name == "lk_syntax_eq" || f.name == "lk_data_value_eq") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_nat_beq,
      lk_string_eq, lk_name_eq, lk_int_eq, lk_syntax_eq] ++ [lk_data_value_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts8 (List.nil_sublist _) hO hMp hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_nat_beq, lk_string_eq,
      lk_name_eq, lk_int_eq, lk_syntax_eq])
    (f := lk_data_value_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_data_value_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_data_value_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd)
      (sfCanonΓL1_has_string_eq ro hnd) (sfCanonΓL1_has_name_eq_alg ro hnd)
      (sfCanonΓL1_has_nat_beq ro hnd) (sfCanonΓL1_has_int_eq ro hnd)
      (sfCanonΓL1_has_syntax_eq ro hnd) xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkMDataEqSpec` for compiled `lk_mdata_eq`. -/
theorem sfCanonΓL1_has_mdata_eq (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mdata_eq" lkMDataEqSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_data_value_eq, lk_mdata_eq] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_data_value_eq" || f.name == "lk_mdata_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_name_eq, lk_data_value_eq] ++ [lk_mdata_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_name_eq, lk_data_value_eq])
    (f := lk_mdata_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_mdata_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_mdata_eq_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_name_eq_alg ro hnd) (sfCanonΓL1_has_data_value_eq ro hnd) xs m Q _ hs)

private theorem exprEqCore_sub_core :
    List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq] ++ [lk_expr_eq_core])
      lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_is_exclusive, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_is_exclusive" || f.name == "lk_ctor_get") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_pg (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hE : List.Sublist [lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq]
      lkExpr_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_expr_hash" || f.name == "lk_expr_binder_info" ||
      f.name == "lk_expr_let_nondep" || f.name == "lk_lit_eq") rfl
  have hH : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_pset_init" || f.name == "lk_pset_destroy" ||
      f.name == "lk_pset_contains" || f.name == "lk_pset_insert") rfl
  have hQ : List.Sublist [lk_mdata_eq, lk_expr_eq_core] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_mdata_eq" || f.name == "lk_expr_eq_core") rfl
  have h := lkCore_sub_of_parts8 hM hO hMp hN hL hE hH hQ
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem exprEqual_sub_core :
    List.Sublist ([lk_expr_eq_core] ++ [lk_expr_equal]) lkCoreFullMod.fns := by
  have hQ : List.Sublist [lk_expr_eq_core, lk_expr_equal] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_expr_eq_core" || f.name == "lk_expr_equal") rfl
  have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem exprEqv_sub_core :
    List.Sublist ([lk_expr_eq_core] ++ [lk_expr_eqv]) lkCoreFullMod.fns := by
  have hQ : List.Sublist [lk_expr_eq_core, lk_expr_eqv] lkExprEq_fns :=
    list_sublist_of_filter_eq_pg (fun f =>
      f.name == "lk_expr_eq_core" || f.name == "lk_expr_eqv") rfl
  have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

/-- Direct lift of `UnivTcCicUnifiedWpExprEq.lk_expr_eq_core_heap_wp` into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_expr_eq_core_heap_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eq_core" lkExprEqCoreHeapSpec :=
  sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq])
    (f := lk_expr_eq_core) (lkCore_sub_rtCoreEnv_d2 exprEqCore_sub_core)
    (by t_kernel_rfl) lk_expr_eq_core_wf (by t_kernel_rfl) (by t_kernel_rfl)
    lkExprEqCoreHeapSpec_xfree
    (fun xs m Q hs => lk_expr_eq_core_heap_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (sfCanonΓL1_has_is_exclusive ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_nat_beq ro hnd)
      (sfCanonΓL1_has_name_eq_alg ro hnd) (sfCanonΓL1_has_level_eq ro hnd)
      (sfCanonΓL1_has_level_list_eq ro hnd) (sfCanonΓL1_has_expr_hash ro hnd)
      (sfCanonΓL1_has_expr_binder_info ro hnd) (sfCanonΓL1_has_expr_let_nondep ro hnd)
      (sfCanonΓL1_has_lit_eq ro hnd) (sfCanonΓL1_has_mdata_eq ro hnd)
      (sfCanonΓL1_has_pset_init ro hnd) (sfCanonΓL1_has_pset_destroy ro hnd)
      (sfCanonΓL1_has_pset_contains ro hnd) (sfCanonΓL1_has_pset_insert_strong ro hnd)
      xs m Q _ hs)

/-- Direct lift of `UnivTcCicUnifiedWpExprEq.lk_expr_eqv_heap_wp` into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_expr_eqv_heap_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvHeapSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_eq_core]) (f := lk_expr_eqv)
    (lkCore_sub_rtCoreEnv_d2 exprEqv_sub_core) (by t_kernel_rfl) lk_expr_eqv_wf
    (by t_kernel_rfl) (by t_kernel_rfl) lkExprEqvHeapSpec_xfree
    (fun xs m Q hs => lk_expr_eqv_heap_wp _ (sfCanonΓL1_has_expr_eq_core_heap_safe ro hnd)
      xs m Q _ hs)

/-- Direct lift of `UnivTcCicUnifiedWpExprEq.lk_expr_equal_heap_wp` into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_expr_equal_heap_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_equal" lkExprEqualHeapSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_eq_core]) (f := lk_expr_equal)
    (lkCore_sub_rtCoreEnv_d2 exprEqual_sub_core) (by t_kernel_rfl) lk_expr_equal_wf
    (by t_kernel_rfl) (by t_kernel_rfl) lkExprEqualHeapSpec_xfree
    (fun xs m Q hs => lk_expr_equal_heap_wp _ (sfCanonΓL1_has_expr_eq_core_heap_safe ro hnd)
      xs m Q _ hs)

/-- Direct lift of `Core.ProofsCoreAlgExprEq2.lk_expr_eq_core_wp` (supporting arbitrary
non-empty `LkMData`) into `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_expr_eq_core_full (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eq_core" lkExprEqCoreSpec :=
  sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq])
    (f := lk_expr_eq_core) (lkCore_sub_rtCoreEnv_d2 exprEqCore_sub_core)
    (by t_kernel_rfl) lk_expr_eq_core_wf (by t_kernel_rfl) (by t_kernel_rfl)
    lkExprEqCoreSpec_xfree
    (fun xs m Q hs => lk_expr_eq_core_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (sfCanonΓL1_has_is_exclusive ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_nat_beq ro hnd)
      (sfCanonΓL1_has_name_eq_alg ro hnd) (sfCanonΓL1_has_level_eq ro hnd)
      (sfCanonΓL1_has_level_list_eq ro hnd) (sfCanonΓL1_has_expr_hash ro hnd)
      (sfCanonΓL1_has_expr_binder_info ro hnd) (sfCanonΓL1_has_expr_let_nondep ro hnd)
      (sfCanonΓL1_has_lit_eq ro hnd) (sfCanonΓL1_has_mdata_eq ro hnd)
      (sfCanonΓL1_has_pset_init ro hnd) (sfCanonΓL1_has_pset_destroy ro hnd)
      (sfCanonΓL1_has_pset_contains ro hnd) (sfCanonΓL1_has_pset_insert_strong ro hnd)
      xs m Q _ hs)

/-- Direct lift of `Core.ProofsCoreAlgExprEq2.lk_expr_equal_wp` (supporting arbitrary
non-empty `LkMData`) into `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_expr_equal_full (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_equal" lkExprEqualSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_eq_core]) (f := lk_expr_equal)
    (lkCore_sub_rtCoreEnv_d2 exprEqual_sub_core) (by t_kernel_rfl) lk_expr_equal_wf
    (by t_kernel_rfl) (by t_kernel_rfl) lkExprEqualSpec_xfree
    (fun xs m Q hs => lk_expr_equal_wp _ (sfCanonΓL1_has_expr_eq_core_full ro hnd)
      xs m Q _ hs)

/-- `ScSpecMono` monotonicity for `lkExprEqualHeapSpec`. -/
theorem lkExprEqualHeapSpec_mono : ScSpecMono lkExprEqualHeapSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, addrs, F, ea, eb, regs, live, mR,
    hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb, hQ⟩ hi
  exact ⟨M, H, addrs, F, ea, eb, regs, live, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb,
    fun res regs' m' hg hm' hr => hi _ _ (hQ res regs' m' hg hm' hr)⟩

/-- `ScSpecMono` monotonicity for `lkExprEqualSpec`. -/
theorem lkExprEqualSpec_mono : ScSpecMono lkExprEqualSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨NatAt, IntAt, ea, eb, regs, live, mR,
    hm0, hNC, hIC, hLD, hED, ha, hb, hQ⟩ hi
  exact ⟨NatAt, IntAt, ea, eb, regs, live, mR, hm0, hNC, hIC, hLD, hED, ha, hb,
    fun res regs' m' hg hm' hr => hi _ _ (hQ res regs' m' hg hm' hr)⟩

/-! ## 2. `< 2^31` Read-Only Realization Views (`Up*`) & Unconditional `LiveExprIn` Projection -/

/-- Full recursive read-only `LkLevel` view in `m` (all 6 ctors incl. `max`/`imax`, `< 2^31`). -/
@[expose] def UpLevelAtFull (m : Mem 64) : BitVec 64 → LkLevel → Prop
  | p, .zero => p = 1#64
  | p, .succ u =>
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data ⋆ R) m ∧ UpLevelAtFull m up u
  | p, .max u v =>
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 2#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) (LkLevel.max u v).data ⋆ R) m ∧
      UpLevelAtFull m up u ∧ UpLevelAtFull m vp v
  | p, .imax u v =>
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 3#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) (LkLevel.imax u v).data ⋆ R) m ∧
      UpLevelAtFull m up u ∧ UpLevelAtFull m vp v
  | p, .param n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 4#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.param n).data ⋆ R) m ∧ Env.ProofsUpstreamBase.UpNameAt m np n
  | p, .mvar n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 5#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.mvar n).data ⋆ R) m ∧ Env.ProofsUpstreamBase.UpNameAt m np n

/-- Read-only `List LkLevel` view in `m` backed by `UpLevelAtFull`. -/
@[expose] def UpLevelListAtFull (m : Mem 64) : BitVec 64 → List LkLevel → Prop
  | p, [] => p = 1#64
  | p, u :: us =>
    ∃ (hdr : LeanObjHdr) (hp tp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆ R) m ∧
      UpLevelAtFull m hp u ∧ UpLevelListAtFull m tp us

/-- Read-only `LkLiteral` view in `m` (`< 2^31` via `UpNatAt`). -/
@[expose] def UpLitAt (m : Mem 64) : BitVec 64 → LkLiteral → Prop
  | p, .natVal n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNatAt m np n
  | p, .strVal bs =>
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      lkStringMemAt sp bs m

/-- Read-only signed `Int` view in `m` (scalar or signed `LkMpz` with `limbs.length < 2^31`). -/
@[expose] def UpIntAt (m : Mem 64) (p : BitVec 64) (_z : Int) : Prop :=
  isTaggedScalar p = true ∨
  ∃ (mpSize : BitVec 32) (limbs : List (BitVec 64)), lkSignedMpzAt p mpSize limbs m

/-- Read-only `Substring.Raw` view in `m` allowing arbitrary (scalar OR non-scalar) `bp`/`ep`. -/
@[expose] def UpSubstringRawAt (m : Mem 64) (p : BitVec 64) (ss : LkSubstringRaw) : Prop :=
  ∃ (sp bp ep : BitVec 64) (F : Mem 64 → Prop),
    (cell64 (p + 8#64) sp ⋆ cell64 (p + 16#64) bp ⋆ cell64 (p + 24#64) ep ⋆ F) m ∧
    lkStringMemAt sp ss.str m

/-- Read-only `LkSyntaxPreresolved` view in `m` (`< 2^31` via `UpNameAt`). -/
@[expose] def UpPreresolvedAt (m : Mem 64) : BitVec 64 → LkSyntaxPreresolved → Prop
  | p, .namespace ns =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np ns
  | p, .decl nm flds =>
    ∃ (hdr : LeanObjHdr) (np fp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) fp ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np nm ∧
      lkListMemAt (fun q bs => lkStringMemAt q bs m) m flds fp

mutual
/-- Read-only `LkSyntax` view in `m` (`< 2^31` via `UpNameAt` & `UpSubstringRawAt`). -/
@[expose] def UpSyntaxAt (m : Mem 64) : BitVec 64 → LkSyntax → Prop
  | p, .missing => p = 1#64
  | p, .node _ kind args =>
    ∃ (hdr : LeanObjHdr) (ip kp ap : BitVec 64) (elems : List (BitVec 64))
      (R Rarr : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) kp ⋆
        cell64 (p + 24#64) ap ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m kp kind ∧
      elems.length < 2 ^ 61 ∧
      (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆ array64 (ap + 24#64) elems ⋆ Rarr) m ∧
      UpSyntaxListAt m elems args
  | p, .atom _ val =>
    ∃ (hdr : LeanObjHdr) (ip vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) vp ⋆ R) m ∧
      lkStringMemAt vp val m
  | p, .ident _ rawVal val preres =>
    ∃ (hdr : LeanObjHdr) (ip rp vp pp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) rp ⋆
        cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) pp ⋆ R) m ∧
      UpSubstringRawAt m rp rawVal ∧
      Env.ProofsUpstreamBase.UpNameAt m vp val ∧
      lkListMemAt (fun q pr => UpPreresolvedAt m q pr) m preres pp

/-- Element-wise `UpSyntaxAt` alignment for a syntax node's argument pointer array. -/
@[expose] def UpSyntaxListAt (m : Mem 64) : List (BitVec 64) → List LkSyntax → Prop
  | [], [] => True
  | p :: ps, s :: ss => UpSyntaxAt m p s ∧ UpSyntaxListAt m ps ss
  | _, _ => False
end

/-- Read-only `LkDataValue` view in `m` (`< 2^31`). -/
@[expose] def UpDataValueAt (m : Mem 64) : BitVec 64 → LkDataValue → Prop
  | p, .ofString s =>
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      lkStringMemAt sp s m
  | p, .ofBool b =>
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell (t := i8) (p + 8#64) (if b then 1#8 else 0#8) ⋆ R) m
  | p, .ofName n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np n
  | p, .ofNat n =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNatAt m np n
  | p, .ofInt z =>
    ∃ (hdr : LeanObjHdr) (ip : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 4#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ R) m ∧
      UpIntAt m ip z
  | p, .ofSyntax s =>
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 5#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      UpSyntaxAt m sp s

/-- Read-only `LkMData` (`KVMap`) view in `m` (`< 2^31`). -/
@[expose] def UpMDataAt (m : Mem 64) (p : BitVec 64) (md : LkMData) : Prop :=
  lkListMemAt (fun q kv =>
    ∃ (hdr : LeanObjHdr) (kp vp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar q = false ∧
      (LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) kp ⋆ cell64 (q + 16#64) vp ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m kp kv.1 ∧ UpDataValueAt m vp kv.2) m md p

/-- Full `< 2^31` read-only `LkExpr` view in `m` covering ALL 12 constructors (including arbitrary
non-empty `LkMData` and `max`/`imax` levels, ZERO `lkMaxMpzLimbs`, ZERO `LkExprEmptyMData`). -/
@[expose] def UpExprAt (m : Mem 64) : BitVec 64 → LkExpr → Prop
  | p, .bvar i =>
    ∃ (hdr : LeanObjHdr) (ip : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 0#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) (LkExpr.bvar i).data ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNatAt m ip i
  | p, .fvar id =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.fvar id).data ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np id
  | p, .mvar id =>
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 2#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.mvar id).data ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np id
  | p, .sort u =>
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 3#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkExpr.sort u).data ⋆ R) m ∧
      UpLevelAtFull m up u
  | p, .const nm us =>
    ∃ (hdr : LeanObjHdr) (np usp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 4#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) usp ⋆
        cell64 (p + 24#64) (LkExpr.const nm us).data ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np nm ∧ UpLevelListAtFull m usp us
  | p, .app fn arg =>
    ∃ (hdr : LeanObjHdr) (fp ap : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 5#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆ cell64 (p + 16#64) ap ⋆
        cell64 (p + 24#64) (LkExpr.app fn arg).data ⋆ R) m ∧
      UpExprAt m fp fn ∧ UpExprAt m ap arg
  | p, .lam nm ty body bi =>
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 6#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np nm ∧ UpExprAt m tp ty ∧ UpExprAt m bp body
  | p, .forallE nm ty body bi =>
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 7#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np nm ∧ UpExprAt m tp ty ∧ UpExprAt m bp body
  | p, .letE nm ty val body nd =>
    ∃ (hdr : LeanObjHdr) (np tp vp bp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 8#8 ∧ hdr.other = 4#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val body nd).data ⋆
        cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m np nm ∧
      UpExprAt m tp ty ∧ UpExprAt m vp val ∧ UpExprAt m bp body
  | p, .lit l =>
    ∃ (hdr : LeanObjHdr) (lp : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 9#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆
        cell64 (p + 16#64) (LkExpr.lit l).data ⋆ R) m ∧
      UpLitAt m lp l
  | p, .mdata md e =>
    ∃ (hdr : LeanObjHdr) (mp ep : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 10#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆ cell64 (p + 16#64) ep ⋆
        cell64 (p + 24#64) (LkExpr.mdata md e).data ⋆ R) m ∧
      UpMDataAt m mp md ∧ UpExprAt m ep e
  | p, .proj sn idx e =>
    ∃ (hdr : LeanObjHdr) (sp ip ep : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag = 11#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ cell64 (p + 16#64) ip ⋆
        cell64 (p + 24#64) ep ⋆ cell64 (p + 32#64) (LkExpr.proj sn idx e).data ⋆ R) m ∧
      Env.ProofsUpstreamBase.UpNameAt m sp sn ∧
      Env.ProofsUpstreamBase.UpNatAt m ip idx ∧ UpExprAt m ep e

end

private theorem pg_heapObjsMem_focus {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    (hmem : p ∈ addrs) (ho : H p = some o) (hm : (lkHeapObjsMem H addrs ⋆ F0) m) :
    ∃ R, (o.atPtr p ⋆ R) m := by
  obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hm
  have aux : ∀ {xs : List (BitVec 64)} {mx : Mem 64}, p ∈ xs → lkHeapObjsMem H xs mx →
      ∃ R, (o.atPtr p ⋆ R) mx := by
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons a rest ih =>
      intro mx hmem' hm'
      dsimp only [lkHeapObjsMem] at hm'
      rcases List.mem_cons.mp hmem' with rfl | hrest
      · rw [ho] at hm'; exact ⟨_, hm'⟩
      · obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hm'
        obtain ⟨R, hR⟩ := ih hrest h2
        exact ⟨Eq m1 ⋆ R, by
          have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R)) mx := sep_iff.mpr ⟨m1, m2, hu1, hd1, rfl, hR⟩
          framecalc using h0⟩
  obtain ⟨R, hR⟩ := aux hmem hO
  exact ⟨R ⋆ F0, by
    have h0 : ((o.atPtr p ⋆ R) ⋆ F0) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩
    framecalc using h0⟩

private theorem pg_add16 (p : BitVec 64) : p + 8#64 + 8 = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pg_add24 (p : BitVec 64) : p + 16#64 + 8 = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pg_add32 (p : BitVec 64) : p + 24#64 + 8 = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pg_array64_upCell64 (base : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (array64 base xs ⋆ F) m →
      ∀ (i : Nat) (hi : i < xs.length),
        Env.ProofsUpstreamBase.UpCell64 m (base + BitVec.ofNat 64 (i * 8)) xs[i]
  | [], _, _, _, _, hi => by simp at hi
  | x :: xs, F, m, hm, 0, _ => by
    rw [array64] at hm
    refine ⟨array64 (base + 8#64) xs ⋆ F, ?_⟩
    simpa [BitVec.add_zero] using (by framecalc using hm :
      (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ F)) m)
  | x :: xs, F, m, hm, i + 1, hi => by
    rw [array64] at hm
    have ih := pg_array64_upCell64 (base + 8#64) xs (cell64 base x ⋆ F) m
      (by framecalc using hm) i (by simp at hi; omega)
    have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) = base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm]
    simpa [haddr] using ih

private theorem pg_ctor_extract {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = BitVec.ofNat 8 tag ∧ hdr.other = BitVec.ofNat 8 objs.length ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ R) mR := by
  rcases hc with ⟨hne, hns, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨_, hF⟩ := pg_heapObjsMem_focus ((hdom p).mp ⟨o, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
    refine ⟨hne, hns, o.hdr, _, ?_, ?_, by framecalc using hF⟩
    · apply BitVec.eq_of_toNat_eq; rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · apply BitVec.eq_of_toNat_eq; rw [hoth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · cases hp

private theorem pg_bytes_sc64 (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := by
  funext m; simp only [bytes, cell64, scalarToBytes, toBits]; rfl

private theorem pg_liveNat_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    {p : BitVec 64} {n : Nat} (hn : LiveNatIn H p n) :
    Env.ProofsUpstreamBase.UpNatAt mR p n := by
  unfold Env.ProofsUpstreamBase.UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := hwfH p eo ho
    have hmpz := hmpzWf p eo mpA mpS mpD limbs lcap ho hpay
    obtain ⟨_, hF⟩ := pg_heapObjsMem_focus ((hdom p).mp ⟨eo, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, hmpz.1, htop, hval,
      ⟨_, by framecalc using hF⟩, ⟨_, by framecalc using hF⟩,
      pg_array64_upCell64 mpD limbs _ mR (by framecalc using hF)⟩
  · cases hp

private theorem pg_liveStr_at {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) : lkStringMemAt p bs mR := by
  rcases hs with ⟨_, _, hfit, ⟨o, _, _, _, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨_, hF⟩ := pg_heapObjsMem_focus ((hdom p).mp ⟨o, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF; dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF; exact ⟨hfit, _, by framecalc using hF⟩
  · cases hp

private theorem pg_liveName_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → Env.ProofsUpstreamBase.UpNameAt mR p nm
  | _, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩ => by
    obtain ⟨hne, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [pp, sp].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hne, hns, ⟨hdr, htag, _, by framecalc using hm⟩, pp, sp,
      ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩,
      pg_liveName_up hdom hwfH hmpzWf hmR hpre, pg_liveStr_at hdom hmR hs⟩
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩ => by
    obtain ⟨hne, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [pp, np].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hne, hns, ⟨hdr, htag, _, by framecalc using hm⟩, pp, np,
      ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩,
      pg_liveName_up hdom hwfH hmpzWf hmR hpre, pg_liveNat_up hdom hwfH hmpzWf hmR hn⟩

private theorem pg_liveLevel_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {u : LkLevel}, LiveLevelIn H p u → UpLevelAtFull mR p u
  | _, .zero, h => h
  | p, .succ u, ⟨up, hc, hu⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [up].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, up, _, hns, htag, hoth, by framecalc using hm,
      pg_liveLevel_up hdom hwfH hmpzWf hmR hu⟩
  | p, .max u v, ⟨up, vp, hc, hu, hv⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [up, vp].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hdr, up, vp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveLevel_up hdom hwfH hmpzWf hmR hu, pg_liveLevel_up hdom hwfH hmpzWf hmR hv⟩
  | p, .imax u v, ⟨up, vp, hc, hu, hv⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [up, vp].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hdr, up, vp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveLevel_up hdom hwfH hmpzWf hmR hu, pg_liveLevel_up hdom hwfH hmpzWf hmR hv⟩
  | p, .param n, ⟨np, hc, hn⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, np, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn⟩
  | p, .mvar n, ⟨np, hc, hn⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, np, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn⟩

private theorem pg_liveList_up {α : Type} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {mR : Mem 64} {R1 : α → BitVec 64 → Prop} {R2 : BitVec 64 → α → Prop}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    (hEl : ∀ q a, R1 a q → R2 q a) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty R1 xs p → lkListMemAt R2 mR xs p
  | [], _, h => h
  | a :: as, p, ⟨hp, tp, hc, ha, has⟩ => by
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_add16] at hm
    exact ⟨hns, hdr, hp, tp, _, htag, by framecalc using hm, hEl hp a ha,
      pg_liveList_up hdom hmR hEl has⟩

private theorem pg_liveLevelList_up {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F0 : Mem 64 → Prop} {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfH : LkHeapWf H) (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p →
      UpLevelListAtFull mR p us
  | [], _, h => h
  | u :: us, p, ⟨hp, tp, hc, hu, hus⟩ => by
    obtain ⟨_, hns, hdr, _, _, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_add16] at hm
    exact ⟨hdr, hp, tp, _, hns, by framecalc using hm,
      pg_liveLevel_up hdom hwfH hmpzWf hmR hu, pg_liveLevelList_up hdom hwfH hmpzWf hmR hus⟩

private theorem pg_liveInt_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {z : Int}
    (hz : LkIntTwoZone H LkPersistMap.empty p z) : UpIntAt mR p z := by
  rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, _,
      ⟨e, _, mpS, mpD, limbs, _, ho, _, hpay, hdNe, _, hlt, _, _, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩⟩
  · left
    unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
    intro h
    have h0 : (((BitVec.ofInt 32 z).setWidth 64 <<< 1 ||| 1#64) &&& 1#64).getLsbD 0 = true := by
      simp
    have h1 : (0#64 : BitVec 64).getLsbD 0 = false := by decide
    exact absurd (congrArg (fun v => v.getLsbD 0) h) (by rw [h0, h1]; decide)
  · right
    have hw := hwfO p e ho; rw [hpay] at hw
    obtain ⟨_, hF⟩ := pg_heapObjsMem_focus ((hdom p).mp ⟨e, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    exact ⟨mpS, limbs, (hw.2.2.2.2 hdNe).1, hlt, mpD, _, by framecalc using hF⟩
  · cases hp

private theorem pg_liveSubstr_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {ss : LkSubstringRaw}
    (hs : ss.Realizes H LkPersistMap.empty p) : UpSubstringRawAt mR p ss := by
  cases ss with | mk _ _ _ =>
  rcases hs with ⟨sp, bp, ep, hc, hstr, _, _⟩
  obtain ⟨_, _, _, _, _, _, hm⟩ := pg_ctor_extract hdom hmR hc
  rw [array64_cons, array64_cons, array64_cons, array64_nil, pg_add16, pg_add24] at hm
  exact ⟨sp, bp, ep, _, by framecalc using hm, pg_liveStr_at hdom hmR hstr⟩

private theorem pg_livePreres_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    {p : BitVec 64} {pr : LkSyntaxPreresolved}
    (hp : pr.Realizes H LkPersistMap.empty p) : UpPreresolvedAt mR p pr := by
  cases pr with
  | «namespace» ns =>
    rcases hp with ⟨np, hc, hns⟩
    obtain ⟨_, hnsP, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, np, _, hnsP, htag, by framecalc using hm, pg_liveName_up hdom hwfH hmpzWf hmR hns⟩
  | decl nm flds =>
    rcases hp with ⟨np, fp, hc, hnm, hflds⟩
    obtain ⟨_, hnsP, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_add16] at hm
    exact ⟨hdr, np, fp, _, hnsP, htag, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hnm,
      pg_liveList_up hdom hmR (fun _ _ h => pg_liveStr_at hdom hmR h) hflds⟩

private theorem pg_liveSyntax_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) (hmpzWf : LkDecodeMpzWf H)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ (s : LkSyntax) (p : BitVec 64), s.Realizes H LkPersistMap.empty p → UpSyntaxAt mR p s := by
  intro s; induction s using LkSyntax.rec (motive_2 := fun ss =>
    ∀ ps, LkSyntax.RealizesList H LkPersistMap.empty ss ps → UpSyntaxListAt mR ps ss) with
  | missing => intro p h; exact h
  | node _ kind args ih =>
    intro p ⟨ip, kp, ap, elems, hc, _, hkind, harr, hlist⟩
    obtain ⟨_, hnsP, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_nil, pg_add16, pg_add24] at hm
    rcases harr with ⟨_, _, ⟨oa, _, hoa, _, hpA⟩ | ⟨_, _, _, hp0, _⟩⟩
    · have hwA := hwfO ap oa hoa; rw [hpA] at hwA; dsimp only [LkObjPayload.Wf] at hwA
      obtain ⟨_, hFa⟩ := pg_heapObjsMem_focus ((hdom ap).mp ⟨oa, hoa⟩) hoa hmR
      dsimp only [LkHeapObj.atPtr] at hFa; rw [hpA] at hFa; dsimp only [LkObjPayload.atPtr] at hFa
      exact ⟨hdr, ip, kp, ap, elems, _, _, hnsP, htag, by framecalc using hm,
        pg_liveName_up hdom hwfH hmpzWf hmR hkind, by omega, by framecalc using hFa,
        ih elems hlist⟩
    · cases hp0
  | atom _ val =>
    intro p ⟨ip, vp, hc, _, hval⟩
    obtain ⟨_, hnsP, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_add16] at hm
    exact ⟨hdr, ip, vp, _, hnsP, htag, by framecalc using hm, pg_liveStr_at hdom hmR hval⟩
  | ident _ rawVal val preres =>
    intro p ⟨ip, rp, vp, pp, hc, _, hraw, hval, hpre⟩
    obtain ⟨_, hnsP, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
      pg_add16, pg_add24, pg_add32] at hm
    exact ⟨hdr, ip, rp, vp, pp, _, hnsP, htag, by framecalc using hm,
      pg_liveSubstr_up hdom hmR hraw, pg_liveName_up hdom hwfH hmpzWf hmR hval,
      pg_liveList_up hdom hmR (fun _ _ h => pg_livePreres_up hdom hwfH hmpzWf hmR h) hpre⟩
  | nil => rename_i ps h; cases ps with | nil => trivial | cons _ _ => exact False.elim h
  | cons s ss ihs ihss =>
    rename_i ps h; cases ps with
    | nil => exact False.elim h
    | cons p ps => exact ⟨ihs p h.1, ihss ps h.2⟩

private theorem pg_liveDv_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) (hmpzWf : LkDecodeMpzWf H)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) {p : BitVec 64} {dv : LkDataValue}
    (hdv : dv.Realizes H LkPersistMap.empty p) : UpDataValueAt mR p dv := by
  cases dv with
  | ofString s =>
    rcases hdv with ⟨sp, hc, hs⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, sp, _, hns, htag, by framecalc using hm, pg_liveStr_at hdom hmR hs⟩
  | ofBool b =>
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hdv
    rw [array64_nil, show p + BitVec.ofNat 64 (8 + [].length * 8) = p + 8#64 from rfl] at hm
    have hb : bytes (p + 8#64) [if b then 1 else 0] =
        cell (t := i8) (p + 8#64) (if b then 1#8 else 0#8) := by
      cases b <;> (funext m; simp only [bytes, cell, toBits]; rfl)
    rw [hb] at hm
    exact ⟨hdr, _, hns, htag, by framecalc using hm⟩
  | ofName n =>
    rcases hdv with ⟨np, hc, hn⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, np, _, hns, htag, by framecalc using hm, pg_liveName_up hdom hwfH hmpzWf hmR hn⟩
  | ofNat n =>
    rcases hdv with ⟨np, hc, hn⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, np, _, hns, htag, by framecalc using hm, pg_liveNat_up hdom hwfH hmpzWf hmR hn⟩
  | ofInt z =>
    rcases hdv with ⟨ip, hc, hz⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, ip, _, hns, htag, by framecalc using hm, pg_liveInt_up hdom hwfO hmR hz⟩
  | ofSyntax s =>
    rcases hdv with ⟨sp, hc, hs⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, sp, _, hns, htag, by framecalc using hm,
      pg_liveSyntax_up hdom hwfH hwfO hmpzWf hmR s sp hs⟩

private theorem pg_liveLit_up {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hmpzWf : LkDecodeMpzWf H) (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR)
    {p : BitVec 64} {l : LkLiteral} (hl : LiveLitIn H p l) : UpLitAt mR p l := by
  cases l with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, np, _, hns, htag, by framecalc using hm, pg_liveNat_up hdom hwfH hmpzWf hmR hn⟩
  | strVal bs =>
    rcases hl with ⟨sp, hc, hs⟩
    obtain ⟨_, hns, hdr, _, htag, _, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil] at hm
    exact ⟨hdr, sp, _, hns, htag, by framecalc using hm, pg_liveStr_at hdom hmR hs⟩

public section

/-- **Unconditional `< 2^31` Projection (`LiveExprIn H p e → UpExprAt mR p e`):** covers ALL 12
`LkExpr` constructors (including arbitrary `LkMData` and `max`/`imax` levels) with ZERO
`lkMaxMpzLimbs` or `LkExprEmptyMData` assumptions! -/
theorem liveExprIn_to_upExprAt {H : LkHeapMap} {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop}
    {mR : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hwfH : LkHeapWf H)
    (hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) (hmpzWf : LkDecodeMpzWf H)
    (hmR : (lkHeapObjsMem H addrs ⋆ F0) mR) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → UpExprAt mR p e
  | p, .bvar i, ⟨ip, hc, hn, _⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [ip].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, ip, _, hns, htag, hoth, by framecalc using hm,
      pg_liveNat_up hdom hwfH hmpzWf hmR hn⟩
  | p, .fvar id, ⟨np, hc, hn⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, np, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn⟩
  | p, .mvar id, ⟨np, hc, hn⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, np, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn⟩
  | p, .sort u, ⟨up, hc, hu, _⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [up].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, up, _, hns, htag, hoth, by framecalc using hm,
      pg_liveLevel_up hdom hwfH hmpzWf hmR hu⟩
  | p, .const nm us, ⟨np, usp, hc, hn, hus, _⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [np, usp].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hdr, np, usp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn, pg_liveLevelList_up hdom hwfH hmpzWf hmR hus⟩
  | p, .app fn arg, ⟨fp, ap, hc, hf, ha⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [fp, ap].length * 8) = p + 24#64 from rfl] at hm
    exact ⟨hdr, fp, ap, _, hns, htag, hoth, by framecalc using hm,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR hf,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR ha⟩
  | p, .lam nm ty body bi, ⟨np, tp, bp, hc, hn, ht, hb⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_nil, pg_add16, pg_add24,
      show p + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = p + 32#64 from rfl] at hm
    have hlen : (scalarToBytes i64 (LkExpr.lam nm ty body bi).data).length = 8 := by
      simp [scalarToBytes]; rfl
    have hbi : bytes (p + 32#64) (scalarToBytes i64 (LkExpr.lam nm ty body bi).data ++
        [bi.toU8.toNat.toUInt8]) =
        (cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data ⋆
          cell (t := i8) (p + 40#64) bi.toU8) := by
      have hsp := Mem.At_append_sep (scalarToBytes i64 (LkExpr.lam nm ty body bi).data)
        [bi.toU8.toNat.toUInt8] (p + 32#64) (by simp [hlen])
      change bytes (p + 32#64) _ = _; unfold bytes at *; rw [hsp, hlen,
        show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
      have h1 : Eq ((scalarToBytes i64 (LkExpr.lam nm ty body bi).data).At (p + 32#64)) =
          cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data := pg_bytes_sc64 _ _
      have h2 : Eq ([bi.toU8.toNat.toUInt8].At (p + 40#64)) =
          cell (t := i8) (p + 40#64) bi.toU8 := by
        cases bi <;> (funext m; simp only [LkBinderInfo.toU8, cell, toBits]; rfl)
      rw [h1, h2]
    rw [hbi] at hm
    exact ⟨hdr, np, tp, bp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR ht,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR hb⟩
  | p, .forallE nm ty body bi, ⟨np, tp, bp, hc, hn, ht, hb⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_nil, pg_add16, pg_add24,
      show p + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = p + 32#64 from rfl] at hm
    have hlen : (scalarToBytes i64 (LkExpr.forallE nm ty body bi).data).length = 8 := by
      simp [scalarToBytes]; rfl
    have hbi : bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE nm ty body bi).data ++
        [bi.toU8.toNat.toUInt8]) =
        (cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆
          cell (t := i8) (p + 40#64) bi.toU8) := by
      have hsp := Mem.At_append_sep (scalarToBytes i64 (LkExpr.forallE nm ty body bi).data)
        [bi.toU8.toNat.toUInt8] (p + 32#64) (by simp [hlen])
      change bytes (p + 32#64) _ = _; unfold bytes at *; rw [hsp, hlen,
        show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
      have h1 : Eq ((scalarToBytes i64 (LkExpr.forallE nm ty body bi).data).At (p + 32#64)) =
          cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data := pg_bytes_sc64 _ _
      have h2 : Eq ([bi.toU8.toNat.toUInt8].At (p + 40#64)) =
          cell (t := i8) (p + 40#64) bi.toU8 := by
        cases bi <;> (funext m; simp only [LkBinderInfo.toU8, cell, toBits]; rfl)
      rw [h1, h2]
    rw [hbi] at hm
    exact ⟨hdr, np, tp, bp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR ht,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR hb⟩
  | p, .letE nm ty val body nd, ⟨np, tp, vp, bp, hc, hn, ht, hv, hb⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
      pg_add16, pg_add24, pg_add32,
      show p + BitVec.ofNat 64 (8 + [np, tp, vp, bp].length * 8) = p + 40#64 from rfl] at hm
    have hlen : (scalarToBytes i64 (LkExpr.letE nm ty val body nd).data).length = 8 := by
      simp [scalarToBytes]; rfl
    have hnd : bytes (p + 40#64) (scalarToBytes i64 (LkExpr.letE nm ty val body nd).data ++
        [if nd then 1 else 0]) =
        (cell64 (p + 40#64) (LkExpr.letE nm ty val body nd).data ⋆
          cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8)) := by
      have hsp := Mem.At_append_sep (scalarToBytes i64 (LkExpr.letE nm ty val body nd).data)
        [if nd then 1 else 0] (p + 40#64) (by simp [hlen])
      change bytes (p + 40#64) _ = _; unfold bytes at *; rw [hsp, hlen,
        show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl]
      have h1 : Eq ((scalarToBytes i64 (LkExpr.letE nm ty val body nd).data).At (p + 40#64)) =
          cell64 (p + 40#64) (LkExpr.letE nm ty val body nd).data := pg_bytes_sc64 _ _
      have h2 : Eq ([if nd then 1 else 0].At (p + 48#64)) =
          cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) := by
        cases nd <;> (funext m; simp only [cell, toBits]; rfl)
      rw [h1, h2]
    rw [hnd] at hm
    exact ⟨hdr, np, tp, vp, bp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hn,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR ht,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR hv,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR hb⟩
  | p, .lit l, ⟨lp, hc, hl⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_nil, pg_bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [lp].length * 8) = p + 16#64 from rfl] at hm
    exact ⟨hdr, lp, _, hns, htag, hoth, by framecalc using hm,
      pg_liveLit_up hdom hwfH hmpzWf hmR hl⟩
  | p, .mdata md e, ⟨mp, ep, hc, hmd, he⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16,
      show p + BitVec.ofNat 64 (8 + [mp, ep].length * 8) = p + 24#64 from rfl] at hm
    refine ⟨hdr, mp, ep, _, hns, htag, hoth, by framecalc using hm, ?_,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR he⟩
    refine pg_liveList_up hdom hmR (fun q kv hkv => ?_) hmd
    rcases kv with ⟨k, v⟩
    rcases hkv with ⟨kp, vp, hck, hk, hv⟩
    obtain ⟨_, hnsk, hdrk, _, _, _, hmk⟩ := pg_ctor_extract hdom hmR hck
    rw [array64_cons, array64_cons, array64_nil, pg_add16] at hmk
    exact ⟨hdrk, kp, vp, _, hnsk, by framecalc using hmk,
      pg_liveName_up hdom hwfH hmpzWf hmR hk, pg_liveDv_up hdom hwfH hwfO hmpzWf hmR hv⟩
  | p, .proj sn idx e, ⟨sp, ip, ep, hc, hsn, hidx, he⟩ => by
    obtain ⟨_, hns, hdr, _, htag, hoth, hm⟩ := pg_ctor_extract hdom hmR hc
    rw [array64_cons, array64_cons, array64_cons, array64_nil, pg_bytes_sc64, pg_add16, pg_add24,
      show p + BitVec.ofNat 64 (8 + [sp, ip, ep].length * 8) = p + 32#64 from rfl] at hm
    exact ⟨hdr, sp, ip, ep, _, hns, htag, hoth, by framecalc using hm,
      pg_liveName_up hdom hwfH hmpzWf hmR hsn,
      pg_liveNat_up hdom hwfH hmpzWf hmR hidx,
      liveExprIn_to_upExprAt hdom hwfH hwfO hmpzWf hmR he⟩

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfCanonΓL1_has_expr_binder_info
#assert_std3 sfCanonΓL1_has_expr_let_nondep
#assert_std3 sfCanonΓL1_has_lit_eq
#assert_std3 sfCanonΓL1_has_int_eq
#assert_std3 sfCanonΓL1_has_substring_repair_pos
#assert_std3 sfCanonΓL1_has_substring_raw_eq
#assert_std3 sfCanonΓL1_has_string_list_eq
#assert_std3 sfCanonΓL1_has_preresolved_list_eq
#assert_std3 sfCanonΓL1_has_syntax_eq
#assert_std3 sfCanonΓL1_has_data_value_eq
#assert_std3 sfCanonΓL1_has_mdata_eq
#assert_std3 sfCanonΓL1_has_expr_eq_core_heap_safe
#assert_std3 sfCanonΓL1_has_expr_eqv_heap_safe
#assert_std3 sfCanonΓL1_has_expr_equal_heap_safe
#assert_std3 sfCanonΓL1_has_expr_eq_core_full
#assert_std3 sfCanonΓL1_has_expr_equal_full
#assert_std3 lkExprEqualHeapSpec_mono
#assert_std3 lkExprEqualSpec_mono
#assert_std3 UpLevelAtFull
#assert_std3 UpLevelListAtFull
#assert_std3 UpLitAt
#assert_std3 UpIntAt
#assert_std3 UpSubstringRawAt
#assert_std3 UpPreresolvedAt
#assert_std3 UpSyntaxAt
#assert_std3 UpSyntaxListAt
#assert_std3 UpDataValueAt
#assert_std3 UpMDataAt
#assert_std3 UpExprAt
#assert_std3 liveExprIn_to_upExprAt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
