/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e Phase 2 `Env/InductiveNested` Closed `25/25` `ModuleOkRoInd` & Cert (`InductiveNestedWp5`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) closed `25/25` (`100%`) `ModuleOkRoInd` certificate over `lkIndNested_fns` combining all
`13` certified functions from `Env/InductiveNestedWp` and all `12` newly certified functions from
`Env/InductiveNestedWp2` + `InductiveNestedWp3` + `InductiveNestedWp4`, plus `4` concrete finite
`Mem 64` non-vacuity witnesses (`nv_*`), unified `LkIndNestedWp2Cert`, and `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveNestedWp5 leaked forbidden imports: {bad.toList}"

/-! ## 1. Closed `25/25` `lkIndNestedAllMod` & `ModuleOkRoInd` Bridge -/

public section

/-- Complete deduplicated list of external callees of `lkIndNested_fns` (`135` externs). -/
@[expose] def lkIndNestedAllExterns : List Extern :=
  [ ⟨"lk_env_erase_vec", t4, []⟩, ⟨"lk_ind_objvec_destroy", t2, []⟩
  , ⟨"lk_dec", t2, [i32]⟩, ⟨"lk_lctx_destroy", t2, []⟩
  , ⟨"lk_ngen_destroy", t2, []⟩, ⟨"c0_mheap_free", t2, []⟩
  , ⟨"lk_decl_induct_nparams", t1, t1⟩, ⟨"lk_is_scalar", t1, [i32]⟩
  , ⟨"c0_mheap_malloc", t2, t1⟩, ⟨"lk_lctx_init", t2, []⟩
  , ⟨"lk_decl_induct_lparams", t1, t1⟩, ⟨"lk_unbox", t1, t1⟩
  , ⟨"lk_decl_is_unsafe_induct", t1, [i32]⟩, ⟨"lk_ind_objvec_init", t1, []⟩
  , ⟨"lk_ind_mk_nested_fresh_name", t1, t1⟩, ⟨"lk_ngen_init", t2, []⟩
  , ⟨"lk_ind_mk_nested_name", t1, t1⟩, ⟨"lk_level_lparams_to_levels", t2, t1⟩
  , ⟨"lk_decl_induct_types", t1, t1⟩, ⟨"lk_list_head", t1, t1⟩
  , ⟨"lk_ind_objvec_push_borrowed", t3, [i32]⟩, ⟨"lk_list_tail", t1, t1⟩
  , ⟨"lk_env_init", [i64, i32], []⟩, ⟨"lk_env_add_const", t4, [i32]⟩
  , ⟨"lk_env_destroy", t2, []⟩, ⟨"lk_name_append_index_after", t3, t1⟩
  , ⟨"lk_env_contains", t3, [i32]⟩, ⟨"lk_expr_abstract", t5, t1⟩
  , ⟨"lk_expr_instantiate_rev", t4, t1⟩, ⟨"lk_obj_tag", t1, [i32]⟩
  , ⟨"lk_expr_get_app_fn", t1, t1⟩, ⟨"lk_ctor_get", [i64, i32], t1⟩
  , ⟨"lk_env_find_rt", t4, t1⟩, ⟨"lk_cinfo_is_induct", t1, [i32]⟩
  , ⟨"lk_cinfo_val", t1, t1⟩, ⟨"lk_induct_val_nparams", t1, t1⟩
  , ⟨"lk_nat_to_u64_sat", t1, t1⟩, ⟨"lk_ind_objvec_new", t1, t1⟩
  , ⟨"lk_ind_get_app_args", t3, t1⟩, ⟨"lk_ind_objvec_delete", t2, []⟩
  , ⟨"lk_expr_has_loose_bvars", t1, [i32]⟩, ⟨"lk_pset_init", t1, []⟩
  , ⟨"lk_pset_destroy", t2, []⟩, ⟨"lk_is_likely_unshared", t1, [i32]⟩
  , ⟨"lk_pset_insert", t4, [i32]⟩, ⟨"lk_indtype_name", t1, t1⟩
  , ⟨"lk_name_eq", t3, [i32]⟩, ⟨"c0_mheap_realloc", t3, t1⟩
  , ⟨"lk_ind_mk_app_borrowed", t4, t1⟩, ⟨"lk_expr_eqv", t4, [i32]⟩
  , ⟨"lk_inc", t1, []⟩, ⟨"lk_expr_mk_const", t3, t1⟩
  , ⟨"lk_ind_mk_app_n", t4, t1⟩, ⟨"lk_induct_val_all", t1, t1⟩
  , ⟨"lk_name_append_core", t3, t1⟩, ⟨"lk_cinfo_lparams", t1, t1⟩
  , ⟨"lk_list_len", t1, t1⟩, ⟨"lk_cinfo_type", t1, t1⟩
  , ⟨"lk_expr_instantiate_lparams_checked", t5, t1⟩, ⟨"lk_lctx_validate_fvars", t3, [i32]⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_ind_objvec_push_owned", t3, [i32]⟩, ⟨"lk_induct_val_ctors", t1, t1⟩
  , ⟨"lk_name_replace_prefix", t5, t1⟩, ⟨"lk_ctor_decl_mk", t3, t1⟩
  , ⟨"lk_ind_vec_to_list", t3, t1⟩, ⟨"lk_indtype_is_impredicative", t1, [i32]⟩
  , ⟨"lk_induct_val_is_k", t1, [i32]⟩, ⟨"lk_induct_val_has_projections", t1, [i32]⟩
  , ⟨"lk_indtype_has_large_elim", t1, [i32]⟩
  , ⟨"lk_indtype_mk_flags", [i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_rep_cache_init", t1, []⟩, ⟨"lk_rep_cache_destroy", t2, []⟩
  , ⟨"lk_rep_cache_lookup", [i64, i64, i32], t1⟩
  , ⟨"lk_rep_cache_insert", [i64, i64, i64, i32, i64], t1⟩
  , ⟨"lk_expr_update_app", t4, t1⟩, ⟨"lk_expr_update_let", t5, t1⟩
  , ⟨"lk_expr_update_mdata", t3, t1⟩, ⟨"lk_expr_update_proj", t3, t1⟩
  , ⟨"lk_expr_update_lam", t4, t1⟩, ⟨"lk_expr_update_forall", t4, t1⟩
  , ⟨"lk_expr_binder_info", t1, [i32]⟩
  , ⟨"lk_lctx_mk_cdecl_fresh", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_expr_instantiate1", t3, t1⟩, ⟨"lk_indtype_type", t1, t1⟩
  , ⟨"lk_indtype_ctors", t1, t1⟩, ⟨"lk_ctor_decl_name", t1, t1⟩
  , ⟨"lk_ctor_decl_type", t1, t1⟩, ⟨"lk_ind_lctx_delete", t2, []⟩
  , ⟨"lk_indtype_is_k", t1, [i32]⟩, ⟨"lk_indtype_has_projections", t1, [i32]⟩
  , ⟨"lk_indtype_has_eta", t1, [i32]⟩, ⟨"lk_box", t1, t1⟩
  , ⟨"lk_decl_mk_induct", [i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_env_erase", t4, [i32]⟩, ⟨"lk_cinfo_is_ctor", t1, [i32]⟩
  , ⟨"lk_ctor_val_induct", t1, t1⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_mk_rec_name", t2, t1⟩, ⟨"lk_cinfo_is_rec", t1, [i32]⟩
  , ⟨"lk_rec_val_rules", t1, t1⟩, ⟨"lk_rec_rule_rhs", t1, t1⟩
  , ⟨"lk_rec_rule_ctor", t1, t1⟩, ⟨"lk_rec_rule_nfields", t1, t1⟩
  , ⟨"lk_rec_rule_mk", t4, t1⟩, ⟨"lk_cval_mk", t4, t1⟩
  , ⟨"lk_rec_val_nparams", t1, t1⟩, ⟨"lk_rec_val_nindices", t1, t1⟩
  , ⟨"lk_rec_val_nmotives", t1, t1⟩, ⟨"lk_rec_val_nminors", t1, t1⟩
  , ⟨"lk_rec_val_k", t1, [i32]⟩, ⟨"lk_rec_val_is_unsafe", t1, [i32]⟩
  , ⟨"lk_rec_val_mk", t6, t1⟩, ⟨"lk_rec_val_finish", [i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_cinfo_mk_rec", t2, t1⟩, ⟨"lk_decl_kind", t1, [i32]⟩
  , ⟨"lean__precheck_decl", t3, tExpV⟩, ⟨"lean__add_inductive_core", t6, tExpV⟩
  , ⟨"lk_induct_val_nindices", t1, t1⟩, ⟨"lk_induct_val_nnested", t1, t1⟩
  , ⟨"lk_induct_val_is_rec", t1, [i32]⟩, ⟨"lk_induct_val_is_unsafe", t1, [i32]⟩
  , ⟨"lk_induct_val_is_impredicative", t1, [i32]⟩, ⟨"lk_induct_val_has_eta", t1, [i32]⟩
  , ⟨"lk_induct_val_has_large_elim", t1, [i32]⟩, ⟨"lk_induct_val_mk", t6, t1⟩
  , ⟨"lk_induct_val_finish", [i64, i64, i64, i32], t1⟩, ⟨"lk_cinfo_mk_induct", t2, t1⟩
  , ⟨"lk_ctor_val_cidx", t1, t1⟩, ⟨"lk_ctor_val_nparams", t1, t1⟩
  , ⟨"lk_ctor_val_nfields", t1, t1⟩, ⟨"lk_ctor_val_mk", t6, t1⟩
  , ⟨"lk_ctor_val_is_unsafe", t1, [i32]⟩, ⟨"lk_ctor_val_set_unsafe", [i64, i32], t1⟩
  , ⟨"lk_cinfo_mk_ctor", t2, t1⟩, ⟨"lk_env_update_clean_induct_block", t5, [i32]⟩ ]

/-- Closed `25/25` `InductiveNested` module covering 100% of `lkIndNested_fns`. -/
@[expose] def lkIndNestedAllMod : LeanQbe.T.Module :=
  { fns := lkIndNested_fns, externs := lkIndNestedAllExterns, exits := [] }

theorem lkIndNestedAllMod_fns_length : lkIndNestedAllMod.fns.length = 25 := rfl

theorem lkIndNestedAllMod_checkAcyclicRo : lkIndNestedAllMod.checkAcyclicRo = true := by
  t_kernel_rfl

theorem lkIndNestedAllMod_checkAcyclicTrie : lkIndNestedAllMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- Construct `ModuleOkRoInd Γ Ψ M` from `M.checkAcyclicRo = true`, `Wf`, and `wpRoInd`. -/
theorem moduleOkRoInd_of_checkAcyclicRo {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv}
    {M : LeanQbe.T.Module} (hcheck : M.checkAcyclicRo = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ ro, RoState.ConformsAt M ro → CodeSpec.Conforms ro (Γ ro) (Ψ ro) →
      ∀ fn ∈ M.fns, ∀ xs m Q X, Γ ro fn.name fn.as fn.rs xs m Q X →
        Func.wpRoInd ro (Γ ro) (Ψ ro) fn.body xs m Q X) :
    ModuleOkRoInd Γ Ψ M := by
  simp only [Module.checkAcyclicRo, Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨hnd, hrwf⟩, hcalls⟩, hroOk⟩
  refine ⟨Module.allNamesNodup_of_checkAllNamesNodup hnd,
    Module.rodataWf_of_checkRodataWf hrwf, fun ro hro hcs pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, Fn.roOk_of_checkRoOk (hroOk fn hmem), hwp ro hro hcs fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcalls hsplit

/-- External-callee specification assumptions for the `13` `InductiveNestedWp` theorems inside
the closed `25/25` `lkIndNestedAllMod` `ModuleOkRoInd` composition. -/
structure LkIndNestedAllExtOk (Γext : Env) : Prop where
  hMalloc : Γext.Has "c0_mheap_malloc" c0MheapMallocSpec
  hFree : Γext.Has "c0_mheap_free" c0MheapFreeSpec
  hDec : Γext.Has "lk_dec" lkDecCoreSpec
  hObjTag : Γext.Has "lk_obj_tag" lkObjTagSpec
  hCtorGet : Γext.Has "lk_ctor_get" lkCtorGetSpec
  hListHead : Γext.Has "lk_list_head" lkListHeadSpec
  hListTail : Γext.Has "lk_list_tail" lkListTailSpec
  hNameEq : Γext.Has "lk_name_eq" lkNameEqSpec
  hEnvInit : Γext.Has "lk_env_init" lkEnvInitSpec
  hEnvDestroy : Γext.Has "lk_env_destroy" lkEnvDestroySpec
  hEnvErase : Γext.Has "lk_env_erase" lkEnvEraseCoreSpec
  hEnvEraseVec : Γext.Has "lk_env_erase_vec" lkEnvEraseVecSpec
  hLctxDestroy : Γext.Has "lk_lctx_destroy" lkLctxDestroySpec
  hNgenDestroy : Γext.Has "lk_ngen_destroy" lkNgenDestroySpec
  hOvNew : Γext.Has "lk_ind_objvec_new" lkIndObjVecNewSpec
  hOvDestroy : Γext.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec
  hOvDelete : Γext.Has "lk_ind_objvec_delete" lkIndObjVecDeleteSpec
  hOvPushB : Γext.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec
  hVecToList : Γext.Has "lk_ind_vec_to_list" lkIndVecToListSpec
  hDeclLparams : Γext.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0)
  hDeclTypes : Γext.Has "lk_decl_induct_types" (lkFieldGetSpec 2)
  hItName : Γext.Has "lk_indtype_name" (lkFieldGetSpec 0)
  hCinfoVal : Γext.Has "lk_cinfo_val" (lkFieldGetSpec 0)
  hCtorInd : Γext.Has "lk_ctor_val_induct" (lkFieldGetSpec 1)
  hCinfoIsCtor : Γext.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32)

/-- Disjoint monotonic base environment restricting `Γext` to names outside `lkIndNested_fns`. -/
@[expose] def lkIndNestedBaseEnv (Γext : Env) : Env :=
  envMonoWrap fun f as bs xs m Q X =>
    f ∉ lkIndNested_fns.map Fn.name ∧ Γext f as bs xs m Q X

/-- Sequential `EnvStep` list binding ALL `25/25` `lkIndNested_fns` to their explicit CPS specs
in exact topological order (zero string-literal `match` arms, zero tautological `wpRoInd`). -/
@[expose] def lkIndNestedAllSteps (Ψ : CodeSpecEnv) : List EnvStep :=
  [ ⟨lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩
  , ⟨lk_nested_state_new, lkNestedStateNewSpec⟩
  , ⟨lk_env_clone_for_nested, fun Γc =>
      lkEnvCloneForNestedSpec (cSpec Γc "lk_env_add_const" t4 [i32])⟩
  , ⟨lk_nested_env_delete, fun _ => lkNestedEnvDeleteSpec⟩
  , ⟨lean__elim_nested_inductive_fn__mk_unique_name, fun Γc =>
      lkNestedMkUniqueNameSpec (cSpec Γc "lk_name_append_index_after" t3 t1)
        (cSpec Γc "lk_env_contains" t3 [i32])⟩
  , ⟨lean__elim_nested_inductive_fn__replace_params, fun Γc =>
      lkNestedReplaceParamsSpec (cSpec Γc "lk_expr_abstract" t5 t1)
        (cSpec Γc "lk_expr_instantiate_rev" t4 t1)⟩
  , ⟨lean__elim_nested_inductive_fn__is_nested_inductive_app, lkIsNestedInductiveAppSpec⟩
  , ⟨lean__elim_nested_inductive_fn__instantiate_pi_params, fun Γc =>
      lkNestedInstPiParamsSpec (cSpec Γc "lk_expr_instantiate_rev" t4 t1)⟩
  , ⟨lean__elim_nested_inductive_fn__replace_if_nested, lkReplaceIfNestedSpec⟩
  , ⟨lean__elim_nested_inductive_fn__replace_all_nested, lkReplaceAllNestedSpec⟩
  , ⟨lean__elim_nested_inductive_fn__get_params, lkNestedGetParamsSpec⟩
  , ⟨lean__elim_nested_inductive_fn__run, lkNestedRunSpec⟩
  , ⟨lean__elim_nested_inductive_result__find_aux_idx, fun _ => lkNestedFindVecIdxSpec 176#64⟩
  , ⟨lean__elim_nested_inductive_result__find_aux_rec_idx, fun _ => lkNestedFindVecIdxSpec 224#64⟩
  , ⟨lean__elim_nested_inductive_result__add_const_tracked, fun Γc =>
      lkNestedAddConstTrackedSpec (cSpec Γc "lk_env_add_const" t4 [i32])⟩
  , ⟨lean__elim_nested_inductive_result__restore_constructor_name, fun Γc =>
      lkNestedRestoreCtorNameSpec (cSpec Γc "lk_env_find_rt" t4 t1)
        (cSpec Γc "lk_expr_get_app_fn" t1 t1) (cSpec Γc "lk_name_replace_prefix" t5 t1)⟩
  , ⟨lean__elim_nested_inductive_result__restore_nested_step, lkRestoreNestedStepSpec⟩
  , ⟨lean__elim_nested_inductive_result__restore_nested, lkRestoreNestedSpec⟩
  , ⟨lean__elim_nested_inductive_result__mk_aux_rec_name_map, lkMkAuxRecNameMapSpec⟩
  , ⟨lean__elim_nested_inductive_result__process_rec, lkProcessRecSpec⟩
  , ⟨lean__elim_nested_inductive_result__check_aux2nested_params, fun _ =>
      lkCheckAux2NestedParamsSpec Ψ⟩
  , ⟨lean__elim_nested_inductive_result__post_checks, fun Γc => lkPostChecksSpec Γc Ψ⟩
  , ⟨lean__orig_all_names_list, fun _ => lkOrigAllNamesListSpec⟩
  , ⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩
  , ⟨lk_env_add_inductive, fun Γc =>
      lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩ ]

/-- Closed `25/25` specification environment for `lkIndNestedAllMod` via sequential `envFold`. -/
@[expose] def lkIndNestedAllEnv (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envFold (lkIndNestedBaseEnv Γext) (lkIndNestedAllSteps (Ψ ro))

end

private theorem base_has_ext {Γext : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hni : f ∉ lkIndNested_fns.map Fn.name) (h : Γext.Has f S)
    (hX : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (lkIndNestedBaseEnv Γext).Has f S := by
  intro xs m Q X hs
  exact ⟨Q, ⟨hni, h xs m Q (fun _ _ _ _ => False) (hX xs m Q X hs)⟩, fun _ _ hq => hq⟩

private theorem has_of_sub {Γ₁ Γ₂ : Env} (hsub : EnvSub Γ₁ Γ₂) {f : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : Γ₁.Has f S) : Γ₂.Has f S :=
  fun xs m Q X hs => hsub f as bs xs m Q X (h xs m Q X hs)

private theorem envBind_has_self {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hX : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (envBind Γ f as bs S).Has f S := by
  intro xs m Q X hs; dsimp only [envBind]
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hX xs m Q X hs, fun _ _ hq => hq⟩

private theorem envBind_has_other {Γ : Env} {f g : Sym} {as bs as' bs' : List Ty}
    {S : Spec as bs} {S' : Spec as' bs'} (hne : g ≠ f) (h : Γ.Has g S') :
    (envBind Γ f as bs S).Has g S' := by
  intro xs m Q X hs; dsimp only [envBind]
  rw [dite_eq_right (fun hEq => hne hEq.1)]
  exact h xs m Q X hs

private theorem func_wp_to_wpRoInd (ro : RoState) (Ψ : CodeSpecEnv) {Γ : Env} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  func_wp_to_wpRoInd4 h

private theorem lkIndNestedAllSteps_fns (Ψ : CodeSpecEnv) :
    (lkIndNestedAllSteps Ψ).map EnvStep.fn = lkIndNested_fns := rfl

private theorem lkIndNestedAllSteps_ok (ro : RoState) (Γext : Env) (hext : LkIndNestedAllExtOk Γext)
    (Ψ : CodeSpecEnv) :
    EnvStepsOk ro Ψ (lkIndNestedBaseEnv Γext) (lkIndNestedAllSteps Ψ) := by
  have hB : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      f ∉ lkIndNested_fns.map Fn.name → Γext.Has f S →
      (∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) →
      (lkIndNestedBaseEnv Γext).Has f S :=
    fun hni h hX => base_has_ext hni h hX
  have hMal0 := hB (by decide) hext.hMalloc (fun _ _ _ _ h => h)
  have hFre0 := hB (by decide) hext.hFree (fun _ _ _ _ h => h)
  have hDec0 := hB (by decide) hext.hDec (fun _ _ _ _ h => h)
  have hTag0 := hB (by decide) hext.hObjTag (fun _ _ _ _ h => h)
  have hGet0 := hB (by decide) hext.hCtorGet (fun _ _ _ _ h => h)
  have hHd0 := hB (by decide) hext.hListHead (fun _ _ _ _ h => h)
  have hTl0 := hB (by decide) hext.hListTail (fun _ _ _ _ h => h)
  have hNeq0 := hB (by decide) hext.hNameEq (fun _ _ _ _ h => h)
  have hEIn0 := hB (by decide) hext.hEnvInit (fun _ _ _ _ h => h)
  have hEDe0 := hB (by decide) hext.hEnvDestroy (fun _ _ _ _ h => h)
  have hEEr0 := hB (by decide) hext.hEnvErase (fun _ _ _ _ h => h)
  have hEEv0 := hB (by decide) hext.hEnvEraseVec (fun _ _ _ _ h => h)
  have hLcD0 := hB (by decide) hext.hLctxDestroy (fun _ _ _ _ h => h)
  have hNgD0 := hB (by decide) hext.hNgenDestroy (fun _ _ _ _ h => h)
  have hOvN0 := hB (by decide) hext.hOvNew (fun _ _ _ _ h => h)
  have hOvD0 := hB (by decide) hext.hOvDestroy (fun _ _ _ _ h => h)
  have hOvL0 := hB (by decide) hext.hOvDelete (fun _ _ _ _ h => h)
  have hOvP0 := hB (by decide) hext.hOvPushB (fun _ _ _ _ h => h)
  have hV2L0 := hB (by decide) hext.hVecToList (fun _ _ _ _ h => h)
  have hDLp0 := hB (by decide) hext.hDeclLparams (fun _ _ _ _ h => h)
  have hDTy0 := hB (by decide) hext.hDeclTypes (fun _ _ _ _ h => h)
  have hItN0 := hB (by decide) hext.hItName (fun _ _ _ _ h => h)
  have hCiV0 := hB (by decide) hext.hCinfoVal (fun _ _ _ _ h => h)
  have hCtI0 := hB (by decide) hext.hCtorInd (fun _ _ _ _ h => h)
  have hIsC0 := hB (by decide) hext.hCinfoIsCtor (fun _ _ _ _ h => h)
  have stepSub : ∀ {Γ₀ : Env} {s : EnvStep},
      s.fn ∈ lkIndNested_fns →
      EnvSub (lkIndNestedBaseEnv Γext) Γ₀ →
      EnvSub (lkIndNestedBaseEnv Γext) (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) := by
    intro Γ₀ s hmem hsub g as' bs' xs m Q X h
    dsimp only [envBind]
    split
    · next heq =>
      rcases heq with ⟨rfl, _, _⟩
      rcases h with ⟨_, ⟨hni, _⟩, _⟩; exact False.elim (hni (List.mem_map_of_mem hmem))
    · exact hsub g as' bs' xs m Q X h
  have mkStep : ∀ {Γ₀ : Env} {s : EnvStep} {ss : List EnvStep},
      (∀ t ∈ s :: ss, t.fn ∈ lkIndNested_fns) →
      EnvSub (lkIndNestedBaseEnv Γext) Γ₀ →
      (∀ Γ, EnvSub (lkIndNestedBaseEnv Γext) Γ → EnvSub Γ₀ Γ → EnvMono Γ →
        ∀ xs m Q X, s.mkSpec Γ₀ xs m Q X → Func.wpRoInd ro Γ Ψ s.fn.body xs m Q X) →
      ((∀ t ∈ ss, t.fn ∈ lkIndNested_fns) →
        EnvSub (lkIndNestedBaseEnv Γext) (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) →
        EnvStepsOk ro Ψ (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss) →
      EnvStepsOk ro Ψ Γ₀ (s :: ss) :=
    fun hmem hbase h1 hrest =>
      ⟨fun Γ hsub hm xs m Q X h => h1 Γ (envSub_trans hbase hsub) hsub hm xs m Q X h,
       hrest (fun t ht => hmem t (List.mem_cons_of_mem _ ht))
         (stepSub (hmem _ List.mem_cons_self) hbase)⟩
  have hmem0 : ∀ t ∈ lkIndNestedAllSteps Ψ, t.fn ∈ lkIndNested_fns := fun t ht => by
    rw [← lkIndNestedAllSteps_fns Ψ]; exact List.mem_map_of_mem ht
  have s0 : EnvSub (lkIndNestedBaseEnv Γext) (lkIndNestedBaseEnv Γext) := fun _ _ _ _ _ _ _ h => h
  dsimp only [lkIndNestedAllSteps] at hmem0 ⊢
  refine mkStep hmem0 s0 (fun Γ hb _ _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lk_nested_state_destroy_wp Γ (has_of_sub hb hEEv0) (has_of_sub hb hOvD0)
        (has_of_sub hb hDec0) (has_of_sub hb hLcD0) (has_of_sub hb hNgD0)
        (has_of_sub hb hFre0) xs m Q X h)) fun hmem1 s1 => ?_
  refine mkStep hmem1 s1 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lk_nested_state_new_wp Γ _ hsub xs m Q X h)) fun hmem2 s2 => ?_
  refine mkStep hmem2 s2 (fun Γ hb hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lk_env_clone_for_nested_wp Γ _ (cSpec_mono _ _ _ _) (has_of_sub hb hMal0)
        (has_of_sub hb hEIn0) (cSpec_has hsub hm _ _ _) (has_of_sub hb hEDe0)
        (has_of_sub hb hFre0) xs m Q X h)) fun hmem3 s3 => ?_
  refine mkStep hmem3 s3 (fun Γ hb _ _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lk_nested_env_delete_wp Γ (has_of_sub hb hEDe0) (has_of_sub hb hFre0) xs m Q X h))
    fun hmem4 s4 => ?_
  refine mkStep hmem4 s4 (fun Γ hb hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__mk_unique_name_wp Γ _ (cSpec_mono _ _ _ _)
        _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
        (has_of_sub hb hDec0) xs m Q X h)) fun hmem5 s5 => ?_
  refine mkStep hmem5 s5 (fun Γ hb hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__replace_params_wp Γ _ (cSpec_mono _ _ _ _)
        _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
        (has_of_sub hb hDec0) xs m Q X h)) fun hmem6 s6 => ?_
  refine mkStep hmem6 s6 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__is_nested_inductive_app_wp Γ _ hsub xs m Q X h))
    fun hmem7 s7 => ?_
  refine mkStep hmem7 s7 (fun Γ hb hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__instantiate_pi_params_wp Γ _ (cSpec_mono _ _ _ _)
        (has_of_sub hb hTag0) (has_of_sub hb hGet0) (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hmem8 s8 => ?_
  refine mkStep hmem8 s8 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__replace_if_nested_wp Γ _ hsub xs m Q X h))
    fun hmem9 s9 => ?_
  refine mkStep hmem9 s9 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__replace_all_nested_wp Γ _ hsub xs m Q X h))
    fun hmem10 s10 => ?_
  refine mkStep hmem10 s10 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__get_params_wp Γ _ hsub xs m Q X h)) fun hmem11 s11 => ?_
  refine mkStep hmem11 s11 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_fn__run_wp Γ _ hsub xs m Q X h)) fun hmem12 s12 => ?_
  refine mkStep hmem12 s12 (fun Γ hb _ _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__find_aux_idx_wp Γ (has_of_sub hb hNeq0) xs m Q X h))
    fun hmem13 s13 => ?_
  refine mkStep hmem13 s13 (fun Γ hb _ _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__find_aux_rec_idx_wp Γ (has_of_sub hb hNeq0) xs m Q X h))
    fun hmem14 s14 => ?_
  refine mkStep hmem14 s14 (fun Γ hb hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__add_const_tracked_wp Γ _ (cSpec_mono _ _ _ _)
        (cSpec_has hsub hm _ _ _) (has_of_sub hb hOvP0) (has_of_sub hb hEEr0) xs m Q X h))
    fun hmem15 s15 => ?_
  refine mkStep hmem15 s15 (fun Γ hb hsub hm xs m Q X h => ?_) fun hmem16 s16 => ?_
  · have hAux : Γ.Has "lean__elim_nested_inductive_result__find_aux_idx"
        (lkNestedFindVecIdxSpec 176#64) :=
      has_of_sub hsub (envBind_has_other (by decide)
        (envBind_has_other (by decide) (envBind_has_self (fun _ _ _ _ h => h))))
    exact func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__restore_constructor_name_wp Γ
        _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _)
        (cSpec_has hsub hm _ _ _) (has_of_sub hb hIsC0) (has_of_sub hb hCiV0)
        (has_of_sub hb hCtI0) hAux (cSpec_has hsub hm _ _ _)
        (has_of_sub hb hTag0) (has_of_sub hb hGet0) (cSpec_has hsub hm _ _ _) xs m Q X h)
  refine mkStep hmem16 s16 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__restore_nested_step_wp Γ _ hsub xs m Q X h))
    fun hmem17 s17 => ?_
  refine mkStep hmem17 s17 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__restore_nested_wp Γ _ hsub xs m Q X h))
    fun hmem18 s18 => ?_
  refine mkStep hmem18 s18 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__mk_aux_rec_name_map_wp Γ _ hsub xs m Q X h))
    fun hmem19 s19 => ?_
  refine mkStep hmem19 s19 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__elim_nested_inductive_result__process_rec_wp Γ _ hsub xs m Q X h))
    fun hmem20 s20 => ?_
  refine mkStep hmem20 s20 (fun Γ hb _ _ xs m Q X h =>
      lean__elim_nested_inductive_result__check_aux2nested_params_wp ro Γ Ψ
        (has_of_sub hb hDLp0) (has_of_sub hb hDec0) xs m Q X h) fun hmem21 s21 => ?_
  refine mkStep hmem21 s21 (fun Γ _ hsub _ xs m Q X h =>
      lean__elim_nested_inductive_result__post_checks_wp ro Γ _ Ψ hsub xs m Q X h)
    fun hmem22 s22 => ?_
  refine mkStep hmem22 s22 (fun Γ hb _ _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__orig_all_names_list_wp Γ (has_of_sub hb hOvN0) (has_of_sub hb hDTy0)
        (has_of_sub hb hHd0) (has_of_sub hb hItN0) (has_of_sub hb hOvP0)
        (has_of_sub hb hTl0) (has_of_sub hb hOvL0) (has_of_sub hb hV2L0) xs m Q X h))
    fun hmem23 s23 => ?_
  refine mkStep hmem23 s23 (fun Γ _ hsub _ xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lean__env_add_inductive_wp Γ _ hsub xs m Q X h)) fun hmem24 s24 => ?_
  exact mkStep hmem24 s24 (fun Γ _ hsub hm xs m Q X h => func_wp_to_wpRoInd ro Ψ
      (lk_env_add_inductive_wp Γ _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun _ _ => trivial

public section

/-- **Closed `25/25` (`100%`) `ModuleOkRoInd` Certificate over `lkIndNested_fns`**:
Every one of the `25` functions in `Env/InductiveNested.lean` is verified with its explicit CPS
contract (including `Func.wpRoInd` indirect type-checker calls in `check_aux2nested_params` and
`post_checks`), zero string-literal `match` bloat, and `XPost := False`. -/
theorem lkIndNestedAllMod_moduleOkRoInd (Γext : Env) (hext : LkIndNestedAllExtOk Γext)
    (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (lkIndNestedAllEnv Γext Ψ) Ψ lkIndNestedAllMod := by
  refine moduleOkRoInd_of_checkAcyclicRo lkIndNestedAllMod_checkAcyclicRo lkIndNested_fns_wf
    fun ro _ _ fn hmem xs m Q X hspec => ?_
  have hndM : (lkIndNestedAllMod.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclicTrie lkIndNestedAllMod_checkAcyclicTrie
  have hndS : ((lkIndNestedAllSteps (Ψ ro)).map (·.fn.name)).Nodup := by
    have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) =
        lkIndNestedAllMod.fns.map Fn.name := by
      change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ EnvStep.fn) = _
      rw [← List.map_map, lkIndNestedAllSteps_fns]; rfl
    rw [hEq]; exact hndM
  have hemp : ∀ s ∈ lkIndNestedAllSteps (Ψ ro), ∀ xs' m' Q' X',
      lkIndNestedBaseEnv Γext s.fn.name s.fn.as s.fn.rs xs' m' Q' X' → False := by
    intro s hs xs' m' Q' X' ⟨_, ⟨hni, _⟩, _⟩
    have hfn : s.fn ∈ lkIndNested_fns := by
      rw [← lkIndNestedAllSteps_fns (Ψ ro)]; exact List.mem_map_of_mem hs
    exact hni (List.mem_map_of_mem hfn)
  have hFold := (envFold_ok ro (Ψ ro) (lkIndNestedAllSteps (Ψ ro)) (lkIndNestedBaseEnv Γext)
    (envMonoWrap_mono _) hndS hemp (lkIndNestedAllSteps_ok ro Γext hext (Ψ ro))).2
  have hmemS : ∃ s ∈ lkIndNestedAllSteps (Ψ ro), s.fn = fn := by
    have : fn ∈ (lkIndNestedAllSteps (Ψ ro)).map EnvStep.fn := by
      simpa [lkIndNestedAllMod, lkIndNestedAllSteps_fns] using hmem
    rcases List.mem_map.mp this with ⟨s, hs, hEq⟩
    exact ⟨s, hs, hEq⟩
  rcases hmemS with ⟨s, hs, rfl⟩
  exact hFold s hs xs m Q X hspec

end

private theorem sep_write_u64s_local (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : ws.length * 8 ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region a (ws.length * 8) ⋆ F) m) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' := by
  induction ws generalizing a F m with
  | nil => simp only [List.length_nil, Nat.zero_mul, region_zero] at h; exact ⟨m, h⟩
  | cons w rest ih =>
    simp only [List.length_cons] at hfit h
    rw [show (rest.length + 1) * 8 = 8 + rest.length * 8 by omega,
      region_split (a := a) (n1 := 8) (n2 := rest.length * 8) (by omega)] at h
    obtain ⟨v0, hv0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
      (show (region a 8 ⋆ (region (a + 8#64) (rest.length * 8) ⋆ F)) m by framecalc using h))
    have h1 := (store_cell64 w hv0).2
    obtain ⟨m2, hm2⟩ := ih (a + 8#64) (by omega)
      (show (region (a + 8#64) (rest.length * 8) ⋆ (cell64 a w ⋆ F)) (storeMem m i64 a w) by
        framecalc using h1)
    exact ⟨m2, by unfold lkU64Array; framecalc using hm2⟩

private theorem sep_replace_u64_exact_local {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ F) m) (ws : List (BitVec 64))
    (hws : ws.length * 8 = n) (hfit : n ≤ 2 ^ 64) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' :=
  sep_write_u64s_local a ws (by omega) (by rw [hws]; exact h)

private theorem cell64_zero_split_i32_local (p : BitVec 64) {f : Mem 64} (hf : cell64 p 0#64 f) :
    (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) f := by
  have hb : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  have h0 : Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p) f := hf
  rw [hb, eq_append_At p _ _ (by decide), Int.toBytes_length] at h0; exact h0

public section

/-! ## 2. Concrete Finite `Mem 64` Non-Vacuity Witnesses (`4` Witnesses) -/

abbrev NvGetParamsProp : Prop :=
  ∃ (Γ : Env) (m0 : Mem 64),
    (∀ o m Q X, o = 1#64 → Q () m → Γ "lk_inc" t1 [] (o, ()) m Q X) ∧
    Func.wp Γ lean__elim_nested_inductive_fn__get_params.body
      (0x0800#64, 0x3000#64, 1#64, 0x4000#64, 0x4100#64, ()) m0
      (fun (ok, res, err, ()) m' => ok = true ∧ res = 1#64 ∧ err = 0#32 ∧ m' = m0)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 1 (`get_params` zero-param execution)**:
Constructs a concrete finite `Mem 64` with `LkNestedState` (`nparams = 0` at `0x3050`) and
executes `lean__elim_nested_inductive_fn__get_params` on scalar `e = 1#64`, returning
`(true, 1#64, 0#32)` with unchanged memory. -/
theorem nv_lk_nested_get_params : NvGetParamsProp := by
  let Γ : Env := fun f as bs xs m Q _ =>
    f = "lk_inc" ∧ ∃ (ha : as = t1) (hb : bs = []),
      (ha ▸ xs : Tup Val t1).1 = 1#64 ∧ Q (hb ▸ ()) m
  let m0 : Mem 64 := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (0x3000#64 + 80#64)
  have hc0 : cell64 (0x3000#64 + 80#64) 0#64 m0 := rfl
  refine ⟨Γ, m0, fun o m Q X ho hq => ⟨rfl, rfl, rfl, ho, hq⟩, ?_⟩
  refine lean__elim_nested_inductive_fn__get_params_wp Γ Γ (fun _ _ _ _ _ _ _ h => h) _ _ _ _ ?_
  dsimp only [lkNestedGetParamsSpec]
  refine ⟨fun _ m' => m' = m0, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ hm => ?_⟩
  subst hm; refine ⟨0, 0#64, emp, by rwa [sep_emp], rfl, rfl, rfl, rfl, rfl⟩

abbrev NvPostChecksWpRoIndProp : Prop :=
  ∃ (Γ : Env) (Ψ : CodeSpecEnv) (m0 : Mem 64),
    (∀ fn as bs xs m Q X, Ψ fn as bs xs m Q X → fn = 0xA000#64) ∧
    Func.wpRoInd RoState.empty Γ Ψ lean__elim_nested_inductive_result__post_checks.body
      (0x0800#64, 0x3000#64, 0x4200#64, ()) m0
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = m0)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 2 (`post_checks` `Func.wpRoInd` with `callInd`)**:
Constructs a concrete finite `Mem 64` containing `LkNestedState` (`0x3000`), `LkIndTcOps` (`0x4000`,
`check_fn = 0xA000`, `ctx = 0x7000`), and `origDecl` (`0x4200`) with `1` inductive type & `1`
constructor, and executes `lean__elim_nested_inductive_result__post_checks` via `Func.wpRoInd`
invoking `callInd 0xA000#64` and returning `(true, 0#32)`. -/
theorem nv_lk_nested_post_checks_wpRoInd : NvPostChecksWpRoIndProp := by
  let Ψ : CodeSpecEnv := fun fn as bs xs m Q _ =>
    fn = 0xA000#64 ∧ ∃ (ha : as = [i64, i64, i64, i32, i64, i64]) (hb : bs = t1),
      (ha ▸ xs : Tup Val [i64, i64, i64, i32, i64, i64]) =
        (0x7000#64, 0x5000#64, 0x6000#64, 0#32, 1#64, 1#64, ()) ∧
      Q (hb ▸ (1#64, ())) m
  let Γ : Env := fun f as bs xs m Q _ =>
    (f = "lk_decl_induct_lparams" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4200#64 ∧ Q (hb ▸ (1#64, ())) m) ∨
    (f = "c0_mheap_malloc" ∧ ∃ (ha : as = t2) (hb : bs = t1),
      (ha ▸ xs : Tup Val t2) = (0x0800#64, 24#64, ()) ∧ Q (hb ▸ (0x6000#64, ())) m) ∨
    (f = "lk_lctx_init" ∧ ∃ (ha : as = t2) (hb : bs = []),
      (ha ▸ xs : Tup Val t2) = (0x6000#64, 0#64, ()) ∧ Q (hb ▸ ()) m) ∨
    (f = "lk_decl_induct_types" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4200#64 ∧ Q (hb ▸ (0x4300#64, ())) m) ∨
    (f = "lk_list_head" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      ((ha ▸ xs : Tup Val t1).1 = 0x4300#64 ∧ Q (hb ▸ (0x4400#64, ())) m) ∨
      ((ha ▸ xs : Tup Val t1).1 = 0x4500#64 ∧ Q (hb ▸ (0x4600#64, ())) m)) ∨
    (f = "lk_list_tail" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      ((ha ▸ xs : Tup Val t1).1 = 0x4300#64 ∨ (ha ▸ xs : Tup Val t1).1 = 0x4500#64) ∧
      Q (hb ▸ (1#64, ())) m) ∨
    (f = "lk_indtype_ctors" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4400#64 ∧ Q (hb ▸ (0x4500#64, ())) m) ∨
    (f = "lk_ctor_decl_name" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4600#64 ∧ Q (hb ▸ (1#64, ())) m) ∨
    (f = "lk_env_find_rt" ∧ ∃ (ha : as = t4) (hb : bs = t1),
      (ha ▸ xs : Tup Val t4) = (0x0800#64, 0#64, 0x5000#64, 1#64, ()) ∧
      Q (hb ▸ (0x4700#64, ())) m) ∨
    (f = "lk_cinfo_type" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4700#64 ∧ Q (hb ▸ (1#64, ())) m) ∨
    (f = "lk_dec" ∧ ∃ (ha : as = t2) (hb : bs = [i32]),
      (ha ▸ xs : Tup Val t2) = (0x0800#64, 1#64, ()) ∧ Q (hb ▸ (0#32, ())) m) ∨
    (f = "lk_ind_lctx_delete" ∧ ∃ (ha : as = t2) (hb : bs = []),
      (ha ▸ xs : Tup Val t2) = (0x0800#64, 0x6000#64, ()) ∧ Q (hb ▸ ()) m)
  have hBase : region 0#64 0x4100 ((List.replicate 0x4100 0).At 0#64) :=
    ⟨List.replicate 0x4100 0, List.length_replicate, rfl⟩
  rw [show (0x4100 : Nat) = 0x3000 + (320 + (0x0EC0 + (56 + 0x00C8))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x3000 = 0x3000#64 := by decide
  have ha1 : 0x3000#64 + BitVec.ofNat 64 320 + BitVec.ofNat 64 0x0EC0 = 0x4000#64 := by decide
  rw [ha0, ha1] at hBase
  let wsSt : List (BitVec 64) :=
    [0x0800#64, 0#64, 0x5000#64, 0x4000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  let wsOps : List (BitVec 64) :=
    [0x9000#64, 0x9008#64, 0xA000#64, 0x9018#64, 0x9020#64, 0x9028#64, 0x7000#64]
  obtain ⟨m1, hm1⟩ := sep_replace_u64_exact_local
    (show (region 0x3000#64 320 ⋆ _) ((List.replicate 0x4100 0).At 0#64) by framecalc using hBase)
    wsSt (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exact_local
    (show (region 0x4000#64 56 ⋆ _) m1 by framecalc using hm1)
    wsOps (by decide) (by decide)
  have hOpsS : lkU64Array 0x4000#64 wsOps =
      (cell64 (0x4000#64 + 16#64) 0xA000#64 ⋆ cell64 (0x4000#64 + 48#64) 0x7000#64 ⋆
       (cell64 0x4000#64 0x9000#64 ⋆ cell64 (0x4000#64 + 8#64) 0x9008#64 ⋆
        cell64 (0x4000#64 + 24#64) 0x9018#64 ⋆ cell64 (0x4000#64 + 32#64) 0x9020#64 ⋆
        cell64 (0x4000#64 + 40#64) 0x9028#64)) := by
    simp [wsOps, lkU64Array, sep_emp]; ac_rfl
  have hStS : lkU64Array 0x3000#64 wsSt =
      (cell64 (0x3000#64 + 8#64) 0#64 ⋆ cell64 (0x3000#64 + 16#64) 0x5000#64 ⋆
       cell64 (0x3000#64 + 24#64) 0x4000#64 ⋆ cell64 (0x3000#64 + 88#64) 0#64 ⋆
       cell64 (0x3000#64 + 280#64) 0#64 ⋆
       (cell64 0x3000#64 0x0800#64 ⋆
        lkU64Array (0x3000#64 + 32#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 96#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 288#64) [0#64, 0#64, 0#64, 0#64])) := by
    simp [wsSt, lkU64Array, sep_emp]; ac_rfl
  rw [hOpsS, hStS] at hm0
  have hTlCell : ∃ R, (cell (t := i32) (0x3000#64 + 92#64) 0#32 ⋆ R) m0 := by
    have hsp := sep_mono (P := cell64 (0x3000#64 + 88#64) 0#64)
      (P' := cell (t := i32) (0x3000#64 + 88#64) 0#32 ⋆ cell (t := i32) (0x3000#64 + 92#64) 0#32)
      (fun _ hx => by
        have h' := cell64_zero_split_i32_local (0x3000#64 + 88#64) hx
        rwa [show 0x3000#64 + 88#64 + 4#64 = 0x3000#64 + 92#64 by decide] at h')
      (show (cell64 (0x3000#64 + 88#64) 0#64 ⋆ _) m0 by framecalc using hm0)
    exact ⟨_, by framecalc using hsp⟩
  refine ⟨Γ, Ψ, m0, fun _ _ _ _ _ _ _ h => h.1, ?_⟩
  refine lean__elim_nested_inductive_result__post_checks_wp RoState.empty Γ Γ Ψ
    (fun _ _ _ _ _ _ _ h => h) _ _ _ _ ?_
  dsimp only [lkPostChecksSpec]
  refine ⟨fun r m' => r = (1#64, ()) ∧ m0 = m', Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨0#64, _, by framecalc using hm0,
    fun r m' => r = (0x6000#64, ()) ∧ m0 = m',
    Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; dsimp only; rw [ite_eq_right (by decide : (0x6000#64 : BitVec 64) ≠ 0#64)]
  refine ⟨fun _ m' => m0 = m', Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), ?_⟩
  rintro _ _ rfl
  refine ⟨fun r m' => r = (0x4300#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; refine ⟨1, by decide, by decide, ?_⟩
  refine ⟨fun r m' => r = (0x4400#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun r m' => r = (0x4500#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))))),
    ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; refine ⟨1, by decide, by decide, ?_⟩
  refine ⟨fun r m' => r = (0x4600#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun r m' => r = (1#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨0#64, _, by framecalc using hm0, 0x5000#64, _, by framecalc using hm0,
    fun r m' => r = (0x4700#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; dsimp only; rw [ite_eq_right (by decide : (0x4700#64 : BitVec 64) ≠ 0#64)]
  rcases hTlCell with ⟨Rtl, htl⟩
  refine ⟨0x4000#64, _, by framecalc using hm0, 0xA000#64, _, by framecalc using hm0,
    0x4000#64, _, by framecalc using hm0, 0x7000#64, _, by framecalc using hm0,
    0x5000#64, _, by framecalc using hm0, 0#32, Rtl, htl,
    fun r m' => r = (1#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun r m' => r = (1#64, ()) ∧ m0 = m', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
  refine ⟨fun _ m' => m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl⟩)))))))))), ?_⟩
  rintro _ _ rfl
  refine ⟨fun r m' => r = (1#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl, rfl, rfl⟩))))),
    ?_⟩
  rintro _ _ ⟨rfl, rfl⟩; refine ⟨Or.inr (by decide), ?_⟩
  refine ⟨fun r m' => r = (1#64, ()) ∧ m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩))))),
    ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨Or.inr (by decide), 0, 0#64, _, by framecalc using hm0, by decide, ?_⟩
  exact ⟨fun _ m' => m0 = m',
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, rfl, rfl, rfl, rfl⟩)))))))))), fun _ _ hm => ⟨rfl, rfl, hm.symm⟩⟩

abbrev NvStateNewNonScalarProp : Prop :=
  ∃ (Γ : Env) (m0 : Mem 64),
    Func.wp Γ lk_nested_state_new.body (0x0800#64, 0#64, 0x5000#64, 0x4200#64, 0x4000#64, ()) m0
      (fun (st, ()) m' => st = 0#64 ∧ m' = m0) (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 3 (`lk_nested_state_new` non-scalar `nparams` guard)**:
Executes `lk_nested_state_new` on a concrete finite `Mem 64` where `nparams = 0x4800#64`
(non-scalar), returning `0#64` cleanly with unchanged memory. -/
theorem nv_lk_nested_state_new_nonscalar : NvStateNewNonScalarProp := by
  let Γ : Env := fun f as bs xs m Q _ =>
    (f = "lk_decl_induct_nparams" ∧ ∃ (ha : as = t1) (hb : bs = t1),
      (ha ▸ xs : Tup Val t1).1 = 0x4200#64 ∧ Q (hb ▸ (0x4800#64, ())) m) ∨
    (f = "lk_is_scalar" ∧ ∃ (ha : as = t1) (hb : bs = [i32]),
      (ha ▸ xs : Tup Val t1).1 = 0x4800#64 ∧ Q (hb ▸ (0#32, ())) m)
  refine ⟨Γ, ∅, lk_nested_state_new_wp Γ Γ (fun _ _ _ _ _ _ _ h => h) _ _ _ _ ?_⟩
  dsimp only [lkNestedStateNewSpec]
  refine ⟨fun r m' => r = (0x4800#64, ()) ∧ m' = ∅, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ ⟨hr, hm⟩ => ?_⟩
  subst hr hm
  refine ⟨fun r m' => r = (0#32, ()) ∧ m' = ∅, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ ⟨hr, hm⟩ => ?_⟩
  subst hr hm; exact ⟨rfl, rfl⟩

abbrev NvEnvAddInductiveNullEnvProp : Prop :=
  ∀ Γ : Env,
    Func.wp Γ lean__env_add_inductive.body (0x0800#64, 0#64, 0#64, 0x4200#64, 0x4000#64, ()) ∅
      (fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = ∅) (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 4 (`lean__env_add_inductive` null-`env` guard)**:
Executes `lean__env_add_inductive` in ANY environment `Γ` on `env = 0#64` and finite `Mem 64`
`∅`, returning `(false, 2#32)` with unchanged memory. -/
theorem nv_lk_env_add_inductive_null_env : NvEnvAddInductiveNullEnvProp := by
  intro Γ
  refine lean__env_add_inductive_wp Γ Γ (fun _ _ _ _ _ _ _ h => h) _ _ _ _ ?_
  dsimp only [lkLeanEnvAddInductiveSpec]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl, rfl⟩

/-! ## 3. Unified Wave 4e Phase-2 `Env/InductiveNested` 25/25 Master Certificate -/

/-- Unified Wave 4e Phase-2 `Env/InductiveNested` master certificate closing `25/25` (`100%`) of
`lkIndNested_fns` under `ModuleOkRoInd`, exporting all `12` newly certified WP theorems and `4`
concrete finite `Mem 64` non-vacuity witnesses (`nv_*`). -/
structure LkIndNestedWp2Cert : Prop where
  fnCount : lkIndNestedAllMod.fns.length = 25
  acyclicRo : lkIndNestedAllMod.checkAcyclicRo = true
  acyclicTrie : lkIndNestedAllMod.checkAcyclicTrie = true
  moduleOkRoInd : ∀ Γext, LkIndNestedAllExtOk Γext → ∀ Ψ,
    ModuleOkRoInd (lkIndNestedAllEnv Γext Ψ) Ψ lkIndNestedAllMod
  wpStateNew : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkNestedStateNewSpec Γc xs m Q X →
    Func.wp Γ lk_nested_state_new.body xs m Q X
  wpIsNestedApp : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkIsNestedInductiveAppSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_fn__is_nested_inductive_app.body xs m Q X
  wpReplaceIfNested : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkReplaceIfNestedSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_fn__replace_if_nested.body xs m Q X
  wpReplaceAllNested : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkReplaceAllNestedSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_fn__replace_all_nested.body xs m Q X
  wpGetParams : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkNestedGetParamsSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_fn__get_params.body xs m Q X
  wpRun : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkNestedRunSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_fn__run.body xs m Q X
  wpRestoreNestedStep : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkRestoreNestedStepSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_result__restore_nested_step.body xs m Q X
  wpRestoreNested : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkRestoreNestedSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_result__restore_nested.body xs m Q X
  wpMkAuxRecNameMap : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkMkAuxRecNameMapSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_result__mk_aux_rec_name_map.body xs m Q X
  wpProcessRec : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkProcessRecSpec Γc xs m Q X →
    Func.wp Γ lean__elim_nested_inductive_result__process_rec.body xs m Q X
  wpPostChecksRoInd : ∀ ro Γ Γc Ψ, EnvSub Γc Γ → ∀ xs m Q X, lkPostChecksSpec Γc Ψ xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__elim_nested_inductive_result__post_checks.body xs m Q X
  wpEnvAddInductive : ∀ Γ Γc, EnvSub Γc Γ → ∀ xs m Q X, lkLeanEnvAddInductiveSpec Γc xs m Q X →
    Func.wp Γ lean__env_add_inductive.body xs m Q X
  nvGetParams : NvGetParamsProp
  nvPostChecksWpRoInd : NvPostChecksWpRoIndProp
  nvStateNewNonScalar : NvStateNewNonScalarProp
  nvEnvAddInductiveNullEnv : NvEnvAddInductiveNullEnvProp

theorem lkIndNestedWp2Cert : LkIndNestedWp2Cert :=
  ⟨lkIndNestedAllMod_fns_length, lkIndNestedAllMod_checkAcyclicRo,
   lkIndNestedAllMod_checkAcyclicTrie, lkIndNestedAllMod_moduleOkRoInd,
   lk_nested_state_new_wp, lean__elim_nested_inductive_fn__is_nested_inductive_app_wp,
   lean__elim_nested_inductive_fn__replace_if_nested_wp,
   lean__elim_nested_inductive_fn__replace_all_nested_wp,
   lean__elim_nested_inductive_fn__get_params_wp, lean__elim_nested_inductive_fn__run_wp,
   lean__elim_nested_inductive_result__restore_nested_step_wp,
   lean__elim_nested_inductive_result__restore_nested_wp,
   lean__elim_nested_inductive_result__mk_aux_rec_name_map_wp,
   lean__elim_nested_inductive_result__process_rec_wp,
   lean__elim_nested_inductive_result__post_checks_wp, lean__env_add_inductive_wp,
   nv_lk_nested_get_params, nv_lk_nested_post_checks_wpRoInd,
   nv_lk_nested_state_new_nonscalar, nv_lk_env_add_inductive_null_env⟩

end

private theorem lkIndNestedWp5_std3_bundle : True := by
  let _ := @lkIndNestedAllMod_fns_length
  let _ := @lkIndNestedAllMod_checkAcyclicRo
  let _ := @lkIndNestedAllMod_checkAcyclicTrie
  let _ := @lkIndNestedAllMod_moduleOkRoInd
  let _ := @nv_lk_nested_get_params
  let _ := @nv_lk_nested_post_checks_wpRoInd
  let _ := @nv_lk_nested_state_new_nonscalar
  let _ := @nv_lk_env_add_inductive_null_env
  let _ := @lkIndNestedWp2Cert
  trivial

#assert_std3 lkIndNestedWp5_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
