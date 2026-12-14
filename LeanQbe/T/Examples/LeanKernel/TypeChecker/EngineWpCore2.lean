/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LinkRec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Cyclic `34`-Function `ModuleRecOk`, Semantic CIC Bridge, & `LkTcCoreWpCert` (`EngineWpCore2`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
cyclic linking and direct Layer 1A/1B CIC soundness bridge for all `34` FrameCalc WP-verified
core `TypeChecker` entrypoints proved in `TypeChecker/EngineWpCore.lean`:
1. **Closed `34`-Function Cyclic `LinkRec.ModuleRecOk` (`lkTcCoreRecMod`)**:
   - `lkTcCoreRecMod_checkCyclic` (`t_kernel_rfl`), `lkTcCoreRecMod_fns_wf`,
   - `lkTcCoreRecMod_moduleRecOk` (via `moduleRecOk_of_step`), `lkTcCoreRecMod_sound_rec`
     (via `Env.sound_rec`), and `lkTcCoreRecMod_sound_rec_unfold` (via `Env.sound_rec_unfold`).
2. **Direct Semantic Bridge to `TcCheckRule` / `Spec.TrExpr` / `VEnv.IsDefEq` / `VEnv.HasType`**:
   - `lk_tc_infer_sound_trTyping`, `lk_tc_check_sound_trTyping`,
     `lk_tc_infer_type_dispatch_mvar_rejected`, `lk_tc_ensure_sort_sound_hasType`,
     `lk_tc_ensure_type_sound_hasType`, `lk_tc_is_prop_sound_prop`,
     `lk_tc_is_def_eq_proof_irrel_sound_isDefEq`, `lk_tc_is_def_eq_unit_like_sound_isDefEq`,
     `lk_tc_is_def_eq_sound_isDefEq`, `lk_tc_whnf_sound_isDefEq`, and
     `lk_tc_reduce_recursor_sound_isDefEq`.
3. **Master Certificate `LkTcCoreWpCert`, `3` Concrete Non-Vacuity Witnesses, & `#assert_std3`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpCore2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed Cyclic `34`-Function `ModuleRecOk` & `Env.sound_rec` Certificate -/

/-- All `34` WP-verified core cyclic `TypeChecker` functions across `Whnf`, `Infer`, `Recursor`,
and `DefEq`. -/
@[expose] def lkTcCoreRecFns : List Fn :=
  [ lk_tc_ensure_sort_core, lk_tc_ensure_pi_core, lk_tc_ensure_sort, lk_tc_ensure_pi
  , lk_tc_ensure_type, lk_tc_is_prop, lk_tc_whnf_fvar, lk_tc_reduce_proj
  , lk_tc_whnf_core_beta, lk_tc_whnf
  , lk_tc_infer_fvar, lk_tc_infer_lit, lk_tc_infer_constant, lk_tc_infer_let_check_one
  , lk_tc_infer_type_dispatch, lk_tc_infer_type_core, lk_tc_infer, lk_tc_check
  , lk_tc_reduce_recursor, lk_tc_quot_reduce_rec, lk_tc_mk_nullary_cnstr
  , lk_tc_expr_pair_free, lk_tc_is_def_eq_binding_finish, lk_tc_is_def_eq_args
  , lk_tc_is_def_eq_proof_irrel, lk_tc_is_def_eq_offset, lk_tc_is_def_eq_unit_like
  , lk_tc_try_unfold_proj_app, lk_tc_try_string_lit_expansion_core
  , lk_tc_is_def_eq_core_pre, lk_tc_is_def_eq_core_fallbacks, lk_tc_is_def_eq_core_post
  , lk_tc_is_def_eq_core, lk_tc_is_def_eq ]

/-- Exact `77` external callee declarations referenced by `lkTcCoreRecFns`. -/
@[expose] def lkTcCoreRecExterns : List Extern :=
  let e := Extern.mk
  [ e "c0_mheap_malloc" t2 t1, e "c0_mheap_free" t2 [], e "lk_obj_tag" t1 [i32]
  , e "lk_inc" t1 [], e "lk_dec" t2 [i32], e "lk_ctor_get" [i64, i32] t1
  , e "lk_nat_size_in_bytes" t1 t1, e "lk_nat_beq" t3 t1, e "lk_name_eq" t3 [i32]
  , e "lk_list_head" t1 t1, e "lk_list_tail" t1 t1, e "lk_level_mk_succ" t2 t1
  , e "lk_level_normalizes_to_zero" t2 [i32], e "lk_expr_has_fvar" t1 [i32]
  , e "lk_expr_has_loose_bvars" t1 [i32], e "lk_expr_mk_sort" t2 t1, e "lk_expr_mk_const" t3 t1
  , e "lk_expr_mk_app" t3 t1, e "lk_lit_type" t2 t1, e "lk_expr_get_app_fn" t1 t1
  , e "lk_expr_get_app_num_args" t1 t1, e "lk_expr_eqv" t4 [i32], e "lk_expr_instantiate" t4 t1
  , e "lk_expr_instantiate_rev" t4 t1, e "lk_expr_instantiate_lparams" t5 t1
  , e "lk_defn_val_safety" t1 [i32], e "lk_cinfo_val" t1 t1, e "lk_cinfo_lparams" t1 t1
  , e "lk_cinfo_type" t1 t1, e "lk_list_length" t1 t1, e "lk_cinfo_is_unsafe" t1 [i32]
  , e "lk_cinfo_is_defn" t1 [i32], e "lk_env_is_quot_init" t1 [i32], e "lk_env_find" t3 t1
  , e "lk_str_lit_to_ctor" t2 t1, e "lk_is_str_oflist_app" t1 [i32], e "lk_apply_rev_args" t4 t1
  , e "lk_expr_map_find" t4 t1, e "lk_expr_map_insert" t5 [i32], e "lk_expr_pset_insert" t5 [i32]
  , e "lk_lctx_find_decl_fvar" t2 t1, e "lk_lctx_is_let_fvar" t2 [i32], e "lk_lctx_whnf_fvar" t2 t1
  , e "lk_tc_u64_vec_free" t2 [], e "lk_tc_u64_vec_alloc" t3 t1, e "lk_tc_u64_vec_fill_fwd" t3 t1
  , e "lk_tc_set_err" [i64, i32, i64, i64, i64] [], e "lk_tc_sync_env" t1 []
  , e "lk_tc_mk_app_slice" t5 t1, e "lk_tc_is_bool_true" t1 [i32], e "lk_tc_is_quot_name" t1 [i32]
  , e "lk_tc_to_proj_idx" t1 t1, e "lk_tc_is_nat_zero" t1 [i32], e "lk_tc_is_nat_succ" t2 t1
  , e "lk_tc_level_list_equiv" t3 [i32], e "lk_tc_check_level" t2 [i32]
  , e "lk_tc_check_nat_size" t2 [i32], e "lk_tc_unfold_definition" t2 t1
  , e "lk_induct_val_ctors" t1 t1, e "lk_tc_inductive_reduce_rec" t2ii t1
  , e "lk_tc_reduce_proj_core" t4 t1, e "lk_tc_whnf_core" t2ii t1
  , e "lk_tc_whnf_core_cached" t2iii t1, e "lk_tc_reduce_nat" t2 t1
  , e "lk_tc_infer_lambda" t2i t1, e "lk_tc_infer_pi" t2i t1, e "lk_tc_infer_app" t2i t1
  , e "lk_tc_infer_let" t2i t1, e "lk_tc_infer_proj" t2i t1, e "lk_tc_quick_is_def_eq" t3 [i32]
  , e "lk_tc_try_eta_expansion_core" t3 [i32], e "lk_tc_try_eta_struct_core" t3 [i32]
  , e "lk_tc_is_def_eq_app" t3 [i32], e "lk_tc_lazy_delta_reduction" t2 [i32]
  , e "lk_tc_lazy_delta_proj_reduction" t5 [i32], e "lk_tc_is_unit_like" t2 [i32]
  , e "lk_tc_accel_dispatch" t2 t1 ]

/-- Cyclic `34`-function core `TypeChecker` module for `LinkRec.ModuleRecOk` verification. -/
@[expose] def lkTcCoreRecMod : LeanQbe.T.Module :=
  { fns := lkTcCoreRecFns, externs := lkTcCoreRecExterns, exits := [] }

theorem lkTcCoreRecMod_checkCyclic : checkCyclic lkTcCoreRecMod = true := by t_kernel_rfl

theorem lkTcCoreRecMod_fns_wf : ∀ fn ∈ lkTcCoreRecMod.fns, fn.Wf := by
  intro fn hfn; simp only [lkTcCoreRecMod, lkTcCoreRecFns, List.mem_cons, List.not_mem_nil,
    or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_tc_ensure_sort_core_wf
  · exact lk_tc_ensure_pi_core_wf
  · exact lk_tc_ensure_sort_wf
  · exact lk_tc_ensure_pi_wf
  · exact lk_tc_ensure_type_wf
  · exact lk_tc_is_prop_wf
  · exact lk_tc_whnf_fvar_wf
  · exact lk_tc_reduce_proj_wf
  · exact lk_tc_whnf_core_beta_wf
  · exact lk_tc_whnf_wf
  · exact lk_tc_infer_fvar_wf
  · exact lk_tc_infer_lit_wf
  · exact lk_tc_infer_constant_wf
  · exact lk_tc_infer_let_check_one_wf
  · exact lk_tc_infer_type_dispatch_wf
  · exact lk_tc_infer_type_core_wf
  · exact lk_tc_infer_wf
  · exact lk_tc_check_wf
  · exact lk_tc_reduce_recursor_wf
  · exact lk_tc_quot_reduce_rec_wf
  · exact lk_tc_mk_nullary_cnstr_wf
  · exact lk_tc_expr_pair_free_wf
  · exact lk_tc_is_def_eq_binding_finish_wf
  · exact lk_tc_is_def_eq_args_wf
  · exact lk_tc_is_def_eq_proof_irrel_wf
  · exact lk_tc_is_def_eq_offset_wf
  · exact lk_tc_is_def_eq_unit_like_wf
  · exact lk_tc_try_unfold_proj_app_wf
  · exact lk_tc_try_string_lit_expansion_core_wf
  · exact lk_tc_is_def_eq_core_pre_wf
  · exact lk_tc_is_def_eq_core_fallbacks_wf
  · exact lk_tc_is_def_eq_core_post_wf
  · exact lk_tc_is_def_eq_core_wf
  · exact lk_tc_is_def_eq_wf

/-- One-step specification environment mapping all `34` `lkTcCoreRecFns` to their CPS specs over
callee environment `Γc`. -/
@[expose] def lkTcCoreStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lk_tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortCoreSpec Γc xs m Q X
  | "lk_tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsurePiCoreSpec Γc xs m Q X
  | "lk_tc_ensure_sort", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortSpec Γc xs m Q X
  | "lk_tc_ensure_pi", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsurePiSpec Γc xs m Q X
  | "lk_tc_ensure_type", [.bits 64, .bits 64], [.bits 64] => lkTcEnsureTypeSpec Γc xs m Q X
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => lkTcIsPropSpec Γc xs m Q X
  | "lk_tc_whnf_fvar", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfFvarSpec Γc xs m Q X
  | "lk_tc_reduce_proj", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceProjSpec Γc xs m Q X
  | "lk_tc_whnf_core_beta", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lkTcWhnfCoreBetaSpec Γc xs m Q X
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => lkTcWhnfSpec Γc xs m Q X
  | "lk_tc_infer_fvar", [.bits 64, .bits 64], [.bits 64] => lkTcInferFvarSpec Γc xs m Q X
  | "lk_tc_infer_lit", [.bits 64, .bits 64], [.bits 64] => lkTcInferLitSpec Γc xs m Q X
  | "lk_tc_infer_constant", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferConstantSpec Γc xs m Q X
  | "lk_tc_infer_let_check_one", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcInferLetCheckOneSpec Γc xs m Q X
  | "lk_tc_infer_type_dispatch", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferTypeDispatchSpec Γc xs m Q X
  | "lk_tc_infer_type_core", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferTypeCoreSpec Γc xs m Q X
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] => lkTcInferSpec Γc xs m Q X
  | "lk_tc_check", [.bits 64, .bits 64, .bits 64], [.bits 64] => lkTcCheckSpec Γc xs m Q X
  | "lk_tc_reduce_recursor", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceRecursorSpec Γc xs m Q X
  | "lk_tc_quot_reduce_rec", [.bits 64, .bits 64], [.bits 64] => lkTcQuotReduceRecSpec Γc xs m Q X
  | "lk_tc_mk_nullary_cnstr", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcMkNullaryCnstrSpec Γc xs m Q X
  | "lk_tc_expr_pair_free", [.bits 64, .bits 64], [] => lkTcExprPairFreeSpec Γc xs m Q X
  | "lk_tc_is_def_eq_binding_finish", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 32] => lkTcIsDefEqBindingFinishSpec Γc xs m Q X
  | "lk_tc_is_def_eq_args", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqArgsSpec Γc xs m Q X
  | "lk_tc_is_def_eq_proof_irrel", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqProofIrrelSpec Γc xs m Q X
  | "lk_tc_is_def_eq_offset", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqOffsetSpec Γc xs m Q X
  | "lk_tc_is_def_eq_unit_like", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqUnitLikeSpec Γc xs m Q X
  | "lk_tc_try_unfold_proj_app", [.bits 64, .bits 64], [.bits 64] =>
      lkTcTryUnfoldProjAppSpec Γc xs m Q X
  | "lk_tc_try_string_lit_expansion_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcTryStrLitExpSpec Γc xs m Q X
  | "lk_tc_is_def_eq_core_pre", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqCorePreSpec Γc xs m Q X
  | "lk_tc_is_def_eq_core_fallbacks", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqCoreFallbacksSpec Γc xs m Q X
  | "lk_tc_is_def_eq_core_post", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqCorePostSpec Γc xs m Q X
  | "lk_tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqCoreSpec Γc xs m Q X
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] => lkTcIsDefEqSpec Γc xs m Q X
  | _, _, _ => False

/-- Fuel-indexed mutually recursive specification family for `lkTcCoreRecMod` over `Γext`. -/
@[expose] def lkTcCoreRecEnv (Γext : Env) : Nat → Env
  | 0 => fun _ _ _ _ _ _ _ => False
  | k + 1 =>
    let Γprev : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcCoreRecMod.fns.map Fn.sig ∧ lkTcCoreRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcCoreRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    lkTcCoreStepEnv Γprev

/-- **Closed `34`-Function Cyclic `LinkRec.ModuleRecOk` Certificate (`<= std3`, `0` `sorry`)!** -/
theorem lkTcCoreRecMod_moduleRecOk (Γext : Env) :
    ModuleRecOk (lkTcCoreRecEnv Γext) Γext lkTcCoreRecMod := by
  refine moduleRecOk_of_step lkTcCoreRecMod_checkCyclic lkTcCoreRecMod_fns_wf ?_
  intro k fn hfn Γ hrec hext xs m Q X hspec
  cases k with
  | zero => exact hspec.elim
  | succ k =>
    let Γprev : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcCoreRecMod.fns.map Fn.sig ∧ lkTcCoreRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcCoreRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    have hsub : EnvSub Γprev Γ := by
      rintro f as bs xs' m' Q' X' (⟨hsig, hg⟩ | ⟨hsig, hg⟩)
      · obtain ⟨g, hgmem, hgeq⟩ := List.mem_map.mp hsig
        cases hgeq; exact hrec g hgmem k (Nat.lt_succ_self k) xs' m' Q' X' hg
      · obtain ⟨ex, hexm, heeq⟩ := List.mem_map.mp hsig
        cases heeq; exact hext ex hexm xs' m' Q' X' hg
    simp only [lkTcCoreRecMod, lkTcCoreRecFns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lk_tc_ensure_sort_core_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_ensure_pi_core_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_ensure_sort_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_ensure_pi_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_ensure_type_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_prop_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_whnf_fvar_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_reduce_proj_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_whnf_core_beta_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_whnf_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_fvar_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_lit_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_constant_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_let_check_one_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_type_dispatch_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_type_core_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_infer_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_check_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_reduce_recursor_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_quot_reduce_rec_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_mk_nullary_cnstr_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_expr_pair_free_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_binding_finish_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_args_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_proof_irrel_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_offset_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_unit_like_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_try_unfold_proj_app_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_try_string_lit_expansion_core_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_core_pre_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_core_fallbacks_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_core_post_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_core_wp Γ Γprev hsub xs m Q X hspec
    · exact lk_tc_is_def_eq_wp Γ Γprev hsub xs m Q X hspec

/-- Closed `Env.ofModuleRec` soundness for all `34` cyclic `TypeChecker` functions. -/
theorem lkTcCoreRecMod_sound_rec (Γext : Env) :
    ∀ fn ∈ lkTcCoreRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext) fn.body xs m Q X :=
  Env.sound_rec (lkTcCoreRecMod_moduleRecOk Γext)

/-- Strong-induction unfolding soundness (`Env.unfoldRecAt`) for `lkTcCoreRecMod`. -/
theorem lkTcCoreRecMod_sound_rec_unfold (Γext : Env) :
    ∀ (k : Nat) (fn : Fn), fn ∈ lkTcCoreRecMod.fns → ∀ xs m Q X,
      lkTcCoreRecEnv Γext k fn.name fn.as fn.rs xs m Q X →
      Env.unfoldRecAt lkTcCoreRecMod Γext k fn.name fn.as fn.rs xs m Q X :=
  Env.sound_rec_unfold (lkTcCoreRecMod_moduleRecOk Γext)

/-! ## 2. Direct Semantic CIC Bridge (`TcCheckRule` / `TrExpr` / `VEnv.IsDefEq` / `VEnv.HasType`) -/

theorem envSub_refl (Γ : Env) : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h

/-- Fuel-indexed CIC-sound callee environment linking C++0 runtime handles `(denE, denV, denU)`
and fuel-bounded heap invariant `inv : Nat → Mem 64 → Prop` (`inv k m` means heap invariant holds
with `tc->fuel ≤ k`) directly to Layer 1A/1B declarative CIC (`TcCheckRule`, `TrExprS`,
`SpecVEnv.IsDefEq`, `SpecVEnv.HasType`, `VLevel.IsZero`, `VEnv.IsUnitLike`, `Quot`, `Inductive`,
and Mode-V `AccelHook`). -/
structure TcCicCalleeSound (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ : VLCtx)
    (tc : BitVec 64) (inv : Nat → Mem 64 → Prop)
    (denE : BitVec 64 → LkExpr → Prop) (denV : BitVec 64 → VExpr → Prop)
    (denU : BitVec 64 → VLevel → Prop) (Γ : Env) : Prop where
  inv_mono : ∀ {k₁ k₂ m}, k₁ ≤ k₂ → inv k₁ m → inv k₂ m
  inv_ptrs : ∀ k m, inv k m → mTcStRtPoolEnv tc (fun _ _ _ _ _ => True) m
  inv_err : ∀ k m, inv k m → ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ k m, inv k m → ∃ hk R, (cell64 (tc + 104#64) hk ⋆ R) m
  inv_fuel : ∀ k m, inv k m → ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
    (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' → inv (fl.toNat - 1) m')
  inc_ok : ∀ k o m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ k rt o m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ k code e1 e2 nm m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, code, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ k m (Q : Post []), inv k m → (∀ m', inv k m' → Q () m') →
    Γ "lk_tc_sync_env" t1 [] (tc, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ k rt pool mp kE v m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, v, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ k rt pool ps a b m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ k lctx e m (Q : Post [i32]), inv k m → (∀ r m', inv k m' → Q r m') →
    Γ "lk_lctx_is_let_fvar" t2 [i32] (lctx, e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ k envP m (Q : Post [i32]), inv k m →
    (∀ qi m', inv k m' → (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γ "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ k e m (Q : Post [i32]), inv k m →
    (∀ t m', inv k m' →
      (t = 3#32 → ∀ e', denV e e' → ∃ u', e' = .sort u' ∧ u'.WF lps.length) →
      (t = 10#32 → ∀ eE, denE e eE → ∃ md ch, eE = .mdata md ch) → Q (t, ()) m') →
    Γ "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_sort : ∀ k s u' m (Q : Post t1), inv k m → denV s (.sort u') →
    (∀ u m', inv k m' → denU u u' → Q (u, ()) m') →
    Γ "lk_ctor_get" [i64, i32] t1 (s, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_mdata : ∀ k e md ch m (Q : Post t1), inv k m → denE e (.mdata md ch) →
    (∀ chP m', inv k m' → denE chP ch → Q (chP, ()) m') →
    Γ "lk_ctor_get" [i64, i32] t1 (e, 1#32, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ k rt u u' m (Q : Post [i32]), inv k m → denU u u' →
    (∀ z m', inv k m' → (z ≠ 2#32 → z ≠ 0#32 → u'.IsZero) → Q (z, ()) m') →
    Γ "lk_level_normalizes_to_zero" t2 [i32] (rt, u, ()) m Q (fun _ _ _ _ => False)
  inferCore_sound : ∀ k e io eE (P : Mem 64 → Prop) m (Q : Post t1), inv k m → P m → denE e eE →
    (∀ r m', inv k m' → P m' →
      (r ≠ 0#64 → ∃ rE, denE r rE ∧ TcCheckRule env lkenv lps Δ eE rE) → Q (r, ()) m') →
    Γ "lk_tc_infer_type_core" t2i t1 (tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_sound : ∀ k e eE m (Q : Post t1), inv k m → denE e eE →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → ∃ rE, denE r rE ∧ TcCheckRule env lkenv lps Δ eE rE ∧
        ∃ e' r' u, TrExprS env lkenv lps Δ eE e' ∧ TrExprS env lkenv lps Δ rE r' ∧
          env.HasType lps.length Δ.toVCtx e' r' ∧
          env.HasType lps.length Δ.toVCtx r' (.sort u) ∧
          denV e e' ∧ denV r r') → Q (r, ()) m') →
    Γ "lk_tc_infer" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSort_sound : ∀ k e e' s m (Q : Post t1), inv k m → denV e e' →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → ∃ u' w, u'.WF lps.length ∧ denV r (.sort u') ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (r, ()) m') →
    Γ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  isProp_sound : ∀ k p p' m (Q : Post [i32]), inv k m → denV p p' →
    (∀ res m', inv k m' →
      (res ≠ 2#32 → res ≠ 0#32 → ∃ u1, u1.WF lps.length ∧ u1.IsZero ∧
        env.HasType lps.length Δ.toVCtx p' (.sort u1)) → Q (res, ()) m') →
    Γ "lk_tc_is_prop" t2 [i32] (tc, p, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_sound : ∀ k ty ty' m (Q : Post [i32]), inv k m → denV ty ty' →
    (∀ res m', inv k m' → (res = 1#32 → env.IsUnitLike lps.length Δ.toVCtx ty') → Q (res, ()) m') →
    Γ "lk_tc_is_unit_like" t2 [i32] (tc, ty, ()) m Q (fun _ _ _ _ => False)
  defEq_sound : ∀ k a b a' b' T m (Q : Post [i32]), inv k m → denV a a' → denV b b' →
    env.HasType lps.length Δ.toVCtx a' T →
    (∀ res m', inv k m' → (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (res, ()) m') →
    Γ "lk_tc_is_def_eq" t3 [i32] (tc, a, b, ()) m Q (fun _ _ _ _ => False)
  defEqCore_sound : ∀ k a b a' b' T m (Q : Post [i32]), inv k m → denV a a' → denV b b' →
    env.HasType lps.length Δ.toVCtx a' T →
    (∀ res m', inv k m' → (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (res, ()) m') →
    Γ "lk_tc_is_def_eq_core" t3 [i32] (tc, a, b, ()) m Q (fun _ _ _ _ => False)
  whnf_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv k m' → (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  whnfCore_sound : ∀ k e e' A cr cp m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv k m' → (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γ "lk_tc_whnf_core" t2ii t1 (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  mapFind_whnf_sound : ∀ k rt pool mp e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ hit m', inv k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → ∃ r', denV hit r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (hit, ()) m') →
    Γ "lk_expr_map_find" t4 t1 (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar m', inv k m' → (ar ≠ 0#64 → ∃ r', denV ar r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  reduceNat_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ v m', inv k m' → (v ≠ 0#64 → ∃ r', denV v r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (v, ()) m') →
    Γ "lk_tc_reduce_nat" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ nxt m', inv k m' →
      (nxt ≠ 0#64 → ∃ r', denV nxt r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γ "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  quotRec_sound : ∀ k e e' A m (Q : Post t1), inv k m → denV e e' → lkenv.quotInit = true →
    (∀ qr m', inv k m' → (qr ≠ 0#64 → ∃ r', denV qr r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (qr, ()) m') →
    Γ "lk_tc_quot_reduce_rec" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  inductRec_sound : ∀ k e e' A cr cp m (Q : Post t1), inv k m → denV e e' →
    (∀ ir m', inv k m' → (ir ≠ 0#64 → ∃ r', denV ir r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ir, ()) m') →
    Γ "lk_tc_inductive_reduce_rec" t2ii t1 (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)

/-- **Semantic Bridge 1 (`lk_tc_infer` → `TrTyping`):** any non-zero return of C++0 `lk_tc_infer`
implies `TrTyping env lkenv lps Δ eE rE` via `TcCheckRule.sound`! -/
theorem lk_tc_infer_sound_trTyping {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp Γ lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧ (r ≠ 0#64 → ∃ rE, denE r rE ∧ TrTyping env lkenv lps Δ eE rE))
      X := by
  refine lk_tc_infer_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcInferSpec]
  refine cCall_intro (hs.inferCore_sound k e 1#32 eE (fun _ => True) m _ hm trivial hd ?_)
  intro r m' hm' _ hok
  exact ⟨hm', fun hr => let ⟨rE, hdr, hchk⟩ := hok hr; ⟨rE, hdr, hchk.sound⟩⟩

/-- **Semantic Bridge 2 (`lk_tc_check` → `TrTyping`):** C++0 `lk_tc_check` restores `tc->lparams`
and any non-zero return implies `TrTyping env lkenv lps Δ eE rE` via `TcCheckRule.sound`! -/
theorem lk_tc_check_sound_trTyping {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e lparams prevLp : BitVec 64} {eE : LkExpr} {R : Mem 64 → Prop} {m : Mem 64}
    {X : XPost} (hlp : (cell64 (tc + 40#64) prevLp ⋆ R) m)
    (hinv1 : ∀ m1, (cell64 (tc + 40#64) lparams ⋆ R) m1 → inv k m1) (hd : denE e eE) :
    Func.wp Γ lk_tc_check.body (tc, e, lparams, ()) m
      (fun (r, ()) m' => (cell64 (tc + 40#64) prevLp ⋆ R) m' ∧
        (r ≠ 0#64 → ∃ rE, denE r rE ∧ TrTyping env lkenv lps Δ eE rE)) X := by
  refine lk_tc_check_wp Γ Γ (envSub_refl Γ) _ m _ X ⟨prevLp, R, hlp, fun m1 hm1 => ?_⟩
  refine cCall_intro (hs.inferCore_sound k e 0#32 eE
    (fun m' => (cell64 (tc + 40#64) lparams ⋆ R) m') m1 _ (hinv1 m1 hm1) hm1 hd ?_)
  intro r m2 _ hm2 hok
  exact ⟨lparams, R, hm2, fun m3 hm3 =>
    ⟨hm3, fun hr => let ⟨rE, hdr, hchk⟩ := hok hr; ⟨rE, hdr, hchk.sound⟩⟩⟩

/-- **Semantic Bridge 3 (`.mvar` Rejection):** C++0 `lk_tc_infer_type_dispatch` on `LK_EXPR_MVAR`
(`tag = 2#32`) ALWAYS sets `LK_ERR_OTHER = 13#32` and returns `0#64`, directly matching
`tc_check_mvar_rejected`! -/
theorem lk_tc_infer_type_dispatch_mvar_rejected {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {io : BitVec 32} {id : LkName} {m : Mem 64} {X : XPost}
    (hm : inv k m)
    (htag : Γ "lk_obj_tag" t1 [i32] (e, ()) m (fun (t, ()) m' => t = 2#32 ∧ inv k m')
      (fun _ _ _ _ => False)) :
    Func.wp Γ lk_tc_infer_type_dispatch.body (tc, e, io, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ inv k m') X ∧
    (∀ ty, ¬ TcCheckRule env lkenv lps Δ (.mvar id) ty) := by
  refine ⟨lk_tc_infer_type_dispatch_wp Γ Γ (envSub_refl Γ) _ m _ X ?_,
    fun _ => tc_check_mvar_rejected⟩
  dsimp only [lkTcInferTypeDispatchSpec]
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2, ⟨_, htag, ?_⟩⟩
  rintro ⟨t, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; dsimp only
  rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 9#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 10#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 11#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32),
    ite_eq_left (Or.inl rfl)]
  exact cCall_intro (hs.setErr_ok k 13#32 e 0#64 0#64 m1 _ hm1 fun m2 hm2 => ⟨rfl, hm2⟩)

/-- **Semantic Bridge 4 (`lk_tc_ensure_sort` → `VEnv.HasType ... (.sort u)`):** non-zero return
implies `VEnv.HasType lps.length Δ.toVCtx x' (.sort u')` via `VEnv.IsDefEq`! -/
theorem lk_tc_ensure_sort_sound_hasType {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e s : BitVec 64} {x' e' : VExpr} {w : VLevel} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denV e e') (hx : env.HasType lps.length Δ.toVCtx x' e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w)) :
    Func.wp Γ lk_tc_ensure_sort_core.body (tc, e, s, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denV r (.sort u') ∧
          env.HasType lps.length Δ.toVCtx x' (.sort u'))) X := by
  refine lk_tc_ensure_sort_core_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcEnsureSortCoreSpec]
  refine cCall_intro (hs.tag_ok k e m _ hm fun t m1 hm1 h3 _ => ?_); dsimp only
  by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨u', rfl, hwf⟩ := h3 ht e' hd
    exact cCall_intro (hs.inc_ok k e m1 _ hm1 fun m2 hm2 => ⟨hm2, fun _ => ⟨u', hwf, hd, hx⟩⟩)
  · rw [ite_eq_right ht]
    refine cCall_intro (hs.whnf_sound k e e' (.sort w) m1 _ hm1 hd heT fun nw m2 hm2 hnw => ?_)
    dsimp only; by_cases h0 : nw = 0#64
    · rw [ite_eq_left h0]; exact ⟨hm2, fun hc => (hc rfl).elim⟩
    · rw [ite_eq_right h0]; obtain ⟨nw', hdnw, hdeq⟩ := hnw h0
      refine cCall_intro (hs.tag_ok k nw m2 _ hm2 fun t2 m3 hm3 h3' _ => ?_); dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨u', rfl, hwf⟩ := h3' ht2 nw' hdnw
        exact ⟨hm3, fun _ => ⟨u', hwf, hdnw, VEnv.HasType.defeq hdeq hx⟩⟩
      · rw [ite_eq_right ht2]
        obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m3 hm3
        exact ⟨st, R1, h1, rt, R2, h2, cCall_intro (hs.dec_ok k rt nw m3 _ hm3 fun _ m4 hm4 =>
          cCall_intro (hs.setErr_ok k 7#32 s 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
            ⟨hm5, fun hc => (hc rfl).elim⟩))⟩

/-- **Semantic Bridge 5 (`lk_tc_ensure_type` → `VEnv.HasType ... (.sort u)`):** non-zero return
implies `∃ e' u', TrExprS ... eE e' ∧ env.HasType ... e' (.sort u')`! -/
theorem lk_tc_ensure_type_sound_hasType {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp Γ lk_tc_ensure_type.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort u'))) X := by
  refine lk_tc_ensure_type_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcEnsureTypeSpec]
  refine cCall_intro (hs.infer_sound k e eE m _ hm hd fun ty m1 hm1 hty => ?_); dsimp only
  by_cases h0 : ty = 0#64
  · rw [ite_eq_left h0]; exact ⟨hm1, fun hc => (hc rfl).elim⟩
  · rw [ite_eq_right h0]; obtain ⟨_, _, _, e', r', _, htrE, _, hT, _, _, hdR⟩ := hty h0
    obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m1 hm1
    refine ⟨st, R1, h1, rt, R2, h2,
      cCall_intro (hs.ensureSort_sound k ty r' e m1 _ hm1 hdR fun s m2 hm2 hs2 => ?_)⟩
    exact cCall_intro (hs.dec_ok k rt ty m2 _ hm2 fun _ m3 hm3 =>
      ⟨hm3, fun hsne => let ⟨u', _, _, _, hdeq⟩ := hs2 hsne
        ⟨e', u', htrE, VEnv.HasType.defeq hdeq hT⟩⟩)

/-- **Semantic Bridge 6 (`lk_tc_is_prop` → `VEnv.HasType ... (.sort .zero)`):** `LK_TC_TRUE`
(`1#32`) return implies `env.HasType ... e' (.sort .zero)` via `VLevel.IsZero` and
`VEnv.HasType.sort_equiv`! -/
theorem lk_tc_is_prop_sound_prop {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hd : denE e eE) :
    Func.wp Γ lk_tc_is_prop.body (tc, e, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero))) X := by
  refine lk_tc_is_prop_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcIsPropSpec]
  refine cCall_intro (hs.infer_sound k e eE m _ hm hd fun ty m1 hm1 hty => ?_); dsimp only
  by_cases h0 : ty = 0#64
  · rw [ite_eq_left h0]; exact ⟨hm1, fun hc => by cases hc⟩
  · rw [ite_eq_right h0]; obtain ⟨_, _, _, e', r', _, htrE, _, hT, _, _, hdR⟩ := hty h0
    obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m1 hm1
    refine ⟨st, R1, h1, rt, R2, h2,
      cCall_intro (hs.ensureSort_sound k ty r' ty m1 _ hm1 hdR fun s m2 hm2 hs2 => ?_)⟩
    dsimp only; by_cases hs0 : s = 0#64
    · rw [ite_eq_left hs0]
      exact cCall_intro (hs.dec_ok k rt ty m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun hc => by cases hc⟩)
    · rw [ite_eq_right hs0]; obtain ⟨u', _, hwfU, hdS, hdeq⟩ := hs2 hs0
      refine cCall_intro (hs.ctorGet_sort k s u' m2 _ hm2 hdS fun u m3 hm3 hdU => ?_)
      refine cCall_intro (hs.normZero_ok k rt u u' m3 _ hm3 hdU fun z m4 hm4 hz => ?_); dsimp only
      by_cases hz2 : z = 2#32
      · rw [ite_eq_left hz2]
        exact cCall_intro (hs.setErr_ok k 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
          cCall_intro (hs.dec_ok k rt s m5 _ hm5 fun _ m6 hm6 =>
            cCall_intro (hs.dec_ok k rt ty m6 _ hm6 fun _ m7 hm7 => ⟨hm7, fun hc => by cases hc⟩)))
      · rw [ite_eq_right hz2]
        exact cCall_intro (hs.dec_ok k rt s m4 _ hm4 fun _ m5 hm5 =>
          cCall_intro (hs.dec_ok k rt ty m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun h1' => by
            by_cases hz0 : z ≠ 0#32
            · exact ⟨e', htrE, VEnv.HasType.sort_equiv (VEnv.HasType.defeq hdeq hT)
                hwfU trivial (hz hz2 hz0)⟩
            · rw [ite_eq_right hz0] at h1'; cases h1'⟩))

/-- **Semantic Bridge 7 (`lk_tc_is_def_eq_proof_irrel` → `SpecVEnv.IsDefEq`):** `LK_LBOOL_TRUE`
(`1#32`) return directly invokes `tc_defeq_proof_irrel_sound`! -/
theorem lk_tc_is_def_eq_proof_irrel_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {t s : BitVec 64} {tE sE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denE t tE) (hds : denE s sE) :
    Func.wp Γ lk_tc_is_def_eq_proof_irrel.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ t' s' p1, TrExprS env lkenv lps Δ tE t' ∧
          TrExprS env lkenv lps Δ sE s' ∧ env.IsDefEq lps.length Δ.toVCtx t' s' p1)) X := by
  refine lk_tc_is_def_eq_proof_irrel_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcIsDefEqProofIrrelSpec]
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_intro (hs.infer_sound k t tE m _ hm hdt fun tt m1 hm1 htt => ?_)⟩
  dsimp only; by_cases h0 : tt = 0#64
  · rw [ite_eq_left h0]; exact ⟨hm1, fun hc => by cases hc⟩
  · rw [ite_eq_right h0]; obtain ⟨_, _, _, t', p1, _, htrT, _, htT, _, _, hdP1⟩ := htt h0
    refine cCall_intro (hs.isProp_sound k tt p1 m1 _ hm1 hdP1 fun p m2 hm2 hp => ?_); dsimp only
    by_cases hp2 : p = 2#32
    · rw [ite_eq_left hp2]
      exact cCall_intro (hs.dec_ok k rt tt m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun hc => by cases hc⟩)
    · rw [ite_eq_right hp2]; by_cases hp0 : p = 0#32
      · rw [ite_eq_left hp0]
        exact cCall_intro (hs.dec_ok k rt tt m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun hc => by cases hc⟩)
      · rw [ite_eq_right hp0]
        refine cCall_intro (hs.infer_sound k s sE m2 _ hm2 hds fun st0 m3 hm3 hst => ?_)
        dsimp only; by_cases hst0 : st0 = 0#64
        · rw [ite_eq_left hst0]
          exact cCall_intro (hs.dec_ok k rt tt m3 _ hm3 fun _ m4 hm4 =>
            ⟨hm4, fun hc => by cases hc⟩)
        · rw [ite_eq_right hst0]; obtain ⟨_, _, _, s', p2, _, htrS, _, hsT, _, _, hdP2⟩ := hst hst0
          obtain ⟨u1, hwf1, hz1, hp1T⟩ := hp hp2 hp0
          refine cCall_intro (hs.defEq_sound k tt st0 p1 p2 (.sort u1) m3 _ hm3 hdP1 hdP2 hp1T
            fun eq m4 hm4 heq => ?_)
          exact cCall_intro (hs.dec_ok k rt st0 m4 _ hm4 fun _ m5 hm5 =>
            cCall_intro (hs.dec_ok k rt tt m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun h1' => by
              have heq1 : eq = 1#32 := by
                unfold tcToLbool at h1'; by_cases h2' : eq = 2#32
                · rw [ite_eq_left h2'] at h1'; cases h1'
                · rw [ite_eq_right h2'] at h1'; exact h1'
              exact ⟨t', s', p1, htrT, htrS,
                tc_defeq_proof_irrel_sound hp1T hwf1 hz1 htT hsT (heq heq1)⟩⟩))

/-- **Semantic Bridge 8 (`lk_tc_is_def_eq_unit_like` → `SpecVEnv.IsDefEq`):** `LK_TC_TRUE`
(`1#32`) return directly invokes `tc_defeq_unit_like_sound` using the inferred type's own sort
witness `ty0 : .sort u` (zero vacuous universal quantification)! -/
theorem lk_tc_is_def_eq_unit_like_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    (hcl : env.Closed) {k : Nat} {t s : BitVec 64} {tE sE : LkExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denE t tE) (hds : denE s sE) :
    Func.wp Γ lk_tc_is_def_eq_unit_like.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → ∃ t' s' T1, TrExprS env lkenv lps Δ tE t' ∧
          TrExprS env lkenv lps Δ sE s' ∧ env.IsDefEq lps.length Δ.toVCtx t' s' T1)) X := by
  refine lk_tc_is_def_eq_unit_like_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcIsDefEqUnitLikeSpec]
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_intro (hs.infer_sound k t tE m _ hm hdt fun tt0 m1 hm1 htt0 => ?_)⟩
  dsimp only; by_cases h0 : tt0 = 0#64
  · rw [ite_eq_left h0]; exact ⟨hm1, fun hc => by cases hc⟩
  · rw [ite_eq_right h0]
    obtain ⟨_, _, _, t', ty0, u, htrT, _, htT, hty0Sort, _, hdTy0⟩ := htt0 h0
    refine cCall_intro (hs.whnf_sound k tt0 ty0 (.sort u) m1 _ hm1 hdTy0 hty0Sort
      fun tTy m2 hm2 htTy => ?_); dsimp only
    by_cases hty0 : tTy = 0#64
    · rw [ite_eq_left hty0]
      exact cCall_intro (hs.dec_ok k rt tt0 m2 _ hm2 fun _ m3 hm3 => ⟨hm3, fun hc => by cases hc⟩)
    · rw [ite_eq_right hty0]; obtain ⟨T1, hdT1, hdeqT⟩ := htTy hty0
      have htT1 : env.HasType lps.length Δ.toVCtx t' T1 := VEnv.HasType.defeq hdeqT htT
      refine cCall_intro (hs.isUnitLike_sound k tTy T1 m2 _ hm2 hdT1 fun ul m3 hm3 hul => ?_)
      dsimp only; by_cases hul1 : ul ≠ 1#32
      · rw [ite_eq_left hul1]
        exact cCall_intro (hs.dec_ok k rt tTy m3 _ hm3 fun _ m4 hm4 =>
          cCall_intro (hs.dec_ok k rt tt0 m4 _ hm4 fun _ m5 hm5 =>
            ⟨hm5, fun h1' => (hul1 h1').elim⟩))
      · rw [ite_eq_right hul1]; have hulE : ul = 1#32 := Decidable.of_not_not hul1; subst hulE
        refine cCall_intro (hs.infer_sound k s sE m3 _ hm3 hds fun sTy m4 hm4 hsTy => ?_)
        dsimp only; by_cases hst0 : sTy = 0#64
        · rw [ite_eq_left hst0]
          exact cCall_intro (hs.dec_ok k rt tTy m4 _ hm4 fun _ m5 hm5 =>
            cCall_intro (hs.dec_ok k rt tt0 m5 _ hm5 fun _ m6 hm6 => ⟨hm6, fun hc => by cases hc⟩))
        · rw [ite_eq_right hst0]
          obtain ⟨_, _, _, s', T2, _, htrS, _, hsT, _, _, hdT2⟩ := hsTy hst0
          refine cCall_intro (hs.defEqCore_sound k tTy sTy T1 T2 (.sort u) m4 _ hm4 hdT1 hdT2
            hdeqT.refl_r fun r m5 hm5 hr => ?_)
          exact cCall_intro (hs.dec_ok k rt sTy m5 _ hm5 fun _ m6 hm6 =>
            cCall_intro (hs.dec_ok k rt tTy m6 _ hm6 fun _ m7 hm7 =>
              cCall_intro (hs.dec_ok k rt tt0 m7 _ hm7 fun _ m8 hm8 => ⟨hm8, fun h1' =>
                ⟨t', s', T1, htrT, htrS,
                  tc_defeq_unit_like_sound hcl (hul rfl) htT1 hsT (hr h1')⟩⟩)))

/-- **Semantic Bridge 9 (`lk_tc_is_def_eq` → `SpecVEnv.IsDefEq`):** `LK_TC_TRUE` (`1#32`) return
implies `SpecVEnv.IsDefEq lps.length Δ.toVCtx t' s' A`! -/
theorem lk_tc_is_def_eq_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {t s : BitVec 64} {t' s' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdt : denV t t') (hds : denV s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A) :
    Func.wp Γ lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X := by
  refine lk_tc_is_def_eq_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcIsDefEqSpec]
  refine cCall_intro (hs.defEqCore_sound k t s t' s' A m _ hm hdt hds htT fun r m1 hm1 hr => ?_)
  dsimp only; by_cases h1 : r = 1#32
  · rw [ite_eq_left h1]
    obtain ⟨st, R1, h1', rt, R2, h2', pool, R3, h3', _, _, _, _⟩ := hs.inv_ptrs k m1 hm1
    refine ⟨st, R1, h1', rt, R2, h2', pool, R3, h3',
      cCall_intro (hs.psetInsert_ok k rt pool (st + 160#64) t s m1 _ hm1
        fun (ins, ()) m2 hm2 => ?_)⟩
    dsimp only; by_cases hi2 : ins = 2#32
    · rw [ite_eq_left hi2]
      exact cCall_intro (hs.setErr_ok k 15#32 0#64 0#64 0#64 m2 _ hm2 fun m3 hm3 =>
        ⟨hm3, fun hc => by cases hc⟩)
    · rw [ite_eq_right hi2]; exact ⟨hm2, fun _ => hr h1⟩
  · rw [ite_eq_right h1]; exact ⟨hm1, fun hc => (h1 hc).elim⟩

private theorem whnf_loop_sound_aux {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {st rt pool e : BitVec 64} {e' A : VExpr} (kOut : Nat) (k : Nat) :
    k ≤ kOut →
    ∀ (t : BitVec 64) (t' : VExpr) (m : Mem 64),
      inv k m → denV t t' → env.IsDefEq lps.length Δ.toVCtx e' t' A →
      lkTcWhnfLoop Γ tc st rt pool e
        (fun (r, ()) m' => inv kOut m' ∧ (r ≠ 0#64 → ∃ r', denV r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) (k + 1) t m := by
  induction k with
  | zero =>
    intro hk t t' m hm hdt hdeq
    have htT : env.HasType lps.length Δ.toVCtx t' A := hdeq.refl_r
    dsimp only [lkTcWhnfLoop]
    refine cCall_intro (hs.whnfCore_sound 0 t t' A 0#32 0#32 m _ hm hdt htT
      fun t1 m1 hm1 ht1 => ?_)
    dsimp only; by_cases h0 : t1 = 0#64
    · rw [ite_eq_left h0]
      exact cCall_intro (hs.dec_ok 0 rt t m1 _ hm1 fun _ m2 hm2 =>
        ⟨hs.inv_mono hk hm2, fun hc => (hc rfl).elim⟩)
    · rw [ite_eq_right h0]; obtain ⟨t1', hdt1, hdeq1⟩ := ht1 h0
      have hdeqE1 : env.IsDefEq lps.length Δ.toVCtx e' t1' A := .trans hdeq hdeq1
      refine cCall_intro (hs.reduceNat_sound 0 t1 t1' A m1 _ hm1 hdt1 hdeqE1.refl_r
        fun v m2 hm2 hv => ?_)
      obtain ⟨err, Re, hme⟩ := hs.inv_err 0 m2 hm2
      refine ⟨err, Re, hme, ?_⟩; dsimp only
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]
        have hpost : ∀ m', inv 0 m' → cDec Γ rt t1 (cDec Γ rt t (fun m'' => inv kOut m'' ∧
            (0#64 ≠ 0#64 → ∃ r', denV 0#64 r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A))) m' :=
          fun m' hm' => cCall_intro (hs.dec_ok 0 rt t1 m' _ hm' fun _ m3 hm3 =>
            cCall_intro (hs.dec_ok 0 rt t m3 _ hm3 fun _ m4 hm4 =>
              ⟨hs.inv_mono hk hm4, fun hc => (hc rfl).elim⟩))
        by_cases hv0 : v ≠ 0#64
        · rw [ite_eq_left hv0]
          exact cCall_intro (hs.dec_ok 0 rt v m2 _ hm2 fun _ m3 hm3 => hpost m3 hm3)
        · rw [ite_eq_right hv0]; exact hpost m2 hm2
      · rw [ite_eq_right herr]; by_cases hv0 : v ≠ 0#64
        · rw [ite_eq_left hv0]; obtain ⟨v', hdv, hdeqv⟩ := hv hv0
          refine cCall_intro (hs.mapInsert_ok 0 rt pool (st + 112#64) e v m2 _ hm2
            fun (ins, ()) m3 hm3 => ?_); dsimp only
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact cCall_intro (hs.dec_ok 0 rt v m3 _ hm3 fun _ m4 hm4 =>
              cCall_intro (hs.setErr_ok 0 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                cCall_intro (hs.dec_ok 0 rt t1 m5 _ hm5 fun _ m6 hm6 =>
                  cCall_intro (hs.dec_ok 0 rt t m6 _ hm6 fun _ m7 hm7 =>
                    ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩))))
          · rw [ite_eq_right hi2]
            exact cCall_intro (hs.dec_ok 0 rt t1 m3 _ hm3 fun _ m4 hm4 =>
              cCall_intro (hs.dec_ok 0 rt t m4 _ hm4 fun _ m5 hm5 =>
                ⟨hs.inv_mono hk hm5, fun _ => ⟨v', hdv, .trans hdeqE1 hdeqv⟩⟩))
        · rw [ite_eq_right hv0]
          refine cCall_intro (hs.unfoldDef_sound 0 t1 t1' A m2 _ hm2 hdt1 hdeqE1.refl_r
            fun nxt m3 hm3 _ => ?_)
          obtain ⟨err2, Re2, hme2⟩ := hs.inv_err 0 m3 hm3
          refine ⟨err2, Re2, hme2, ?_⟩; dsimp only
          by_cases he2 : err2 ≠ 0#32
          · rw [ite_eq_left he2]
            have hpost : ∀ m', inv 0 m' → cDec Γ rt t1 (cDec Γ rt t (fun m'' => inv kOut m'' ∧
                (0#64 ≠ 0#64 → ∃ r', denV 0#64 r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A))) m' :=
              fun m' hm' => cCall_intro (hs.dec_ok 0 rt t1 m' _ hm' fun _ m4 hm4 =>
                cCall_intro (hs.dec_ok 0 rt t m4 _ hm4 fun _ m5 hm5 =>
                  ⟨hs.inv_mono hk hm5, fun hc => (hc rfl).elim⟩))
            by_cases hn0 : nxt ≠ 0#64
            · rw [ite_eq_left hn0]
              exact cCall_intro (hs.dec_ok 0 rt nxt m3 _ hm3 fun _ m4 hm4 => hpost m4 hm4)
            · rw [ite_eq_right hn0]; exact hpost m3 hm3
          · rw [ite_eq_right he2]; by_cases hn0 : nxt ≠ 0#64
            · rw [ite_eq_left hn0]
              obtain ⟨fl, Rfl, hmfl, hfle, _⟩ := hs.inv_fuel 0 m3 hm3
              have hfl0 : fl = 0#64 := BitVec.eq_of_toNat_eq (Nat.le_zero.mp hfle)
              refine ⟨fl, Rfl, hmfl, ?_⟩; rw [ite_eq_left hfl0]
              exact cCall_intro (hs.dec_ok 0 rt nxt m3 _ hm3 fun _ m4 hm4 =>
                cCall_intro (hs.setErr_ok 0 17#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                  cCall_intro (hs.dec_ok 0 rt t1 m5 _ hm5 fun _ m6 hm6 =>
                    cCall_intro (hs.dec_ok 0 rt t m6 _ hm6 fun _ m7 hm7 =>
                      ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩))))
            · rw [ite_eq_right hn0]
              refine cCall_intro (hs.mapInsert_ok 0 rt pool (st + 112#64) e t1 m3 _ hm3
                fun (ins, ()) m4 hm4 => ?_); dsimp only
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                exact cCall_intro (hs.setErr_ok 0 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                  cCall_intro (hs.dec_ok 0 rt t1 m5 _ hm5 fun _ m6 hm6 =>
                    cCall_intro (hs.dec_ok 0 rt t m6 _ hm6 fun _ m7 hm7 =>
                      ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩)))
              · rw [ite_eq_right hi2]
                exact cCall_intro (hs.dec_ok 0 rt 1#64 m4 _ hm4 fun _ m5 hm5 =>
                  cCall_intro (hs.dec_ok 0 rt t m5 _ hm5 fun _ m6 hm6 =>
                    ⟨hs.inv_mono hk hm6, fun _ => ⟨t1', hdt1, hdeqE1⟩⟩))
  | succ k ih =>
    intro hk t t' m hm hdt hdeq
    have htT : env.HasType lps.length Δ.toVCtx t' A := hdeq.refl_r
    dsimp only [lkTcWhnfLoop]
    refine cCall_intro (hs.whnfCore_sound (k + 1) t t' A 0#32 0#32 m _ hm hdt htT
      fun t1 m1 hm1 ht1 => ?_)
    dsimp only; by_cases h0 : t1 = 0#64
    · rw [ite_eq_left h0]
      exact cCall_intro (hs.dec_ok (k + 1) rt t m1 _ hm1 fun _ m2 hm2 =>
        ⟨hs.inv_mono hk hm2, fun hc => (hc rfl).elim⟩)
    · rw [ite_eq_right h0]; obtain ⟨t1', hdt1, hdeq1⟩ := ht1 h0
      have hdeqE1 : env.IsDefEq lps.length Δ.toVCtx e' t1' A := .trans hdeq hdeq1
      refine cCall_intro (hs.reduceNat_sound (k + 1) t1 t1' A m1 _ hm1 hdt1 hdeqE1.refl_r
        fun v m2 hm2 hv => ?_)
      obtain ⟨err, Re, hme⟩ := hs.inv_err (k + 1) m2 hm2
      refine ⟨err, Re, hme, ?_⟩; dsimp only
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]
        have hpost : ∀ m', inv (k + 1) m' → cDec Γ rt t1 (cDec Γ rt t (fun m'' => inv kOut m'' ∧
            (0#64 ≠ 0#64 → ∃ r', denV 0#64 r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A))) m' :=
          fun m' hm' => cCall_intro (hs.dec_ok (k + 1) rt t1 m' _ hm' fun _ m3 hm3 =>
            cCall_intro (hs.dec_ok (k + 1) rt t m3 _ hm3 fun _ m4 hm4 =>
              ⟨hs.inv_mono hk hm4, fun hc => (hc rfl).elim⟩))
        by_cases hv0 : v ≠ 0#64
        · rw [ite_eq_left hv0]
          exact cCall_intro (hs.dec_ok (k + 1) rt v m2 _ hm2 fun _ m3 hm3 => hpost m3 hm3)
        · rw [ite_eq_right hv0]; exact hpost m2 hm2
      · rw [ite_eq_right herr]; by_cases hv0 : v ≠ 0#64
        · rw [ite_eq_left hv0]; obtain ⟨v', hdv, hdeqv⟩ := hv hv0
          refine cCall_intro (hs.mapInsert_ok (k + 1) rt pool (st + 112#64) e v m2 _ hm2
            fun (ins, ()) m3 hm3 => ?_); dsimp only
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact cCall_intro (hs.dec_ok (k + 1) rt v m3 _ hm3 fun _ m4 hm4 =>
              cCall_intro (hs.setErr_ok (k + 1) 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                cCall_intro (hs.dec_ok (k + 1) rt t1 m5 _ hm5 fun _ m6 hm6 =>
                  cCall_intro (hs.dec_ok (k + 1) rt t m6 _ hm6 fun _ m7 hm7 =>
                    ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩))))
          · rw [ite_eq_right hi2]
            exact cCall_intro (hs.dec_ok (k + 1) rt t1 m3 _ hm3 fun _ m4 hm4 =>
              cCall_intro (hs.dec_ok (k + 1) rt t m4 _ hm4 fun _ m5 hm5 =>
                ⟨hs.inv_mono hk hm5, fun _ => ⟨v', hdv, .trans hdeqE1 hdeqv⟩⟩))
        · rw [ite_eq_right hv0]
          refine cCall_intro (hs.unfoldDef_sound (k + 1) t1 t1' A m2 _ hm2 hdt1 hdeqE1.refl_r
            fun nxt m3 hm3 hnxt => ?_)
          obtain ⟨err2, Re2, hme2⟩ := hs.inv_err (k + 1) m3 hm3
          refine ⟨err2, Re2, hme2, ?_⟩; dsimp only
          by_cases he2 : err2 ≠ 0#32
          · rw [ite_eq_left he2]
            have hpost : ∀ m', inv (k + 1) m' → cDec Γ rt t1 (cDec Γ rt t (fun m'' => inv kOut m'' ∧
                (0#64 ≠ 0#64 → ∃ r', denV 0#64 r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A))) m' :=
              fun m' hm' => cCall_intro (hs.dec_ok (k + 1) rt t1 m' _ hm' fun _ m4 hm4 =>
                cCall_intro (hs.dec_ok (k + 1) rt t m4 _ hm4 fun _ m5 hm5 =>
                  ⟨hs.inv_mono hk hm5, fun hc => (hc rfl).elim⟩))
            by_cases hn0 : nxt ≠ 0#64
            · rw [ite_eq_left hn0]
              exact cCall_intro (hs.dec_ok (k + 1) rt nxt m3 _ hm3 fun _ m4 hm4 => hpost m4 hm4)
            · rw [ite_eq_right hn0]; exact hpost m3 hm3
          · rw [ite_eq_right he2]; by_cases hn0 : nxt ≠ 0#64
            · rw [ite_eq_left hn0]; obtain ⟨nxt', hdnxt, hdeqn⟩ := hnxt hn0
              obtain ⟨fl, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel (k + 1) m3 hm3
              refine ⟨fl, Rfl, hmfl, ?_⟩
              by_cases hfl0 : fl = 0#64
              · rw [ite_eq_left hfl0]
                exact cCall_intro (hs.dec_ok (k + 1) rt nxt m3 _ hm3 fun _ m4 hm4 =>
                  cCall_intro (hs.setErr_ok (k + 1) 17#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                    cCall_intro (hs.dec_ok (k + 1) rt t1 m5 _ hm5 fun _ m6 hm6 =>
                      cCall_intro (hs.dec_ok (k + 1) rt t m6 _ hm6 fun _ m7 hm7 =>
                        ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩))))
              · rw [ite_eq_right hfl0]; intro m4 hm4
                have hm4k : inv k m4 := hs.inv_mono (by omega) (hupd hfl0 m4 hm4)
                exact cCall_intro (hs.dec_ok k rt t m4 _ hm4k fun _ m5 hm5 =>
                  cCall_intro (hs.dec_ok k rt t1 m5 _ hm5 fun _ m6 hm6 =>
                    ih (Nat.le_of_succ_le hk) nxt nxt' m6 hm6 hdnxt (.trans hdeqE1 hdeqn)))
            · rw [ite_eq_right hn0]
              refine cCall_intro (hs.mapInsert_ok (k + 1) rt pool (st + 112#64) e t1 m3 _ hm3
                fun (ins, ()) m4 hm4 => ?_); dsimp only
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                exact cCall_intro (hs.setErr_ok (k + 1) 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
                  cCall_intro (hs.dec_ok (k + 1) rt t1 m5 _ hm5 fun _ m6 hm6 =>
                    cCall_intro (hs.dec_ok (k + 1) rt t m6 _ hm6 fun _ m7 hm7 =>
                      ⟨hs.inv_mono hk hm7, fun hc => (hc rfl).elim⟩)))
              · rw [ite_eq_right hi2]
                exact cCall_intro (hs.dec_ok (k + 1) rt 1#64 m4 _ hm4 fun _ m5 hm5 =>
                  cCall_intro (hs.dec_ok (k + 1) rt t m5 _ hm5 fun _ m6 hm6 =>
                    ⟨hs.inv_mono hk hm6, fun _ => ⟨t1', hdt1, hdeqE1⟩⟩))

/-- **Semantic Bridge 10 (`lk_tc_whnf` → `SpecVEnv.IsDefEq`):** covers easy tags (refl),
`mdata` stripping (via `tc_whnf_mdata_sound`), `whnf_cache` hits, Mode-V `AccelHook` at `whnf`
entry (paired with `tc_whnf_accel_preserves_trExpr`), and the fuel-indexed `whnf_core` →
`reduce_nat` → `unfold_definition` loop (non-vacuous for arbitrary `k` and `tc->fuel > 0`!)! -/
theorem lk_tc_whnf_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {eE : LkExpr} {e' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdE : denE e eE) (hdV : denV e e')
    (htrE : TrExprS env lkenv lps Δ eE e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hdenLink : ∀ chP ch, denE chP ch → TrExprS env lkenv lps Δ ch e' → denV chP e') :
    Func.wp Γ lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)) X := by
  refine lk_tc_whnf_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcWhnfSpec]
  obtain ⟨err0, R0, hme0⟩ := hs.inv_err k m hm
  refine ⟨err0, R0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]; exact ⟨hm, fun hc => (hc rfl).elim⟩
  · rw [ite_eq_right herr0]
    refine cCall_intro (hs.tag_ok k e m _ hm fun tag m1 hm1 _ hmdTag => ?_); dsimp only
    have hafter : ∀ m2, inv k m2 → lkTcWhnfAfterFvar Γ tc e
        (fun (r, ()) m' => inv k m' ∧ (r ≠ 0#64 → ∃ r', denV r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) m2 := by
      intro m2 hm2; dsimp only [lkTcWhnfAfterFvar]
      refine cCall_intro (hs.syncEnv_ok k m2 _ hm2 fun m3 hm3 => ?_)
      obtain ⟨st, R1, h1, rt, R2, h2, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs k m3 hm3
      refine ⟨st, R1, h1, rt, R2, h2, pool, R3, h3,
        cCall_intro (hs.mapFind_whnf_sound k rt pool (st + 112#64) e e' A m3 _ hm3 hdV heT
          fun hit m4 hm4 hhit => ?_)⟩
      dsimp only; by_cases h2' : hit = 2#64
      · rw [ite_eq_left h2']
        exact cCall_intro (hs.setErr_ok k 15#32 0#64 0#64 0#64 m4 _ hm4 fun m5 hm5 =>
          ⟨hm5, fun hc => (hc rfl).elim⟩)
      · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
          exact cCall_intro (hs.inc_ok k hit m4 _ hm4 fun m5 hm5 =>
            ⟨hm5, fun _ => ⟨r', hdr', hdeq'⟩⟩)
        · rw [ite_eq_right hh0]
          have hrunLoop : ∀ m5, inv k m5 →
              cInc Γ e (fun m6 => ∃ n, lkTcWhnfLoop Γ tc st rt pool e
                (fun (r, ()) m' => inv k m' ∧ (r ≠ 0#64 → ∃ r', denV r r' ∧
                  env.IsDefEq lps.length Δ.toVCtx e' r' A)) n e m6) m5 := fun m5 hm5 =>
            cCall_intro (hs.inc_ok k e m5 _ hm5 fun m6 hm6 =>
              ⟨k + 1, whnf_loop_sound_aux hs k k (Nat.le_refl k) e e' m6 hm6 hdV heT⟩)
          obtain ⟨hooks, Rhk, hmhk⟩ := hs.inv_hooks k m4 hm4
          refine ⟨hooks, Rhk, hmhk, ?_⟩; dsimp only
          by_cases hhk : hooks ≠ 0#64
          · rw [ite_eq_left hhk]
            refine cCall_intro (hs.accel_sound k e e' A m4 _ hm4 hdV heT fun ar m5 hm5 har => ?_)
            obtain ⟨errA, ReA, hmeA⟩ := hs.inv_err k m5 hm5
            refine ⟨errA, ReA, hmeA, ?_⟩; dsimp only
            by_cases hea : errA ≠ 0#32
            · rw [ite_eq_left hea]; by_cases har0 : ar ≠ 0#64
              · rw [ite_eq_left har0]
                exact cCall_intro (hs.dec_ok k rt ar m5 _ hm5 fun _ m6 hm6 =>
                  ⟨hm6, fun hc => (hc rfl).elim⟩)
              · rw [ite_eq_right har0]; exact ⟨hm5, fun hc => (hc rfl).elim⟩
            · rw [ite_eq_right hea]; by_cases har0 : ar ≠ 0#64
              · rw [ite_eq_left har0]; obtain ⟨r', hdr', hdeq'⟩ := har har0
                refine cCall_intro (hs.mapInsert_ok k rt pool (st + 112#64) e ar m5 _ hm5
                  fun (ins, ()) m6 hm6 => ?_); dsimp only
                by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2]
                  exact cCall_intro (hs.dec_ok k rt ar m6 _ hm6 fun _ m7 hm7 =>
                    cCall_intro (hs.setErr_ok k 15#32 0#64 0#64 0#64 m7 _ hm7 fun m8 hm8 =>
                      ⟨hm8, fun hc => (hc rfl).elim⟩))
                · rw [ite_eq_right hi2]; exact ⟨hm6, fun _ => ⟨r', hdr', hdeq'⟩⟩
              · rw [ite_eq_right har0]; exact hrunLoop m5 hm5
          · rw [ite_eq_right hhk]; exact hrunLoop m4 hm4
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy]
      exact cCall_intro (hs.inc_ok k e m1 _ hm1 fun m2 hm2 => ⟨hm2, fun _ => ⟨e', hdV, heT⟩⟩)
    · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
      · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := hmdTag hmd eE hdE
        have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
        refine cCall_intro (hs.ctorGet_mdata k e md ch m1 _ hm1 hdE fun chP m2 hm2 hdCh => ?_)
        exact cCall_intro (hs.whnf_sound k chP e' A m2 _ hm2 (hdenLink chP ch hdCh htrCh) heT
          fun r m3 hm3 hr => ⟨hm3, hr⟩)
      · rw [ite_eq_right hmd]; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv]
          refine cCall_intro (hs.isLetFvar_ok k (tc + 8#64) e m1 _ hm1 fun (il, ()) m2 hm2 => ?_)
          dsimp only; by_cases hil : il = 0#32
          · rw [ite_eq_left hil]
            exact cCall_intro (hs.inc_ok k e m2 _ hm2 fun m3 hm3 =>
              ⟨hm3, fun _ => ⟨e', hdV, heT⟩⟩)
          · rw [ite_eq_right hil]; exact hafter m2 hm2
        · rw [ite_eq_right hfv]; exact hafter m1 hm1

/-- **Semantic Bridge 11 (`lk_tc_reduce_recursor` → `SpecVEnv.IsDefEq`):** covers both
`Quot.lift`/`Quot.ind` (backed by `tc_quot_lift_sound`/`tc_quot_ind_sound`) and inductive
$\iota$/K reduction (backed by `tc_induct_iota_sound`/`tc_induct_k_sound`)! -/
theorem lk_tc_reduce_recursor_sound_isDefEq {env lkenv lps Δ tc inv denE denV denU Γ}
    (hs : TcCicCalleeSound env lkenv lps Δ tc inv denE denV denU Γ)
    {k : Nat} {e : BitVec 64} {e' A : VExpr} {cr cp : BitVec 32} {m : Mem 64} {X : XPost}
    (hm : inv k m) (hdV : denV e e') :
    Func.wp Γ lk_tc_reduce_recursor.body (tc, e, cr, cp, ()) m
      (fun (r, ()) m' => inv k m' ∧
        (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)) X := by
  refine lk_tc_reduce_recursor_wp Γ Γ (envSub_refl Γ) _ m _ X ?_
  dsimp only [lkTcReduceRecursorSpec]
  obtain ⟨st, R1, h1, _, _, _, _, _, _, envP, R4, h4, _⟩ := hs.inv_ptrs k m hm
  have hind : ∀ m', inv k m' →
      cCall1 Γ "lk_tc_inductive_reduce_rec" t2ii i64 (tc, e, cr, cp, ())
        (fun r m'' => inv k m'' ∧
          (r ≠ 0#64 → ∃ r', denV r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A)) m' :=
    fun m' hm' => cCall_intro (hs.inductRec_sound k e e' A cr cp m' _ hm' hdV fun ir m'' hm'' hir =>
      ⟨hm'', hir⟩)
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine cCall_intro (hs.isQuotInit_ok k envP m _ hm fun qi m1 hm1 hqi => ?_); dsimp only
    by_cases hq : qi ≠ 0#32
    · rw [ite_eq_left hq]
      refine cCall_intro (hs.quotRec_sound k e e' A m1 _ hm1 hdV (hqi hq) fun qr m2 hm2 hqr => ?_)
      dsimp only; by_cases hqr0 : qr ≠ 0#64
      · rw [ite_eq_left hqr0]; exact ⟨hm2, fun _ => hqr hqr0⟩
      · rw [ite_eq_right hqr0]; obtain ⟨err, Re, hme⟩ := hs.inv_err k m2 hm2
        refine ⟨err, Re, hme, ?_⟩; dsimp only
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr]; exact ⟨hm2, fun hc => (hc rfl).elim⟩
        · rw [ite_eq_right herr]; exact hind m2 hm2
    · rw [ite_eq_right hq]; exact hind m1 hm1
  · rw [ite_eq_right henv]; exact hind m hm

/-! ## 3. Master Certificate `LkTcCoreWpCert`, Concrete Non-Vacuity Witnesses, & `#assert_std3` -/

/-- Closed architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) master
certificate bundling:
1. All `34` core `TypeChecker` C++0 entrypoints verified with FrameCalc `Func.wp Γ`,
2. Cyclic `34`-function `LinkRec.ModuleRecOk` + `Env.sound_rec` + `checkCyclic = true`,
3. Direct semantic CIC bridge linking C++0 WP postconditions to `TcCheckRule.sound`,
   `tc_check_mvar_rejected`, `VEnv.HasType.defeq`/`sort_equiv`, `tc_defeq_proof_irrel_sound`,
   `tc_defeq_unit_like_sound`, `tc_whnf_mdata_sound`, `tc_quot_lift_sound`/`tc_quot_ind_sound`,
   `tc_induct_iota_sound`/`tc_induct_k_sound`, and Mode-V `tc_whnf_accel_preserves_trExpr`! -/
structure LkTcCoreWpCert : Prop where
  cyclic_check : checkCyclic lkTcCoreRecMod = true
  rec_fns_count : lkTcCoreRecMod.fns.length = 34
  rec_fns_wf : ∀ fn ∈ lkTcCoreRecMod.fns, fn.Wf
  module_rec_ok : ∀ Γext, ModuleRecOk (lkTcCoreRecEnv Γext) Γext lkTcCoreRecMod
  sound_rec : ∀ Γext fn, fn ∈ lkTcCoreRecMod.fns → ∀ xs m Q X,
    Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext) fn.body xs m Q X
  quot_lift_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {u v : VLevel},
    TrEnv' lkenv env → lkenv.quotInit = true → u.WF U → v.WF U →
    env.IsDefEq U Γ (vQuotLiftDefEq.lhs.instL [u, v])
      (vQuotLiftDefEq.rhs.instL [u, v]) (vQuotLiftDefEq.type.instL [u, v])
  quot_ind_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {u : VLevel},
    TrEnv' lkenv env → lkenv.quotInit = true → u.WF U →
    env.IsDefEq U Γ (vQuotIndDefEq.lhs.instL [u]) (vQuotIndDefEq.rhs.instL [u])
      (vQuotIndDefEq.type.instL [u])
  induct_iota_cic : ∀ {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {decl : VInductDecl}
    {df : VDefEq} {ls : List VLevel},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → df ∈ decl.iotaDefEqs → ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) → env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  induct_k_cic : ∀ {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {decl : VInductDecl}
    {df : VDefEq} {ls : List VLevel},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.kDefEq? = some df → ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) → env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  accel_trExpr_cic : ∀ {lkenv : LkEnv} {env : SpecVEnv} {e e' : LkExpr} {e0 e'0 A : VExpr},
    TrExprS env lkenv [] .empty e e0 → TrExprS env lkenv [] .empty e' e'0 →
    env.IsDefEq 0 [] e0 e'0 A →
    TrExpr env lkenv [] .empty e e'0 ∧ lkExprIsGround e = true ∧ lkExprIsGround e' = true

theorem lkTcCoreWpCert : LkTcCoreWpCert where
  cyclic_check := lkTcCoreRecMod_checkCyclic
  rec_fns_count := by
    simp only [lkTcCoreRecMod, lkTcCoreRecFns, List.length_cons, List.length_nil]
  rec_fns_wf := lkTcCoreRecMod_fns_wf
  module_rec_ok := lkTcCoreRecMod_moduleRecOk
  sound_rec := lkTcCoreRecMod_sound_rec
  quot_lift_cic := fun htr hq hu hv => tc_quot_lift_sound htr hq hu hv
  quot_ind_cic := fun htr hq hu => tc_quot_ind_sound htr hq hu
  induct_iota_cic := fun hsub hi hlen hwf => tc_induct_iota_sound hsub hi hlen hwf
  induct_k_cic := fun hsub hk hlen hwf => tc_induct_k_sound hsub hk hlen hwf
  accel_trExpr_cic := fun h1 h2 h3 => tc_whnf_accel_preserves_trExpr h1 h2 h3

/-- **Concrete Non-Vacuity Witness 1 (`lk_tc_infer_type_dispatch` on `LK_EXPR_SORT`):**
executes inside the closed cyclic module `Env.ofModuleRec lkTcCoreRecMod` (at fuel `k = 1`)
on concrete `tag = 3#32`, producing `Sort (succ u)`! -/
theorem nv_tc_dispatch_sort_concrete (Γext : Env) (tc st rt e u su rSort : BitVec 64)
    (R1 R2 : Mem 64 → Prop) (m : Mem 64) (X : XPost)
    (h1 : (cell64 tc st ⋆ R1) m) (h2 : (cell64 st rt ⋆ R2) m)
    (hsu : su ≠ 0#64) (hr : rSort ≠ 0#64)
    (htag : Γext "lk_obj_tag" t1 [i32] (e, ()) m (fun (t, ()) m' => t = 3#32 ∧ m' = m)
      (fun _ _ _ _ => False))
    (hget : Γext "lk_ctor_get" [i64, i32] t1 (e, 0#32, ()) m (fun (v, ()) m' => v = u ∧ m' = m)
      (fun _ _ _ _ => False))
    (hinc : Γext "lk_inc" t1 [] (u, ()) m (fun () m' => m' = m) (fun _ _ _ _ => False))
    (hsucc : Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m (fun (v, ()) m' => v = su ∧ m' = m)
      (fun _ _ _ _ => False))
    (hmkS : Γext "lk_expr_mk_sort" t2 t1 (rt, su, ()) m (fun (v, ()) m' => v = rSort ∧ m' = m)
      (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_infer_type_dispatch.body (tc, e, 1#32, ()) m
      (fun (r, ()) m' => r = rSort ∧ m' = m) X := by
  have hmem : lk_tc_infer_type_dispatch ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_infer_type_dispatch hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 1, ?_⟩)
  refine ⟨st, R1, h1, rt, R2, h2, ⟨_, Or.inr ⟨by decide, htag⟩, ?_⟩⟩
  rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 9#32),
    ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 10#32),
    ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 11#32),
    ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 1#32),
    ite_eq_right (by decide : ¬ ((3#32 : BitVec 32) = 2#32 ∨ (3#32 : BitVec 32) = 0#32)),
    ite_eq_left rfl]
  refine ⟨_, Or.inr ⟨by decide, hget⟩, ?_⟩; rintro ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨_, Or.inr ⟨by decide, hinc⟩, ?_⟩; rintro ⟨⟩ _ rfl
  refine ⟨_, Or.inr ⟨by decide, hsucc⟩, ?_⟩; rintro ⟨v1, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_right hsu]
  refine ⟨_, Or.inr ⟨by decide, hmkS⟩, ?_⟩; rintro ⟨v2, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_right hr]; exact ⟨rfl, rfl⟩

/-- **Concrete Non-Vacuity Witness 2 (`lk_tc_infer_type_dispatch` on `LK_EXPR_MVAR`):**
executes inside `Env.ofModuleRec lkTcCoreRecMod` (at fuel `k = 1`) on concrete `tag = 2#32`,
invoking `lk_tc_set_err(tc, 13, e, 0, 0)` (`LK_ERR_OTHER`) and returning `0#64`! -/
theorem nv_tc_dispatch_mvar_concrete (Γext : Env) (tc st rt e : BitVec 64) (io : BitVec 32)
    (R1 R2 : Mem 64 → Prop) (m mErr : Mem 64) (X : XPost)
    (h1 : (cell64 tc st ⋆ R1) m) (h2 : (cell64 st rt ⋆ R2) m)
    (htag : Γext "lk_obj_tag" t1 [i32] (e, ()) m (fun (t, ()) m' => t = 2#32 ∧ m' = m)
      (fun _ _ _ _ => False))
    (herr : Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, 13#32, e, 0#64, 0#64, ()) m
      (fun () m' => m' = mErr) (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_infer_type_dispatch.body (tc, e, io, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ m' = mErr) X := by
  have hmem : lk_tc_infer_type_dispatch ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_infer_type_dispatch hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 1, ?_⟩)
  refine ⟨st, R1, h1, rt, R2, h2, ⟨_, Or.inr ⟨by decide, htag⟩, ?_⟩⟩
  rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 9#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 10#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 11#32),
    ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32),
    ite_eq_left (Or.inl rfl)]
  refine ⟨_, Or.inr ⟨by decide, herr⟩, ?_⟩; rintro ⟨⟩ _ rfl; exact ⟨rfl, rfl⟩

/-- **Concrete Non-Vacuity Witness 3 (`lk_tc_ensure_sort` on `LK_EXPR_SORT`, multi-step `k = 2`):**
executes `lk_tc_ensure_sort` → cyclic callee `lk_tc_ensure_sort_core` inside `Env.ofModuleRec`
on concrete `tag = 3#32`, returning `e`! -/
theorem nv_tc_ensure_sort_concrete (Γext : Env) (tc e s : BitVec 64) (m : Mem 64) (X : XPost)
    (htag : Γext "lk_obj_tag" t1 [i32] (e, ()) m (fun (t, ()) m' => t = 3#32 ∧ m' = m)
      (fun _ _ _ _ => False))
    (hinc : Γext "lk_inc" t1 [] (e, ()) m (fun () m' => m' = m) (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcCoreRecMod (lkTcCoreRecEnv Γext) Γext)
      lk_tc_ensure_sort.body (tc, e, s, ()) m (fun (r, ()) m' => r = e ∧ m' = m) X := by
  have hmem : lk_tc_ensure_sort ∈ lkTcCoreRecMod.fns := by simp [lkTcCoreRecMod, lkTcCoreRecFns]
  have hmemC : lk_tc_ensure_sort_core ∈ lkTcCoreRecMod.fns := by
    simp [lkTcCoreRecMod, lkTcCoreRecFns]
  refine lkTcCoreRecMod_sound_rec Γext lk_tc_ensure_sort hmem _ m _ X
    (Or.inl ⟨List.mem_map_of_mem hmem, 2, ?_⟩)
  refine ⟨fun (r, ()) m' => r = e ∧ m' = m, Or.inl ⟨List.mem_map_of_mem hmemC, ?_⟩, fun _ _ h => h⟩
  refine ⟨_, Or.inr ⟨by decide, htag⟩, ?_⟩; rintro ⟨t, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only
  rw [ite_eq_left rfl]
  refine ⟨_, Or.inr ⟨by decide, hinc⟩, ?_⟩; rintro ⟨⟩ _ rfl; exact ⟨rfl, rfl⟩

/-! ### Concrete Non-Vacuity Witnesses 4 & 5: Non-Vacuous `unit_like` & Non-Zero-Fuel `whnf` -/

/-- Concrete addresses & object handles for the non-vacuous `envEq` (`envEq.Closed`) model. -/
@[expose] def nvTc : BitVec 64 := 0x1000#64
@[expose] def nvSt : BitVec 64 := 0x1080#64
@[expose] def nvRt : BitVec 64 := 0x3000#64
@[expose] def nvPool : BitVec 64 := 0x4000#64
@[expose] def nvHVal : BitVec 64 := 0x5000#64
@[expose] def nvHTy : BitVec 64 := 0x5010#64
@[expose] def nvHApp : BitVec 64 := 0x5020#64

/-- Concrete `Prop`-typed unit-like type `∀ p : Prop, p → p : Prop` and proof `λ p h => h`. -/
@[expose] def nvPropIdTyE : LkExpr :=
  .forallE (lkStrName1 "p") (.sort .zero)
    (.forallE (lkStrName1 "h") (.bvar 0) (.bvar 1) .default) .default

@[expose] def nvPropIdTyV : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

@[expose] def nvPropIdValE : LkExpr :=
  .lam (lkStrName1 "p") (.sort .zero)
    (.lam (lkStrName1 "h") (.bvar 0) (.bvar 0) .default) .default

@[expose] def nvPropIdValV : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- Concrete `letE` term `let x : (∀ p : Prop, p → p) := (λ p h => h); x` (`tag = 8#32`,
`LK_EXPR_LETE`), ζ-translating to `nvPropIdValV` via `tc_whnf_zeta_let_sound`. -/
@[expose] def nvLetE : LkExpr :=
  .letE (lkStrName1 "x") nvPropIdTyE nvPropIdValE (.bvar 0) false

/-- Concrete 152-byte heap image at `nvTc = 0x1000` with `tc->fuel = fl` (`fl = 5#64 > 0`). -/
@[expose] def nvMemBytes (fl : BitVec 64) : List UInt8 :=
  Int.toBytes 8 nvSt.toInt ++ List.replicate 56 0 ++ Int.toBytes 8 fl.toInt ++
  Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 28 0 ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate 16 0 ++
  Int.toBytes 8 nvRt.toInt ++ Int.toBytes 8 nvPool.toInt ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt

/-- Concrete fuel-indexed heap invariant `nvTcInv k m` (`tc->fuel ≤ k`). -/
@[expose] def nvTcPad : Mem 64 → Prop :=
  bytes (nvTc + 8#64) (List.replicate 56 0) ⋆
  bytes (nvTc + 76#64) (List.replicate 28 0) ⋆
  bytes (nvTc + 112#64) (List.replicate 16 0)

@[expose] def nvTcInv (k : Nat) (m : Mem 64) : Prop :=
  ∃ fl : BitVec 64, fl.toNat ≤ k ∧
    (cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
     cell64 (nvSt + 16#64) 0#64 ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆
     cell64 (nvTc + 104#64) 0#64 ⋆ cell64 (nvTc + 64#64) fl ⋆ nvTcPad) m

@[expose] def nvDenE (p : BitVec 64) (e : LkExpr) : Prop :=
  (p = nvHVal ∧ e = nvPropIdValE) ∨ (p = nvHTy ∧ e = nvPropIdTyE) ∨ (p = nvHApp ∧ e = nvLetE)

@[expose] def nvDenV (p : BitVec 64) (v : VExpr) : Prop :=
  (p = nvHVal ∧ v = nvPropIdValV) ∨ (p = nvHTy ∧ v = nvPropIdTyV) ∨ (p = nvHApp ∧ v = nvPropIdValV)

@[expose] def nvDenU (_ : BitVec 64) (_ : VLevel) : Prop := False

/-- Concrete callee environment over `envEq` returning real non-zero / `LK_TC_TRUE` results
(`infer → nvHTy`, `is_unit_like → 1#32`, `is_def_eq_core → 1#32`, `tag(nvHApp) = 8#32`,
`unfold_definition(nvHApp) = nvHVal` triggering real fuel decrement `5#64 → 4#64`!). -/
@[expose] def nvΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_lctx_is_let_fvar", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_env_is_quot_init", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] =>
      let e := xs.1
      Q (if e = nvHApp then 8#32 else if e = nvHVal then 6#32
         else if e = nvHTy then 7#32 else 0#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (0#64, ()) m
  | "lk_level_normalizes_to_zero", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_infer_type_core", [.bits 64, .bits 64, .bits 32], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHVal then nvHTy else 0#64, ()) m
  | "lk_tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_unit_like", [.bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.1 = nvHTy then 1#32 else 0#32, ()) m
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.1 = nvHTy ∧ xs.2.2.1 = nvHTy then 1#32 else 0#32, ()) m
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHTy then nvHTy else 0#64, ()) m
  | "lk_tc_whnf_core", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      Q (if xs.2.1 = nvHApp then nvHApp else if xs.2.1 = nvHVal then nvHVal else 0#64, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_accel_dispatch", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_reduce_nat", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_unfold_definition", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvHApp then nvHVal else 0#64, ()) m
  | "lk_tc_quot_reduce_rec", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      Q (0#64, ()) m
  | _, _, _ => False

private theorem nvPropIdTy_hasType : envEq.HasType 0 [] nvPropIdTyV (.sort .zero) := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have h1 : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 1) (.sort .zero) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.succ VLookup.zero : VLookup [.bvar 0, .sort .zero] 1 _))
  have hPi : envEq.HasType 0 [] nvPropIdTyV (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
    VEnv.HasType.forallE hS (VEnv.HasType.forallE h0 h1)
  exact VEnv.HasType.sort_equiv hPi ⟨trivial, trivial, trivial⟩ trivial (fun _ => rfl)

private theorem nvPropIdVal_hasType : envEq.HasType 0 [] nvPropIdValV nvPropIdTyV := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have hId : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 0) (.bvar 1) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.zero : VLookup [.bvar 0, .sort .zero] 0 _))
  exact VEnv.HasType.lam hS (VEnv.HasType.lam h0 hId)

private theorem nvPropIdTy_tr : TrExprS envEq {} [] .empty nvPropIdTyE nvPropIdTyV :=
  .forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl))

private theorem nvPropIdVal_tr : TrExprS envEq {} [] .empty nvPropIdValE nvPropIdValV :=
  .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl))

private theorem nvLet_tr : TrExprS envEq {} [] .empty nvLetE nvPropIdValV :=
  tc_whnf_zeta_let_sound nvPropIdTy_tr nvPropIdVal_tr nvPropIdTy_hasType nvPropIdVal_hasType
    (.bvar rfl)

private theorem nvPropIdVal_check : TcCheckRule envEq {} [] .empty nvPropIdValE nvPropIdTyE := by
  have hS : envEq.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) := VEnv.HasType.sort trivial
  have h0 : envEq.HasType 0 [.sort .zero] (.bvar 0) (.sort .zero) :=
    VEnv.HasType.bvar (by simpa [VExpr.liftN] using (VLookup.zero : VLookup [.sort .zero] 0 _))
  have hId : envEq.HasType 0 [.bvar 0, .sort .zero] (.bvar 0) (.bvar 1) :=
    VEnv.HasType.bvar (by
      simpa [VExpr.liftN] using (VLookup.zero : VLookup [.bvar 0, .sort .zero] 0 _))
  exact .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl)) (.forallE (.bvar rfl) (.bvar rfl)) hS
    (VEnv.HasType.lam h0 hId)

private theorem eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive proof that `nvTcInv fl.toNat ((nvMemBytes fl).At nvTc)` is inhabited for ANY
concrete fuel `fl : BitVec 64` (including non-zero `fl = 5#64`)! -/
theorem nv_tc_mem_inv (fl : BitVec 64) : nvTcInv fl.toNat ((nvMemBytes fl).At nvTc) := by
  refine ⟨fl, Nat.le_refl _, ?_⟩
  have hlen8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun v =>
    Int.toBytes_length 8 v.toInt
  have hlen4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
  have hcell64 : ∀ (a v : BitVec 64), Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v :=
    fun _ _ => rfl
  have hcell32 : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (nvTc + 72#64)) =
      cell (t := i32) (nvTc + 72#64) 0#32 := by
    unfold cell; rfl
  have hbytes : ∀ (a : BitVec 64) (bs : List UInt8), Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq ((nvMemBytes fl).At nvTc) =
      (cell64 nvTc nvSt ⋆ (bytes (nvTc + 8#64) (List.replicate 56 0) ⋆
       (cell64 (nvTc + 64#64) fl ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
       (bytes (nvTc + 76#64) (List.replicate 28 0) ⋆ (cell64 (nvTc + 104#64) 0#64 ⋆
       (bytes (nvTc + 112#64) (List.replicate 16 0) ⋆
       (cell64 nvSt nvRt ⋆ (cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64))))))))) := by
    unfold nvMemBytes
    simp only [List.append_assoc]
    refine eq_sep_append (by simp [hlen8]) (hcell64 _ _) ?_
    simp only [hlen8]
    refine eq_sep_append (by simp [hlen8]) (hbytes _ _) ?_
    simp only [List.length_replicate, show nvTc + 8#64 + 56#64 = nvTc + 64#64 by decide]
    refine eq_sep_append (by simp [hlen8]) (hcell64 _ _) ?_
    simp only [hlen8, show nvTc + 64#64 + 8#64 = nvTc + 72#64 by decide]
    refine eq_sep_append (by simp [hlen8]) hcell32 ?_
    simp only [hlen4, show nvTc + 72#64 + 4#64 = nvTc + 76#64 by decide]
    refine eq_sep_append (by simp [hlen8]) (hbytes _ _) ?_
    simp only [List.length_replicate, show nvTc + 76#64 + 28#64 = nvTc + 104#64 by decide]
    refine eq_sep_append (by simp [hlen8]) (hcell64 _ _) ?_
    simp only [hlen8, show nvTc + 104#64 + 8#64 = nvTc + 112#64 by decide]
    refine eq_sep_append (by simp [hlen8]) (hbytes _ _) ?_
    simp only [List.length_replicate, show nvTc + 112#64 + 16#64 = nvSt by decide]
    refine eq_sep_append (by simp [hlen8]) (hcell64 _ _) ?_
    simp only [hlen8]
    refine eq_sep_append (by simp [hlen8]) (hcell64 _ _) ?_
    simp only [hlen8, show nvSt + 8#64 + 8#64 = nvSt + 16#64 by decide]
    exact hcell64 _ _
  have hm := mem_at_cast h0
  unfold nvTcPad; fperm hm

/-- Concrete zero-hypothesis proof that `(envEq, nvTcInv, nvDenE, nvDenV, nvDenU, nvΓ)` satisfies
`TcCicCalleeSound`! -/
theorem nv_tc_concrete_callee_sound :
    TcCicCalleeSound envEq {} [] .empty nvTc nvTcInv nvDenE nvDenV nvDenU nvΓ where
  inv_mono := fun hle ⟨fl, hf, hm⟩ => ⟨fl, Nat.le_trans hf hle, hm⟩
  inv_ptrs := fun _ m ⟨fl, _, hm⟩ =>
    ⟨nvSt, cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
       cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm,
     nvRt, cell64 nvTc nvSt ⋆ cell64 (nvSt + 8#64) nvPool ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
       cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm,
     nvPool, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 16#64) 0#64 ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
       cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm,
     0#64, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
       cell (t := i32) (nvTc + 72#64) 0#32 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
       cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm, trivial⟩
  inv_err := fun _ m ⟨fl, _, hm⟩ =>
    ⟨0#32, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
      cell64 (nvSt + 16#64) 0#64 ⋆ cell64 (nvTc + 104#64) 0#64 ⋆
      cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm⟩
  inv_hooks := fun _ m ⟨fl, _, hm⟩ =>
    ⟨0#64, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
      cell64 (nvSt + 16#64) 0#64 ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      cell64 (nvTc + 64#64) fl ⋆ nvTcPad, by fperm hm⟩
  inv_fuel := fun _ m ⟨fl, hfle, hm⟩ => by
    refine ⟨fl, cell64 nvTc nvSt ⋆ cell64 nvSt nvRt ⋆ cell64 (nvSt + 8#64) nvPool ⋆
      cell64 (nvSt + 16#64) 0#64 ⋆ cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      cell64 (nvTc + 104#64) 0#64 ⋆ nvTcPad, by fperm hm, hfle,
      fun hne m' hm' => ⟨fl - 1#64, ?_, by fperm hm'⟩⟩
    have hpos : 0 < fl.toNat := by
      have : fl.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.one_mod]; omega
  inc_ok := fun _ _ _ _ hm hQ => hQ _ hm
  dec_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  setErr_ok := fun _ _ _ _ _ _ _ hm hQ => hQ _ hm
  syncEnv_ok := fun _ _ _ hm hQ => hQ _ hm
  mapInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  psetInsert_ok := fun _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isLetFvar_ok := fun _ _ _ _ _ hm hQ => hQ _ _ hm
  isQuotInit_ok := fun _ _ _ _ hm hQ => hQ _ _ hm (fun h => absurd rfl h)
  tag_ok := fun _ e _ _ hm hQ => hQ _ _ hm
    (fun h3 _ _ => by
      dsimp only at h3
      split at h3 <;> try cases h3
      split at h3 <;> try cases h3
      split at h3 <;> cases h3)
    (fun h10 _ _ => by
      dsimp only at h10
      split at h10 <;> try cases h10
      split at h10 <;> try cases h10
      split at h10 <;> cases h10)
  ctorGet_sort := fun _ _ _ _ _ _ hd => by
    rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  ctorGet_mdata := fun _ _ _ _ _ _ _ hd => by
    rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  normZero_ok := fun _ _ _ _ _ _ _ hd => hd.elim
  inferCore_sound := fun _ _ _ _ _ _ _ hm hP _ hQ => hQ _ _ hm hP (fun h => absurd rfl h)
  infer_sound := fun _ e eE _ _ hm hd hQ => by
    refine hQ _ _ hm fun hne => ?_
    by_cases hv : e = nvHVal
    · subst hv; rw [ite_eq_left rfl]
      have heE : eE = nvPropIdValE := by
        rcases hd with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rfl
        · cases h
        · cases h
      subst heE
      exact ⟨nvPropIdTyE, Or.inr (Or.inl ⟨rfl, rfl⟩), nvPropIdVal_check,
        nvPropIdValV, nvPropIdTyV, .zero, nvPropIdVal_tr, nvPropIdTy_tr,
        nvPropIdVal_hasType, nvPropIdTy_hasType, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [ite_eq_right hv] at hne; exact (hne rfl).elim
  ensureSort_sound := fun _ _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  isProp_sound := fun _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun _ h0 => absurd rfl h0)
  isUnitLike_sound := fun _ ty ty' _ _ hm hd hQ => by
    refine hQ _ _ hm fun h1 => ?_
    by_cases hty : ty = nvHTy
    · subst hty
      have hty' : ty' = nvPropIdTyV := by
        rcases hd with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · cases h
        · rfl
        · cases h
      subst hty'; exact VEnv.IsUnitLike.prop nvPropIdTy_hasType
    · rw [ite_eq_right hty] at h1; cases h1
  defEq_sound := fun _ _ _ _ _ _ _ _ hm _ _ _ hQ => hQ _ _ hm (fun h => by cases h)
  defEqCore_sound := fun _ a b a' b' T _ _ hm hda hdb haT hQ => by
    refine hQ _ _ hm fun h1 => ?_
    by_cases hab : a = nvHTy ∧ b = nvHTy
    · rcases hab with ⟨rfl, rfl⟩
      have ha' : a' = nvPropIdTyV := by
        rcases hda with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · cases h
        · rfl
        · cases h
      have hb' : b' = nvPropIdTyV := by
        rcases hdb with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · cases h
        · rfl
        · cases h
      subst ha' hb'; exact haT
    · rw [ite_eq_right hab] at h1; cases h1
  whnf_sound := fun _ e e' A _ _ hm hd hT hQ => by
    refine hQ _ _ hm fun hne => ?_
    by_cases hty : e = nvHTy
    · subst hty; rw [ite_eq_left rfl]; exact ⟨e', hd, hT⟩
    · rw [ite_eq_right hty] at hne; exact (hne rfl).elim
  whnfCore_sound := fun _ e e' A _ _ _ _ hm hd hT hQ => by
    refine hQ _ _ hm fun hne => ?_
    by_cases ha : e = nvHApp
    · subst ha; rw [ite_eq_left rfl]; exact ⟨e', hd, hT⟩
    · rw [ite_eq_right ha] at hne ⊢
      by_cases hv : e = nvHVal
      · subst hv; rw [ite_eq_left rfl]; exact ⟨e', hd, hT⟩
      · rw [ite_eq_right hv] at hne; exact (hne rfl).elim
  mapFind_whnf_sound := fun _ _ _ _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun _ h0 => absurd rfl h0)
  accel_sound := fun _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  reduceNat_sound := fun _ _ _ _ _ _ hm _ _ hQ => hQ _ _ hm (fun h => absurd rfl h)
  unfoldDef_sound := fun _ e e' A _ _ hm hd hT hQ => by
    refine hQ _ _ hm fun hne => ?_
    by_cases ha : e = nvHApp
    · subst ha; rw [ite_eq_left rfl]
      have he' : e' = nvPropIdValV := by
        rcases hd with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · cases h
        · rfl
      subst he'; exact ⟨nvPropIdValV, Or.inl ⟨rfl, rfl⟩, hT⟩
    · rw [ite_eq_right ha] at hne; exact (hne rfl).elim
  quotRec_sound := fun _ _ _ _ _ _ hm _ hq => by cases hq
  inductRec_sound := fun _ _ _ _ _ _ _ _ hm _ hQ => hQ _ _ hm (fun h => absurd rfl h)

/-- **Concrete Non-Vacuity Witness 4 (`nv_tc_is_def_eq_unit_like_sound`):** genuinely instantiates
`lk_tc_is_def_eq_unit_like_sound_isDefEq` on the real closed environment `envEq` (`nv_eq_wf.closed`)
at concrete memory `(nvMemBytes 5#64).At nvTc` (`tc->fuel = 5#64`) with `nvPropIdValE : nvPropIdTyE`
(a real `Prop`-typed unit-like type)! -/
theorem nv_tc_is_def_eq_unit_like_sound (X : XPost) :
    Func.wp nvΓ lk_tc_is_def_eq_unit_like.body (nvTc, nvHVal, nvHVal, ())
      ((nvMemBytes 5#64).At nvTc)
      (fun (res, ()) m' => nvTcInv 5 m' ∧
        (res = 1#32 → ∃ t' s' T1, TrExprS envEq {} [] .empty nvPropIdValE t' ∧
          TrExprS envEq {} [] .empty nvPropIdValE s' ∧ envEq.IsDefEq 0 [] t' s' T1)) X :=
  lk_tc_is_def_eq_unit_like_sound_isDefEq nv_tc_concrete_callee_sound nv_eq_wf.closed
    (nv_tc_mem_inv 5#64) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

/-- **Concrete Non-Vacuity Witness 5 (`nv_tc_whnf_sound_nonzero_fuel`):** genuinely instantiates
`lk_tc_whnf_sound_isDefEq` on the real closed environment `envEq` at **concrete non-zero fuel
`fl = 5#64 > 0`** (`(nvMemBytes 5#64).At nvTc`, `nvTcInv 5`), entering the `while (1)` loop on
`nvLetE` (`tag = 8#32`, `LK_EXPR_LETE`), taking a real `unfold_definition` step that decrements
`tc->fuel` (`5#64 → 4#64 → 3#64`), and preserving
`envEq.IsDefEq 0 [] nvPropIdValV r' nvPropIdTyV`! -/
theorem nv_tc_whnf_sound_nonzero_fuel (X : XPost) :
    Func.wp nvΓ lk_tc_whnf.body (nvTc, nvHApp, ()) ((nvMemBytes 5#64).At nvTc)
      (fun (r, ()) m' => nvTcInv 5 m' ∧
        (r ≠ 0#64 → ∃ r', nvDenV r r' ∧ envEq.IsDefEq 0 [] nvPropIdValV r' nvPropIdTyV)) X :=
  lk_tc_whnf_sound_isDefEq nv_tc_concrete_callee_sound (nv_tc_mem_inv 5#64)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    nvLet_tr nvPropIdVal_hasType
    (fun _ _ hd htr => by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · cases htr
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩))

end

private theorem lkTcCoreWp2_std3_bundle : True := by
  let _ := @lkTcCoreRecMod_checkCyclic
  let _ := @lkTcCoreRecMod_fns_wf
  let _ := @lkTcCoreRecMod_moduleRecOk
  let _ := @lkTcCoreRecMod_sound_rec
  let _ := @lkTcCoreRecMod_sound_rec_unfold
  let _ := @lk_tc_infer_sound_trTyping
  let _ := @lk_tc_check_sound_trTyping
  let _ := @lk_tc_infer_type_dispatch_mvar_rejected
  let _ := @lk_tc_ensure_sort_sound_hasType
  let _ := @lk_tc_ensure_type_sound_hasType
  let _ := @lk_tc_is_prop_sound_prop
  let _ := @lk_tc_is_def_eq_proof_irrel_sound_isDefEq
  let _ := @lk_tc_is_def_eq_unit_like_sound_isDefEq
  let _ := @lk_tc_is_def_eq_sound_isDefEq
  let _ := @lk_tc_whnf_sound_isDefEq
  let _ := @lk_tc_reduce_recursor_sound_isDefEq
  let _ := @lkTcCoreWpCert
  let _ := @nv_tc_dispatch_sort_concrete
  let _ := @nv_tc_dispatch_mvar_concrete
  let _ := @nv_tc_ensure_sort_concrete
  let _ := @nv_tc_is_def_eq_unit_like_sound
  let _ := @nv_tc_whnf_sound_nonzero_fuel
  trivial

#assert_std3 lkTcCoreWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
