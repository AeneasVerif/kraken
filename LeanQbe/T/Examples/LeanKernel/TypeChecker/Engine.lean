/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.SccLemmas
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
meta import LeanQbe.T.Native.Std3Guard

/-!
# Assembled Cyclic Lean 4.38.0 `TypeChecker` Engine Modules (`TypeChecker/Engine`)

100% architecture-free (`0` ISA imports, `<= std3`) assembly combining the five C++0/`c0++1`
`TypeChecker` units (`State`, `Recursor`, `Whnf`, `Infer`, `DefEq`) into ready-to-verify modules:
1. **`lkTcEngineOwn_fns` (`136` functions) & `lkTcEngineNoAccel_fns` (`137` functions)**:
   - Every single function has `<= 6` arguments, `Fn.noStackAlloc = true`, and `Fn.Wf` (`<= std3`).
2. **`lkTcEngineSccMod` (`137` functions + exact lower-layer `lkTcLowerExterns`)**:
   - Cyclic Tarjan-SCC module ready for automated single-pass `MainLinkSccAuto.autoLinkSccTables`
     linking on BOTH SysV x86-64 (`Lk3aTypeCheckerX64Test`) and AAPCS64 AArch64
     (`Lk3aTypeCheckerArm64Test`), with `checkModuleSccOrder` proved via `t_kernel_rfl`!
3. **`lkTcEnginePureClosedMod` (`0` externs, `0` `callInd`, `0` `stackalloc`)**:
   - Full closed TypeChecker + `Runtime` + `Core` + `ExprMap` + `Env` + `LocalCtx` module ready
     for `FlatInterp`, `FastInterp.RB64`, and `PrintC`.
4. **`lkTcEngineLiveClosedMod` (`0` externs, live Mode-V `AccelHook` at `whnf` entry)**:
   - Full closed TypeChecker wiring `lk_tc_accel_dispatch` → `lk_cpp0_try_reduce_accel_gated`,
     ready for `PrintC` + ASan/UBSan + live `libleanshared.so` differential oracle testing!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.Engine leaked arch imports: {arch.toList}"

public section

/-- All `136` core C++0/`c0++1` `TypeChecker` engine functions (`State` + `Recursor` + `Whnf` +
`Infer` + `DefEq`), with `0` `callInd` and `0` `stackalloc`. -/
@[expose] def lkTcEngineOwn_fns : List Fn :=
  lkTcState_fns ++ lkTcRecursor_fns ++ lkTcWhnf_fns ++ lkTcInfer_fns ++ lkTcDefEq_fns

/-- `137`-function `0`-`callInd` `TypeChecker` engine (with no-op `lk_tc_accel_dispatch`). -/
@[expose] def lkTcEngineNoAccel_fns : List Fn :=
  lkTcEngineOwn_fns ++ [lkTcAccelNoopAsDispatch]

/-- `137`-function live-Mode-V `TypeChecker` engine (with `lk_tc_accel_dispatch` delegating to
`lk_cpp0_try_reduce_accel_gated`). -/
@[expose] def lkTcEngineLive_fns : List Fn :=
  lkTcEngineOwn_fns ++ lkTcAccelLive_fns

/-- Complete acyclic lower-layer foundation (`Runtime` + `Core` + `ExprMap` + `Env` + `LocalCtx`).
-/
@[expose] def lkTcLower_fns : List Fn :=
  lkEnvFullMod.fns ++ lkExprMap_fns ++ lkLocalCtx_fns

/-- Helper: collect the exact external callee signatures referenced by `fns` outside `fns` itself,
resolved against `lower` (for lean, fast `MainLinkSccAuto` linking). -/
@[expose] def collectUsedExterns (fns lower : List Fn) : List Extern :=
  let ownNames := fns.map Fn.name
  let calledNames := (fns.flatMap fun f => f.callees.map Prod.fst).eraseDups
  lower.filterMap fun g =>
    if !ownNames.contains g.name && calledNames.contains g.name then
      some (Extern.mk g.name g.as g.rs)
    else
      none

/-- Exact `113` lower-layer extern declarations referenced by `lkTcEngineNoAccel_fns`
(materialized as a literal constant list for fast kernel `t_kernel_rfl` in `MainLinkSccAuto`). -/
@[expose] def lkTcLowerExterns : List Extern :=
  [ Extern.mk "c0_mheap_malloc" [i64, i64] [i64]
  , Extern.mk "c0_mheap_free" [i64, i64] []
  , Extern.mk "c0_mheap_realloc" [i64, i64, i64] [i64]
  , Extern.mk "lk_box" [i64] [i64]
  , Extern.mk "lk_obj_tag" [i64] [i32]
  , Extern.mk "lk_inc" [i64] []
  , Extern.mk "lk_dec" [i64, i64] [i32]
  , Extern.mk "lk_ctor_get" [i64, i32] [i64]
  , Extern.mk "lk_nat_to_u64_sat" [i64] [i64]
  , Extern.mk "lk_nat_size_in_bytes" [i64] [i64]
  , Extern.mk "lk_nat_beq" [i64, i64, i64] [i64]
  , Extern.mk "lk_nat_succ" [i64, i64, i64] [i64]
  , Extern.mk "lk_nat_sub" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_name_eq" [i64, i64, i64] [i32]
  , Extern.mk "lk_list_nil" [] [i64]
  , Extern.mk "lk_list_head" [i64] [i64]
  , Extern.mk "lk_list_tail" [i64] [i64]
  , Extern.mk "lk_level_mk_succ" [i64, i64] [i64]
  , Extern.mk "lk_level_normalizes_to_zero" [i64, i64] [i32]
  , Extern.mk "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
  , Extern.mk "lk_expr_has_fvar" [i64] [i32]
  , Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]
  , Extern.mk "lk_expr_binder_info" [i64] [i32]
  , Extern.mk "lk_lit_mk_nat" [i64, i64] [i64]
  , Extern.mk "lk_lit_eq" [i64, i64, i64] [i32]
  , Extern.mk "lk_expr_mk_bvar" [i64, i64] [i64]
  , Extern.mk "lk_expr_mk_sort" [i64, i64] [i64]
  , Extern.mk "lk_expr_mk_const" [i64, i64, i64] [i64]
  , Extern.mk "lk_expr_mk_app" [i64, i64, i64] [i64]
  , Extern.mk "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
  , Extern.mk "lk_expr_mk_lit" [i64, i64] [i64]
  , Extern.mk "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_lit_type" [i64, i64] [i64]
  , Extern.mk "lk_expr_get_app_fn" [i64] [i64]
  , Extern.mk "lk_expr_get_app_num_args" [i64] [i64]
  , Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]
  , Extern.mk "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_instantiate1" [i64, i64, i64] [i64]
  , Extern.mk "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
  , Extern.mk "lk_rh_is_regular" [i64] [i32]
  , Extern.mk "lk_rh_compare" [i64, i64] [i32]
  , Extern.mk "lk_cval_name" [i64] [i64]
  , Extern.mk "lk_defn_val_safety" [i64] [i32]
  , Extern.mk "lk_induct_val_nparams" [i64] [i64]
  , Extern.mk "lk_induct_val_ctors" [i64] [i64]
  , Extern.mk "lk_induct_val_has_projections" [i64] [i32]
  , Extern.mk "lk_induct_val_has_eta" [i64] [i32]
  , Extern.mk "lk_induct_val_has_large_elim" [i64] [i32]
  , Extern.mk "lk_ctor_val_induct" [i64] [i64]
  , Extern.mk "lk_ctor_val_nparams" [i64] [i64]
  , Extern.mk "lk_ctor_val_nfields" [i64] [i64]
  , Extern.mk "lk_rec_rule_ctor" [i64] [i64]
  , Extern.mk "lk_rec_rule_nfields" [i64] [i64]
  , Extern.mk "lk_rec_rule_rhs" [i64] [i64]
  , Extern.mk "lk_rec_val_nparams" [i64] [i64]
  , Extern.mk "lk_rec_val_nmotives" [i64] [i64]
  , Extern.mk "lk_rec_val_nminors" [i64] [i64]
  , Extern.mk "lk_rec_val_rules" [i64] [i64]
  , Extern.mk "lk_rec_val_k" [i64] [i32]
  , Extern.mk "lk_rec_val_get_major_idx" [i64] [i64]
  , Extern.mk "lk_rec_val_get_major_induct" [i64] [i64]
  , Extern.mk "lk_cinfo_val" [i64] [i64]
  , Extern.mk "lk_cinfo_name" [i64] [i64]
  , Extern.mk "lk_cinfo_lparams" [i64] [i64]
  , Extern.mk "lk_cinfo_type" [i64] [i64]
  , Extern.mk "lk_list_length" [i64] [i64]
  , Extern.mk "lk_cinfo_num_lparams" [i64] [i64]
  , Extern.mk "lk_cinfo_has_value" [i64, i32] [i32]
  , Extern.mk "lk_cinfo_value_or_null" [i64, i32] [i64]
  , Extern.mk "lk_cinfo_hints" [i64] [i64]
  , Extern.mk "lk_cinfo_is_unsafe" [i64] [i32]
  , Extern.mk "lk_cinfo_is_defn" [i64] [i32]
  , Extern.mk "lk_cinfo_is_ctor" [i64] [i32]
  , Extern.mk "lk_cinfo_is_induct" [i64] [i32]
  , Extern.mk "lk_cinfo_is_rec" [i64] [i32]
  , Extern.mk "lk_env_is_quot_init" [i64] [i32]
  , Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_level_check_structural" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_str_eq_u64_le" [i64, i64, i64, i64] [i32]
  , Extern.mk "lk_name_is_str1" [i64, i64, i64] [i32]
  , Extern.mk "lk_name_is_nat_op" [i64] [i32]
  , Extern.mk "lk_mk_const_str1" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_to_nat_val" [i64] [i64]
  , Extern.mk "lk_nat_lit_to_ctor" [i64, i64, i64] [i64]
  , Extern.mk "lk_str_lit_to_ctor" [i64, i64] [i64]
  , Extern.mk "lk_is_str_oflist_app" [i64] [i32]
  , Extern.mk "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
  , Extern.mk "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_map_init" [i64] []
  , Extern.mk "lk_expr_map_clear" [i64, i64] []
  , Extern.mk "lk_expr_map_destroy" [i64, i64] []
  , Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]
  , Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
  , Extern.mk "lk_expr_pset_init" [i64] []
  , Extern.mk "lk_expr_pset_clear" [i64, i64] []
  , Extern.mk "lk_expr_pset_destroy" [i64, i64] []
  , Extern.mk "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
  , Extern.mk "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
  , Extern.mk "lk_ngen_destroy" [i64, i64] []
  , Extern.mk "lk_lctx_init" [i64, i64] []
  , Extern.mk "lk_lctx_destroy" [i64, i64] []
  , Extern.mk "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
  , Extern.mk "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
  , Extern.mk "lk_ngen_init_kernel_fresh" [i64, i64] [i32]
  , Extern.mk "lk_lctx_find_decl_fvar" [i64, i64] [i64]
  , Extern.mk "lk_lctx_is_let_fvar" [i64, i64] [i32]
  , Extern.mk "lk_lctx_whnf_fvar" [i64, i64] [i64]
  , Extern.mk "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
  , Extern.mk "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
  , Extern.mk "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
  ]

/-- Build target-legal external callee stack-bound table `ext₀` for `lkTcLowerExterns`. -/
@[expose] def lkTcLowerExtBounds (lt : LegalTarget) (bound : Nat) : List (SigEntry × Nat) :=
  lkTcLowerExterns.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), bound)

/-- Cyclic `137`-function `TypeChecker` engine module for dual-arch `MainLinkSccAuto` linking. -/
@[expose] def lkTcEngineSccMod : LeanQbe.T.Module :=
  { fns := lkTcEngineNoAccel_fns
    externs := lkTcLowerExterns
    exits := [] }

/-- Closed `0`-extern, `0`-`callInd` `TypeChecker` module (`FlatInterp`/`FastInterp`/`PrintC`). -/
@[expose] def lkTcEnginePureClosedMod : LeanQbe.T.Module :=
  { fns := lkTcLower_fns ++ lkTcEngineNoAccel_fns
    externs := []
    exits := [] }

/-- Closed `0`-extern live-Mode-V `TypeChecker` module (`PrintC` + ASan/UBSan + `libleanshared`). -/
@[expose] def lkTcEngineLiveClosedMod : LeanQbe.T.Module :=
  { fns := lkTcLower_fns ++ lkTcAccel_fns ++ lkTcEngineLive_fns
    externs := []
    exits := [] }

end

#guard lkTcEngineOwn_fns.length == 136
#guard lkTcEngineNoAccel_fns.length == 137
#guard lkTcEngineLive_fns.length == 137
#guard lkTcEngineNoAccel_fns.all Fn.noStackAlloc
#guard lkTcEngineLive_fns.all Fn.noStackAlloc
#guard lkTcEngineNoAccel_fns.all (fun f => f.as.length <= 6)
#guard lkTcEngineLive_fns.all (fun f => f.as.length <= 6)
#guard (lkTcLower_fns.map Fn.name).eraseDups.length == lkTcLower_fns.length
#guard (lkTcEnginePureClosedMod.fns.map Fn.name).eraseDups.length ==
  lkTcEnginePureClosedMod.fns.length
#guard (lkTcEngineLiveClosedMod.fns.map Fn.name).eraseDups.length ==
  lkTcEngineLiveClosedMod.fns.length
#guard lkTcLowerExterns == collectUsedExterns lkTcEngineNoAccel_fns lkTcLower_fns
#guard lkTcEngineSccMod.checkNamesNodup == true
#guard checkModuleSccOrder lkTcEngineSccMod (sccOrder lkTcEngineSccMod.fns) == true
#guard checkModuleSccOrder lkTcEnginePureClosedMod (sccOrder lkTcEnginePureClosedMod.fns) == true

public section

theorem lkTcEngineOwn_fns_wf : ∀ f ∈ lkTcEngineOwn_fns, f.Wf := by
  intro f hf
  simp only [lkTcEngineOwn_fns, List.mem_append] at hf
  rcases hf with (((h1 | h2) | h3) | h4) | h5
  · exact lkTcState_fns_wf f h1
  · exact lkTcRecursor_fns_wf f h2
  · exact lkTcWhnf_fns_wf f h3
  · exact lkTcInfer_fns_wf f h4
  · exact lkTcDefEq_fns_wf f h5

theorem lkTcEngineNoAccel_fns_wf : ∀ f ∈ lkTcEngineNoAccel_fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkTcEngineOwn_fns_wf f h1
  · simp only [List.mem_singleton] at h2
    subst h2
    exact lkTcAccelNoopAsDispatch_wf

theorem lkTcEngineLive_fns_wf : ∀ f ∈ lkTcEngineLive_fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkTcEngineOwn_fns_wf f h1
  · exact lkTcAccelLive_fns_wf f h2

theorem lkTcEngineSccMod_checkSccOrder :
    checkModuleSccOrder lkTcEngineSccMod (sccOrder lkTcEngineSccMod.fns) = true := by
  t_kernel_rfl

end

private theorem lkTcEngine_std3_bundle : True := by
  let _ := @lkTcEngineOwn_fns_wf
  let _ := @lkTcEngineNoAccel_fns_wf
  let _ := @lkTcEngineLive_fns_wf
  let _ := @lkTcEngineSccMod_checkSccOrder
  trivial

#assert_std3 lkTcEngine_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
