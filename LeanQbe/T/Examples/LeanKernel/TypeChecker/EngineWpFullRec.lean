/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LinkRec
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified `102/102` Cyclic TypeChecker `ModuleRecOk` & Live Mode-V `438`-Fn Composition

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
unification of ALL `102/102` `c0++1` TypeChecker engine functions (`Recursor` `14` + `Whnf` `30` +
`Infer` `22` + `DefEq` `36`, combining `EngineWpCore2`'s `54` + `EngineWpInfer`'s `10` +
`EngineWpWhnf`'s `10` + `EngineWpRecursor`'s `8` + `EngineWpDefEq3`'s `20`) into ONE closed cyclic
module `lkTcFullRecMod`:
1. **`lkTcFullRecMod` (`102` fns, `115` lower-layer acyclic externs, `0` internal externs)**:
   - `lkTcFullRecFns_length` (`102`), `lkTcFullRecFns_covers_engine_names` (exact coverage of
     `Recursor ++ Whnf ++ Infer ++ DefEq`), `lkTcFullRecExterns_no_internal` (ZERO `lean__tc_*`
     or engine externs).
   - `lkTcFullRecMod_checkCyclic : checkCyclic lkTcFullRecMod = true` (`t_kernel_rfl`),
     `lkTcFullRecMod_fns_wf`.
2. **Sequential `envFold` `lkTcFullStepEnv` (zero giant string-literal matches!)**:
   - Dispatches sequentially across the `5` disjoint segment `StepEnv`s (`Core`, `InferRem`,
     `WhnfRem`, `RecursorRem`, `DefEqExt`) with O(1) per-segment unfolding lemmas and
     `lkTcFullRecMod_step_wp`.
3. **Closed `102`-Function Cyclic `LinkRec.ModuleRecOk` & `Env.sound_rec`**:
   - Cumulative fuel-indexed `lkTcFullRecEnv Γext : Nat → Env` (`lkTcFullRecMod_moduleRecOk`,
     `lkTcFullRecMod_sound_rec`, `lkTcFullRecMod_sound_rec_unfold`).
4. **Live Mode-V `LiveAccelWp` (`336` fns) Composition (`438` Total Certified Functions!)**:
   - Plugs `LiveAccelWp.lkTcStateLiveCertMod_moduleOkRoInd` (`336` fns, including compiled LIVE
     `lk_tc_accel_dispatch.body`, covering `73/115` externs of `lkTcFullRecMod`) directly into
     `lkTcFullRecMod` to form unified `438`-fn `lkTcFullWithLiveEnv Ψ Γrem` with
     `lkTcFullWithLive_wpRoInd_ok`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullRec leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unified `102`-Function Cyclic Module `lkTcFullRecMod` (`0` Internal Externs) -/

/-- All `102/102` cyclic `c0++1` TypeChecker engine functions (`Core2` `54` + `InferRem` `10` +
`WhnfRem` `10` + `RecursorRem` `8` + `DefEqExt` `20`), covering 100% of `Recursor`, `Whnf`,
`Infer`, and `DefEq`. -/
@[expose] def lkTcFullRecFns : List Fn :=
  lkTcCoreRecFns ++ lkTcInferRemFns ++ lkTcWhnfRemFns ++ lkTcRecursorRemFns ++ lkTcDefEqExtFns

/-- Exact `115` lower-layer acyclic external callees referenced by `lkTcFullRecFns` (ZERO
internal `lean__tc_*` or `Recursor`/`Whnf`/`Infer`/`DefEq` externs; `73/115` — including LIVE
`lk_tc_accel_dispatch` — are certified inside `LiveAccelWp.lkTcStateLiveCertMod`). -/
@[expose] def lkTcFullRecExterns : List Extern :=
  let e := Extern.mk
  [ e "lk_obj_tag" t1 [i32]
  , e "lk_inc" t1 []
  , e "lk_tc_set_err" [i64, i32, i64, i64, i64] []
  , e "lk_dec" t2 [i32]
  , e "lk_ctor_get" [i64, i32] t1
  , e "lk_level_normalizes_to_zero" t2 [i32]
  , e "lk_lctx_whnf_fvar" t2 t1
  , e "lk_tc_to_proj_idx" t1 t1
  , e "lk_lctx_is_let_fvar" t2 [i32]
  , e "lk_tc_sync_env" t1 []
  , e "lk_expr_map_find" t4 t1
  , e "lk_tc_accel_dispatch" t2 t1
  , e "lk_expr_map_insert" t5 [i32]
  , e "lk_tc_unfold_definition" t2 t1
  , e "lk_lctx_find_decl_fvar" t2 t1
  , e "lk_nat_size_in_bytes" t1 t1
  , e "lk_tc_check_nat_size" t2 [i32]
  , e "lk_lit_type" t2 t1
  , e "lk_env_find_rt" t4 t1
  , e "lk_cinfo_lparams" t1 t1
  , e "lk_list_length" t1 t1
  , e "lk_cinfo_is_unsafe" t1 [i32]
  , e "lk_cinfo_is_defn" t1 [i32]
  , e "lk_cinfo_val" t1 t1
  , e "lk_defn_val_safety" t1 [i32]
  , e "lk_list_head" t1 t1
  , e "lk_tc_check_level" t2 [i32]
  , e "lk_list_tail" t1 t1
  , e "lk_cinfo_type" t1 t1
  , e "lk_expr_instantiate_lparams" t5 t1
  , e "lk_expr_has_loose_bvars" t1 [i32]
  , e "lk_level_mk_succ" t2 t1
  , e "lk_expr_mk_sort" t2 t1
  , e "lk_env_is_quot_init" t1 [i32]
  , e "lk_expr_get_app_fn" t1 t1
  , e "lk_tc_is_quot_name" t1 [i32]
  , e "lk_expr_get_app_num_args" t1 t1
  , e "lk_tc_u64_vec_alloc" t3 t1
  , e "lk_tc_u64_vec_fill_fwd" t3 t1
  , e "lk_tc_u64_vec_free" t2 []
  , e "lk_expr_mk_app" t3 t1
  , e "lk_tc_mk_app_slice" t5 t1
  , e "lk_induct_val_ctors" t1 t1
  , e "lk_expr_mk_const" t3 t1
  , e "lk_tc_is_nat_zero" t1 [i32]
  , e "lk_tc_is_nat_succ" t2 t1
  , e "lk_expr_eqv" t4 [i32]
  , e "lk_is_str_oflist_app" t1 [i32]
  , e "lk_str_lit_to_ctor" t2 t1
  , e "lk_expr_pset_contains" t5 [i32]
  , e "lk_level_is_equivalent" t4 [i32]
  , e "lk_lit_eq" t3 [i32]
  , e "lk_expr_pset_insert" t5 [i32]
  , e "lk_expr_instantiate_rev" t4 t1
  , e "lk_tc_obj_vec_free" t3 []
  , e "lk_expr_binder_info" t1 [i32]
  , e "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
  , e "lk_tc_vec_next_cap" t2 t1
  , e "lk_expr_cheap_beta_reduce" t2 t1
  , e "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] t1
  , e "lk_lctx_validate_fvars" t3 [i32]
  , e "lk_level_mk_imax" t4 t1
  , e "lk_tc_is_eager_reduce" t1 [i32]
  , e "lk_expr_instantiate1" t3 t1
  , e "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] t1
  , e "lk_name_eq" t3 [i32]
  , e "lk_cinfo_is_induct" t1 [i32]
  , e "lk_induct_val_has_projections" t1 [i32]
  , e "lk_induct_val_nparams" t1 t1
  , e "lk_box" t1 t1
  , e "lk_expr_mk_proj" t4 t1
  , e "lk_cinfo_is_ctor" t1 [i32]
  , e "lk_ctor_val_induct" t1 t1
  , e "lk_ctor_val_nparams" t1 t1
  , e "lk_nat_to_u64_sat" t1 t1
  , e "lk_tc_u64_vec_fill_rev" t3 t1
  , e "lk_expr_instantiate" t4 t1
  , e "lk_apply_rev_args" t4 t1
  , e "lk_expr_to_nat_val" t1 t1
  , e "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
  , e "lk_tc_get_count_arg" t2 t1
  , e "lk_name_is_nat_op" t1 [i32]
  , e "lk_nat_succ" t3 t1
  , e "lk_lit_mk_nat" t2 t1
  , e "lk_expr_mk_lit" t2 t1
  , e "lk_cval_name" t1 t1
  , e "lk_ctor_val_nfields" t1 t1
  , e "lk_induct_val_has_eta" t1 [i32]
  , e "lk_tc_is_constructor_app" t2 [i32]
  , e "lk_cinfo_is_rec" t1 [i32]
  , e "lk_rec_val_rules" t1 t1
  , e "lk_rec_val_get_major_induct" t1 t1
  , e "lk_induct_val_has_large_elim" t1 [i32]
  , e "lk_rec_val_get_major_idx" t1 t1
  , e "lk_rec_val_k" t1 [i32]
  , e "lk_rec_val_nparams" t1 t1
  , e "lk_nat_lit_to_ctor" t3 t1
  , e "lk_tc_get_rec_rule_for" t3 t1
  , e "lk_rec_rule_nfields" t1 t1
  , e "lk_rec_rule_rhs" t1 t1
  , e "lk_rec_val_nmotives" t1 t1
  , e "lk_rec_val_nminors" t1 t1
  , e "lk_expr_mk_bvar" t2 t1
  , e "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
  , e "lk_tc_mk_dont_care" t1 t1
  , e "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
  , e "lk_tc_is_delta" t2 t1
  , e "lk_cinfo_hints" t1 t1
  , e "lk_rh_compare" t2 [i32]
  , e "lk_cinfo_name" t1 t1
  , e "lk_rh_is_regular" t1 [i32]
  , e "lk_tc_level_list_equiv" t3 [i32]
  , e "lk_expr_has_fvar" t1 [i32]
  , e "lk_tc_is_bool_true" t1 [i32]
  , e "lk_nat_beq" t3 t1 ]

/-- Unified `102`-function cyclic TypeChecker engine module (`0` internal externs, `0` exits). -/
@[expose] def lkTcFullRecMod : LeanQbe.T.Module :=
  { fns := lkTcFullRecFns, externs := lkTcFullRecExterns, exits := [] }

theorem lkTcFullRecFns_length : lkTcFullRecFns.length = 102 := by
  simp only [lkTcFullRecFns, lkTcCoreRecFns, lkTcInferRemFns, lkTcWhnfRemFns,
    lkTcRecursorRemFns, lkTcDefEqExtFns, List.length_append, List.length_cons, List.length_nil]

theorem lkTcFullRecExterns_length : lkTcFullRecExterns.length = 115 := by
  simp only [lkTcFullRecExterns, List.length_cons, List.length_nil]

theorem lkTcFullRecMod_checkCyclic : checkCyclic lkTcFullRecMod = true := by
  t_kernel_rfl

theorem lkTcFullRecMod_namesNodup : lkTcFullRecMod.namesNodup := by
  have h := lkTcFullRecMod_checkCyclic
  simp only [checkCyclic, Bool.and_eq_true] at h
  exact Module.namesNodup_of_checkNamesNodup h.1

theorem lkTcFullRecFns_namesNodup : (lkTcFullRecFns.map Fn.name).Nodup :=
  (List.nodup_append.mp lkTcFullRecMod_namesNodup).1

theorem lkTcFullRecExterns_no_internal :
    ∀ ex ∈ lkTcFullRecExterns, ex.name ∉ lkTcFullRecFns.map Fn.name := by
  intro ex hex hmem
  exact (List.nodup_append.mp lkTcFullRecMod_namesNodup).2.2
    ex.name hmem ex.name (List.mem_map_of_mem hex) rfl

theorem lkTcFullRecExterns_has_accel :
    Extern.mk "lk_tc_accel_dispatch" t2 t1 ∈ lkTcFullRecExterns := by
  dsimp only [lkTcFullRecExterns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

end

private theorem wf_cons {f : Fn} {fs : List Fn} (hf : f.Wf) (hfs : ∀ g ∈ fs, g.Wf) :
    ∀ g ∈ f :: fs, g.Wf :=
  List.forall_mem_cons.mpr ⟨hf, hfs⟩

private theorem wf_append {fs1 fs2 : List Fn}
    (h1 : ∀ f ∈ fs1, f.Wf) (h2 : ∀ f ∈ fs2, f.Wf) : ∀ f ∈ fs1 ++ fs2, f.Wf :=
  fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

public section

theorem lkTcFullRecMod_fns_wf : ∀ fn ∈ lkTcFullRecMod.fns, fn.Wf := by
  have hInf : ∀ fn ∈ lkTcInferRemFns, fn.Wf := by
    let c := @wf_cons
    exact c lean__tc_infer_lambda_wf <| c lean__tc_infer_pi_wf <| c lean__tc_infer_app_wf <|
      c lean__tc_infer_let_wf <| c lean__tc_infer_proj_wf <| c lk_tc_infer_lambda_wf <|
      c lk_tc_infer_pi_wf <| c lk_tc_infer_app_wf <| c lk_tc_infer_let_wf <|
      c lk_tc_infer_proj_wf fun _ h => by cases h
  have hWhnf : ∀ fn ∈ lkTcWhnfRemFns, fn.Wf := by
    let c := @wf_cons
    exact c lean__tc_reduce_proj_core_wf <| c lk_tc_reduce_proj_core_wf <|
      c lean__tc_whnf_core_cached_wf <| c lk_tc_whnf_core_cached_wf <|
      c lean__tc_reduce_bin_nat_op_wf <| c lean__tc_reduce_pow_wf <|
      c lean__tc_reduce_shiftLeft_wf <| c lean__tc_reduce_bin_nat_pred_wf <|
      c lean__tc_reduce_nat_wf <| c lk_tc_reduce_nat_wf fun _ h => by cases h
  have hRec : ∀ fn ∈ lkTcRecursorRemFns, fn.Wf := by
    let c := @wf_cons
    exact c lean__tc_to_cnstr_when_K_wf <| c lean__tc_expand_eta_struct_wf <|
      c lean__tc_to_cnstr_when_structure_wf <| c lean__tc_inductive_reduce_rec_wf <|
      c lk_tc_to_cnstr_when_k_wf <| c lk_tc_expand_eta_struct_wf <|
      c lk_tc_to_cnstr_when_structure_wf <| c lk_tc_inductive_reduce_rec_wf fun _ h => by cases h
  exact wf_append (wf_append (wf_append (wf_append
    lkTcCoreRecMod_fns_wf hInf) hWhnf) hRec) lkTcDefEqExtRecMod_fns_wf

/-- Exact 100% coverage theorem: `lkTcFullRecFns` contains EVERY function name across
`Recursor` (`14`), `Whnf` (`30`), `Infer` (`22`), and `DefEq` (`36`) (`102/102`). -/
theorem lkTcFullRecFns_covers_engine_names :
    ((lkTcRecursor_fns ++ lkTcWhnf_fns ++ lkTcInfer_fns ++ lkTcDefEq_fns).all
      (fun f => (lkTcFullRecFns.map Fn.name).contains f.name)) = true ∧
    (lkTcRecursor_fns ++ lkTcWhnf_fns ++ lkTcInfer_fns ++ lkTcDefEq_fns).length = 102 := by
  exact ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. Sequential `envFold` Unified `StepEnv` (Zero Giant String-Literal Matches!) -/

/-- Sequential environment dispatch over a list of `(segmentNames, segmentEnv)` pairs, avoiding
giant monolithic string-literal pattern matches that inflate `.olean` size. -/
@[expose] def envFold : List (List Sym × Env) → Env
  | [] => fun _ _ _ _ _ _ _ => False
  | (names, Γ) :: rest => fun f as bs xs m Q X =>
      if f ∈ names then Γ f as bs xs m Q X else envFold rest f as bs xs m Q X

theorem envFold_head {names : List Sym} {Γ : Env} {rest : List (List Sym × Env)}
    {f : Sym} (hin : f ∈ names) {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost} :
    envFold ((names, Γ) :: rest) f as bs xs m Q X ↔ Γ f as bs xs m Q X := by
  simp only [envFold, ite_eq_left hin]

theorem envFold_tail {names : List Sym} {Γ : Env} {rest : List (List Sym × Env)}
    {f : Sym} (hout : f ∉ names) {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost} :
    envFold ((names, Γ) :: rest) f as bs xs m Q X ↔ envFold rest f as bs xs m Q X := by
  simp only [envFold, ite_eq_right hout]

/-- Unified `102`-function one-step CPS specification environment built via sequential `envFold`
over the `5` pairwise-disjoint segment `StepEnv`s (`Core`, `InferRem`, `WhnfRem`, `RecursorRem`,
`DefEqExt`). -/
@[expose] def lkTcFullStepEnv (Γc : Env) : Env :=
  envFold
    [ (lkTcCoreRecFns.map Fn.name, lkTcCoreStepEnv Γc)
    , (lkTcInferRemFns.map Fn.name, lkTcInferRemStepEnv Γc)
    , (lkTcWhnfRemFns.map Fn.name, lkTcWhnfRemStepEnv Γc)
    , (lkTcRecursorRemFns.map Fn.name, lkTcRecursorRemStepEnv Γc)
    , (lkTcDefEqExtFns.map Fn.name, lkTcDefEqExtStepEnv Γc) ]

end

private theorem nodup_disj_left {α : Type} {a b : List α} (h : (a ++ b).Nodup)
    {x : α} (hb : x ∈ b) : x ∉ a :=
  fun ha => (List.nodup_append.mp h).2.2 x ha x hb rfl

private theorem nodup_disj_mid {α : Type} {a b c : List α} (h : (a ++ b ++ c).Nodup) :
    (a ++ b).Nodup ∧ (∀ x ∈ c, x ∉ a ∧ x ∉ b) := by
  have h1 := List.nodup_append.mp h
  refine ⟨h1.1, fun x hx => ?_⟩
  have hnab : x ∉ a ++ b := fun hab => h1.2.2 x hab x hx rfl
  simpa [List.mem_append, not_or] using hnab

private theorem fullNames_split :
    lkTcFullRecFns.map Fn.name =
      lkTcCoreRecFns.map Fn.name ++ lkTcInferRemFns.map Fn.name ++
      lkTcWhnfRemFns.map Fn.name ++ lkTcRecursorRemFns.map Fn.name ++
      lkTcDefEqExtFns.map Fn.name := by
  simp only [lkTcFullRecFns, List.map_append]

private theorem fullNames_disjoint :
    (∀ x ∈ lkTcInferRemFns.map Fn.name, x ∉ lkTcCoreRecFns.map Fn.name) ∧
    (∀ x ∈ lkTcWhnfRemFns.map Fn.name,
      x ∉ lkTcCoreRecFns.map Fn.name ∧ x ∉ lkTcInferRemFns.map Fn.name) ∧
    (∀ x ∈ lkTcRecursorRemFns.map Fn.name,
      x ∉ lkTcCoreRecFns.map Fn.name ∧ x ∉ lkTcInferRemFns.map Fn.name ∧
      x ∉ lkTcWhnfRemFns.map Fn.name) ∧
    (∀ x ∈ lkTcDefEqExtFns.map Fn.name,
      x ∉ lkTcCoreRecFns.map Fn.name ∧ x ∉ lkTcInferRemFns.map Fn.name ∧
      x ∉ lkTcWhnfRemFns.map Fn.name ∧ x ∉ lkTcRecursorRemFns.map Fn.name) := by
  have hnd : (lkTcCoreRecFns.map Fn.name ++ lkTcInferRemFns.map Fn.name ++
      lkTcWhnfRemFns.map Fn.name ++ lkTcRecursorRemFns.map Fn.name ++
      lkTcDefEqExtFns.map Fn.name).Nodup := fullNames_split ▸ lkTcFullRecFns_namesNodup
  have h4 := List.nodup_append.mp hnd
  have h3 := List.nodup_append.mp h4.1
  have h2 := List.nodup_append.mp h3.1
  have h1 := List.nodup_append.mp h2.1
  refine ⟨fun x hx => nodup_disj_left h2.1 hx, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hna : x ∉ lkTcCoreRecFns.map Fn.name ++ lkTcInferRemFns.map Fn.name :=
      nodup_disj_left h3.1 hx
    simpa [List.mem_append, not_or] using hna
  · have hna : x ∉ lkTcCoreRecFns.map Fn.name ++ lkTcInferRemFns.map Fn.name ++
        lkTcWhnfRemFns.map Fn.name := nodup_disj_left h4.1 hx
    simp only [List.mem_append, not_or] at hna
    exact ⟨hna.1.1, hna.1.2, hna.2⟩
  · have hna : x ∉ lkTcCoreRecFns.map Fn.name ++ lkTcInferRemFns.map Fn.name ++
        lkTcWhnfRemFns.map Fn.name ++ lkTcRecursorRemFns.map Fn.name := nodup_disj_left hnd hx
    simp only [List.mem_append, not_or] at hna
    exact ⟨hna.1.1.1, hna.1.1.2, hna.1.2, hna.2⟩

public section

theorem lkTcFullStepEnv_core {Γc : Env} {fn : Fn} (hfn : fn ∈ lkTcCoreRecFns)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} :
    lkTcFullStepEnv Γc fn.name as bs xs m Q X ↔ lkTcCoreStepEnv Γc fn.name as bs xs m Q X :=
  envFold_head (List.mem_map_of_mem hfn)

theorem lkTcFullStepEnv_inferRem {Γc : Env} {fn : Fn} (hfn : fn ∈ lkTcInferRemFns)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} :
    lkTcFullStepEnv Γc fn.name as bs xs m Q X ↔ lkTcInferRemStepEnv Γc fn.name as bs xs m Q X := by
  have hm : fn.name ∈ lkTcInferRemFns.map Fn.name := List.mem_map_of_mem hfn
  rw [lkTcFullStepEnv, envFold_tail (fullNames_disjoint.1 _ hm), envFold_head hm]

theorem lkTcFullStepEnv_whnfRem {Γc : Env} {fn : Fn} (hfn : fn ∈ lkTcWhnfRemFns)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} :
    lkTcFullStepEnv Γc fn.name as bs xs m Q X ↔ lkTcWhnfRemStepEnv Γc fn.name as bs xs m Q X := by
  have hm : fn.name ∈ lkTcWhnfRemFns.map Fn.name := List.mem_map_of_mem hfn
  have hd := fullNames_disjoint.2.1 _ hm
  rw [lkTcFullStepEnv, envFold_tail hd.1, envFold_tail hd.2, envFold_head hm]

theorem lkTcFullStepEnv_recRem {Γc : Env} {fn : Fn} (hfn : fn ∈ lkTcRecursorRemFns)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} :
    lkTcFullStepEnv Γc fn.name as bs xs m Q X ↔
      lkTcRecursorRemStepEnv Γc fn.name as bs xs m Q X := by
  have hm : fn.name ∈ lkTcRecursorRemFns.map Fn.name := List.mem_map_of_mem hfn
  have hd := fullNames_disjoint.2.2.1 _ hm
  rw [lkTcFullStepEnv, envFold_tail hd.1, envFold_tail hd.2.1, envFold_tail hd.2.2, envFold_head hm]

theorem lkTcFullStepEnv_defEqExt {Γc : Env} {fn : Fn} (hfn : fn ∈ lkTcDefEqExtFns)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} :
    lkTcFullStepEnv Γc fn.name as bs xs m Q X ↔
      lkTcDefEqExtStepEnv Γc fn.name as bs xs m Q X := by
  have hm : fn.name ∈ lkTcDefEqExtFns.map Fn.name := List.mem_map_of_mem hfn
  have hd := fullNames_disjoint.2.2.2 _ hm
  rw [lkTcFullStepEnv, envFold_tail hd.1, envFold_tail hd.2.1, envFold_tail hd.2.2.1,
    envFold_tail hd.2.2.2, envFold_head hm]

end

private theorem stepCons {Γ S : Env} {f : Fn} {fs : List Fn}
    (hf : ∀ xs m Q X, S f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hfs : ∀ g ∈ fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ g ∈ f :: fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X :=
  fun _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)

public section

/-- Composable one-step WP theorem for all `54` functions in `lkTcCoreRecFns`. -/
theorem lkTcCoreRecFns_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcCoreRecFns, ∀ xs m Q X,
      lkTcCoreStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  let c := @stepCons Γ (lkTcCoreStepEnv Γc)
  exact c (lean__tc_ensure_sort_core_wp Γ Γc hsub) <| c (lean__tc_ensure_pi_core_wp Γ Γc hsub) <|
    c (lean__tc_ensure_sort_wp Γ Γc hsub) <| c (lean__tc_ensure_pi_wp Γ Γc hsub) <|
    c (lean__tc_ensure_type_wp Γ Γc hsub) <| c (lean__tc_is_prop_wp Γ Γc hsub) <|
    c (lean__tc_whnf_fvar_wp Γ Γc hsub) <| c (lean__tc_reduce_proj_wp Γ Γc hsub) <|
    c (lean__tc_whnf_core_wp Γ Γc hsub) <| c (lean__tc_whnf_wp Γ Γc hsub) <|
    c (lk_tc_ensure_sort_core_wp Γ Γc hsub) <| c (lk_tc_ensure_pi_core_wp Γ Γc hsub) <|
    c (lk_tc_ensure_sort_wp Γ Γc hsub) <| c (lk_tc_ensure_pi_wp Γ Γc hsub) <|
    c (lk_tc_ensure_type_wp Γ Γc hsub) <| c (lk_tc_is_prop_wp Γ Γc hsub) <|
    c (lk_tc_whnf_fvar_wp Γ Γc hsub) <| c (lk_tc_reduce_proj_wp Γ Γc hsub) <|
    c (lk_tc_whnf_core_wp Γ Γc hsub) <| c (lk_tc_whnf_wp Γ Γc hsub) <|
    c (lean__tc_infer_fvar_wp Γ Γc hsub) <| c (lean__tc_infer_lit_wp Γ Γc hsub) <|
    c (lean__tc_infer_constant_wp Γ Γc hsub) <| c (lean__tc_infer_type_core_wp Γ Γc hsub) <|
    c (lean__tc_infer_wp Γ Γc hsub) <| c (lean__tc_check_wp Γ Γc hsub) <|
    c (lk_tc_infer_fvar_wp Γ Γc hsub) <| c (lk_tc_infer_lit_wp Γ Γc hsub) <|
    c (lk_tc_infer_constant_wp Γ Γc hsub) <| c (lk_tc_infer_type_core_wp Γ Γc hsub) <|
    c (lk_tc_infer_wp Γ Γc hsub) <| c (lk_tc_check_wp Γ Γc hsub) <|
    c (lean__tc_reduce_recursor_wp Γ Γc hsub) <| c (lean__tc_quot_reduce_rec_wp Γ Γc hsub) <|
    c (lean__tc_mk_nullary_cnstr_wp Γ Γc hsub) <| c (lk_tc_reduce_recursor_wp Γ Γc hsub) <|
    c (lk_tc_quot_reduce_rec_wp Γ Γc hsub) <| c (lk_tc_mk_nullary_cnstr_wp Γ Γc hsub) <|
    c (lean__tc_is_def_eq_args_wp Γ Γc hsub) <| c (lean__tc_is_def_eq_proof_irrel_wp Γ Γc hsub) <|
    c (lean__tc_is_def_eq_offset_wp Γ Γc hsub) <| c (lean__tc_is_def_eq_unit_like_wp Γ Γc hsub) <|
    c (lean__tc_try_unfold_proj_app_wp Γ Γc hsub) <|
    c (lean__tc_try_string_lit_expansion_core_wp Γ Γc hsub) <|
    c (lean__tc_quick_is_def_eq_wp Γ Γc hsub) <| c (lean__tc_is_def_eq_wp Γ Γc hsub) <|
    c (lk_tc_is_def_eq_args_wp Γ Γc hsub) <| c (lk_tc_is_def_eq_proof_irrel_wp Γ Γc hsub) <|
    c (lk_tc_is_def_eq_offset_wp Γ Γc hsub) <| c (lk_tc_is_def_eq_unit_like_wp Γ Γc hsub) <|
    c (lk_tc_try_unfold_proj_app_wp Γ Γc hsub) <|
    c (lk_tc_try_string_lit_expansion_core_wp Γ Γc hsub) <|
    c (lk_tc_quick_is_def_eq_wp Γ Γc hsub) <|
    c (lk_tc_is_def_eq_wp Γ Γc hsub) fun _ h => by cases h

/-- Unified one-step FrameCalc WP theorem for ALL `102/102` TypeChecker engine functions! -/
theorem lkTcFullRecMod_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
      lkTcFullStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  intro fn hfn xs m Q X hspec
  dsimp only [lkTcFullRecMod, lkTcFullRecFns] at hfn
  simp only [List.mem_append] at hfn
  rcases hfn with (((h1 | h2) | h3) | h4) | h5
  · exact lkTcCoreRecFns_step_wp Γ Γc hsub fn h1 xs m Q X
      ((lkTcFullStepEnv_core h1).mp hspec)
  · exact lkTcInferRem_step_wp Γ Γc hsub fn h2 xs m Q X
      ((lkTcFullStepEnv_inferRem h2).mp hspec)
  · exact lkTcWhnfRem_step_wp Γ Γc hsub fn h3 xs m Q X
      ((lkTcFullStepEnv_whnfRem h3).mp hspec)
  · exact lkTcRecursorRem_step_wp Γ Γc hsub fn h4 xs m Q X
      ((lkTcFullStepEnv_recRem h4).mp hspec)
  · exact lkTcDefEqExtFns_step_wp Γ Γc hsub fn h5 xs m Q X
      ((lkTcFullStepEnv_defEqExt h5).mp hspec)

/-! ## 3. Closed `102`-Function Cyclic `LinkRec.ModuleRecOk` & `Env.sound_rec` -/

/-- Structural pair `(cur_k, below_k)` defining cumulative call-depth specs over `lkTcFullRecMod`:
at `k + 1`, any cyclic callee may be invoked at ANY strictly smaller `j < k + 1` (automatically
monotone without per-spec monotonicity proofs). -/
@[expose] def lkTcFullRecEnvAux (Γext : Env) : Nat → Env × Env
  | 0 => (fun _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ => False)
  | k + 1 =>
    let (cur, below) := lkTcFullRecEnvAux Γext k
    let below' : Env := fun f as bs xs m Q X =>
      cur f as bs xs m Q X ∨ below f as bs xs m Q X
    let Γprev : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcFullRecMod.fns.map Fn.sig ∧ below' f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcFullRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    (lkTcFullStepEnv Γprev, below')

/-- Measure/call-depth-indexed mutually recursive specification family for `lkTcFullRecMod`
over lower-layer external environment `Γext`. -/
@[expose] def lkTcFullRecEnv (Γext : Env) (k : Nat) : Env :=
  (lkTcFullRecEnvAux Γext k).1

/-- Cumulative union of `lkTcFullRecEnv Γext j` over all `j < k`. -/
@[expose] def lkTcFullRecBelow (Γext : Env) (k : Nat) : Env :=
  (lkTcFullRecEnvAux Γext k).2

/-- One-step callee environment available to `lkTcFullStepEnv` at depth `k + 1`. -/
@[expose] def lkTcFullStepPrev (Γext : Env) (k : Nat) : Env := fun f as bs xs m Q X =>
  ((f, as, bs) ∈ lkTcFullRecMod.fns.map Fn.sig ∧
    lkTcFullRecBelow Γext (k + 1) f as bs xs m Q X) ∨
  ((f, as, bs) ∈ lkTcFullRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)

theorem lkTcFullRecEnv_succ_eq (Γext : Env) (k : Nat) :
    lkTcFullRecEnv Γext (k + 1) = lkTcFullStepEnv (lkTcFullStepPrev Γext k) := rfl

theorem lkTcFullRecBelow_iff (Γext : Env) :
    ∀ k f as bs xs m Q X,
      lkTcFullRecBelow Γext k f as bs xs m Q X ↔
      ∃ j, j < k ∧ lkTcFullRecEnv Γext j f as bs xs m Q X
  | 0, _, _, _, _, _, _, _ =>
      ⟨fun h => False.elim h, fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, f, as, bs, xs, m, Q, X => by
      change (lkTcFullRecEnv Γext k f as bs xs m Q X ∨
        lkTcFullRecBelow Γext k f as bs xs m Q X) ↔ _
      rw [lkTcFullRecBelow_iff Γext k]
      constructor
      · rintro (hk | ⟨j, hjk, hj⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
      · rintro ⟨j, hjk, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · exact Or.inr ⟨j, hlt, hj⟩
        · exact Or.inl hj

theorem lkTcFullStepPrev_fn {Γext : Env} {k j : Nat} (hj : j ≤ k) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost}
    (h : lkTcFullRecEnv Γext j fn.name fn.as fn.rs xs m Q X) :
    lkTcFullStepPrev Γext k fn.name fn.as fn.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hfn,
    (lkTcFullRecBelow_iff Γext (k + 1) _ _ _ _ _ _ _).mpr ⟨j, Nat.lt_succ_of_le hj, h⟩⟩

theorem lkTcFullStepPrev_ext {Γext : Env} {k : Nat} {ex : Extern}
    (hex : ex ∈ lkTcFullRecMod.externs) {xs : Tup Val ex.as} {m : Mem 64}
    {Q : Post ex.rs} {X : XPost}
    (h : Γext ex.name ex.as ex.rs xs m Q X) :
    lkTcFullStepPrev Γext k ex.name ex.as ex.rs xs m Q X :=
  Or.inr ⟨List.mem_map_of_mem hex, h⟩

theorem lkTcFullRecMod_mem_core {fn : Fn} (h : fn ∈ lkTcCoreRecFns) :
    fn ∈ lkTcFullRecMod.fns := by
  simp only [lkTcFullRecMod, lkTcFullRecFns, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem lkTcFullRecMod_mem_inferRem {fn : Fn} (h : fn ∈ lkTcInferRemFns) :
    fn ∈ lkTcFullRecMod.fns := by
  simp only [lkTcFullRecMod, lkTcFullRecFns, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

theorem lkTcFullRecMod_mem_whnfRem {fn : Fn} (h : fn ∈ lkTcWhnfRemFns) :
    fn ∈ lkTcFullRecMod.fns := by
  simp only [lkTcFullRecMod, lkTcFullRecFns, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))

theorem lkTcFullRecMod_mem_recRem {fn : Fn} (h : fn ∈ lkTcRecursorRemFns) :
    fn ∈ lkTcFullRecMod.fns := by
  simp only [lkTcFullRecMod, lkTcFullRecFns, List.mem_append]; exact Or.inl (Or.inr h)

theorem lkTcFullRecMod_mem_defEqExt {fn : Fn} (h : fn ∈ lkTcDefEqExtFns) :
    fn ∈ lkTcFullRecMod.fns := by
  simp only [lkTcFullRecMod, lkTcFullRecFns, List.mem_append]; exact Or.inr h

theorem lkTcFullRecEnv_core_intro {Γext : Env} {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcCoreRecFns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcCoreStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X) :
    lkTcFullRecEnv Γext (k + 1) fn.name fn.as fn.rs xs m Q X :=
  (lkTcFullStepEnv_core hfn).mpr h

theorem lkTcFullRecEnv_inferRem_intro {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcInferRemFns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcInferRemStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X) :
    lkTcFullRecEnv Γext (k + 1) fn.name fn.as fn.rs xs m Q X :=
  (lkTcFullStepEnv_inferRem hfn).mpr h

theorem lkTcFullRecEnv_whnfRem_intro {Γext : Env} {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcWhnfRemFns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcWhnfRemStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X) :
    lkTcFullRecEnv Γext (k + 1) fn.name fn.as fn.rs xs m Q X :=
  (lkTcFullStepEnv_whnfRem hfn).mpr h

theorem lkTcFullRecEnv_recRem_intro {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcRecursorRemFns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcRecursorRemStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X) :
    lkTcFullRecEnv Γext (k + 1) fn.name fn.as fn.rs xs m Q X :=
  (lkTcFullStepEnv_recRem hfn).mpr h

theorem lkTcFullRecEnv_defEqExt_intro {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcDefEqExtFns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : lkTcDefEqExtStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X) :
    lkTcFullRecEnv Γext (k + 1) fn.name fn.as fn.rs xs m Q X :=
  (lkTcFullStepEnv_defEqExt hfn).mpr h

theorem cCall_fullRec_fn {Γext : Env} {k j : Nat} (hj : j ≤ k) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {cont : Post fn.rs}
    (h : lkTcFullRecEnv Γext j fn.name fn.as fn.rs xs m cont (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs cont m :=
  cCall_intro (lkTcFullStepPrev_fn hj hfn h)

theorem cCall_fullRec_ext {Γext : Env} {k : Nat} {ex : Extern}
    (hex : ex ∈ lkTcFullRecMod.externs) {xs : Tup Val ex.as} {m : Mem 64} {cont : Post ex.rs}
    (h : Γext ex.name ex.as ex.rs xs m cont (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext k) ex.name ex.as ex.rs xs cont m :=
  cCall_intro (lkTcFullStepPrev_ext hex h)

theorem lkTcFullRec_ofModuleRec_fn {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost}
    (h : lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q X) :
    Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hfn, k, h⟩

theorem lkTcFullRec_ofModuleRec_ext {Γext : Env} {ex : Extern}
    (hex : ex ∈ lkTcFullRecMod.externs) {xs : Tup Val ex.as} {m : Mem 64}
    {Q : Post ex.rs} {X : XPost}
    (h : Γext ex.name ex.as ex.rs xs m Q X) :
    Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext ex.name ex.as ex.rs xs m Q X :=
  Or.inr ⟨List.mem_map_of_mem hex, h⟩

/-- **Unified `102/102` Cyclic `LinkRec.ModuleRecOk` Certificate (`<= std3`, `0` `sorry`)!** -/
theorem lkTcFullRecMod_moduleRecOk (Γext : Env) :
    ModuleRecOk (lkTcFullRecEnv Γext) Γext lkTcFullRecMod := by
  refine moduleRecOk_of_step lkTcFullRecMod_checkCyclic lkTcFullRecMod_fns_wf ?_
  intro k fn hfn Γ hrec hext xs m Q X hspec
  cases k with
  | zero => exact hspec.elim
  | succ k =>
    have hs : EnvSub (lkTcFullStepPrev Γext k) Γ := by
      rintro f as bs xs' m' Q' X' (⟨hsig, hbel⟩ | ⟨hsig, hge⟩)
      · obtain ⟨g, hgmem, hgeq⟩ := List.mem_map.mp hsig
        cases hgeq
        obtain ⟨j, hjk, hj⟩ := (lkTcFullRecBelow_iff Γext (k + 1) _ _ _ _ _ _ _).mp hbel
        exact hrec g hgmem j hjk xs' m' Q' X' hj
      · obtain ⟨ex, hexm, heeq⟩ := List.mem_map.mp hsig
        cases heeq
        exact hext ex hexm xs' m' Q' X' hge
    exact lkTcFullRecMod_step_wp Γ (lkTcFullStepPrev Γext k) hs fn hfn xs m Q X hspec

/-- Closed `Env.ofModuleRec` soundness for ALL `102/102` cyclic TypeChecker functions! -/
theorem lkTcFullRecMod_sound_rec (Γext : Env) :
    ∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) fn.body xs m Q X :=
  Env.sound_rec (lkTcFullRecMod_moduleRecOk Γext)

/-- Strong-induction unfolding soundness (`Env.unfoldRecAt`) for ALL `102/102` functions! -/
theorem lkTcFullRecMod_sound_rec_unfold (Γext : Env) :
    ∀ (k : Nat) (fn : Fn), fn ∈ lkTcFullRecMod.fns → ∀ xs m Q X,
      lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q X →
      Env.unfoldRecAt lkTcFullRecMod Γext k fn.name fn.as fn.rs xs m Q X :=
  Env.sound_rec_unfold (lkTcFullRecMod_moduleRecOk Γext)

/-- Measure-`k` direct `Func.wp` corollary inside `Env.ofModuleRec lkTcFullRecMod`. -/
theorem lkTcFullRecMod_sound_rec_at (Γext : Env) (k : Nat) (fn : Fn)
    (hfn : fn ∈ lkTcFullRecMod.fns) (xs : Tup Val fn.as) (m : Mem 64)
    (Q : Post fn.rs) (X : XPost)
    (h : lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) fn.body xs m Q X :=
  Env.sound_rec_at (lkTcFullRecMod_moduleRecOk Γext) k fn hfn xs m Q X h

/-! ## 4. Direct Live Mode-V `LiveAccelWp` (`336`-Fn `ModuleOkRoInd`) Composition (`438` Fns!) -/

theorem lkTcFullRecMod_disjoint_liveMod_bool :
    (lkTcFullRecMod.fns.all fun f =>
      !(lkTcStateLiveCertMod.fns.map Fn.name).contains f.name) = true := by
  t_kernel_rfl

theorem lkTcFullRecMod_disjoint_liveMod :
    ∀ fn ∈ lkTcFullRecMod.fns, fn.name ∉ lkTcStateLiveCertMod.fns.map Fn.name := by
  intro fn hfn hmem
  have hall := List.all_eq_true.mp lkTcFullRecMod_disjoint_liveMod_bool fn hfn
  simp only [Bool.not_eq_true'] at hall
  have hcont : (lkTcStateLiveCertMod.fns.map Fn.name).contains fn.name = true :=
    List.contains_iff_mem.mpr hmem
  rw [hcont] at hall
  cases hall

theorem lkTcStateLiveCertMod_disjoint_fullRecMod :
    ∀ fn ∈ lkTcStateLiveCertMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name := by
  intro fn hfn hmem
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
  exact lkTcFullRecMod_disjoint_liveMod g hg (hgnm ▸ List.mem_map_of_mem hfn)

/-- External environment for `lkTcFullRecMod` plugging in the certified `336`-function LIVE
`LiveAccelWp.lkTcStateLiveCertEnv Ψ` (including compiled LIVE `lk_tc_accel_dispatch.body`,
covering `73/115` externs!) while delegating the remaining `42` lower-layer acyclic externs
to `Γrem`. -/
@[expose] def lkTcFullLiveExtEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  Env.override (lkTcStateLiveCertMod.fns.map Fn.name) (lkTcStateLiveCertEnv Ψ) Γrem

/-- Unified `438`-function environment combining ALL `102` cyclic `lkTcFullRecMod` functions
and ALL `336` acyclic `lkTcStateLiveCertMod` functions (including compiled LIVE
`lk_tc_accel_dispatch.body`) over `Γrem`. -/
@[expose] def lkTcFullWithLiveEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  Env.override (lkTcFullRecMod.fns.map Fn.name)
    (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem))
      (lkTcFullLiveExtEnv Ψ Γrem))
    (lkTcFullLiveExtEnv Ψ Γrem)

theorem lkTcFullLiveExtEnv_has_live_accel (Ψ : CodeSpecEnv) (Γrem : Env) :
    (lkTcFullLiveExtEnv Ψ Γrem).Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) := by
  have hmem : "lk_tc_accel_dispatch" ∈ lkTcStateLiveCertMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_accel_dispatch, lk_tc_accel_dispatch_in_liveMod, rfl⟩
  have hHas : (lkTcStateLiveCertEnv Ψ).Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) :=
    Env.Sat.has_of_noExit_false (lkTcStateLiveCertEnv_sat Ψ)
      (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
  exact hHas.override_new hmem

theorem lkTcFullRec_envSub_withLive (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem))
        (lkTcFullLiveExtEnv Ψ Γrem))
      (lkTcFullWithLiveEnv Ψ Γrem) := by
  rintro f as bs xs m Q X (⟨hsig, k, hk⟩ | ⟨hsig, hge⟩)
  · obtain ⟨fn, hfn, hfeq⟩ := List.mem_map.mp hsig
    cases hfeq
    exact (Env.override_pos (List.mem_map_of_mem hfn)).mpr (Or.inl ⟨hsig, k, hk⟩)
  · obtain ⟨ex, hex, heeq⟩ := List.mem_map.mp hsig
    cases heeq
    exact (Env.override_neg (lkTcFullRecExterns_no_internal ex hex)).mpr hge

theorem lkTcStateLive_envSub_withLive (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub (lkTcStateLiveCertEnv Ψ) (lkTcFullWithLiveEnv Ψ Γrem) := by
  intro f as bs xs m Q X h
  have hmem : f ∈ lkTcStateLiveCertMod.fns.map Fn.name := by
    have hnames : (lkTcStateLiveCertSpecs Ψ).map SpecEntry.name =
        lkTcStateLiveCertMod.fns.map Fn.name := by
      have hs := congrArg (List.map Prod.fst) (lkTcStateLiveCertSpecs_sigs Ψ)
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
    rw [← hnames]
    have haux : ∀ {tbl : List SpecEntry},
        Env.ofTable tbl f as bs xs m Q X → f ∈ tbl.map SpecEntry.name := by
      intro tbl; induction tbl with
      | nil => intro hf; exact False.elim hf
      | cons e es ih =>
        intro ho
        rcases ho with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hr⟩
        · exact List.mem_cons.mpr (Or.inl heq.symm)
        · exact List.mem_cons.mpr (Or.inr (ih hr))
    exact haux h
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hmem
  rw [lkTcFullWithLiveEnv, Env.override_neg (lkTcStateLiveCertMod_disjoint_fullRecMod fn hfn)]
  exact (Env.override_pos hmem).mpr h

/-- **Unified `438`-Function (`102` Cyclic TypeChecker + `336` Live-Accel/State/Env/Core/Runtime)
`Func.wpRoInd` Soundness Theorem (`<= std3`, `0` `sorry`, `0` ISA imports)!**
Under the single shared environment `lkTcFullWithLiveEnv Ψ Γrem`:
1. Every function `fn ∈ lkTcFullRecMod.fns` (`102` cyclic TypeChecker engine functions) satisfies
   `Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body`, directly invoking compiled LIVE
   `lk_tc_accel_dispatch.body` (NOT a noop stub!) at `whnf` entry!
2. Every function `fn ∈ lkTcStateLiveCertMod.fns` (`336` acyclic functions including compiled LIVE
   `lk_tc_accel_dispatch.body`, `lk_cpp0_try_reduce_accel_gated.body`, `lk_cpp0_try_reduce_accel`)
   satisfies `Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body`! -/
theorem lkTcFullWithLive_wpRoInd_ok (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    (∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem))
        (lkTcFullLiveExtEnv Ψ Γrem) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X) ∧
    (∀ fn ∈ lkTcStateLiveCertMod.fns, ∀ xs m Q X,
      lkTcStateLiveCertEnv Ψ fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X) := by
  have hce : ro.CodeExtends ro :=
    { toExtends := { addr_mono := fun _ _ h => h, mem_mono := fun _ _ h => h }
      codeAddr_mono := fun _ _ h => h }
  refine ⟨fun fn hfn xs m Q X hspec => ?_, fun fn hfn xs m Q X hspec => ?_⟩
  · have hwp := lkTcFullRecMod_sound_rec (lkTcFullLiveExtEnv Ψ Γrem) fn hfn xs m Q X hspec
    exact func_wp_to_wpRoInd
      (wp_env_mono (lkTcFullRec_envSub_withLive Ψ Γrem) _ m hwp)
  · have hro := (lkTcStateLiveCertMod_wpRoInd_ok ro Ψ fn hfn).2 xs m Q X hspec
    exact wpRoInd_conseq hce (lkTcStateLive_envSub_withLive Ψ Γrem)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hro

/-- Direct corollary certifying compiled LIVE `lk_tc_accel_dispatch.body` inside the unified
`438`-function environment `lkTcFullWithLiveEnv Ψ Γrem`. -/
theorem lkTcFullWithLive_accel_dispatch_cert (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    ∀ xs m Q X, lkTcAccelDispatchSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_accel_dispatch.body xs m Q X := by
  intro xs m Q X hspec
  have hHas : (lkTcStateLiveCertEnv Ψ).Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) :=
    Env.Sat.has_of_noExit_false (lkTcStateLiveCertEnv_sat Ψ)
      (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
  exact (lkTcFullWithLive_wpRoInd_ok ro Ψ Γrem).2 lk_tc_accel_dispatch
    lk_tc_accel_dispatch_in_liveMod xs m Q X (hHas xs m Q X hspec)

/-! ## 5. Master Unified `102 + 336 = 438`-Fn Certificate `LkTcFullRecCert` & `#assert_std3` -/

/-- Closed architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) master
certificate for the unified `102/102` cyclic TypeChecker module composed with LIVE `336`-fn
`LiveAccelWp.lkTcStateLiveCertMod`. -/
structure LkTcFullRecCert : Prop where
  cyclic_check : checkCyclic lkTcFullRecMod = true
  fn_count : lkTcFullRecMod.fns.length = 102
  extern_count : lkTcFullRecMod.externs.length = 115
  no_internal_externs : ∀ ex ∈ lkTcFullRecMod.externs, ex.name ∉ lkTcFullRecMod.fns.map Fn.name
  all_fns_wf : ∀ fn ∈ lkTcFullRecMod.fns, fn.Wf
  covers_engine :
    ((lkTcRecursor_fns ++ lkTcWhnf_fns ++ lkTcInfer_fns ++ lkTcDefEq_fns).all
      (fun f => (lkTcFullRecFns.map Fn.name).contains f.name)) = true
  module_rec_ok : ∀ Γext, ModuleRecOk (lkTcFullRecEnv Γext) Γext lkTcFullRecMod
  sound_rec : ∀ Γext fn, fn ∈ lkTcFullRecMod.fns → ∀ xs m Q X,
    Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X →
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) fn.body xs m Q X
  sound_rec_unfold : ∀ Γext k fn, fn ∈ lkTcFullRecMod.fns → ∀ xs m Q X,
    lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q X →
    Env.unfoldRecAt lkTcFullRecMod Γext k fn.name fn.as fn.rs xs m Q X
  live_module_ok_ro_ind :
    ∀ Ψ, ModuleOkRoInd (fun ro => lkTcStateLiveCertEnv (Ψ ro)) Ψ lkTcStateLiveCertMod
  unified_438_wp_ro_ind : ∀ ro Ψ Γrem,
    (∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem))
        (lkTcFullLiveExtEnv Ψ Γrem) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X) ∧
    (∀ fn ∈ lkTcStateLiveCertMod.fns, ∀ xs m Q X,
      lkTcStateLiveCertEnv Ψ fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X)

theorem lkTcFullRecCert : LkTcFullRecCert where
  cyclic_check := lkTcFullRecMod_checkCyclic
  fn_count := lkTcFullRecFns_length
  extern_count := lkTcFullRecExterns_length
  no_internal_externs := lkTcFullRecExterns_no_internal
  all_fns_wf := lkTcFullRecMod_fns_wf
  covers_engine := lkTcFullRecFns_covers_engine_names.1
  module_rec_ok := lkTcFullRecMod_moduleRecOk
  sound_rec := lkTcFullRecMod_sound_rec
  sound_rec_unfold := lkTcFullRecMod_sound_rec_unfold
  live_module_ok_ro_ind := lkTcStateLiveCertMod_moduleOkRoInd
  unified_438_wp_ro_ind := lkTcFullWithLive_wpRoInd_ok

end

private theorem lkTcFullRec_std3_bundle : True := by
  let _ := @lkTcFullRecFns_length
  let _ := @lkTcFullRecExterns_length
  let _ := @lkTcFullRecMod_checkCyclic
  let _ := @lkTcFullRecMod_namesNodup
  let _ := @lkTcFullRecExterns_no_internal
  let _ := @lkTcFullRecMod_fns_wf
  let _ := @lkTcFullRecFns_covers_engine_names
  let _ := @lkTcFullStepEnv_core
  let _ := @lkTcFullStepEnv_inferRem
  let _ := @lkTcFullStepEnv_whnfRem
  let _ := @lkTcFullStepEnv_recRem
  let _ := @lkTcFullStepEnv_defEqExt
  let _ := @lkTcCoreRecFns_step_wp
  let _ := @lkTcFullRecMod_step_wp
  let _ := @lkTcFullRecMod_moduleRecOk
  let _ := @lkTcFullRecMod_sound_rec
  let _ := @lkTcFullRecMod_sound_rec_unfold
  let _ := @lkTcFullRecMod_sound_rec_at
  let _ := @lkTcFullWithLive_wpRoInd_ok
  let _ := @lkTcFullWithLive_accel_dispatch_cert
  let _ := @lkTcFullRecCert
  trivial

#assert_std3 lkTcFullRec_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
