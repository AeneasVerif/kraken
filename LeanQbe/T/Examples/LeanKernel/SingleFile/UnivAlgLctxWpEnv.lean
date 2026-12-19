/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Closed Zero-Mock LocalCtx Compiled Environment (`SingleFile/UnivAlgLctxWpEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) closed zero-mock compiled environment
`sfAlgLctxCompiledEnv Ψ` extending `sfUnifiedCompiledEnv Ψ` via `envOr` (ZERO `Env.override`!):

- Adds all `20` real compiled LocalCtx/Core C0 WPs (covering ALL 5 Wave-E3 targets:
  `lk_lctx_mk_cdecl_fresh`, `lk_lctx_mk_ldecl_fresh`, `lk_lctx_validate_fvars`, `lk_lctx_mk_pi`,
  `lk_lctx_mk_lambda`, plus `lk_lctx_mk_binding`, `lk_ngen_next`, `lk_ldecl_mk_{cdecl,ldecl}`,
  `lk_lctx_mk_{cdecl,ldecl}`, stealing Core ctors, and fast-path Core expr transformers).
- Verifies every function in `sfAlgLctxExtraFns` belongs to BOTH `lkSfRtLiveMod.fns` and
  `lkSfFullMod.fns` via `t_kernel_rfl`.
- Proves `sfAlgLctxCompiledEnv_sound`: every call accepted by `sfAlgLctxCompiledEnv Ψ` is
  implemented by a real compiled `f ∈ sfAlgLctxCompiledMod.fns` (`0` mocks, `0` externs, `0` exits).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpEnv leaked arch imports: {arch.toList}"

/-! ## 0. Private Table & Membership Helpers -/

private theorem mem_coreFullMod_to_sfRtCore_e {f : Fn} (h : f ∈ lkCoreFullMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ h))))))))))))

private theorem mem_sfFull_of_rtLive_e {f : Fn} (h : f ∈ lkSfRtLiveMod.fns) :
    f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLiveMod] at h ⊢
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem func_wp_to_wpRoInd_e {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_e {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sat_append_split_e {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_e {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_e" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkUnivRtCoreSpecs_nodup_e : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfLowerExtraSpecs_nodup_e (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

public section

/-! ## 1. Closed Zero-Mock LocalCtx+Unified Compiled Environment (`sfAlgLctxCompiledEnv Ψ`) -/

/-- All 20 real compiled LocalCtx & Core C0/C++0 functions added on top of `sfUnifiedCompiledEnv Ψ`
(covering ALL 5 Wave-E3 targets + their exact-RC stealing helpers & fast-path Core callees; EVERY
function is verified to belong to BOTH `lkSfRtLiveMod.fns` and `lkSfFullMod.fns`!). -/
@[expose] def sfAlgLctxExtraFns : List Fn :=
  [ lk_name_mk_num, lk_expr_mk_fvar, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let
  , lk_ngen_next, lk_ldecl_mk_cdecl, lk_ldecl_mk_ldecl, lk_lctx_mk_cdecl, lk_lctx_mk_ldecl
  , lk_lctx_mk_cdecl_fresh, lk_lctx_mk_ldecl_fresh, lk_lctx_validate_fvars
  , lk_expr_abstract, lk_expr_has_loose_bvar, lk_expr_shift_loose_bvars_core
  , lk_expr_lower_loose_bvars, lk_lctx_mk_binding, lk_lctx_mk_pi, lk_lctx_mk_lambda ]

/-- Every function in `sfAlgLctxExtraFns` is literally a member of `lkSfRtLiveMod.fns`! -/
theorem sfAlgLctxExtraFns_mem_rtLiveMod :
    ∀ f ∈ sfAlgLctxExtraFns, f ∈ lkSfRtLiveMod.fns := by
  have hTgt : ∀ {f : Fn}, f ∈ sfAlgLctxTargetFns → f ∈ lkSfRtLiveMod.fns :=
    fun h => sfAlgLctxTargetFns_mem_rtLiveMod _ h
  have hCore : ∀ {f : Fn}, f ∈ lkCoreFullMod.fns → lkSfRtLiveNames.contains f.name = true →
      f ∈ lkSfRtLiveMod.fns := fun hm hl =>
    List.mem_filter.mpr ⟨mem_coreFullMod_to_sfRtCore_e hm, hl⟩
  intro f hf
  dsimp only [sfAlgLctxExtraFns] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · refine hCore ?_ (by t_kernel_rfl)
    dsimp only [lkCoreFullMod, lkAbstract_fns]
    exact List.mem_append_right _ (by mem_spec_e lkAbstractCore_fns)
  · refine hCore ?_ (by t_kernel_rfl)
    dsimp only [lkCoreFullMod, lkInstantiate_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (by mem_spec_e lkLiftLowerCore_fns)))
  · refine hCore ?_ (by t_kernel_rfl)
    dsimp only [lkCoreFullMod, lkInstantiate_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (by mem_spec_e lkLiftLowerCore_fns)))
  · refine hCore ?_ (by t_kernel_rfl)
    dsimp only [lkCoreFullMod, lkInstantiate_fns]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (by mem_spec_e lkLiftLowerCore_fns)))
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)
  · exact hTgt (by mem_spec_e sfAlgLctxTargetFns)

/-- Every function in `sfAlgLctxExtraFns` is literally a member of `lkSfFullMod.fns`! -/
theorem sfAlgLctxExtraFns_mem_fullMod :
    ∀ f ∈ sfAlgLctxExtraFns, f ∈ lkSfFullMod.fns :=
  fun f hf => mem_sfFull_of_rtLive_e (sfAlgLctxExtraFns_mem_rtLiveMod f hf)

/-- Exact zero-mock specification table for all 20 functions in `sfAlgLctxExtraFns`. -/
@[expose] def sfAlgLctxExtraSpecs : List SpecEntry :=
  [ ⟨"lk_name_mk_num", [i64, i64, i64], [i64], lkNameMkNumExtSpec, false⟩
  , ⟨"lk_expr_mk_fvar", [i64, i64], [i64], lkExprMkFVarExtSpec, false⟩
  , ⟨"lk_expr_mk_lam", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderExtSpec 6 29#32, false⟩
  , ⟨"lk_expr_mk_forall", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderExtSpec 7 31#32, false⟩
  , ⟨"lk_expr_mk_let", [i64, i64, i64, i64, i64, i32], [i64], lkExprMkLetExtSpec, false⟩
  , ⟨"lk_ngen_next", [i64, i64], [i64], lkNgenNextExtSpec, false⟩
  , ⟨"lk_ldecl_mk_cdecl", [i64, i64, i64, i64, i64, i32], [i64], lkLdeclMkCdeclExtSpec, false⟩
  , ⟨"lk_ldecl_mk_ldecl", [i64, i64, i64, i64, i64, i64], [i64], lkLdeclMkLdeclExtSpec, false⟩
  , ⟨"lk_lctx_mk_cdecl", [i64, i64, i64, i64, i64, i32], [i64], lkLctxMkCdeclExtSpec, false⟩
  , ⟨"lk_lctx_mk_ldecl", [i64, i64, i64, i64, i64, i64], [i64], lkLctxMkLdeclExtSpec, false⟩
  , ⟨"lk_lctx_mk_cdecl_fresh", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkCdeclFreshExtSpec, false⟩
  , ⟨"lk_lctx_mk_ldecl_fresh", [i64, i64, i64, i64, i64, i64], [i64],
      lkLctxMkLdeclFreshExtSpec, false⟩
  , ⟨"lk_lctx_validate_fvars", [i64, i64, i64], [i32], lkLctxValidateFvarsSpec, false⟩
  , ⟨"lk_expr_abstract", [i64, i64, i64, i64, i64], [i64], lkExprAbstractFastSpec, false⟩
  , ⟨"lk_expr_has_loose_bvar", [i64, i64, i64], [i32], lkExprHasLooseBVarFastSpec, false⟩
  , ⟨"lk_expr_shift_loose_bvars_core", [i64, i64, i64, i64, i32], [i64],
      lkExprShiftLooseBVarsCoreFastSpec, false⟩
  , ⟨"lk_expr_lower_loose_bvars", [i64, i64, i64, i64], [i64],
      lkExprLowerLooseBVarsFastSpec, false⟩
  , ⟨"lk_lctx_mk_binding", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec, false⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec, false⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec, false⟩ ]

/-- Closed backing compiled module (`0` externs, `0` exits) for `sfAlgLctxCompiledEnv Ψ`. -/
@[expose] def sfAlgLctxCompiledMod : LeanQbe.T.Module :=
  { fns := sfLowerCompiledMod.fns ++ sfAlgLctxExtraFns
    externs := []
    exits := [] }

/-- **Closed Zero-Mock Compiled Environment (`sfAlgLctxCompiledEnv Ψ`):**
extends `sfUnifiedCompiledEnv Ψ` via `envOr` (ZERO `Env.override` shadowing, ZERO mocks!)
with all 20 real compiled LocalCtx/Core C0 WPs! -/
abbrev sfAlgLctxCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfUnifiedCompiledEnv Ψ) (Env.ofTable sfAlgLctxExtraSpecs)

end

/-! ## 2. Private Table Soundness Proof -/

private theorem sfAlgLctxExtraSpecs_nodup :
    (sfAlgLctxExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgLctxExtraSpecs.map SpecEntry.name =
      [ "lk_name_mk_num", "lk_expr_mk_fvar", "lk_expr_mk_lam", "lk_expr_mk_forall"
      , "lk_expr_mk_let", "lk_ngen_next", "lk_ldecl_mk_cdecl", "lk_ldecl_mk_ldecl"
      , "lk_lctx_mk_cdecl", "lk_lctx_mk_ldecl", "lk_lctx_mk_cdecl_fresh"
      , "lk_lctx_mk_ldecl_fresh", "lk_lctx_validate_fvars", "lk_expr_abstract"
      , "lk_expr_has_loose_bvar", "lk_expr_shift_loose_bvars_core"
      , "lk_expr_lower_loose_bvars", "lk_lctx_mk_binding", "lk_lctx_mk_pi"
      , "lk_lctx_mk_lambda" ] := rfl
  rw [hEq]; decide

private theorem sfAlgLctxExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAlgLctxCompiledEnv Ψ) Ψ sfAlgLctxExtraFns sfAlgLctxExtraSpecs := by
  let Γ := sfAlgLctxCompiledEnv Ψ
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgLctxExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_e
  obtain ⟨hsatFull, _⟩ := sat_append_split_e hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_e hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_e hF0
  obtain ⟨hF2, _⟩ := sat_append_split_e hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_e hF2
  obtain ⟨hC0, _⟩ := sat_append_split_e hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_e hC0
  obtain ⟨hC2, hsatNmLv⟩ := sat_append_split_e hC1
  obtain ⟨_, hsatObj⟩ := sat_append_split_e hC2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_e Ψ)
  have hSatExA : (Env.ofTable sfAlgLctxExtraSpecs).Sat sfAlgLctxExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLctxExtraSpecs_nodup
  -- Core/Runtime callees
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hBox : Γ.Has "lk_box" lkBoxSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    hLCore (has_of_sat_mem_e hsatObj (by mem_spec_e lkCoreLeanObjSpecs))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    hLCore (has_of_sat_mem_e hsatNmLv (by mem_spec_e lkCoreNameLevelSpecs))
  have hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec :=
    hLCore (has_of_sat_mem_e hsatNmLv (by mem_spec_e lkCoreNameLevelSpecs))
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    hLCore (has_of_sat_mem_e hsatNmLv (by mem_spec_e lkCoreNameLevelSpecs))
  have hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec :=
    hLCore (has_of_sat_mem_e hsatNmLv (by mem_spec_e lkCoreNameLevelSpecs))
  have hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    hLCore (has_of_sat_mem_e hsatExpr (by mem_spec_e lkCoreExprReplaceSpecs))
  have hHFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    hLCore (has_of_sat_mem_e hsatExpr (by mem_spec_e lkCoreExprReplaceSpecs))
  have hHEM : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec :=
    hLCore (has_of_sat_mem_e hsatExpr (by mem_spec_e lkCoreExprReplaceSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (has_of_sat_mem_e hsatExpr (by mem_spec_e lkCoreExprReplaceSpecs))
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_e hSatExLow (by mem_spec_e sfLowerExtraSpecs))
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExLow (has_of_sat_mem_e hSatExLow (by mem_spec_e sfLowerExtraSpecs))
  have hFindFv : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec :=
    hLExLow (has_of_sat_mem_e hSatExLow (by mem_spec_e sfLowerExtraSpecs))
  -- Self-table LocalCtx/Core callees
  have hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hMkFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hLdeclC : Γ.Has "lk_ldecl_mk_cdecl" lkLdeclMkCdeclExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hLdeclL : Γ.Has "lk_ldecl_mk_ldecl" lkLdeclMkLdeclExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hLctxC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hLctxL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclExtSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hVal : Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractFastSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarFastSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hShift : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreFastSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hLow : Γ.Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsFastSpec :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  have hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec lkExprAbstractFastSpec
      lkExprHasLooseBVarFastSpec lkExprLowerLooseBVarsFastSpec) :=
    hLExA (has_of_sat_mem_e hSatExA (by mem_spec_e sfAlgLctxExtraSpecs))
  refine
    ⟨⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_name_mk_num_ext_wp Γ hNH hNumH
        hMix hAlloc hDec hSet hSetU64 xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_mk_fvar_ext_wp Γ hDec hAlloc
        hSet hSetU64 hMix hNH hMkData xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_mk_lam_ext_wp Γ hDec hAlloc
        hSet hSetU8 hSetU64 hED hMix32 hMkData xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_mk_forall_ext_wp Γ hDec hAlloc
        hSet hSetU8 hSetU64 hED hMix32 hMkData xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_mk_let_ext_wp Γ hDec hAlloc
        hSet hSetU8 hSetU64 hED hMix32 hMkData xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_ngen_next_ext_wp Γ hBox hInc hDec
        hMkNum xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_ldecl_mk_cdecl_ext_wp Γ hAlloc hDec
        hSet hSetU8 xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_ldecl_mk_ldecl_ext_wp Γ hAlloc hDec
        hSet xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_cdecl_ext_wp Γ hBox hInc
        hDec hAlloc hSet hSetU64 hNH hLdeclC xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_ldecl_ext_wp Γ hBox hInc
        hDec hAlloc hSet hSetU64 hNH hLdeclL xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_cdecl_fresh_ext_wp Γ hNext
        hInc hDec hMkFVar hLctxC xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_ldecl_fresh_ext_wp Γ hNext
        hInc hDec hMkFVar hLctxL xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_validate_fvars_wp Γ hFindFv
        xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_abstract_fast_wp Γ hHFv hHEM
        hInc xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_has_loose_bvar_fast_wp Γ hBvr
        xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_shift_loose_bvars_core_fast_wp
        Γ hBvr hInc xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_expr_lower_loose_bvars_fast_wp Γ
        hShift xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_binding_ext_wp Γ
        (absSpec := lkExprAbstractFastSpec) (hasBVarSpec := lkExprHasLooseBVarFastSpec)
        (lowSpec := lkExprLowerLooseBVarsFastSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsFastSpec_mono h1 hi)
        hVal hAbs hIsSc hTag hGet hGetU8 hFind hHasBVar hLow hInc hDec hMkLet hMkLam hMkForall
        xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_pi_ext_wp Γ
        (absSpec := lkExprAbstractFastSpec) (hasBVarSpec := lkExprHasLooseBVarFastSpec)
        (lowSpec := lkExprLowerLooseBVarsFastSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsFastSpec_mono h1 hi)
        hBind xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_e (lk_lctx_mk_lambda_ext_wp Γ
        (absSpec := lkExprAbstractFastSpec) (hasBVarSpec := lkExprHasLooseBVarFastSpec)
        (lowSpec := lkExprLowerLooseBVarsFastSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarFastSpec_mono h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsFastSpec_mono h1 hi)
        hBind xs m Q X h)⟩,
     trivial⟩

public section

/-! ## 3. Zero-Mock Soundness & Direct Target Extraction -/

/-- **Closed Zero-Mock LocalCtx+Unified Compiled Soundness (`sfAlgLctxCompiledEnv_sound`):**
EVERY call accepted by `sfAlgLctxCompiledEnv Ψ` is implemented by a real compiled function
`f ∈ sfAlgLctxCompiledMod.fns` (`0` mocks, `0` `Env.override`, `0` externs, `0` exits!). -/
theorem sfAlgLctxCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAlgLctxCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfAlgLctxCompiledMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAlgLctxCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hUni | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfUnifiedCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hUni
    exact ⟨f, List.mem_append_left _ hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_e (sfAlgLctxExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs, hwp⟩

/-- Direct `.Has` extraction for ALL 5 LocalCtx targets + `lk_lctx_mk_binding` on the closed
zero-mock compiled environment `sfAlgLctxCompiledEnv Ψ`! -/
theorem sfAlgLctxCompiledEnv_has_targets (Ψ : CodeSpecEnv) :
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_mk_binding"
      (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) ∧
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_mk_pi"
      (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) ∧
    (sfAlgLctxCompiledEnv Ψ).Has "lk_lctx_mk_lambda"
      (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) := by
  have hSat : (Env.ofTable sfAlgLctxExtraSpecs).Sat sfAlgLctxExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLctxExtraSpecs_nodup
  have hL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgLctxExtraSpecs).Has nm S → (sfAlgLctxCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  exact ⟨hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs)),
    hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs)),
    hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs)),
    hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs)),
    hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs)),
    hL (has_of_sat_mem_e hSat (by mem_spec_e sfAlgLctxExtraSpecs))⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAlgLctxExtraFns
#assert_std3 sfAlgLctxExtraFns_mem_rtLiveMod
#assert_std3 sfAlgLctxExtraFns_mem_fullMod
#assert_std3 sfAlgLctxExtraSpecs
#assert_std3 sfAlgLctxCompiledMod
#assert_std3 sfAlgLctxCompiledEnv
#assert_std3 sfAlgLctxCompiledEnv_sound
#assert_std3 sfAlgLctxCompiledEnv_has_targets

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
