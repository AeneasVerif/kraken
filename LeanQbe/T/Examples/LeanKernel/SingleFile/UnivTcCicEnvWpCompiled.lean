/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
public import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.WPLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock End-to-End Compiled Instantiation of `SfLowerCalleeEnv` (`UnivTcCicEnvWpCompiled`)

Closes audit finding `[P0-6]` (and reinforces `[P0-5]` unification with `SF-2a1`):
constructs a closed, zero-mock, zero-extern compiled C0/C++0 environment `sfLowerCompiledEnv Ψ`
joining:
1. `lkUnivRtCoreEnv` (`248` compiled C0 functions from `SF-2a1`'s `UnivTcCicRuntimeWp`),
2. `lkRuntimeCertEnv` (compiled `Runtime` C0 functions including `bn_sub`, `lk_finish_mpz_limbs`,
   `lk_hmap_{init,destroy,rehash,get_or}`),
3. `lkTcStateFullCertEnv` (`333` compiled C0 functions from `TypeChecker/EngineWpState2`), and
4. `sfLowerExtraSpecs Ψ` (`46` compiled `Ext` / `LvlChk` / `StrLit` / `Bridges` / `Maps` /
   `LocalCtx` / `SingleFile` / `Accel` / `Unfold` functions, EVERY ONE verified directly against
   its real `.body` via `Func.wp` / `Func.wpRoInd`).

Exports:
- `sfLowerCompiledEnv_sound`: EVERY call accepted by `sfLowerCompiledEnv Ψ` is backed by a real
  compiled `f ∈ sfLowerCompiledMod.fns` whose `.body` satisfies `Func.wpRoInd`.
- `sfLowerCompiledEnv_runtimeSpecs`: discharges ALL `26` `SF-2a1` `LkRuntimeCoreSpecs` on the
  EXACT SAME compiled `Env`.
- `sfLowerCalleeEnv_compiled`: discharges ALL `25` `SF-2a2` `SfLowerCalleeEnv` specs on the
  EXACT SAME compiled `Env` (ZERO mocks!).
- `sfTcLowerCicEnvBundle_compiled`: end-to-end ZERO-MOCK compiled `Env` witness discharging ALL
  `34` fields (`11` structural invariants + `23` externs), mirroring `SF-2a1`'s
  `lkUnivTcCicRuntimePart_compiled`!
- `sfMissCodeSpecEnv_mono`: positive witness that the concrete Mode-V miss callback `CodeSpecEnv`
  (`UnivTcCicEnvWpInv.sfMissCodeSpecEnv`) satisfies `∀ p as bs, SpecMono (Ψ p as bs)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpStrLit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpCompiled leaked arch imports: {arch.toList}"

public section

/-! ## 1. Spec-Disjunction Environment Combinator (`envOr`) & `TableImplRoInd` -/

/-- Pointwise spec disjunction `Γ1 ⊔ Γ2`: any function call satisfied by either compiled
environment is accepted, while monotonicity of `Func.wpRoInd` preserves full soundness across
both environments. -/
@[expose] def envOr (Γ1 Γ2 : Env) : Env :=
  fun nm as bs xs m Q X => Γ1 nm as bs xs m Q X ∨ Γ2 nm as bs xs m Q X

/-- Row-by-row `Func.wpRoInd` implementation of a function list `fns` by specification table `tbl`
(generalizing `TableImpl` to support C++0 indirect-call functions like `lk_tc_accel_dispatch`). -/
@[expose] def TableImplRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    List Fn → List SpecEntry → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | fn :: fs, e :: es =>
    (fn.name = e.name ∧ ∃ (has : fn.as = e.as) (hrs : fn.rs = e.rs),
      ∀ xs m Q X, e.eff xs m Q X →
        Func.wpRoInd ro Γ Ψ fn.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    TableImplRoInd ro Γ Ψ fs es

/-- Combined `lk_drop_children` spec supporting both `lkDropChildrenExtCoreSpec` and
`lkDropChildrenExtSpec` under one compiled `lk_drop_children.body` WP. -/
@[expose] def lkDropChildrenExtAllSpec : Spec [i64, i64] [i64] :=
  fun xs m Q X => lkDropChildrenExtCoreSpec xs m Q X ∨ lkDropChildrenExtSpec xs m Q X

/-- Compiled `lk_drop_children.body` WP for `lkDropChildrenExtAllSpec`. -/
theorem lk_drop_children_ext_all_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkDropChildrenExtAllSpec xs m Q X →
      Func.wp Γ lk_drop_children.body xs m Q X :=
  fun xs m Q X h => h.elim
    (lk_drop_children_ext_core_wp Γ hDecChild hFree xs m Q X)
    (lk_drop_children_ext_wp Γ (fun xs m Q X h' => hDecChild xs m Q X (Or.inl h')) hFree xs m Q X)

/-! ## 2. Closed Zero-Mock Compiled Environment (`sfLowerCompiledEnv Ψ`) -/

/-- SingleFile's real compiled implementation of `"lk_env_find_rt"`
(`SingleFile/Kernel.lean:1565`: `{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }`). -/
@[expose] def sfEnvFindRtFn : Fn :=
  { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }

/-- The `46` real compiled C0/C++0 functions extending `lkUnivRtCoreMod` + `lkRuntimeCertMod` +
`lkTcStateFullCertMod` to discharge 100% of `SfLowerCalleeEnv` with ZERO mocks! -/
@[expose] def sfLowerExtraFns : List Fn :=
  [ lk_drop_children, lk_dec
  , lk_lit_mk_nat, lk_expr_mk_lit, lk_name_mk_str, lk_expr_mk_const, lk_expr_mk_app
  , lk_list_cons, lk_mk_const_str1, lk_mk_const_str2, lk_level_mk_succ, lk_expr_mk_sort
  , lk_nat_sub, lk_expr_instantiate_lparams, lk_expr_eq_core, lk_expr_eqv
  , lk_hmap_insert, lk_level_check_with_vis, lk_level_check_structural, lk_str_lit_to_ctor
  , lk_expr_map_find, lk_expr_map_insert
  , lk_expr_pset_contains_ordered, lk_expr_pset_contains, lk_expr_pset_insert
  , lk_lit_type, lk_is_str_oflist_app
  , lk_lctx_find_decl, lk_lctx_find_decl_fvar
  , lk_lctx_is_let_fvar, lk_lctx_get_let_value, lk_lctx_whnf_fvar
  , lk_sf_env_is_quot_init, lk_sf_env_find_local, sfEnvFindRtFn
  , lk_tc_check_level, lk_tc_is_nat_succ, lk_tc_is_delta, lk_apply_rev_args
  , lk_tc_unfold_definition_core, lk_tc_unfold_definition
  , lk_sf_tc_unfold_app_spine
  , lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated, lk_tc_accel_dispatch
  , lk_sf_tc_unfold_definition ]

/-- Exact specification table for all `46` functions in `sfLowerExtraFns`. -/
@[expose] def sfLowerExtraSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  [ ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenExtAllSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecExtCoreSpec, false⟩
  , ⟨"lk_lit_mk_nat", [i64, i64], [i64], lkLitMkExtSpec 0, false⟩
  , ⟨"lk_expr_mk_lit", [i64, i64], [i64], lkExprMkLitExtSpec, false⟩
  , ⟨"lk_name_mk_str", [i64, i64, i64], [i64], lkNameMkStrExtSpec, false⟩
  , ⟨"lk_expr_mk_const", [i64, i64, i64], [i64], lkExprMkConstExtSpec, false⟩
  , ⟨"lk_expr_mk_app", [i64, i64, i64], [i64], lkExprMkAppExtSpec, false⟩
  , ⟨"lk_list_cons", [i64, i64, i64], [i64], lkListConsExtSpec, false⟩
  , ⟨"lk_mk_const_str1", [i64, i64, i64, i64], [i64], lkMkConstStr1ExtSpec, false⟩
  , ⟨"lk_mk_const_str2", [i64, i64, i64, i64, i64, i64], [i64], lkMkConstStr2ExtSpec, false⟩
  , ⟨"lk_level_mk_succ", [i64, i64], [i64], lkLevelMkSuccExtSpec, false⟩
  , ⟨"lk_expr_mk_sort", [i64, i64], [i64], lkExprMkSortExtSpec, false⟩
  , ⟨"lk_nat_sub", [i64, i64, i64, i64], [i64], lkNatSubExtSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64],
      lkExprInstantiateLParamsExtSpec, false⟩
  , ⟨"lk_expr_eq_core", [i64, i64, i64, i64, i32], [i32], lkExprEqCoreExtSpec, false⟩
  , ⟨"lk_expr_eqv", [i64, i64, i64, i64], [i32], lkExprEqvExtSpec, false⟩
  , ⟨"lk_hmap_insert", [i64, i64, i64, i64], [i64], lkHmapInsertSemSpec, false⟩
  , ⟨"lk_level_check_with_vis", [i64, i64, i64, i64, i64], [i64],
      lkLevelCheckWithVisLiveSpec, false⟩
  , ⟨"lk_level_check_structural", [i64, i64, i64, i64], [i64],
      lkLevelCheckStructuralLiveSpec, false⟩
  , ⟨"lk_str_lit_to_ctor", [i64, i64], [i64], lkStrLitToCtorLiveSpec, false⟩
  , ⟨"lk_expr_map_find", [i64, i64, i64, i64], [i64], lkExprMapFindLiveSpec, false⟩
  , ⟨"lk_expr_map_insert", [i64, i64, i64, i64, i64], [i32],
      lkExprMapInsertLiveSpec lkDecExtCoreSpec, false⟩
  , ⟨"lk_expr_pset_contains_ordered", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsOrderedLiveSpec, false⟩
  , ⟨"lk_expr_pset_contains", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsLiveSpec, false⟩
  , ⟨"lk_expr_pset_insert", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetInsertLiveSpec, false⟩
  , ⟨"lk_lit_type", [i64, i64], [i64],
      lkLitTypeLiveSpec lkNameMkStrExtSpec lkExprMkConstExtSpec, false⟩
  , ⟨"lk_is_str_oflist_app", [i64], [i32], lkIsStrOfListAppSpec, false⟩
  , ⟨"lk_lctx_find_decl", [i64, i64], [i64], lkLctxFindDeclSpec, false⟩
  , ⟨"lk_lctx_find_decl_fvar", [i64, i64], [i64], lkLctxFindDeclFvarSpec, false⟩
  , ⟨"lk_lctx_is_let_fvar", [i64, i64], [i32], lkLctxIsLetFvarSpec, false⟩
  , ⟨"lk_lctx_get_let_value", [i64, i64], [i64], lkLctxGetLetValueSpec, false⟩
  , ⟨"lk_lctx_whnf_fvar", [i64, i64], [i64], lkLctxWhnfFvarSpec, false⟩
  , ⟨"lk_sf_env_is_quot_init", [i64], [i32], lkSfEnvIsQuotInitSpec, false⟩
  , ⟨"lk_sf_env_find_local", [i64, i64, i64], [i64], lkSfEnvFindLocalSpec, false⟩
  , ⟨"lk_env_find_rt", [i64, i64, i64, i64], [i64], lkSfEnvFindRtLocalSpec, false⟩
  , ⟨"lk_tc_check_level", [i64, i64], [i32],
      lkTcCheckLevelSpec lkLevelCheckStructuralLiveSpec, false⟩
  , ⟨"lk_tc_is_nat_succ", [i64, i64], [i64],
      lkTcIsNatSuccLiveSpec lkNatSubExtSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec, false⟩
  , ⟨"lk_tc_is_delta", [i64, i64], [i64], lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec, false⟩
  , ⟨"lk_apply_rev_args", [i64, i64, i64, i64], [i64],
      lkApplyRevArgsLiveSpec lkExprMkAppExtSpec, false⟩
  , ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], SfUnfoldCoreSpec, false⟩
  , ⟨"lk_tc_unfold_definition", [i64, i64], [i64], SfUnfoldDefPlainSpec, false⟩
  , ⟨"lk_sf_tc_unfold_app_spine", [i64, i64], [i64],
      lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec), false⟩
  , ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64],
      lkCpp0TryReduceAccelSpec Ψ, false⟩
  , ⟨"lk_cpp0_try_reduce_accel_gated", [i64, i64, i64, i64, i32], [i64],
      lkCpp0TryReduceAccelGatedSpec Ψ, false⟩
  , ⟨"lk_tc_accel_dispatch", [i64, i64], [i64], lkTcAccelDispatchSpec Ψ, false⟩
  , ⟨"lk_sf_tc_unfold_definition", [i64, i64], [i64], SfUnfoldDefSpec Ψ, false⟩ ]

/-- Closed compiled base environment joining `lkUnivRtCoreEnv` (`248` fns), `lkRuntimeCertEnv`,
and `lkTcStateFullCertEnv` (`333` fns). -/
abbrev sfLowerBaseEnv : Env :=
  envOr (envOr lkUnivRtCoreEnv lkRuntimeCertEnv) lkTcStateFullCertEnv

/-- **Closed Zero-Mock Compiled Environment (`sfLowerCompiledEnv Ψ`)**:
unifies `SF-2a1` (`lkUnivRtCoreEnv`) + `Runtime` + `TypeChecker/State` + all `46` `SF-2a2`
`Ext`/`SingleFile`/`Accel` compiled C0/C++0 functions (`0` externs, `0` mocks!). -/
abbrev sfLowerCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr sfLowerBaseEnv (Env.ofTable (sfLowerExtraSpecs Ψ))

/-- Backing closed compiled module (`0` externs, `0` exits) whose `.body` terms implement 100% of
`sfLowerCompiledEnv Ψ`. -/
@[expose] def sfLowerCompiledMod : LeanQbe.T.Module :=
  { fns := lkUnivRtCoreMod.fns ++ lkRuntimeCertMod.fns ++ lkTcStateFullCertMod.fns ++
      sfLowerExtraFns
    externs := []
    exits := [] }

end

/-! ## 3. Private `SpecMono` & Table-Lookup Helpers -/

private theorem func_wp_to_wpRoInd_c {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem func_wp_env_mono {Γ1 Γ2 : Env} {as rs : List Ty} {f : Func as rs}
    (hle : ∀ g a b x m P E, Γ1 g a b x m P E → Γ2 g a b x m P E)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ1 f xs m Q X) : Func.wp Γ2 f xs m Q X :=
  wp_conseq hle (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem envOfTable_impl_sound {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

private theorem tableImpl_to_roInd {ro : RoState} {Γ0 Γ : Env} {Ψ : CodeSpecEnv}
    (hle : ∀ g a b x m P E, Γ0 g a b x m P E → Γ g a b x m P E)
    {fs : List Fn} {tbl : List SpecEntry} (hlen : fs.length = tbl.length)
    (hok : TableImpl Γ0 fs tbl) :
    TableImplRoInd ro Γ Ψ fs tbl := by
  induction fs generalizing tbl with
  | nil => cases tbl with | nil => trivial | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases tbl with
    | nil => exact False.elim hok
    | cons e es =>
      obtain ⟨⟨⟨hnm, has0, hrs0⟩, hwp⟩, hrest⟩ := hok
      refine ⟨⟨hnm.symm, has0.symm, hrs0.symm, fun xs m Q X heff => ?_⟩,
        ih (by simpa using hlen) hrest⟩
      cases f with
      | mk fnm fas frs fbd =>
        cases e with
        | mk enm eas ers esp eno =>
          dsimp only at hnm has0 hrs0 hwp heff ⊢
          subst has0; subst hrs0
          exact func_wp_to_wpRoInd_c (func_wp_env_mono hle (hwp xs m Q X heff))

private theorem moduleOk_ofTable_sound {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {M : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hM : ModuleOk (Env.ofTable tbl) M)
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hle : ∀ g a b x m P E, Env.ofTable tbl g a b x m P E → Γ g a b x m P E) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ M.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  have hmemFn : ∀ {ts : List SpecEntry} {fs : List Fn},
      ts.map SpecEntry.sig = fs.map Fn.sig →
      ∀ nm as bs xs m Q X, Env.ofTable ts nm as bs xs m Q X →
        ∃ f ∈ fs, f.name = nm ∧ f.as = as ∧ f.rs = bs := by
    intro ts; induction ts with
    | nil => intro _ _ _ _ _ _ _ _ _ h; exact False.elim h
    | cons e es ih =>
      intro fs hs nm as bs xs m Q X h
      cases fs with
      | nil => simp at hs
      | cons f fs' =>
        simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hs
        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨_, htail⟩
        · exact ⟨f, List.mem_cons_self, hs.1.1.symm, hs.1.2.1.symm, hs.1.2.2.symm⟩
        · obtain ⟨f', hf', h1, h2, h3⟩ := ih hs.2 nm as bs xs m Q X htail
          exact ⟨f', List.mem_cons_of_mem _ hf', h1, h2, h3⟩
  intro nm as bs xs m Q X h
  obtain ⟨f, hf, hfn, has, hrs⟩ := hmemFn hsigs nm as bs xs m Q X h
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  have hwp := (hM.fnsOk pre f post hsplit).2.2
  subst hfn; subst has; subst hrs
  exact ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd_c (func_wp_env_mono hle (hwp xs m Q X h))⟩

private theorem lkLevelCheckStructuralLiveSpec_mono : SpecMono lkLevelCheckStructuralLiveSpec := by
  rintro ⟨rt, pool, l, lpsP, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hrt, H, uE, lps, ext, F, hmpz, hcs, hu, hlp, hFr,
    hm, hQ⟩ himp
  exact ⟨hrt, H, uE, lps, ext, F, hmpz, hcs, hu, hlp, hFr, hm,
    fun u m' h0 h1 hm' => himp _ _ (hQ u m' h0 h1 hm')⟩

private theorem lkNatSubExtSpec_mono : SpecMono lkNatSubExtSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with ⟨regs, live, rm, aV, bV, Rm, hm, hQ⟩ |
      ⟨H, aV, bV, ext, F, hb, hmpz, ha, hbL, hm, hQ⟩
  · left; exact ⟨regs, live, rm, aV, bV, Rm, hm, fun r m' hr => himp _ _ (hQ r m' hr)⟩
  · right
    exact ⟨H, aV, bV, ext, F, hb, hmpz, ha, hbL, hm,
      fun r H' m' h1 h2 h3 h4 hm' hr => himp _ _ (hQ r H' m' h1 h2 h3 h4 hm' hr)⟩

private theorem lkSfEnvFindRtLocalSpec_mono : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩
    refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem lkTcIsDeltaSpec_mono {SF : Spec [i64, i64, i64, i64] [i64]} (hSF : SpecMono SF) :
    SpecMono (lkTcIsDeltaSpec SF) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcIsDeltaSpec] at h ⊢
  refine lkCps_mono lkExprGetAppFnSpec_mono h fun (f, ()) _ h1 => ?_
  refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right ht] at h2 ⊢
    rcases h2 with ⟨st, envP, R1, hm1, h3⟩
    refine ⟨st, envP, R1, hm1, ?_⟩
    by_cases he : envP = 0#64
    · rw [ite_eq_left he] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he] at h3 ⊢
      rcases h3 with ⟨rt, pool, R2, hm2, h4⟩
      refine ⟨rt, pool, R2, hm2, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
      refine lkCps_mono hSF h5 fun (ci, ()) _ h6 => ?_; dsimp only at h6 ⊢
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h6 ⊢; exact himp _ _ h6
      · rw [ite_eq_right hci] at h6 ⊢
        refine lkCps_mono lkCinfoHasValueSpec_mono h6 fun (hv, ()) _ h7 => ?_
        dsimp only at h7 ⊢
        by_cases hhv : hv = 0#32
        · rw [ite_eq_left hhv] at h7 ⊢; exact himp _ _ h7
        · rw [ite_eq_right hhv] at h7 ⊢
          refine lkCps_mono lkCtorGetSpec_mono h7 fun (us, ()) _ h8 => ?_
          refine lkCps_mono lkListLengthSpec_mono h8 fun (ul, ()) _ h9 => ?_
          refine lkCps_mono lkCinfoNumLParamsSpec_mono h9 fun (nl, ()) _ h10 => ?_
          dsimp only at h10 ⊢
          by_cases hne : ul ≠ nl
          · rw [ite_eq_left hne] at h10 ⊢; exact himp _ _ h10
          · rw [ite_eq_right hne] at h10 ⊢; exact himp _ _ h10

private theorem lkExprMapFindLiveSpec_mono : SpecMono lkExprMapFindLiveSpec := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
      hwf, hm0, hmR, hk, hSlots, hQ⟩ himp
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hm0, hmR, hk, hSlots, fun r regs' m' hg hm' hr => himp _ _ (hQ r regs' m' hg hm' hr)⟩

private theorem lkExprInstantiateLParamsExtSpec_mono :
    SpecMono lkExprInstantiateLParamsExtSpec := by
  rintro ⟨rt, pool, eP, lpP, lvP, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩ |
      ⟨H, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, hm, hQ⟩
  · left
    exact ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, h7, h8, hm,
      fun r s' m' hstep hm' hr => himp _ _ (hQ r s' m' hstep hm' hr)⟩
  · right
    exact ⟨H, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

private theorem lkExprMapInsertAfterLiveSpec_mono {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) {rt pool mp kE v : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkExprMapInsertAfterLiveSpec SDec rt pool mp kE v m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapInsertAfterLiveSpec SDec rt pool mp kE v m Q2 := by
  rcases h with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mObjs,
    mR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQoom, hEmp, hUpd⟩
  refine ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mObjs, mR,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun regs' m' hg hm' => himp _ _ (hQoom regs' m' hg hm'), ?_, ?_⟩
  · intro dst hdst regs' m2 hst hg hm2
    refine lkCps_mono lkIncSpec_mono (hEmp dst hdst regs' m2 hst hg hm2) fun () _ ⟨R3, hm3, hk1⟩ =>
      ⟨R3, hm3, lkCps_mono lkIncSpec_mono hk1 fun () _ ⟨R4, hm4, hk2⟩ =>
        ⟨R4, hm4, fun m5 hm5 => himp _ _ (hk2 m5 hm5)⟩⟩
  · intro dst hdst regs' m2 hst hkh heqv hg hm2
    refine lkCps_mono lkIncSpec_mono (hUpd dst hdst regs' m2 hst hkh heqv hg hm2)
      fun () _ ⟨R3, hm3, hk1⟩ =>
        ⟨R3, hm3, fun m4 hm4 => lkCps_mono hDecM (hk1 m4 hm4) fun _ _ hq => himp _ _ hq⟩

private theorem lkExprMapRehashSpec_mono_c : SpecMono lkExprMapRehashSpec := by
  rintro ⟨rt, p, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, ent, cap, len, es, oac, R, hw, hm, hQ⟩ himp
  exact ⟨regs, live, ent, cap, len, es, oac, R, hw, hm, fun ok m' hr => himp _ _ (hQ ok m' hr)⟩

private theorem lkExprMapInsertLiveSpec_mono {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) : SpecMono (lkExprMapInsertLiveSpec SDec) := by
  rintro ⟨rt, pool, mp, kE, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ent, cap, len, R, hm, hbr⟩ himp
  refine ⟨ent, cap, len, R, hm, ?_⟩
  by_cases hc0 : cap = 0#64
  · rw [ite_eq_left hc0] at hbr ⊢
    refine lkCps_mono lkExprMapRehashSpec_mono_c hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hok : ok = 0#64
    · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterLiveSpec_mono hDecM h1 himp
  · rw [ite_eq_right hc0] at hbr ⊢
    by_cases hgr : cap.ult ((len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr] at hbr ⊢
      refine lkCps_mono lkExprMapRehashSpec_mono_c hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hok : ok = 0#64
      · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterLiveSpec_mono hDecM h1 himp
    · rw [ite_eq_right hgr] at hbr ⊢; exact lkExprMapInsertAfterLiveSpec_mono hDecM hbr himp

private theorem lkTcUnfoldCoreLiveSpec_mono
    {SDelta : Spec [i64, i64] [i64]} (hDeltaM : SpecMono SDelta)
    {SMapFind : Spec [i64, i64, i64, i64] [i64]} (hMapFindM : SpecMono SMapFind)
    {SInstLp : Spec [i64, i64, i64, i64, i64] [i64]} (hInstLpM : SpecMono SInstLp)
    {SMapIns : Spec [i64, i64, i64, i64, i64] [i32]} (hMapInsM : SpecMono SMapIns)
    {SDec : Spec [i64, i64] [i32]} (hDecM : SpecMono SDec) :
    SpecMono (lkTcUnfoldCoreLiveSpec SDelta SMapFind SInstLp SMapIns SDec) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcUnfoldCoreLiveSpec] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right ht] at h1 ⊢
    refine lkCps_mono hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2 ⊢
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hci] at h2 ⊢
      rcases h2 with ⟨st, rt, pool, R0, hm0, h3⟩
      refine ⟨st, rt, pool, R0, hm0, lkCps_mono lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_⟩
      dsimp only at h4 ⊢
      by_cases hsc : (us &&& 1#64) = 0#64
      · rw [ite_eq_left hsc] at h4 ⊢
        refine lkCps_mono lkTcSyncEnvSpec_mono h4 fun () _ h5 => ?_
        refine lkCps_mono hMapFindM h5 fun (hit, ()) _ h6 => ?_; dsimp only at h6 ⊢
        by_cases h2 : hit = 2#64
        · rw [ite_eq_left h2] at h6 ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h6 fun () _ hq => himp _ _ hq
        · rw [ite_eq_right h2] at h6 ⊢
          by_cases hne0 : hit ≠ 0#64
          · rw [ite_eq_left hne0] at h6 ⊢
            exact lkCps_mono lkIncSpec_mono h6 fun () _ hq => himp _ _ hq
          · rw [ite_eq_right hne0] at h6 ⊢
            refine lkCps_mono lkCinfoValueOrNullSpec_mono h6 fun (val, ()) _ h7 => ?_
            rcases h7 with ⟨dv, cv, lps, F1, F2, F3, hF1, hF2, hF3, h8⟩
            refine ⟨dv, cv, lps, F1, F2, F3, hF1, hF2, hF3,
              lkCps_mono hInstLpM h8 fun (res, ()) _ h9 => ?_⟩
            dsimp only at h9 ⊢
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h9 ⊢
              exact lkCps_mono lkTcSetErrSpec_mono h9 fun () _ hq => himp _ _ hq
            · rw [ite_eq_right hr0] at h9 ⊢
              refine lkCps_mono hMapInsM h9 fun (ins, ()) _ h10 => ?_; dsimp only at h10 ⊢
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at h10 ⊢
                refine lkCps_mono hDecM h10 fun _ _ h11 => ?_
                exact lkCps_mono lkTcSetErrSpec_mono h11 fun () _ hq => himp _ _ hq
              · rw [ite_eq_right hi2] at h10 ⊢; exact himp _ _ h10
      · rw [ite_eq_right hsc] at h4 ⊢
        refine lkCps_mono lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 => ?_
        exact lkCps_mono lkIncSpec_mono h5 fun () _ hq => himp _ _ hq

private theorem lkSfTcUnfoldAppSpineSpec_mono
    {SUnfoldCore : Spec [i64, i64] [i64]} (hUCoreM : SpecMono SUnfoldCore)
    {SDec : Spec [i64, i64] [i32]} (hDecM : SpecMono SDec)
    {SRevApp : Spec [i64, i64, i64, i64] [i64]} (hRevAppM : SpecMono SRevApp) :
    SpecMono (lkSfTcUnfoldAppSpineSpec SUnfoldCore SDec SRevApp) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, R0, hm0, h⟩ himp
  refine ⟨st, rt, R0, hm0, lkCps_mono lkExprGetAppFnSpec_mono h fun (f0, ()) _ h1 => ?_⟩
  refine lkCps_mono hUCoreM h1 fun (f, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases hf0 : f = 0#64
  · rw [ite_eq_left hf0] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right hf0] at h2 ⊢
    refine lkCps_mono lkExprGetAppNumArgsSpec_mono h2 fun (n, ()) _ h3 => ?_
    dsimp only at h3 ⊢
    have hContM : ∀ data sz ret m4,
        (if ret = 0#64 then
          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
          lkCps SDec (rt, f, ()) (fun _ m7 => Q1 (0#64, ()) m7))) m4
        else
          lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q1 (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q1 (out, ()) m7)) m5) m4) →
        (if ret = 0#64 then
          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
          lkCps SDec (rt, f, ()) (fun _ m7 => Q2 (0#64, ()) m7))) m4
        else
          lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q2 (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q2 (out, ()) m7)) m5) m4) := by
      intro data sz ret m4 hc
      by_cases hr0 : ret = 0#64
      · rw [ite_eq_left hr0] at hc ⊢
        exact lkCps_mono lkTcSetErrSpec_mono hc fun () _ h' =>
          lkCps_mono lkTcU64VecFreeSpec_mono h' fun () _ h'' =>
            lkCps_mono hDecM h'' fun _ _ hq => himp _ _ hq
      · rw [ite_eq_right hr0] at hc ⊢
        refine lkCps_mono hRevAppM hc fun (out, ()) _ h' => ?_; dsimp only at h' ⊢
        by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0] at h' ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h' fun () _ h'' =>
            lkCps_mono lkTcU64VecFreeSpec_mono h'' fun () _ h''' =>
              lkCps_mono hDecM h''' fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right ho0] at h' ⊢
          exact lkCps_mono lkTcU64VecFreeSpec_mono h' fun () _ h'' =>
            lkCps_mono hDecM h'' fun _ _ hq => himp _ _ hq
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0] at h3 ⊢; exact hContM 0#64 0#64 e _ h3
    · rw [ite_eq_right hn0] at h3 ⊢
      refine lkCps_mono lkTcU64VecAllocSpec_mono h3 fun (raw, ()) _ h4 => ?_; dsimp only at h4 ⊢
      by_cases hraw0 : raw = 0#64
      · rw [ite_eq_left hraw0] at h4 ⊢; exact hContM 0#64 0#64 0#64 _ h4
      · rw [ite_eq_right hraw0] at h4 ⊢
        exact lkCps_mono lkTcU64VecFillRevSpec_mono h4 fun (hd, ()) _ h5 => hContM raw n hd _ h5

private theorem lkDecCoreSpec_mono_c : SpecMono lkDecCoreSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hc, hk⟩ | ⟨eo, H', minCap, hH, hl, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hcap' hm' => himp _ _ (hk m' hcap' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, H', minCap, hH, hl, hwd, hcap,
        fun m' hcap' hm' => himp _ _ (hk m' hcap' hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hc, hk⟩ | ⟨eo, st, postH, hH, hl, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hl, hwd, fun H' m' hp hm' =>
        himp _ _ (hk H' m' hp hm')⟩)
  · right; dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hs] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hs] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkCpp0TryReduceAccelSpec_mono {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) : SpecMono (lkCpp0TryReduceAccelSpec Ψ) := by
  rintro ⟨rt, ctx, hooks, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen] at h ⊢
  by_cases hh : hooks = 0#64
  · rw [ite_eq_left hh] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hh] at h ⊢
    rcases h with ⟨cb, cbCtx, inH, wpM, hits, misses, rej, R, hm, h1⟩
    refine ⟨cb, cbCtx, inH, wpM, hits, misses, rej, R, hm, ?_⟩
    by_cases hg1 : cb = 0#64 ∨ wpM = 0#32 ∨ inH ≠ 0#32
    · rw [ite_eq_left hg1] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hg1] at h1 ⊢
      by_cases hg2 : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hg2] at h1 ⊢; exact fun m' hm' => himp _ _ (h1 m' hm')
      · rw [ite_eq_right hg2] at h1 ⊢
        rcases h1 with ⟨eHdr, Re, hmE, h2⟩
        refine ⟨eHdr, Re, hmE, ?_⟩
        by_cases ht5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left ht5] at h2 ⊢; exact fun m' hm' => himp _ _ (h2 m' hm')
        · rw [ite_eq_right ht5] at h2 ⊢
          rcases h2 with ⟨eData, hED, h3⟩
          refine ⟨eData, hED, ?_⟩
          by_cases hgnd : lkDataIsGround eData = false
          · rw [ite_eq_left hgnd] at h3 ⊢; exact fun m' hm' => himp _ _ (h3 m' hm')
          · rw [ite_eq_right hgnd] at h3 ⊢
            rcases h3 with ⟨argPtr, Ra, hmA, h4⟩
            refine ⟨argPtr, Ra, hmA, ?_⟩
            by_cases ha0 : argPtr = 0#64 ∨ isTaggedScalar argPtr = true
            · rw [ite_eq_left ha0] at h4 ⊢; exact fun m' hm' => himp _ _ (h4 m' hm')
            · rw [ite_eq_right ha0] at h4 ⊢
              rcases h4 with ⟨aHdr, aData, hAD, h5⟩
              refine ⟨aHdr, aData, hAD, ?_⟩
              by_cases hag : lkDataIsGround aData = false
              · rw [ite_eq_left hag] at h5 ⊢; exact fun m' hm' => himp _ _ (h5 m' hm')
              · rw [ite_eq_right hag] at h5 ⊢
                intro m1 hm1
                refine hΨM cb [i64, i64, i64, i64] [i64] _ _ _ _ _ _ (h5 m1 hm1)
                  fun (rawR, ()) m2 ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hm2, h6⟩ =>
                  ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hm2, ?_⟩
                by_cases hr0 : rawR = 0#64
                · rw [ite_eq_left hr0] at h6 ⊢
                  by_cases hc0 : ctx = 0#64
                  · rw [ite_eq_left hc0] at h6 ⊢; exact fun m3 hm3 => himp _ _ (h6 m3 hm3)
                  · rw [ite_eq_right hc0] at h6 ⊢
                    rcases h6 with ⟨err2, Re2, hmE2, h7⟩
                    refine ⟨err2, Re2, hmE2, ?_⟩
                    by_cases he2 : err2 = 0#32
                    · rw [ite_eq_left he2] at h7 ⊢; exact fun m3 hm3 => himp _ _ (h7 m3 hm3)
                    · rw [ite_eq_right he2] at h7 ⊢; exact fun m3 hm3 => himp _ _ (h7 m3 hm3)
                · rw [ite_eq_right hr0] at h6 ⊢
                  by_cases hsc : isTaggedScalar rawR = true
                  · rw [ite_eq_left hsc] at h6 ⊢; exact fun m3 hm3 => himp _ _ (h6 m3 hm3)
                  · rw [ite_eq_right hsc] at h6 ⊢
                    rcases h6 with ⟨rHdr, rData, hRD, h7⟩
                    refine ⟨rHdr, rData, hRD, ?_⟩
                    by_cases hrg : lkDataIsGround rData = false
                    · rw [ite_eq_left hrg] at h7 ⊢
                      intro m3 hm3
                      exact lkDecCoreSpec_mono_c _ _ _ _ _ _ (h7 m3 hm3)
                        fun _ m4 ⟨inH4, R4, hm4, hk5⟩ =>
                          ⟨inH4, R4, hm4, fun m5 hm5 => himp _ _ (hk5 m5 hm5)⟩
                    · rw [ite_eq_right hrg] at h7 ⊢
                      exact fun m3 hm3 => himp _ _ (h7 m3 hm3)

private theorem lkTcAccelDispatchSpec_mono {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) : SpecMono (lkTcAccelDispatchSpec Ψ) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hooks, Rh0, hm0, h⟩ himp
  refine ⟨hooks, Rh0, hm0, ?_⟩
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hh0] at h ⊢
    rcases h with ⟨cb, cbCtx, inH, wpM, hits, misses, rej, Rh, hmH, h1⟩
    refine ⟨cb, cbCtx, inH, wpM, hits, misses, rej, Rh, hmH, ?_⟩
    by_cases hg1 : cb = 0#64 ∨ wpM = 0#32 ∨ inH ≠ 0#32
    · rw [ite_eq_left hg1] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hg1] at h1 ⊢
      by_cases hg2 : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hg2] at h1 ⊢; exact fun m' hm' => himp _ _ (h1 m' hm')
      · rw [ite_eq_right hg2] at h1 ⊢
        rcases h1 with ⟨eHdr, Re, hmE, h2⟩
        refine ⟨eHdr, Re, hmE, ?_⟩
        by_cases ht5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left ht5] at h2 ⊢; exact fun m' hm' => himp _ _ (h2 m' hm')
        · rw [ite_eq_right ht5] at h2 ⊢
          rcases h2 with ⟨eData, hED, h3⟩
          refine ⟨eData, hED, ?_⟩
          by_cases hgnd : lkDataIsGround eData = false
          · rw [ite_eq_left hgnd] at h3 ⊢; exact fun m' hm' => himp _ _ (h3 m' hm')
          · rw [ite_eq_right hgnd] at h3 ⊢
            rcases h3 with ⟨st, rt, Rst, hmSt, hMal⟩
            refine ⟨st, rt, Rst, hmSt,
              c0MheapMallocSpec_mono _ _ _ _ _ _ hMal fun (raw, ()) m1 h4 => ?_⟩
            dsimp only at h4 ⊢
            by_cases hraw0 : raw = 0#64
            · rw [ite_eq_left hraw0] at h4 ⊢
              exact lkTcSetErrSpec_mono _ _ _ _ _ _ h4 fun () m2 hq => himp _ _ hq
            · rw [ite_eq_right hraw0] at h4 ⊢
              have hAfterM : ∀ m2,
                  lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                    (fun (r, ()) m3 =>
                      ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                        (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                        (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                        (cell64 (tc + 64#64) fuelOld ⋆
                          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                            fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                        ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                          c0MheapFreeSpec (rt, raw, ()) m4
                            (fun () m5 =>
                              if werr ≠ 0#32 then
                                let ec := lkWhnfErrToTcErr werr
                                if r ≠ 0#64 then
                                  lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                      (fun () m7 => Q1 (0#64, ()) m7) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                    (fun () m6 => Q1 (0#64, ()) m6) (fun _ _ _ _ => False)
                              else Q1 (r, ()) m5) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False) →
                  lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                    (fun (r, ()) m3 =>
                      ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                        (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                        (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                        (cell64 (tc + 64#64) fuelOld ⋆
                          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                            fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                        ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                          c0MheapFreeSpec (rt, raw, ()) m4
                            (fun () m5 =>
                              if werr ≠ 0#32 then
                                let ec := lkWhnfErrToTcErr werr
                                if r ≠ 0#64 then
                                  lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                      (fun () m7 => Q2 (0#64, ()) m7) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                    (fun () m6 => Q2 (0#64, ()) m6) (fun _ _ _ _ => False)
                              else Q2 (r, ()) m5) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False) := by
                intro m2 hG
                dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen] at hG ⊢
                rw [ite_eq_right (by decide)] at hG ⊢
                refine lkCpp0TryReduceAccelSpec_mono hΨM _ _ _ _ _ _ hG
                  fun (r, ()) m3 ⟨fo, fn, we, e', wE, wC, wL, dE, dC, dL, ce, cv, u, p, cp, R3,
                    hm3, h4'⟩ =>
                  ⟨fo, fn, we, e', wE, wC, wL, dE, dC, dL, ce, cv, u, p, cp, R3, hm3,
                    fun m4 hm4 => c0MheapFreeSpec_mono _ _ _ _ _ _ (h4' m4 hm4) fun () m5 h5 => by
                      dsimp only at h5 ⊢
                      by_cases hwe : we ≠ 0#32
                      · rw [ite_eq_left hwe] at h5 ⊢
                        by_cases hr0 : r ≠ 0#64
                        · rw [ite_eq_left hr0] at h5 ⊢
                          exact lkDecCoreSpec_mono_c _ _ _ _ _ _ h5 fun _ m6 h6 =>
                            lkTcSetErrSpec_mono _ _ _ _ _ _ h6 fun () m7 hq => himp _ _ hq
                        · rw [ite_eq_right hr0] at h5 ⊢
                          exact lkTcSetErrSpec_mono _ _ _ _ _ _ h5 fun () m6 hq => himp _ _ hq
                      · rw [ite_eq_right hwe] at h5 ⊢; exact himp _ _ h5⟩
              rcases h4 with ⟨envP, fuel0, R1, h5⟩
              refine ⟨envP, fuel0, R1, ?_⟩
              by_cases hep0 : envP = 0#64
              · rw [ite_eq_left hep0] at h5 ⊢
                exact ⟨h5.1, fun m2 hm2 => hAfterM m2 (h5.2 m2 hm2)⟩
              · rw [ite_eq_right hep0] at h5 ⊢
                rcases h5 with ⟨envVer, hm1, hk2⟩
                exact ⟨envVer, hm1, fun m2 hm2 => hAfterM m2 (hk2 m2 hm2)⟩

private theorem sat_append_split_c {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_c {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_c" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem sfLowerExtraSpecs_nodup (Ψ : CodeSpecEnv) :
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

private theorem lkUnivRtCoreSpecs_nodup_c : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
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

private theorem lkTcStateFullCertSpecs_nodup_c :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem sfLowerExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    TableImplRoInd ro (sfLowerCompiledEnv Ψ) Ψ sfLowerExtraFns (sfLowerExtraSpecs Ψ) := by
  let Γ := sfLowerCompiledEnv Ψ
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs)))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs)))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs))
  have hLExt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  -- Split `lkUnivRtCoreEnv` sat table
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_c
  obtain ⟨hsatFull, _⟩ := sat_append_split_c hSatCoreAll
  obtain ⟨hF0, hsatEm⟩ := sat_append_split_c hsatFull
  obtain ⟨hF1, hsatLi⟩ := sat_append_split_c hF0
  obtain ⟨hF2, hsatBase⟩ := sat_append_split_c hF1
  obtain ⟨hsatCore, hsatHm⟩ := sat_append_split_c hF2
  obtain ⟨hC0, hsatStr⟩ := sat_append_split_c hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_c hC0
  obtain ⟨hC2, hsatNmLv⟩ := sat_append_split_c hC1
  obtain ⟨hsatMh, hsatObj⟩ := sat_append_split_c hC2
  -- Split `lkRuntimeCertEnv` sat table
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨hR0, hsatCont⟩ := sat_append_split_c hSatRtAll
  obtain ⟨hR1, hsatMpz⟩ := sat_append_split_c hR0
  obtain ⟨hR2, _⟩ := sat_append_split_c hR1
  obtain ⟨_, hsatBn⟩ := sat_append_split_c hR2
  -- Split `lkTcStateFullCertEnv` sat table
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_c
  obtain ⟨hT0, hsatSt⟩ := sat_append_split_c hSatTcAll
  obtain ⟨hT1, hsatHlp⟩ := sat_append_split_c hT0
  obtain ⟨hT2, _⟩ := sat_append_split_c hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_c hT2
  obtain ⟨hE0, hsatWhnf⟩ := sat_append_split_c hsatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_c hE0
  obtain ⟨hE2, _⟩ := sat_append_split_c hE1
  obtain ⟨hE3, hsatDecl⟩ := sat_append_split_c hE2
  obtain ⟨_, hsatEnvRt⟩ := sat_append_split_c hE3
  -- Sat table for `sfLowerExtraSpecs Ψ`
  have hSatEx : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup Ψ)
  -- Extract shared `Γ.Has` witnesses from `lkUnivRtCoreEnv`
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_c hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_c mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hLCore (has_of_sat_mem_c hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_c mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_c hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_c mheapSpecs))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hDecCore : Γ.Has "lk_dec" lkDecCoreSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hBox : Γ.Has "lk_box" lkBoxSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hAllocCtor : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hStrH : Γ.Has "lk_string_hash" lkStringHashSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hNatBle : Γ.Has "lk_nat_ble" lkNatBleSpec :=
    hLRt (has_of_sat_mem_c hsatMpz (by mem_spec_c lkMpzCertSpecs))
  have hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec :=
    hLCore (has_of_sat_mem_c hsatObj (by mem_spec_c lkCoreLeanObjSpecs))
  have hEH : Γ.Has "lk_expr_hash" lkExprHashSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hNil : Γ.Has "lk_list_nil" lkListNilSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hLD : Γ.Has "lk_level_data" lkLevelDataSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hLH : Γ.Has "lk_level_hash" lkLevelHashSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hLMkD : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    hLCore (has_of_sat_mem_c hsatNmLv (by mem_spec_c lkCoreNameLevelSpecs))
  have hLitH : Γ.Has "lk_lit_hash" lkLitHashSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hAppData : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hMkSortC : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hMkConstC : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_c hsatExpr (by mem_spec_c lkCoreExprReplaceSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32) :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32) :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hGetAppN : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hNEqCore : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec :=
    hLCore (has_of_sat_mem_c hsatStr (by mem_spec_c lkCoreStrUpdatersSpecs))
  have hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hHashPair : Γ.Has "lk_hash_pair" lkHashPairSpec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hPsetInit : Γ.Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hPsetDest : Γ.Has "lk_pset_destroy" Runtime.ProofsContainers.lkPsetDestroySpec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hPsetCont0 : Γ.Has "lk_pset_contains" Runtime.ProofsContainers2.lkPsetContainsSpec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hPsetIns0 : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    hLCore (has_of_sat_mem_c hsatHm (by mem_spec_c lkCoreHashMapSpecs))
  have hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec :=
    hLCore (has_of_sat_mem_c hsatBase (by mem_spec_c lkCoreAlgBaseSpecs))
  have hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec :=
    hLCore (has_of_sat_mem_c hsatLi (by mem_spec_c lkCoreAlgLevelInstSpecs))
  have hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateSpec :=
    hLCore (has_of_sat_mem_c hsatLi (by mem_spec_c lkCoreAlgLevelInstSpecs))
  have hMapReh : Γ.Has "lk_expr_map_rehash" lkExprMapRehashSpec :=
    hLCore (has_of_sat_mem_c hsatEm (by mem_spec_c lkCoreAlgExprMapSpecs))
  have hPsetReh : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashSpec :=
    hLCore (has_of_sat_mem_c hsatEm (by mem_spec_c lkCoreAlgExprMapSpecs))
  -- Extract from `lkRuntimeCertEnv`
  have hBnSub : Γ.Has "bn_sub" bnSubSpec :=
    hLRt (has_of_sat_mem_c hsatBn (by mem_spec_c lkBnCertSpecs))
  have hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec :=
    hLRt (has_of_sat_mem_c hsatMpz (by mem_spec_c lkMpzCertSpecs))
  have hHmapInit : Γ.Has "lk_hmap_init" lkHmapInitSpec :=
    hLRt (has_of_sat_mem_c hsatCont (by mem_spec_c lkContainersCertSpecs))
  have hHmapDest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec :=
    hLRt (has_of_sat_mem_c hsatCont (by mem_spec_c lkContainersCertSpecs))
  have hHmapReh : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec :=
    hLRt (has_of_sat_mem_c hsatCont (by mem_spec_c lkContainersCertSpecs))
  have hHmapGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec :=
    hLRt (has_of_sat_mem_c hsatCont (by mem_spec_c lkContainersCertSpecs))
  -- Extract from `lkTcStateFullCertEnv`
  have hAsc : Γ.Has "lk_mk_ascii_str_u64" lkMkAsciiStrU64Spec :=
    hLTc (has_of_sat_mem_c hsatHlp (by mem_spec_c lkTcExtraHelpersSpecs))
  have hStrEqU64 : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec :=
    hLTc (has_of_sat_mem_c hsatHlp (by mem_spec_c lkTcExtraHelpersSpecs))
  have hNameStr1 : Γ.Has "lk_name_is_str1" lkNameIsStr1Spec :=
    hLTc (has_of_sat_mem_c hsatHlp (by mem_spec_c lkTcExtraHelpersSpecs))
  have hNameNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec :=
    hLTc (has_of_sat_mem_c hsatHlp (by mem_spec_c lkTcExtraHelpersSpecs))
  have hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec :=
    hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
  have hSyncEnv : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec :=
    hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
  have hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec :=
    hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
  have hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec :=
    hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
  have hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec :=
    hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
  have hListLen : Γ.Has "lk_list_length" lkListLengthSpec :=
    hLTc (has_of_sat_mem_c hsatDecl (by mem_spec_c lkEnvDeclFullSpecs))
  have hCinfoHV : Γ.Has "lk_cinfo_has_value" lkCinfoHasValueSpec :=
    hLTc (has_of_sat_mem_c hsatDecl (by mem_spec_c lkEnvDeclFullSpecs))
  have hCinfoNumLp : Γ.Has "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec :=
    hLTc (has_of_sat_mem_c hsatDecl (by mem_spec_c lkEnvDeclFullSpecs))
  have hCinfoVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec :=
    hLTc (has_of_sat_mem_c hsatDecl (by mem_spec_c lkEnvDeclFullSpecs))
  have hCinfoLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) :=
    hLTc (has_of_sat_mem_c hsatDecl (by mem_spec_c lkEnvDeclFullSpecs))
  have hNEqUp : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    hLTc (has_of_sat_mem_c hsatEnvRt (by mem_spec_c lkEnvRuntimeSpecs))
  have hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec :=
    hLTc (has_of_sat_mem_c hsatWhnf (by mem_spec_c lkEnvWhnfCertSpecs))
  -- Extract from `sfLowerExtraSpecs Ψ`
  have hDropAll : Γ.Has "lk_drop_children" lkDropChildrenExtAllSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hLitNatExt : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMkLitExt : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMkStrExt : Γ.Has "lk_name_mk_str" lkNameMkStrExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMkConstExt : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMkAppExt : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hConsExt : Γ.Has "lk_list_cons" lkListConsExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hC1Ext : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hC2Ext : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hNatSubExt : Γ.Has "lk_nat_sub" lkNatSubExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hInstLpExt : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hEqCoreExt : Γ.Has "lk_expr_eq_core" lkExprEqCoreExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hEqvExt : Γ.Has "lk_expr_eqv" lkExprEqvExtSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hHmapInsSem : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hLvlVis : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisLiveSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hLvlStruct : Γ.Has "lk_level_check_structural" lkLevelCheckStructuralLiveSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMapFind : Γ.Has "lk_expr_map_find" lkExprMapFindLiveSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hMapIns : Γ.Has "lk_expr_map_insert" (lkExprMapInsertLiveSpec lkDecExtCoreSpec) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hPsetOrd : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedLiveSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hPsetCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsLiveSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hFindDecl : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hGetLet : Γ.Has "lk_lctx_get_let_value" lkLctxGetLetValueSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hFindLoc : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hFindRt : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hIsDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hRevApp : Γ.Has "lk_apply_rev_args" (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hUCore : Γ.Has "lk_tc_unfold_definition_core" SfUnfoldCoreSpec :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hAppSpine : Γ.Has "lk_sf_tc_unfold_app_spine"
      (lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hTryAcc : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  have hAccel : Γ.Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) :=
    hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
  -- Wrap plain `Func.wp` into `TableImplRoInd` row
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_c (h xs m Q X hs)⟩
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h himp => lkDecExtCoreSpec_mono h himp
  have hUCoreM : SpecMono SfUnfoldCoreSpec :=
    lkTcUnfoldCoreLiveSpec_mono (lkTcIsDeltaSpec_mono lkSfEnvFindRtLocalSpec_mono)
      lkExprMapFindLiveSpec_mono lkExprInstantiateLParamsExtSpec_mono
      (lkExprMapInsertLiveSpec_mono hDecM) hDecM
  have hRevAppM : SpecMono (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    lkApplyRevArgsLiveSpec_mono (fun _ _ _ _ _ _ h himp => lkExprMkAppExtSpec_mono h himp)
  -- Assemble all 46 verified rows!
  dsimp only [TableImplRoInd, sfLowerExtraFns, sfLowerExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_drop_children_ext_all_wp Γ hDecChild hFree),
    wpRow (lk_dec_ext_core_wp Γ (fun xs m Q X h => hDropAll xs m Q X (Or.inl h))
      (fun xs m Q X h => hDropAll xs m Q X (Or.inr h)) hFree),
    wpRow (lk_lit_mk_nat_ext_wp Γ hDecExt hAllocCtor hSet),
    wpRow (lk_expr_mk_lit_ext_wp Γ hDecExt hAllocCtor hSet hSetU64 hMix hLitH hMkData),
    wpRow (lk_name_mk_str_ext_wp Γ hDecExt hAllocCtor hSet hSetU64 hMix hNH hStrH),
    wpRow (lk_expr_mk_const_ext_wp Γ hDecExt hAllocCtor hSet hSetU64 hMix hNH hLLH hLLF hMkData),
    wpRow (lk_expr_mk_app_ext_wp Γ hDecExt hED hAppData hAllocCtor hSet hSetU64),
    wpRow (lk_list_cons_ext_wp Γ hAllocCtor hDecExt hSet),
    wpRow (lk_mk_const_str1_ext_wp Γ hAsc hDecExt hAnon hMkStrExt hMkConstExt),
    wpRow (lk_mk_const_str2_ext_wp Γ hAsc hDecExt hAnon hMkStrExt hMkConstExt),
    wpRow (lk_level_mk_succ_ext_wp Γ hLD hDecExt hMix hLMkD hAllocCtor hSet hSetU64),
    wpRow (lk_expr_mk_sort_ext_wp Γ hDecExt hAllocCtor hSet hSetU64 hMix hLH hHM hHP hMkData),
    wpRow (lk_nat_sub_ext_wp Γ hNatBle hMalloc hBnSub hFinish),
    wpRow (lk_expr_instantiate_lparams_ext_wp Γ hMalloc hRealloc hFree hTag hInc hDecCore hGet
      hHasLP hMkSortC hMkConstC hLvlInst hLvlListInst hUnsh hRepInit hRepLk hRepIns hRepDes
      hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_expr_eq_core_ext_wp Γ hMalloc hRealloc hFree hTag hExcl hGet hNatBeq hNEqCore
      hLevEq hLLEq hEH hBI hND hLitEq hMdEq hPsetInit hPsetDest hPsetCont0 hPsetIns0),
    wpRow (lk_expr_eqv_ext_wp Γ hEqCoreExt),
    wpRow (lk_hmap_insert_sem_wp Γ hHashU64 hHmapReh),
    wpRow (lk_level_check_with_vis_live_wp Γ hMalloc hRealloc hFree hHmapGetOr hHmapInsSem
      hTag hGet hED hNEqCore hHead hTail),
    wpRow (lk_level_check_structural_live_wp Γ hMalloc hFree hHmapInit hHmapDest hLvlVis),
    wpRow (lk_str_lit_to_ctor_live_wp hTag hGet hStrSz hByte hBox hInc hDecExt hMalloc hFree
      hNil hLZero hConsExt hLitNatExt hMkLitExt hMkAppExt hC1Ext hC2Ext),
    wpRow (lk_expr_map_find_live_wp Γ hEH hHashU64 hEqvExt),
    wpRow (lk_expr_map_insert_live_wp Γ lkDecExtCoreSpec hDecM hMapReh hEH hHashU64 hEqvExt
      hInc hDecExt),
    wpRow (lk_expr_pset_contains_ordered_live_wp Γ hEH hHashPair hEqvExt),
    wpRow (lk_expr_pset_contains_live_wp Γ hEH hPsetOrd),
    wpRow (lk_expr_pset_insert_live_wp Γ hPsetCont hPsetReh hEH hHashPair hInc),
    wpRow (lk_lit_type_live_wp Γ lkNameMkStrExtSpec
      (fun _ _ _ _ _ _ h himp => lkNameMkStrExtSpec_mono h himp)
      lkExprMkConstExtSpec (fun _ _ _ _ _ _ h himp => lkExprMkConstExtSpec_mono h himp)
      hTag hAllocStr hMkStrExt hMkConstExt),
    wpRow (lk_is_str_oflist_app_wp Γ hTag hGet hNameStr1 hStrEqU64),
    wpRow (lk_lctx_find_decl_wp Γ hScal hGet hGetU64 hNH hNEqCore),
    wpRow (lk_lctx_find_decl_fvar_wp Γ hScal hTag hGet hFindDecl),
    wpRow (lk_lctx_is_let_fvar_wp Γ hFindFvar hTag),
    wpRow (lk_lctx_get_let_value_wp Γ hFindFvar hTag hGet),
    wpRow (lk_lctx_whnf_fvar_wp Γ hGetLet hInc),
    wpRow (lk_sf_env_is_quot_init_wp Γ),
    wpRow (lk_sf_env_find_local_wp Γ hNH hNEqUp),
    wpRow (lk_sf_env_find_rt_local_wp Γ hFindLoc),
    wpRow (lk_tc_check_level_wp Γ lkLevelCheckStructuralLiveSpec
      lkLevelCheckStructuralLiveSpec_mono hLvlStruct hSetErr),
    wpRow (lk_tc_is_nat_succ_live_wp Γ lkNatSubExtSpec lkNatSubExtSpec_mono
      (lkLitMkExtSpec 0) (fun _ _ _ _ _ _ h himp => lkLitMkExtSpec_mono h himp)
      lkExprMkLitExtSpec (fun _ _ _ _ _ _ h himp => lkExprMkLitExtSpec_mono h himp)
      hTag hGet hNatSubExt hSetErr hLitNatExt hMkLitExt hNameNatOp hInc),
    wpRow (lk_tc_is_delta_wp Γ lkSfEnvFindRtLocalSpec lkSfEnvFindRtLocalSpec_mono
      hGetAppFn hTag hGet hFindRt hCinfoHV hListLen hCinfoNumLp),
    wpRow (lk_apply_rev_args_live_wp Γ lkExprMkAppExtSpec
      (fun _ _ _ _ _ _ h himp => lkExprMkAppExtSpec_mono h himp) hInc hMkAppExt),
    wpRow (lk_tc_unfold_definition_core_live_wp Γ
      (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) (lkTcIsDeltaSpec_mono lkSfEnvFindRtLocalSpec_mono)
      lkExprMapFindLiveSpec lkExprMapFindLiveSpec_mono
      lkExprInstantiateLParamsExtSpec lkExprInstantiateLParamsExtSpec_mono
      (lkExprMapInsertLiveSpec lkDecExtCoreSpec) (lkExprMapInsertLiveSpec_mono hDecM)
      lkDecExtCoreSpec hDecM
      hTag hIsDelta hGet hSyncEnv hMapFind hSetErr hInc hCinfoVal hCinfoLps hInstLpExt
        hMapIns hDecExt),
    wpRow (lk_tc_unfold_definition_live_wp Γ SfUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hTag hGetAppFn hUCore hGetAppN hVAlloc hVFill hSetErr hVFree hDecExt hRevApp),
    wpRow (lk_sf_tc_unfold_app_spine_wp Γ SfUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hGetAppFn hUCore hGetAppN hVAlloc hVFill hSetErr hVFree hDecExt hRevApp),
    ⟨rfl, rfl, rfl, lk_cpp0_try_reduce_accel_wp ro Γ Ψ hScal hTag hGnd hGet hDecCore⟩,
    ⟨rfl, rfl, rfl, lk_cpp0_try_reduce_accel_gated_wp ro Γ Ψ hTryAcc⟩,
    ⟨rfl, rfl, rfl, lk_tc_accel_dispatch_wpRoInd ro Γ Ψ hScal hTag hGnd hMalloc hFree hSetErr
      hDecCore hTryGated⟩,
    wpRow (lk_sf_tc_unfold_definition_wp Γ (lkTcAccelDispatchSpec Ψ)
      (lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec))
      SfUnfoldCoreSpec lkDecExtCoreSpec
      (lkTcAccelDispatchSpec_mono hΨM)
      (lkSfTcUnfoldAppSpineSpec_mono hUCoreM hDecM hRevAppM) hUCoreM hDecM
      hAccel hDecExt hTag hAppSpine hUCore),
    trivial⟩

public section

/-! ## 4. Main Zero-Mock Compiled Soundness & Bundle Theorems (`[P0-5]`, `[P0-6]`) -/

/-- **Closed Zero-Mock Compiled Soundness (`sfLowerCompiledEnv_sound`)**:
EVERY call accepted by `sfLowerCompiledEnv Ψ` (across `lkUnivRtCoreEnv` + `lkRuntimeCertEnv` +
`lkTcStateFullCertEnv` + all `46` `sfLowerExtraFns`) is implemented by a real compiled function
`f ∈ sfLowerCompiledMod.fns` whose `.body` satisfies `Func.wpRoInd ro (sfLowerCompiledEnv Ψ) Ψ`!
(`0` externs, `0` exits, `0` mocks!) -/
theorem sfLowerCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfLowerCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfLowerCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with ((hCore | hRt) | hTc) | hEx
  · have hLenCore : lkUnivRtCoreMod.fns.length = lkUnivRtCoreSpecsTable.length := by
      have h0 := congrArg List.length lkCoreFullCertSpecs_sigs
      simp only [List.length_map] at h0
      simp only [lkUnivRtCoreMod, lkUnivRtCoreSpecsTable, lkUnivRtCoreExtraSpecs,
        List.length_append, List.length_cons, List.length_nil]
      omega
    have hTI := tableImpl_to_roInd (ro := ro) (Γ := sfLowerCompiledEnv Ψ) (Ψ := Ψ)
      (fun _ _ _ _ _ _ _ hx => Or.inl (Or.inl (Or.inl hx))) hLenCore lkUnivRtCoreMod_tableImpl
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := envOfTable_impl_sound hTI nm as bs xs m Q X hCore
    exact ⟨f, by dsimp only [sfLowerCompiledMod]; simp [hf], hfn, has, hrs, hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      moduleOk_ofTable_sound (ro := ro) (Γ := sfLowerCompiledEnv Ψ) (Ψ := Ψ)
        lkRuntimeCertMod_moduleOk lkRuntimeCertSpecs_sigs
        (fun _ _ _ _ _ _ _ hx => Or.inl (Or.inl (Or.inr hx))) nm as bs xs m Q X hRt
    exact ⟨f, by dsimp only [sfLowerCompiledMod]; simp [hf], hfn, has, hrs, hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      moduleOk_ofTable_sound (ro := ro) (Γ := sfLowerCompiledEnv Ψ) (Ψ := Ψ)
        lkTcStateFullCertMod_moduleOk lkTcStateFullCertSpecs_sigs
        (fun _ _ _ _ _ _ _ hx => Or.inl (Or.inr hx)) nm as bs xs m Q X hTc
    exact ⟨f, by dsimp only [sfLowerCompiledMod]; simp [hf], hfn, has, hrs, hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound (sfLowerExtraSpecs_tableImplRoInd ro Ψ hΨM) nm as bs xs m Q X hEx
    exact ⟨f, by dsimp only [sfLowerCompiledMod]; simp [hf], hfn, has, hrs, hwp⟩

/-- **Unified `SF-2a1` Compatibility (`sfLowerCompiledEnv_runtimeSpecs`)**:
ALL `26` `SF-2a1` `Runtime`/`Core` specs (`LkRuntimeCoreSpecs`) hold on `sfLowerCompiledEnv Ψ`! -/
theorem sfLowerCompiledEnv_runtimeSpecs (Ψ : CodeSpecEnv) :
    LkRuntimeCoreSpecs (sfLowerCompiledEnv Ψ) := by
  have h := lkUnivRtCoreEnv_specs
  have lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → (sfLowerCompiledEnv Ψ).Has nm S :=
    fun h' xs m Q X hs => Or.inl (Or.inl (Or.inl (h' xs m Q X hs)))
  exact
    { inc_has := lift h.inc_has, dec_has := lift h.dec_has, tag_has := lift h.tag_has
      ctorGet_has := lift h.ctorGet_has, natSizeInBytes_has := lift h.natSizeInBytes_has
      hasLooseBvars_has := lift h.hasLooseBvars_has, hasFvar_has := lift h.hasFvar_has
      getAppFn_has := lift h.getAppFn_has, normZero_has := lift h.normZero_has
      levelEquiv_has := lift h.levelEquiv_has, levelEq_has := lift h.levelEq_has
      levelMkSucc_has := lift h.levelMkSucc_has, exprMkSort_has := lift h.exprMkSort_has
      exprEqv_has := lift h.exprEqv_has, litEq_has := lift h.litEq_has
      litType_has := lift h.litType_has, nameEq_has := lift h.nameEq_has
      stringEq_has := lift h.stringEq_has, natBeq_has := lift h.natBeq_has
      natToU64Sat_has := lift h.natToU64Sat_has, exprData_has := lift h.exprData_has
      exprBinderInfo_has := lift h.exprBinderInfo_has
      exprGetAppNumArgs_has := lift h.exprGetAppNumArgs_has
      listHead_has := lift h.listHead_has, listTail_has := lift h.listTail_has
      box_has := lift h.box_has }

/-- **Zero-Mock Compiled `SfLowerCalleeEnv` Discharge (`sfLowerCalleeEnv_compiled`, `[P0-6]`)**:
Every single one of the `25` lower-layer externs in `SfLowerCalleeEnv` is directly satisfied by
the closed compiled environment `sfLowerCompiledEnv Ψ` (ZERO mocks!). -/
theorem sfLowerCalleeEnv_compiled (Ψ : CodeSpecEnv) :
    SfLowerCalleeEnv (sfLowerCompiledEnv Ψ) Ψ := by
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → (sfLowerCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs)))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → (sfLowerCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs))
  have hLExt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → (sfLowerCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_c
  obtain ⟨hT0, hsatSt⟩ := sat_append_split_c hSatTcAll
  obtain ⟨hT1, _⟩ := sat_append_split_c hT0
  obtain ⟨hT2, _⟩ := sat_append_split_c hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_c hT2
  obtain ⟨hE0, _⟩ := sat_append_split_c hsatEnv
  obtain ⟨_, hsatTbl⟩ := sat_append_split_c hE0
  have hSatEx : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup Ψ)
  exact
    { hSetErr := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hSyncEnv := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hIsEager := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hToProj := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hChkNat := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hChkLvl := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hBoolT := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hNatZ := hLTc (has_of_sat_mem_c hsatSt (by mem_spec_c lkTcStateClosedSpecs))
      hNatS := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hUnfold := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hSfUnfold := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hQuot := hLTc (has_of_sat_mem_c hsatTbl (by mem_spec_c lkEnvTableFullSpecs))
      hSfQuot := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hStrOfList := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hStrToCtor := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hLitTy := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hMapIns := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hMapFind := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hPsetIns := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hPsetCont := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hIsLet := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hFindFvar := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hCtorGet := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
      hWhnfFvar := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs))
      hAccel := hLExt (has_of_sat_mem_c hSatEx (by mem_spec_c sfLowerExtraSpecs)) }

/-- **End-to-End Zero-Mock Compiled Env Bundle (`sfTcLowerCicEnvBundle_compiled`, `[P0-6]`)**:
Discharges ALL `34` fields (`11` structural invariants + `23` externs) directly on the real
compiled C0/C++0 environment `sfLowerCompiledEnv Ψ` (ZERO mocks, analogous to `SF-2a1`'s
`lkUnivTcCicRuntimePart_compiled`!). -/
theorem sfTcLowerCicEnvBundle_compiled {cfg env lkenv Ψ} (hMeta : SfTcCicEnvMeta env lkenv) :
    SfTcLowerCicEnvBundle cfg env lkenv Ψ (sfLowerCompiledEnv Ψ) :=
  sfTcLowerCicEnvBundle_of_env hMeta (sfLowerCalleeEnv_compiled Ψ)

/-- Concrete positive witness: `sfMissCodeSpecEnv` (for `cfg.hooks ≠ 0#64` in `[P0-2]`) is
monotone, so `sfLowerCompiledEnv_sound ro sfMissCodeSpecEnv sfMissCodeSpecEnv_mono` discharges
100% of `sfLowerCompiledMod` concretely! -/
theorem sfMissCodeSpecEnv_mono : ∀ p as bs, SpecMono (sfMissCodeSpecEnv p as bs) := by
  intro p as bs xs m Q1 Q2 _ _ h himp
  unfold sfMissCodeSpecEnv at h ⊢
  split at h
  · rename_i hEq; cases hEq; exact himp _ _ h
  · exact False.elim h

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 envOr
#assert_std3 TableImplRoInd
#assert_std3 lkDropChildrenExtAllSpec
#assert_std3 lk_drop_children_ext_all_wp
#assert_std3 sfEnvFindRtFn
#assert_std3 sfLowerExtraFns
#assert_std3 sfLowerExtraSpecs
#assert_std3 sfLowerBaseEnv
#assert_std3 sfLowerCompiledEnv
#assert_std3 sfLowerCompiledMod
#assert_std3 sfLowerCompiledEnv_sound
#assert_std3 sfLowerCompiledEnv_runtimeSpecs
#assert_std3 sfLowerCalleeEnv_compiled
#assert_std3 sfTcLowerCicEnvBundle_compiled
#assert_std3 sfMissCodeSpecEnv_mono

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
