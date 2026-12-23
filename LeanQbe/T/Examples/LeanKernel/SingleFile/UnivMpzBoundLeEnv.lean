/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Closed `725`-Fn Compiled Environment (`SingleFile/UnivMpzBoundLeEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) zero-mock closed execution
environment (`725` unique real compiled C0 functions inside `sfMasterTcCbMod.fns`) augmenting
`sfTcMemSafeCompiledEnv Ψ` strictly via `envOr` with all `40` inclusive-MPZ (`LkHeapMpzBoundLe`)
compiled C0 specifications:

1. **`sfMpzBoundLeExtraSpecs` (`40` real compiled C0 functions, ALL already in
   `sfFullCompiledTcMod.fns`):** level ops (`add_offset`, `mk_imax_aux`, `finish_max`, `normalize`,
   `mk_max`, `mk_imax`, `is_geq_core`, `is_geq`, `is_equivalent`, `tc_level_list_equiv`,
   `check_with_vis`, `check_structural`, `tc_check_level`), level/expr instantiate
   (`lookup_param`, `level_instantiate`, `level_list_instantiate`, `expr_instantiate_lparams`),
   expr substitution/binding (`shift_loose_bvars_core`, `lift_loose_bvars`, `instantiate_from`,
   `instantiate_core`, `instantiate`, `instantiate_rev`, `instantiate1`, `cheap_beta_reduce`,
   `lower_loose_bvars`, `abstract`, `mk_binding`, `mk_pi`, `mk_lambda`), literal-to-ctor
   (`nat_lit_to_ctor`, `str_lit_to_ctor`), map/pset RC (`expr_map_{find,insert}`,
   `expr_pset_{contains_ordered,contains,insert}`), unfold (`tc_unfold_definition{_core}`),
   and nat-succ match (`tc_is_nat_succ`).
2. **Closed Zero-Mock `Func.wpRoInd` Soundness (`0` mocks, `0` externs, `0` exits!):**
   `sfMpzBoundLeCompiledEnv_sound` (`614` lower fns), `sfMpzBoundLeFullEnv_sound` (`102 + 614`),
   and `sfMpzBoundLeClosedEnv_sound` (ALL `725` unique real C0 fns in `sfMasterTcCbMod.fns`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
  (lkHashPairSpec lkHmapInitSpec lkHmapGetOrSpec lkHmapDestroySpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt (lkLevelNormLtSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkHmapInsertSemSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd (lkNatSubViewSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeqCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeEnv leaked arch imports: {arch.toList}"

private theorem wpRoInd_env_lift_le {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : ∀ nm a b x m0 P E, Γ1 nm a b x m0 P E → Γ2 nm a b x m0 P E)
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) : Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hle (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem envOfTable_impl_sound_le {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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
      rcases h with ⟨⟨rfl, rfl, rfl⟩, hs⟩ | ⟨_, htl⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X hs⟩
      · obtain ⟨g, hg, hgnm, has, hrs, hgwp⟩ := ih hrest nm as bs xs m Q X htl
        exact ⟨g, List.mem_cons_of_mem f hg, hgnm, has, hrs, hgwp⟩

private theorem sat_append_split_le {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_le {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_list_le" d:ident : tactic =>
  `(tactic| (dsimp only [$d:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem lkUnivRtCoreSpecs_nodup_le :
    (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h1 : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := lkCoreFullCertSpecs_nodup
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
    change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
  have hdisj : ∀ nm ∈ lkCoreFullCertSpecs.map SpecEntry.name,
      nm ∉ lkUnivRtCoreExtraSpecs.map SpecEntry.name := by
    intro nm hmem hin
    have hin' : nm = "lk_nat_size_in_bytes" ∨ nm = "lk_nat_to_u64_sat" := by
      simpa [lkUnivRtCoreExtraSpecs] using hin
    rcases hin' with rfl | rfl
    · exact absurd hmem (by decide)
    · exact absurd hmem (by decide)
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩

private theorem lkTcStateFullCertSpecs_nodup_le :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem sfLowerExtraSpecs_nodup_le (Ψ : CodeSpecEnv) :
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

private theorem sfAlgExprExtraSpecs_nodup_le :
    (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall"
      , "lk_expr_update_let", "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

private theorem sfAlgNatRecExtraSpecs_nodup_le :
    (sfAlgNatRecExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgNatRecExtraSpecs.map SpecEntry.name =
      [ "bn_bitwise", "lk_nat_beq", "lk_nat_ble", "lk_mpz_add_u64", "lk_mpz_add_mpz"
      , "lk_nat_succ", "lk_nat_add", "lk_nat_sub", "lk_nat_divmod", "lk_nat_div", "lk_nat_mod"
      , "lk_nat_gcd", "lk_nat_pow", "lk_nat_shl", "lk_nat_shr", "lk_nat_bitwise_slow"
      , "lk_nat_land", "lk_nat_lor", "lk_nat_lxor", "lk_expr_to_nat_val", "lk_nat_lit_to_ctor"
      , "lk_reduce_nat_binop", "lk_tc_is_constructor_app" ] := rfl
  rw [hEq]; decide

private theorem sfAlgLevelExtraSpecs_nodup_le :
    (sfAlgLevelExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgLevelExtraSpecs.map SpecEntry.name =
      [ "lk_level_mk_max_raw", "lk_level_mk_imax_raw", "lk_level_get_level_offset"
      , "lk_level_add_offset", "lk_level_mk_imax_aux", "lk_level_finish_max"
      , "lk_level_normalize", "lk_level_is_geq_core", "lk_level_is_geq"
      , "lk_level_is_equivalent", "lk_tc_level_list_equiv" ] := rfl
  rw [hEq]; decide

private theorem lkExprMapInsertAfterRcLeSpec_mono {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) {rt pool p key val m Q1 Q2}
    (h : lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m Q2 := by
  rcases h with ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hcap0, hent0, hesLen, hcapLt, hm, hmR, hk, hSlots, hOom, hInsE, hInsU⟩
  refine ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hcap0, hent0, hesLen, hcapLt, hm, hmR, hk, hSlots,
    fun r' m' hg hm' => himp _ _ (hOom r' m' hg hm'),
    fun dst hdst r' m1 hs0 hg hm1 =>
      lkCps_mono lkIncSpec_mono (hInsE dst hdst r' m1 hs0 hg hm1) fun () m2 ⟨R2, hm2, h2⟩ =>
        ⟨R2, hm2, lkCps_mono lkIncSpec_mono h2 fun () m3 ⟨R3, hm3, h3⟩ =>
          ⟨R3, hm3, fun m4 hm4 => himp _ _ (h3 m4 hm4)⟩⟩,
    fun dst hdst r' m1 hsne hh heqv hg hm1 =>
      lkCps_mono lkIncSpec_mono (hInsU dst hdst r' m1 hsne hh heqv hg hm1)
        fun () m2 ⟨R2, hm2, h2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkCps_mono hDecM (h2 m3 hm3) fun _ m4 hq => himp _ _ hq⟩⟩

private theorem lkSfEnvFindRtLocalSpec_mono_le : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem lkTcIsDeltaSpec_mono_le {SF : Spec [i64, i64, i64, i64] [i64]}
    (hSF : SpecMono SF) : SpecMono (lkTcIsDeltaSpec SF) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcIsDeltaSpec] at h ⊢
  refine lkCps_mono lkExprGetAppFnSpec_mono h fun (f, ()) _ h1 => ?_
  refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right ht] at h2 ⊢
    rcases h2 with ⟨st, envP, R1, hm1, h3⟩; refine ⟨st, envP, R1, hm1, ?_⟩
    by_cases he : envP = 0#64
    · rw [ite_eq_left he] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he] at h3 ⊢
      rcases h3 with ⟨rt, pool, R2, hm2, h4⟩; refine ⟨rt, pool, R2, hm2, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
      refine lkCps_mono hSF h5 fun (ci, ()) _ h6 => ?_; dsimp only at h6 ⊢
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h6 ⊢; exact himp _ _ h6
      · rw [ite_eq_right hci] at h6 ⊢
        refine lkCps_mono lkCinfoHasValueSpec_mono h6 fun (hv, ()) _ h7 => ?_; dsimp only at h7 ⊢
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

private theorem lkTcUnfoldCoreLiveSpec_mono_le {SDelta : Spec [i64, i64] [i64]}
    {SMapFind : Spec [i64, i64, i64, i64] [i64]}
    {SInstLp : Spec [i64, i64, i64, i64, i64] [i64]}
    {SMapIns : Spec [i64, i64, i64, i64, i64] [i32]} {SDec : Spec [i64, i64] [i32]}
    (hDeltaM : SpecMono SDelta) (hMapFindM : SpecMono SMapFind) (hInstLpM : SpecMono SInstLp)
    (hMapInsM : SpecMono SMapIns) (hDecM : SpecMono SDec) :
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
      rcases h2 with ⟨st, rt, pool, R, hm, h3⟩; refine ⟨st, rt, pool, R, hm, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4 ⊢
      by_cases hsc : (us &&& 1#64) = 0#64
      · rw [ite_eq_left hsc] at h4 ⊢
        refine lkCps_mono lkTcSyncEnvSpec_mono h4 fun () _ h5 => ?_
        refine lkCps_mono hMapFindM h5 fun (hit, ()) _ h6 => ?_; dsimp only at h6 ⊢
        by_cases h2h : hit = 2#64
        · rw [ite_eq_left h2h] at h6 ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h6 fun () _ hq => himp _ _ hq
        · rw [ite_eq_right h2h] at h6 ⊢
          by_cases hhit : hit ≠ 0#64
          · rw [ite_eq_left hhit] at h6 ⊢
            exact lkCps_mono lkIncSpec_mono h6 fun () _ hq => himp _ _ hq
          · rw [ite_eq_right hhit] at h6 ⊢
            refine lkCps_mono lkCinfoValueOrNullSpec_mono h6 fun (val, ()) _ h7 => ?_
            refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h7 fun (lps, ()) _ h8 => ?_
            refine lkCps_mono hInstLpM h8 fun (res, ()) _ h9 => ?_; dsimp only at h9 ⊢
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h9 ⊢
              exact lkCps_mono lkTcSetErrSpec_mono h9 fun () _ hq => himp _ _ hq
            · rw [ite_eq_right hr0] at h9 ⊢
              refine lkCps_mono hMapInsM h9 fun (ins, ()) _ h10 => ?_; dsimp only at h10 ⊢
              by_cases h2i : ins = 2#32
              · rw [ite_eq_left h2i] at h10 ⊢
                refine lkCps_mono hDecM h10 fun _ _ h11 => ?_
                exact lkCps_mono lkTcSetErrSpec_mono h11 fun () _ hq => himp _ _ hq
              · rw [ite_eq_right h2i] at h10 ⊢; exact himp _ _ h10
      · rw [ite_eq_right hsc] at h4 ⊢
        exact lkCps_mono lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 =>
          lkCps_mono lkIncSpec_mono h5 fun () _ hq => himp _ _ hq

private theorem lkApplyRevArgsLiveSpec_mono_le {SMkApp : Spec [i64, i64, i64] [i64]}
    (hMkAppM : SpecMono SMkApp) : SpecMono (lkApplyRevArgsLiveSpec SMkApp) := by
  have hLoop : ∀ rem rt raw cur m Q1 Q2,
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q1 m → (∀ r m', Q1 r m' → Q2 r m') →
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q2 m := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ h himp; exact himp _ _ h
    | succ r ih =>
      intro rt raw cur m Q1 Q2 ⟨arg, R0, hm0, hInc⟩ himp
      exact ⟨arg, R0, hm0, lkCps_mono lkIncSpec_mono hInc fun () _ hApp =>
        lkCps_mono hMkAppM hApp fun (nxt, ()) _ hbr => by
          dsimp only at hbr ⊢; by_cases h0 : nxt = 0#64
          · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
          · rw [ite_eq_right h0] at hbr ⊢; exact ih _ _ _ _ _ _ hbr himp⟩
  rintro ⟨rt, f, data, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hlt, hL⟩ himp
  exact ⟨hlt, hLoop sz.toNat rt data f m Q1 Q2 hL himp⟩

public section

/-! ## 1. `SpecMono` & Unfold-Le Specs -/

/-- `SpecMono` for `lkLevelCheckStructuralLeSpec`. -/
theorem lkLevelCheckStructuralLeSpec_mono : SpecMono lkLevelCheckStructuralLeSpec := by
  rintro ⟨rt, pool, l, lpsP, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨hrt0, H, uE, lps, ext, F, hmpz, hcs, hu, hlps, huN, hlpsN, hExtFr, hm, hQ⟩ himp
  exact ⟨hrt0, H, uE, lps, ext, F, hmpz, hcs, hu, hlps, huN, hlpsN, hExtFr, hm,
    fun undef m' h0 hne hm' => himp _ _ (hQ undef m' h0 hne hm')⟩

/-- `SpecMono` for `lkExprMapFindRcLeSpec`. -/
theorem lkExprMapFindRcLeSpec_mono : SpecMono lkExprMapFindRcLeSpec := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
      hwf, hm0, hmR, hk, hSlots, hQ⟩ himp
  exact ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hm0, hmR, hk, hSlots, fun r regs' m' hg hm' hr => himp _ _ (hQ r regs' m' hg hm' hr)⟩

/-- `SpecMono` for `lkExprMapInsertRcLeSpec SDec`. -/
theorem lkExprMapInsertRcLeSpec_mono {SDec : Spec [i64, i64] [i32]} (hDecM : SpecMono SDec) :
    SpecMono (lkExprMapInsertRcLeSpec SDec) := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m Q1 Q2 _ _ ⟨entries, cap, len, R0, hm0, hbr⟩ himp
  refine ⟨entries, cap, len, R0, hm0, ?_⟩
  by_cases hcap0 : cap = 0#64
  · rw [ite_eq_left hcap0] at hbr ⊢
    refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hok0 : ok = 0#64
    · rw [ite_eq_left hok0] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok0] at h1 ⊢; exact lkExprMapInsertAfterRcLeSpec_mono hDecM h1 himp
  · rw [ite_eq_right hcap0] at hbr ⊢
    by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgrow] at hbr ⊢
      refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hok0] at h1 ⊢; exact lkExprMapInsertAfterRcLeSpec_mono hDecM h1 himp
    · rw [ite_eq_right hgrow] at hbr ⊢; exact lkExprMapInsertAfterRcLeSpec_mono hDecM hbr himp

/-- Inclusive-MPZ exact-RC spec of `lk_tc_unfold_definition_core` backed by
`lkExprMapFindRcLeSpec`, `lkExprInstantiateLParamsLeSpec`, `lkExprMapInsertRcLeSpec`, and
`lkDecExtCoreSpec` (100% reachable-MPZ compatible!). -/
abbrev sfMsUnfoldCoreLe2Spec : Spec [i64, i64] [i64] :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindRcLeSpec
    lkExprInstantiateLParamsLeSpec (lkExprMapInsertRcLeSpec lkDecExtCoreSpec) lkDecExtCoreSpec

/-- Inclusive-MPZ exact-RC spec of `lk_tc_unfold_definition` backed by `sfMsUnfoldCoreLe2Spec`,
`lkDecExtCoreSpec`, and `lkApplyRevArgsLiveSpec lkExprMkAppExtSpec`. -/
abbrev sfMsUnfoldDefLe2Spec : Spec [i64, i64] [i64] :=
  lkTcUnfoldDefinitionLiveSpec sfMsUnfoldCoreLe2Spec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

/-- Inclusive-MPZ exact-RC spec of `lk_tc_is_nat_succ` backed by `lkNatSubViewSpec`,
`lkLitMkExtSpec 0`, and `lkExprMkLitExtSpec` (100% reachable-MPZ compatible!). -/
abbrev sfMsIsNatSuccLeSpec : Spec [i64, i64] [i64] :=
  lkTcIsNatSuccLiveSpec lkNatSubViewSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec

/-! ## 2. Closed Zero-Mock `725`-Fn Inclusive-MPZ Compiled Environment (`sfMpzBoundLeClosedEnv`) -/

/-- All `40` real compiled C0 functions receiving inclusive-MPZ (`LkHeapMpzBoundLe`) upgrades in
Wave-E6 (`0` new C0 functions — EVERY function is ALREADY in `sfFullCompiledTcMod.fns`!). -/
@[expose] def sfMpzBoundLeExtraFns : List Fn :=
  [ lk_level_add_offset, lk_level_mk_imax_aux, lk_level_finish_max, lk_level_normalize
  , lk_level_mk_max, lk_level_mk_imax, lk_level_is_geq_core, lk_level_is_geq
  , lk_level_is_equivalent, lk_tc_level_list_equiv, lk_level_check_with_vis
  , lk_level_check_structural, lk_tc_check_level, lk_level_lookup_param, lk_level_instantiate
  , lk_level_list_instantiate, lk_expr_instantiate_lparams, lk_expr_shift_loose_bvars_core
  , lk_expr_lift_loose_bvars, lk_expr_instantiate_from, lk_expr_instantiate_core
  , lk_expr_instantiate, lk_expr_instantiate_rev, lk_expr_instantiate1
  , lk_expr_cheap_beta_reduce, lk_expr_lower_loose_bvars, lk_expr_abstract
  , lk_lctx_mk_binding, lk_lctx_mk_pi, lk_lctx_mk_lambda, lk_nat_lit_to_ctor, lk_str_lit_to_ctor
  , lk_expr_map_find, lk_expr_map_insert, lk_expr_pset_contains_ordered, lk_expr_pset_contains
  , lk_expr_pset_insert, lk_tc_unfold_definition_core, lk_tc_unfold_definition
  , lk_tc_is_nat_succ ]

/-- Exact `40`-entry inclusive-MPZ specification table matching `sfMpzBoundLeExtraFns` 1-to-1! -/
@[expose] def sfMpzBoundLeExtraSpecs : List SpecEntry :=
  [ ⟨"lk_level_add_offset", [i64, i64, i64], [i64], lkLevelAddOffsetLeSpec, false⟩
  , ⟨"lk_level_mk_imax_aux", [i64, i64, i64, i64], [i64], lkLevelMkIMaxAuxLeSpec, false⟩
  , ⟨"lk_level_finish_max", [i64, i64, i64, i64, i64], [i64], lkLevelFinishMaxLeSpec, false⟩
  , ⟨"lk_level_normalize", [i64, i64, i64], [i64], lkLevelNormalizeLeSpec, false⟩
  , ⟨"lk_level_mk_max", [i64, i64, i64, i64], [i64], lkLevelMkMaxLeSpec, false⟩
  , ⟨"lk_level_mk_imax", [i64, i64, i64, i64], [i64], lkLevelMkIMaxLeSpec, false⟩
  , ⟨"lk_level_is_geq_core", [i64, i64, i64, i64], [i32], lkLevelIsGeqCoreLeSpec, false⟩
  , ⟨"lk_level_is_geq", [i64, i64, i64, i64], [i32], lkLevelIsGeqLeSpec, false⟩
  , ⟨"lk_level_is_equivalent", [i64, i64, i64, i64], [i32], lkLevelIsEquivalentLeSpec, false⟩
  , ⟨"lk_tc_level_list_equiv", [i64, i64, i64], [i32], lkTcLevelListEquivLeSpec, false⟩
  , ⟨"lk_level_check_with_vis", [i64, i64, i64, i64, i64], [i64], lkLevelCheckWithVisLeSpec, false⟩
  , ⟨"lk_level_check_structural", [i64, i64, i64, i64], [i64], lkLevelCheckStructuralLeSpec, false⟩
  , ⟨"lk_tc_check_level", [i64, i64], [i32], lkTcCheckLevelSpec lkLevelCheckStructuralLeSpec, false⟩
  , ⟨"lk_level_lookup_param", [i64, i64, i64, i64], [i64], lkLevelLookupParamLeSpec, false⟩
  , ⟨"lk_level_instantiate", [i64, i64, i64, i64, i64], [i64], lkLevelInstantiateLeSpec, false⟩
  , ⟨"lk_level_list_instantiate", [i64, i64, i64, i64, i64], [i64],
      lkLevelListInstantiateLeSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64],
      lkExprInstantiateLParamsLeSpec, false⟩
  , ⟨"lk_expr_shift_loose_bvars_core", [i64, i64, i64, i64, i32], [i64],
      lkExprShiftLooseBVarsCoreLeSpec, false⟩
  , ⟨"lk_expr_lift_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLiftLooseBVarsLeSpec, false⟩
  , ⟨"lk_expr_instantiate_from", [i64, i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateFromLeSpec, false⟩
  , ⟨"lk_expr_instantiate_core", [i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateCoreLeSpec, false⟩
  , ⟨"lk_expr_instantiate", [i64, i64, i64, i64], [i64], lkExprInstantiateLeSpec, false⟩
  , ⟨"lk_expr_instantiate_rev", [i64, i64, i64, i64], [i64], lkExprInstantiateRevLeSpec, false⟩
  , ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], lkExprInstantiate1LeSpec, false⟩
  , ⟨"lk_expr_cheap_beta_reduce", [i64, i64], [i64], lkExprCheapBetaReduceLeSpec, false⟩
  , ⟨"lk_expr_lower_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLowerLooseBVarsLeSpec, false⟩
  , ⟨"lk_expr_abstract", [i64, i64, i64, i64, i64], [i64], lkExprAbstractLeSpec, false⟩
  , ⟨"lk_lctx_mk_binding", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkBindingLeSpec, false⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkPiLeSpec, false⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkLambdaLeSpec, false⟩
  , ⟨"lk_nat_lit_to_ctor", [i64, i64, i64], [i64], lkNatLitToCtorLeSpec, false⟩
  , ⟨"lk_str_lit_to_ctor", [i64, i64], [i64], lkStrLitToCtorLeSpec, false⟩
  , ⟨"lk_expr_map_find", [i64, i64, i64, i64], [i64], lkExprMapFindRcLeSpec, false⟩
  , ⟨"lk_expr_map_insert", [i64, i64, i64, i64, i64], [i32],
      lkExprMapInsertRcLeSpec lkDecExtCoreSpec, false⟩
  , ⟨"lk_expr_pset_contains_ordered", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsOrderedRcLeSpec, false⟩
  , ⟨"lk_expr_pset_contains", [i64, i64, i64, i64, i64], [i32], lkExprPsetContainsRcLeSpec, false⟩
  , ⟨"lk_expr_pset_insert", [i64, i64, i64, i64, i64], [i32], lkExprPsetInsertRcLeSpec, false⟩
  , ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], sfMsUnfoldCoreLe2Spec, false⟩
  , ⟨"lk_tc_unfold_definition", [i64, i64], [i64], sfMsUnfoldDefLe2Spec, false⟩
  , ⟨"lk_tc_is_nat_succ", [i64, i64], [i64], sfMsIsNatSuccLeSpec, false⟩ ]

/-- **Closed Zero-Mock Inclusive-MPZ Lower Environment (`sfMpzBoundLeCompiledEnv Ψ`)**:
joins `sfTcMemSafeCompiledEnv Ψ` (`614` unique real C0 lower fns) with `sfMpzBoundLeExtraSpecs`
(`40` inclusive-MPZ upgrades on existing fns of `sfFullCompiledTcMod.fns`) strictly via `envOr`! -/
abbrev sfMpzBoundLeCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfTcMemSafeCompiledEnv Ψ) (Env.ofTable sfMpzBoundLeExtraSpecs)

/-- **Closed Zero-Mock `102 + 614`-Unique-Fn TypeChecker Execution Environment
(`sfMpzBoundLeFullEnv Ψ`)**: executes ALL `102` cyclic `lkTcFullRecMod` functions over unshadowed
`sfMpzBoundLeCompiledEnv Ψ` (`0` mocks, `0` externs, `0` exits!). -/
abbrev sfMpzBoundLeFullEnv (Ψ : CodeSpecEnv) : Env :=
  Env.override (lkTcFullRecMod.fns.map Fn.name)
    (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfMpzBoundLeCompiledEnv Ψ))
      (sfMpzBoundLeCompiledEnv Ψ))
    (sfMpzBoundLeCompiledEnv Ψ)

/-- **Closed Zero-Mock Unified `725`-Fn Execution Environment (`sfMpzBoundLeClosedEnv ro Ψ`)**:
joins `sfMpzBoundLeFullEnv Ψ` (`102 + 614` fns) AND `sfMasterTcCbClosedEnv ro Ψ` (`9` callback
wrappers + `102 + 614` fns) strictly inside `sfMasterTcCbMod.fns` (`725` unique real C0 fns,
`0` mocks, `0` externs, `0` exits!). -/
abbrev sfMpzBoundLeClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  envOr (sfMpzBoundLeFullEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ)

theorem sfMpzBoundLeExtraFns_sub_mod :
    ∀ f ∈ sfMpzBoundLeExtraFns, f ∈ sfFullCompiledTcMod.fns := by
  have hLAsm : ∀ f, f ∈ sfLowerCompiledMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hf)))))
  have hLNat : ∀ f, f ∈ sfAlgNatRecExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf)))
  have hLExpr : ∀ f, f ∈ sfAlgExprExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf))
  have hLLctx : ∀ f, f ∈ sfAlgLctxExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_right _ hf)
  have hLLvl : ∀ f, f ∈ sfAlgLevelExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_right _ hf
  have hLCoreFull : ∀ f, f ∈ lkCoreFullCertMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLAsm f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
  have hLCore : ∀ f, f ∈ lkCoreCertMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLCoreFull f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
  have hLEx : ∀ f, f ∈ sfLowerExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLAsm f (List.mem_append_right _ hf)
  intro f hf
  dsimp only [sfMpzBoundLeExtraFns] at hf
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLvl _ (by mem_list_le sfAlgLevelExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hLCore _ (List.mem_append_right _ (by mem_list_le lkCoreStrUpdaters_fns))
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hLCoreFull _ (List.mem_append_left _ (List.mem_append_right _
      (by mem_list_le lkCoreAlgLevelInst_fns)))
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hLCoreFull _ (List.mem_append_left _ (List.mem_append_right _
      (by mem_list_le lkCoreAlgLevelInst_fns)))
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLExpr _ (by mem_list_le sfAlgExprExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLctx _ (by mem_list_le sfAlgLctxExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLctx _ (by mem_list_le sfAlgLctxExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLctx _ (by mem_list_le sfAlgLctxExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLctx _ (by mem_list_le sfAlgLctxExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLLctx _ (by mem_list_le sfAlgLctxExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLNat _ (by mem_list_le sfAlgNatRecExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  rcases List.mem_cons.mp hf with rfl | hf; · exact hLEx _ (by mem_list_le sfLowerExtraFns)
  exact False.elim (List.not_mem_nil hf)

theorem sfMpzBoundLeExtraSpecs_nodup :
    (sfMpzBoundLeExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfMpzBoundLeExtraSpecs.map SpecEntry.name =
      [ "lk_level_add_offset", "lk_level_mk_imax_aux", "lk_level_finish_max", "lk_level_normalize"
      , "lk_level_mk_max", "lk_level_mk_imax", "lk_level_is_geq_core", "lk_level_is_geq"
      , "lk_level_is_equivalent", "lk_tc_level_list_equiv", "lk_level_check_with_vis"
      , "lk_level_check_structural", "lk_tc_check_level", "lk_level_lookup_param"
      , "lk_level_instantiate", "lk_level_list_instantiate", "lk_expr_instantiate_lparams"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars", "lk_expr_instantiate_from"
      , "lk_expr_instantiate_core", "lk_expr_instantiate", "lk_expr_instantiate_rev"
      , "lk_expr_instantiate1", "lk_expr_cheap_beta_reduce", "lk_expr_lower_loose_bvars"
      , "lk_expr_abstract", "lk_lctx_mk_binding", "lk_lctx_mk_pi", "lk_lctx_mk_lambda"
      , "lk_nat_lit_to_ctor", "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition", "lk_tc_is_nat_succ" ] := rfl
  rw [hEq]; decide

end

private theorem sfMpzBoundLeExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfMpzBoundLeCompiledEnv Ψ) Ψ
      sfMpzBoundLeExtraFns sfMpzBoundLeExtraSpecs := by
  let Γ := sfMpzBoundLeCompiledEnv Ψ
  have hLMemSafe : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfTcMemSafeCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLTot : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfTcTotalTermCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLMemSafe (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLFull : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfFullCompiledTcEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLTot (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLAsm : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAssemblyCoreCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAssemblyCore_lift_full h)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLAsm (fun xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs)))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLAsm (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLAlgN : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgNatRecExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAlgNatRec_lift_full (fun xs m Q X hs => Or.inr (h xs m Q X hs)))
  have hLAlgE : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAlgExpr_lift_full (fun xs m Q X hs => Or.inr (h xs m Q X hs)))
  have hLAlgLvl : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgLevelExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAlgLevel_lift_full (fun xs m Q X hs => Or.inr (h xs m Q X hs)))
  have hLAlgX : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfTcTotalTermAlgExtSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLTot (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLSelf : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfMpzBoundLeExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_le
  obtain ⟨hsatFull, _⟩ := sat_append_split_le hsatUniv
  obtain ⟨hF0, hsatEm⟩ := sat_append_split_le hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_le hF0
  obtain ⟨hF2, hsatBase⟩ := sat_append_split_le hF1
  obtain ⟨hsatCore, hsatHm⟩ := sat_append_split_le hF2
  obtain ⟨hC0, hsatStr⟩ := sat_append_split_le hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_le hC0
  obtain ⟨hC2, hsatNmLv⟩ := sat_append_split_le hC1
  obtain ⟨hsatMh, hsatLo⟩ := sat_append_split_le hC2
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨_, hsatCont⟩ := sat_append_split_le hSatRtAll
  have hsatTc : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_le
  obtain ⟨ht0, _⟩ := sat_append_split_le hsatTc
  obtain ⟨ht1, _⟩ := sat_append_split_le ht0
  obtain ⟨ht2, _⟩ := sat_append_split_le ht1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_le ht2
  obtain ⟨he0, _⟩ := sat_append_split_le hsatEnv
  obtain ⟨he1, _⟩ := sat_append_split_le he0
  obtain ⟨he2, _⟩ := sat_append_split_le he1
  obtain ⟨he3, hsatDecl⟩ := sat_append_split_le he2
  obtain ⟨_, hsatEnvRt⟩ := sat_append_split_le he3
  have hsatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_le Ψ)
  have hsatAlgN : (Env.ofTable sfAlgNatRecExtraSpecs).Sat sfAlgNatRecExtraSpecs :=
    Env.Sat.ofTable_self sfAlgNatRecExtraSpecs_nodup_le
  have hsatAlgE : (Env.ofTable sfAlgExprExtraSpecs).Sat sfAlgExprExtraSpecs :=
    Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup_le
  have hsatAlgLvl : (Env.ofTable sfAlgLevelExtraSpecs).Sat sfAlgLevelExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLevelExtraSpecs_nodup_le
  have hsatAlgX : (Env.ofTable sfTcTotalTermAlgExtSpecs).Sat sfTcTotalTermAlgExtSpecs :=
    Env.Sat.ofTable_self sfTcTotalTermAlgExtSpecs_nodup
  have hsatSelf : (Env.ofTable sfMpzBoundLeExtraSpecs).Sat sfMpzBoundLeExtraSpecs :=
    Env.Sat.ofTable_self sfMpzBoundLeExtraSpecs_nodup
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEx := sfAssemblyCore_extraCompiledSpecs Ψ
  have hW := sfAssemblyCore_whnfRecCompiledSpecs Ψ
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_le hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_list_le mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    hLCore (has_of_sat_mem_le hsatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_list_le mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_le hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_list_le mheapSpecs))
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (has_of_sat_mem_le hsatLo (by mem_list_le lkCoreLeanObjSpecs))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    hLCore (has_of_sat_mem_le hsatLo (by mem_list_le lkCoreLeanObjSpecs))
  have hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec :=
    hLCore (has_of_sat_mem_le hsatLo (by mem_list_le lkCoreLeanObjSpecs))
  have hStrByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec :=
    hLCore (has_of_sat_mem_le hsatLo (by mem_list_le lkCoreLeanObjSpecs))
  have hExprData : Γ.Has "lk_expr_data" lkExprDataSpec :=
    hLCore (has_of_sat_mem_le hsatLo (by mem_list_le lkCoreLeanObjSpecs))
  have hListNil : Γ.Has "lk_list_nil" lkListNilSpec :=
    hLCore (has_of_sat_mem_le hsatNmLv (by mem_list_le lkCoreNameLevelSpecs))
  have hListHead : Γ.Has "lk_list_head" lkListHeadSpec :=
    hLCore (has_of_sat_mem_le hsatNmLv (by mem_list_le lkCoreNameLevelSpecs))
  have hListTail : Γ.Has "lk_list_tail" lkListTailSpec :=
    hLCore (has_of_sat_mem_le hsatNmLv (by mem_list_le lkCoreNameLevelSpecs))
  have hLvlZero : Γ.Has "lk_level_zero" lkLevelZeroSpec :=
    hLCore (has_of_sat_mem_le hsatNmLv (by mem_list_le lkCoreNameLevelSpecs))
  have hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    hLCore (has_of_sat_mem_le hsatNmLv (by mem_list_le lkCoreNameLevelSpecs))
  have hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hHasEM : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_le hsatExpr (by mem_list_le lkCoreExprReplaceSpecs))
  have hLvlCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hLvlGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hLvlIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hLvlNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hLvlEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hLvlSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec :=
    hLCore (has_of_sat_mem_le hsatHm (by mem_list_le lkCoreHashMapSpecs))
  have hHashPair : Γ.Has "lk_hash_pair" lkHashPairSpec :=
    hLCore (has_of_sat_mem_le hsatHm (by mem_list_le lkCoreHashMapSpecs))
  have hNormLt : Γ.Has "lk_level_norm_lt" lkLevelNormLtSpec :=
    hLCore (has_of_sat_mem_le hsatBase (by mem_list_le lkCoreAlgBaseSpecs))
  have hsatExU : (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Sat (sfUnifiedExtraSpecs Ψ) := by
    refine Env.Sat.ofTable_self ?_
    have hEq : (sfUnifiedExtraSpecs Ψ).map SpecEntry.name =
        [ "lk_expr_eq_core", "lk_expr_eqv", "lk_nat_sub", "lk_tc_is_nat_succ", "lk_expr_map_rehash"
        , "lk_expr_map_insert", "lk_expr_map_find", "lk_expr_pset_contains_ordered"
        , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_tc_unfold_definition_core"
        , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_expr_pset_rehash"
        , "lk_sf_tc_unfold_definition" ] := rfl
    rw [hEq]; decide
  have hPsetReh : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashRcSpec :=
    hLExU (has_of_sat_mem_le hsatExU (by mem_list_le sfUnifiedExtraSpecs))
  have hHmapInit : Γ.Has "lk_hmap_init" lkHmapInitSpec :=
    hLRt (has_of_sat_mem_le hsatCont (by mem_list_le lkContainersCertSpecs))
  have hHmapGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec :=
    hLRt (has_of_sat_mem_le hsatCont (by mem_list_le lkContainersCertSpecs))
  have hHmapDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec :=
    hLRt (has_of_sat_mem_le hsatCont (by mem_list_le lkContainersCertSpecs))
  have hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    hLTc (has_of_sat_mem_le hsatEnvRt (by mem_list_le lkEnvRuntimeSpecs))
  have hCinfoVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec :=
    hLTc (has_of_sat_mem_le hsatDecl (by mem_list_le lkEnvDeclFullSpecs))
  have hCinfoLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) :=
    hLTc (has_of_sat_mem_le hsatDecl (by mem_list_le lkEnvDeclFullSpecs))
  have hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hCons : Γ.Has "lk_list_cons" lkListConsExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hC1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hHmapIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hRevApp : Γ.Has "lk_apply_rev_args" (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    hLExLow (has_of_sat_mem_le hsatExLow (by mem_list_le sfLowerExtraSpecs))
  have hNatSub : Γ.Has "lk_nat_sub" lkNatSubViewSpec :=
    hLAlgN (has_of_sat_mem_le hsatAlgN (by mem_list_le sfAlgNatRecExtraSpecs))
  have hToNat : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec :=
    hLAlgN (has_of_sat_mem_le hsatAlgN (by mem_list_le sfAlgNatRecExtraSpecs))
  have hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hMkFor : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hMkMaxRaw : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawExtSpec :=
    hLAlgLvl (has_of_sat_mem_le hsatAlgLvl (by mem_list_le sfAlgLevelExtraSpecs))
  have hMkIMaxRaw : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawExtSpec :=
    hLAlgLvl (has_of_sat_mem_le hsatAlgLvl (by mem_list_le sfAlgLevelExtraSpecs))
  have hGLOffLvl : Γ.Has "lk_level_get_level_offset"
      UnivAlgLevelWpBase.lkLevelGetLevelOffsetLiveSpec :=
    hLAlgLvl (has_of_sat_mem_le hsatAlgLvl (by mem_list_le sfAlgLevelExtraSpecs))
  have hGLOffExpr : Γ.Has "lk_level_get_level_offset"
      UnivAlgExprWpCtors.lkLevelGetLevelOffsetLiveSpec :=
    hLAlgE (has_of_sat_mem_le hsatAlgE (by mem_list_le sfAlgExprExtraSpecs))
  have hNEqCore : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec :=
    hLCore (has_of_sat_mem_le hsatStr (by mem_list_le lkCoreStrUpdatersSpecs))
  have hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarHeapSpec :=
    hLAlgX (has_of_sat_mem_le hsatAlgX (by mem_list_le sfTcTotalTermAlgExtSpecs))
  have hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hFinMax : Γ.Has "lk_level_finish_max" lkLevelFinishMaxLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hGeqCore : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hEquiv : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hWithVis : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hChkStr : Γ.Has "lk_level_check_structural" lkLevelCheckStructuralLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hLvInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hLLInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hInstLp : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hShift : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hInstFrom : Γ.Has "lk_expr_instantiate_from" lkExprInstantiateFromLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hInstCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hLow : Γ.Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hBind : Γ.Has "lk_lctx_mk_binding" sfMsMkBindingLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hMapFind : Γ.Has "lk_expr_map_find" lkExprMapFindRcLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hMapIns : Γ.Has "lk_expr_map_insert" (lkExprMapInsertRcLeSpec lkDecExtCoreSpec) :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hPsetOrd : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedRcLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hPsetCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsRcLeSpec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hUCore : Γ.Has "lk_tc_unfold_definition_core" sfMsUnfoldCoreLe2Spec :=
    hLSelf (has_of_sat_mem_le hsatSelf (by mem_list_le sfMpzBoundLeExtraSpecs))
  have hNatSubM : SpecMono lkNatSubViewSpec := by
    rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, aV, bV, va, vb, R, ha, hb, hm, hQ⟩ hi
    exact ⟨regs, live, rm, aV, bV, va, vb, R, ha, hb, hm, fun p m' ho => hi _ _ (hQ p m' ho)⟩
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi
  have hMkAppM : SpecMono lkExprMkAppExtSpec := fun _ _ _ _ _ _ h hi => lkExprMkAppExtSpec_mono h hi
  have hDeltaM : SpecMono (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    lkTcIsDeltaSpec_mono_le lkSfEnvFindRtLocalSpec_mono_le
  have hUCoreM : SpecMono sfMsUnfoldCoreLe2Spec :=
    lkTcUnfoldCoreLiveSpec_mono_le hDeltaM lkExprMapFindRcLeSpec_mono
      lkExprInstantiateLParamsLeSpec_mono (lkExprMapInsertRcLeSpec_mono hDecM) hDecM
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfMpzBoundLeExtraFns, sfMpzBoundLeExtraSpecs, SpecEntry.eff]
  refine ⟨
    wpRow (lk_level_add_offset_le_wp Γ (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hLvlMkSuccExt)),
    wpRow (lk_level_mk_imax_aux_le_wp Γ (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has)
      (hLAsm hC.hRtCore.inc_has) hLvlEq hMkIMaxRaw),
    wpRow (lk_level_finish_max_le_wp Γ (hLAsm hC.hDecExt) hAddOff hLvlEq hGLOffLvl hLvlGOff
      hMkMaxRaw hNormLt),
    wpRow (lk_level_normalize_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.inc_has)
      (hLAsm hC.hDecExt) (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has) hLvlCheap
      hLvlGOff hGLOffLvl hLvlNZ hAddOff hIMaxAux hFinMax),
    wpRow (lk_level_mk_max_le_wp Γ (hLAsm hC.hRtCore.inc_has) hLvlEq hLvlSub hLvlGOff hGLOffExpr
      hMkMaxRaw),
    wpRow (lk_level_mk_imax_le_wp Γ (hLAsm hC.hRtCore.inc_has) hLvlIsOne hLvlNZ hMkMax hLvlEq
      hMkIMaxRaw),
    wpRow (lk_level_is_geq_core_le_wp Γ hMalloc hFree hRealloc (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) hLvlGOff hGLOffLvl hLvlEq),
    wpRow (lk_level_is_geq_le_wp Γ hMalloc hFree hRealloc (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hDecExt) (hLAsm hC.hRtCore.ctorGet_has) hNEqCore hLvlEq hNorm hGeqCore),
    wpRow (lk_level_is_equivalent_le_wp Γ hLvlEq hNorm (hLAsm hC.hDecExt) hGeq),
    wpRow (lk_tc_level_list_equiv_le_wp Γ hListHead hEquiv (hLAsm hC.hLower.hSetErr) hListTail),
    wpRow (lk_level_check_with_vis_le_wp Γ hMalloc hRealloc hFree hHmapGetOr hHmapIns
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has) hExprData hNEqCore hListHead
      hListTail),
    wpRow (lk_level_check_structural_le_wp Γ hMalloc hFree hHmapInit hHmapDestroy hWithVis),
    wpRow (lk_tc_check_level_wp Γ lkLevelCheckStructuralLeSpec lkLevelCheckStructuralLeSpec_mono
      hChkStr (hLAsm hC.hLower.hSetErr)),
    wpRow (lk_level_lookup_param_le_wp Γ (hLAsm hC.hRtCore.ctorGet_has) hNEq),
    wpRow (lk_level_instantiate_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hHasP hLkP
      (hLAsm hC.hLvlMkSuccExt) hMkMax hMkIMax),
    wpRow (lk_level_list_instantiate_le_wp Γ hMalloc hFree (hLAsm hC.hRtCore.ctorGet_has)
      (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hCons hLvInst),
    wpRow (lk_expr_instantiate_lparams_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hHasLP hUnsh
      hRepInit hRepLk hRepIns hRepDes hLvInst hLLInst (hLAsm hC.hMkSortExt) hMkConst hUpdApp
      hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_expr_shift_loose_bvars_core_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.box_has)
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt)
      (hLAsm hC.hRtCore.ctorGet_has) hBvr hMkBVar hUnsh hRepInit hRepLk hRepIns hRepDes hUpdApp
      hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_expr_lift_loose_bvars_le_wp Γ hShift),
    wpRow (lk_expr_instantiate_from_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.box_has)
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt)
      (hLAsm hC.hRtCore.ctorGet_has) hMkBVar hBvr hLift hUnsh hRepInit hRepLk hRepIns hRepDes
      hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_expr_instantiate_core_le_wp Γ hInstFrom),
    wpRow (lk_expr_instantiate_le_wp Γ hInstCore),
    wpRow (lk_expr_instantiate_rev_le_wp Γ hInstCore),
    wpRow (lk_expr_instantiate1_le_wp Γ hMalloc hFree (hLAsm hC.hRtCore.inc_has) hBvr hInstCore),
    wpRow (lk_expr_cheap_beta_reduce_le_wp Γ hMalloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) (hLAsm hC.hRtCore.hasLooseBvars_has) (hLAsm hC.hRtCore.inc_has)
      hMkApp),
    wpRow (lk_expr_lower_loose_bvars_le_wp Γ hShift),
    wpRow (lk_expr_abstract_le_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.box_has)
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt)
      (hLAsm hC.hRtCore.ctorGet_has) hNEq (hLAsm hC.hRtCore.hasFvar_has) hHasEM hBvr hMkBVar hUnsh
      hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_lctx_mk_binding_ext_wp Γ lkExprAbstractLeSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsLeSpec_mono (hLAsm hEx.has_validateFvars) hAbs hIsSc
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has) hGetU8 hFind hHasBVar hLow
      (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hMkLet hMkLam hMkFor),
    wpRow (lk_lctx_mk_pi_ext_wp Γ lkExprAbstractLeSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsLeSpec_mono hBind),
    wpRow (lk_lctx_mk_lambda_ext_wp Γ lkExprAbstractLeSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsLeSpec_mono hBind),
    wpRow (lk_nat_lit_to_ctor_le_wp Γ hToNat hListNil hC2 hNatSub hLitNat hMkLit
      (hLAsm hC.hDecExt) hMkApp),
    wpRow (lk_str_lit_to_ctor_le_wp (hTag := hLAsm hC.hRtCore.tag_has)
      (hGet := hLAsm hC.hRtCore.ctorGet_has) (hStrSz := hStrSz) (hByte := hStrByte)
      (hBox := hLAsm hC.hRtCore.box_has) (hInc := hLAsm hC.hRtCore.inc_has)
      (hDec := hLAsm hC.hDecExt) (hMalloc := hMalloc) (hFree := hFree) (hNil := hListNil)
      (hLZero := hLvlZero) (hCons := hCons) (hLitNat := hLitNat) (hMkLit := hMkLit)
      (hMkApp := hMkApp) (hC1 := hC1) (hC2 := hC2)),
    wpRow (lk_expr_map_find_rc_le_wp Γ hExprHash hHashU64 (hLAsm hC.hExprEqvHeap)),
    wpRow (lk_expr_map_insert_rc_le_wp Γ lkDecExtCoreSpec hDecM (hLAsm hC.hMapRehRc) hExprHash
      hHashU64 (hLAsm hC.hExprEqvHeap) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt)),
    wpRow (lk_expr_pset_contains_ordered_rc_le_wp Γ hExprHash hHashPair (hLAsm hC.hExprEqvHeap)),
    wpRow (lk_expr_pset_contains_rc_le_wp Γ hExprHash hPsetOrd),
    wpRow (lk_expr_pset_insert_rc_le_wp Γ hPsetCont hPsetReh hExprHash hHashPair
      (hLAsm hC.hRtCore.inc_has)),
    wpRow (lk_tc_unfold_definition_core_live_wp Γ _ hDeltaM _ lkExprMapFindRcLeSpec_mono _
      lkExprInstantiateLParamsLeSpec_mono _ (lkExprMapInsertRcLeSpec_mono hDecM) _ hDecM
      (hLAsm hC.hRtCore.tag_has) (hLAsm hEx.has_isDelta) (hLAsm hC.hRtCore.ctorGet_has)
      (hLAsm hC.hLower.hSyncEnv) hMapFind (hLAsm hC.hLower.hSetErr) (hLAsm hC.hRtCore.inc_has)
      hCinfoVal hCinfoLps hInstLp hMapIns (hLAsm hC.hDecExt)),
    wpRow (lk_tc_unfold_definition_live_wp Γ _ hUCoreM _ hDecM _
      (lkApplyRevArgsLiveSpec_mono_le hMkAppM) (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.getAppFn_has) hUCore (hLAsm hC.hRtCore.exprGetAppNumArgs_has)
      (hLAsm hW.has_u64VecAlloc) (hLAsm hW.has_u64VecFillRev) (hLAsm hC.hLower.hSetErr)
      (hLAsm hW.has_u64VecFree) (hLAsm hC.hDecExt) hRevApp),
    wpRow (lk_tc_is_nat_succ_live_wp Γ lkNatSubViewSpec hNatSubM
      (lkLitMkExtSpec 0) (fun _ _ _ _ _ _ h hi => lkLitMkExtSpec_mono h hi)
      lkExprMkLitExtSpec (fun _ _ _ _ _ _ h hi => lkExprMkLitExtSpec_mono h hi)
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has) hNatSub
      (hLAsm hC.hLower.hSetErr) hLitNat hMkLit (hLAsm hEx.has_nameIsNatOp)
      (hLAsm hC.hRtCore.inc_has)),
    trivial⟩

public section

/-- **Closed Zero-Mock Compiled Lower Soundness (`sfMpzBoundLeCompiledEnv_sound`)**:
EVERY call accepted by `sfMpzBoundLeCompiledEnv Ψ` is implemented by a real compiled C0 function
`f ∈ sfFullCompiledTcMod.fns` (`614` unique lower fns, `0` mocks, `0` externs, `0` exits!). -/
theorem sfMpzBoundLeCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfMpzBoundLeCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMpzBoundLeCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hBase | hExt
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcMemSafeCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hBase
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_le (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_le (sfMpzBoundLeExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hExt
    exact ⟨f, sfMpzBoundLeExtraFns_sub_mod f hf, hfn, has, hrs, hwp⟩

theorem sfMpzBoundLeCompiled_envSub_full (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    EnvSub (sfMpzBoundLeCompiledEnv Ψ) (sfMpzBoundLeFullEnv Ψ) := by
  intro f as bs xs m Q X h
  obtain ⟨fn, hfn, hfnEq, _⟩ := sfMpzBoundLeCompiledEnv_sound ro Ψ hΨM f as bs xs m Q X h
  have hnot : f ∉ lkTcFullRecMod.fns.map Fn.name :=
    hfnEq ▸ sfFullCompiledTcEnv_disjoint_fullRec fn hfn
  exact (Env.override_neg hnot).mpr h

theorem sfMpzBoundLeRec_envSub_full (Ψ : CodeSpecEnv) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfMpzBoundLeCompiledEnv Ψ))
        (sfMpzBoundLeCompiledEnv Ψ))
      (sfMpzBoundLeFullEnv Ψ) := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · exact (Env.override_pos hmem).mpr h
  · rcases h with ⟨hsig, _⟩ | ⟨hsig, hExt⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hfn ▸ List.mem_map_of_mem hf) hmem
    · exact (Env.override_neg hmem).mpr hExt

theorem sfMpzBoundLeRec_envSub_closed (ro : RoState) (Ψ : CodeSpecEnv) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfMpzBoundLeCompiledEnv Ψ))
        (sfMpzBoundLeCompiledEnv Ψ))
      (sfMpzBoundLeClosedEnv ro Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inl (sfMpzBoundLeRec_envSub_full Ψ _ _ _ _ _ _ _ h)

/-- **Closed Zero-Mock `102 + 614`-Unique-Fn Soundness (`sfMpzBoundLeFullEnv_sound`)**. -/
theorem sfMpzBoundLeFullEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfMpzBoundLeFullEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMpzBoundLeFullEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · have hRec := (Env.override_pos hmem).mp h
    rcases hRec with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      have has : f.as = as := congrArg (fun t => t.2.1) hsigEq
      have hrs : f.rs = bs := congrArg (fun t => t.2.2) hsigEq
      subst hfn; subst has; subst hrs
      have hwp := lkTcFullRecMod_sound_rec (sfMpzBoundLeCompiledEnv Ψ) f hf xs m Q X
        (Or.inl ⟨hsig, k, hk⟩)
      exact ⟨f, List.mem_append_left _ hf, rfl, rfl, rfl,
        func_wp_to_wpRoInd (wp_env_mono (sfMpzBoundLeRec_envSub_full Ψ) _ m hwp)⟩
    · obtain ⟨ex, hex, hsigEq⟩ := List.mem_map.mp hsig
      have hExNm : ex.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hExNm.symm ▸ hmem) (lkTcFullRecExterns_no_internal ex hex)
  · have hComp := (Env.override_neg hmem).mp h
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfMpzBoundLeCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hComp
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_env_lift_le (sfMpzBoundLeCompiled_envSub_full ro Ψ hΨM) hwp⟩

/-- **Master Closed Zero-Mock `725`-Fn Soundness (`sfMpzBoundLeClosedEnv_sound`)**:
EVERY call accepted by `sfMpzBoundLeClosedEnv ro Ψ` is implemented by a real compiled C0 function
`f ∈ sfMasterTcCbMod.fns` (`725` unique real C0 fns, `0` mocks, `0` externs, `0` exits!). -/
theorem sfMpzBoundLeClosedEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfMpzBoundLeClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hCb
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfMpzBoundLeFullEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    have hfM : f ∈ sfMasterTcCbMod.fns := by
      dsimp only [sfMasterTcCbMod]
      rcases List.mem_append.mp hf with hRec | hComp
      · exact List.mem_append_left _ (List.mem_append_right _ hRec)
      · exact List.mem_append_right _ hComp
    exact ⟨f, hfM, hfn, has, hrs,
      wpRoInd_env_lift_le (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q X hCb
    exact ⟨f, hf, hfn, has, hrs,
      wpRoInd_env_lift_le (fun _ _ _ _ _ _ _ hg => Or.inr hg) hwp⟩

/-! ## 3. `.Has` Lifts Into `sfMpzBoundLeCompiledEnv Ψ` -/

theorem sfMpzBoundLe_lift_memSafe {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfTcMemSafeCompiledEnv Ψ).Has nm S) : (sfMpzBoundLeCompiledEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (h xs m Q X hs)

theorem sfMpzBoundLe_lift_totalTerm {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfTcTotalTermCompiledEnv Ψ).Has nm S) :
    (sfMpzBoundLeCompiledEnv Ψ).Has nm S :=
  sfMpzBoundLe_lift_memSafe (fun xs m Q X hs => Or.inl (h xs m Q X hs))

theorem sfMpzBoundLe_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfFullCompiledTcEnv Ψ).Has nm S) : (sfMpzBoundLeCompiledEnv Ψ).Has nm S :=
  sfMpzBoundLe_lift_totalTerm (sfMs_lift_full h)

theorem sfMpzBoundLe_lift_asm {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAssemblyCoreCompiledEnv Ψ).Has nm S) : (sfMpzBoundLeCompiledEnv Ψ).Has nm S :=
  sfMpzBoundLe_lift_totalTerm (sfMs_lift_asm h)

theorem sfMpzBoundLe_lift_extra {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ sfMpzBoundLeExtraSpecs) :
    (sfMpzBoundLeCompiledEnv Ψ).Has nm S := by
  have hSat : (Env.ofTable sfMpzBoundLeExtraSpecs).Sat sfMpzBoundLeExtraSpecs :=
    Env.Sat.ofTable_self sfMpzBoundLeExtraSpecs_nodup
  have hHas : (Env.ofTable sfMpzBoundLeExtraSpecs).Has nm S :=
    Env.Sat.has_of_noExit_false hSat hmem rfl
  exact fun xs m Q X hs => Or.inr (hHas xs m Q X hs)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkLevelCheckStructuralLeSpec_mono
#assert_std3 lkExprMapFindRcLeSpec_mono
#assert_std3 lkExprMapInsertRcLeSpec_mono
#assert_std3 sfMsUnfoldCoreLe2Spec
#assert_std3 sfMsUnfoldDefLe2Spec
#assert_std3 sfMsIsNatSuccLeSpec
#assert_std3 sfMpzBoundLeExtraFns
#assert_std3 sfMpzBoundLeExtraSpecs
#assert_std3 sfMpzBoundLeCompiledEnv
#assert_std3 sfMpzBoundLeFullEnv
#assert_std3 sfMpzBoundLeClosedEnv
#assert_std3 sfMpzBoundLeExtraFns_sub_mod
#assert_std3 sfMpzBoundLeExtraSpecs_nodup
#assert_std3 sfMpzBoundLeCompiledEnv_sound
#assert_std3 sfMpzBoundLeCompiled_envSub_full
#assert_std3 sfMpzBoundLeRec_envSub_full
#assert_std3 sfMpzBoundLeRec_envSub_closed
#assert_std3 sfMpzBoundLeFullEnv_sound
#assert_std3 sfMpzBoundLeClosedEnv_sound
#assert_std3 sfMpzBoundLe_lift_memSafe
#assert_std3 sfMpzBoundLe_lift_totalTerm
#assert_std3 sfMpzBoundLe_lift_full
#assert_std3 sfMpzBoundLe_lift_asm
#assert_std3 sfMpzBoundLe_lift_extra

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
