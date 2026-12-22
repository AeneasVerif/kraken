/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Safe `List`/`Array`-Nested Inductive Handler (`SingleFile/SimpleInductV3Nested`)

100% standalone, arch-free (`0` ISA imports, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`,
ZERO Layer-3a `Env/Inductive*` dependency) Stage-3 inductive handler extending unchanged
`SimpleInductV3` (`lk_sf_v3_add_inductive_budget`) with sound `List`/`Array`-nested single
inductives matching `MR 141` `UnivV3NestedIndSem`:
1. **Non-Nested Fast Path:** calls unchanged `lk_sf_v3_add_inductive_budget` first (identical
   behavior on all non-nested Phase-1 inductives).
2. **Sound `List`/`Array`-Nested Fallback (`lk_sf_v3n_add_inductive_budget`):**
   - Verifies canonical `List.{u}` (`nil`/`cons`) and `Array.{u}` (`mk`) shapes in `env`.
   - Accepts single safe 0-index `Type`-valued inductives (`I params : Sort (Succ c_lvl)`) whose
     constructor fields are non-recursive, direct positive recursive, `Array.{c_lvl} (I params)`,
     or `List.{c_lvl} (I params)` (rejecting negative/unsupported nested/spoofed containers).
   - Registers exact Lean `4.38.0` `InductiveVal` (`numNested = 2` for `Array`, `1` for `List`),
     `ConstructorVal`s, and restored `RecursorVal`s (`I.rec`, `I.rec_1`, and `I.rec_2` for `Array`),
     runs defensive TC type & reduction self-checks on all recursors/rules, and guarantees atomic
     rollback + `leaked == 0` on every path.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.SimpleInductV3Nested leaked arch imports: {arch.toList}"

public section

/-! ## 1. C++0 ABI Header (`lk_sf_v3_nested.hpp`) -/

cpp0_header! "lk_sf_v3_nested.hpp" "
#ifndef LK_SF_V3_NESTED_HPP
#define LK_SF_V3_NESTED_HPP

#include \"lk_sf_v3_ind.hpp\"

#define LK_V3N_MAX_CTORS 60ULL

/* Heap-allocated state wrapping `LkSimpleIndSt` at offset 0 for `List`/`Array`-nested types. */
struct LkNestedIndSt {
  LkSimpleIndSt base;
  u64           list_nm;
  u64           array_nm;
  u64           list_nil_nm;
  u64           list_cons_nm;
  u64           array_mk_nm;
  u64           c_lvl;
  u64           c_lvls;
  u64           i_app;
  u64           arr_app;
  u64           lst_app;
  u64           rec_names[3];
  u64           motives[3];
  u64           majors[3];
  u64           aux_fvs[4];
  u64           u_kind[64];
  u64           nmotives;
  u64           lst_m_idx;
  u32           use_array;
  u32           use_list;
};

static_assert(offsetof(LkNestedIndSt, base) == 0ULL, \"LkNestedIndSt.base off\");

extern \"C\" {
  u32 lk_sc_name_is_str1(u64 nm, u64 sz, u64 w0, u64 w1);
  u32 lk_sc_name_is_str2(u64 nm, u64 p_sz, u64 p_w0, u64 p_w1, u64 s_sz, u64 s_w0);
  u32 lk_sc_lvl_is_param(BiPool *pool, u64 lv, u64 u_nm);
  u32 lk_sc_expr_is_bvar(u64 e, u64 idx);
  u32 lk_sc_expr_is_const1_lvl(
      BiPool *pool, u64 e, u64 sz, u64 w0, u32 lvl_kind, u64 u_nm);
  u64 lk_sc_env_find_local(BiPool *pool, LkEnv *env, u64 name);
  void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n);
  u64 lk_v2_ind_mk_short_str(LkRuntime *rt, u64 w_le, u64 len);
  u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len);
  u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  u32 lk_v2_ind_check_no_mvar_fvar(u64 e);
  u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u32 lk_v2_ind_has_occ(LkRuntime *rt, BiPool *pool, u64 ind_name, u64 e);
  u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_check(LkSimpleIndSt *st, u64 e, u64 lparams);
  u64 lk_v2_ind_tc_ensure_sort(LkSimpleIndSt *st, u64 e);
  u32 lk_v2_ind_tc_is_def_eq(LkSimpleIndSt *st, u64 t, u64 s);
  u64 lk_v2_ind_mk_local_for(LkSimpleIndSt *st, u64 pi_expr);
  u32 lk_v2_ind_is_valid_app(LkSimpleIndSt *st, u64 t, u64 *out_idxs);
  u32 lk_v2_ind_check_positivity(LkSimpleIndSt *st, u64 t);
  u32 lk_v2_ind_is_rec_arg(LkSimpleIndSt *st, u64 t);
  void lk_v2_ind_destroy(LkSimpleIndSt *st, u32 do_rollback);
  u32 lk_v2_ind_add_const(LkSimpleIndSt *st, u64 ci, u64 nm);
  u32 lk_v2_ind_check_type(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_flags_and_elim(LkSimpleIndSt *st);
  u32 lk_sf_v3_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u32 lk_v3n_init_containers(LkNestedIndSt *nst);
  u32 lk_v3n_classify_field(LkNestedIndSt *nst, u64 t);
  u32 lk_v3n_check_ctors(LkNestedIndSt *nst);
  u32 lk_v3n_declare_ind_ctors(LkNestedIndSt *nst);
  u64 lk_v3n_mk_rec_pre(LkNestedIndSt *nst, u64 r_idx, u64 rec_lvls);
  u64 lk_v3n_wrap_rhs(LkNestedIndSt *nst, u64 nf, u64 *flds, u64 body_owned);
  u64 lk_v3n_build_ctor_minor(LkNestedIndSt *nst, u64 cnstr, u64 ih_str);
  u32 lk_v3n_build_aux_minors(LkNestedIndSt *nst);
  u64 lk_v3n_build_ctor_rule(LkNestedIndSt *nst, u64 cnstr, u64 cidx, u64 rec_lvls);
  u64 lk_v3n_build_aux_rules(LkNestedIndSt *nst, u64 is_list, u64 rec_lvls);
  u32 lk_v3n_declare_and_check_recs(LkNestedIndSt *nst);
}

#endif
"

/-! ## 2. Canonical `List`/`Array` Checks, Field Classification & Ctor Checking -/

lk_cpp0! lkSfV3nCanonSrc "
#include \"lk_sf_v3_nested.hpp\"

extern \"C\" u32 lk_v3n_is_type_param(BiPool *pool, u64 e, u64 u_nm) {
  if (e == 0ULL || lk_is_scalar(e) != 0u || lk_obj_tag(e) != LK_EXPR_SORT) { return 0u; }
  u64 lv = lk_ctor_get(e, 0u);
  if (lv == 0ULL || lk_is_scalar(lv) != 0u || lk_obj_tag(lv) != LK_LEVEL_TAG_SUCC) { return 0u; }
  return lk_sc_lvl_is_param(pool, lk_ctor_get(lv, 0u), u_nm);
}

extern \"C\" u32 lk_v3n_is_c1_bvar(
    BiPool *pool, u64 e, u64 sz, u64 w0, u64 u_nm, u64 bv) {
  if (e == 0ULL || lk_is_scalar(e) != 0u || lk_obj_tag(e) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(e, 1u), bv) == 0u) { return 0u; }
  return lk_sc_expr_is_const1_lvl(pool, lk_ctor_get(e, 0u), sz, w0, 1u, u_nm);
}

/* Verify `env` binds canonical `List.{u}` (`Type u -> Type u`, ctors `List.nil`, `List.cons`). */
extern \"C\" u32 lk_v3n_env_has_canon_list(BiPool *pool, LkEnv *env, u64 list_nm) {
  u64 ci = lk_sc_env_find_local(pool, env, list_nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_INDUCT) { return 0u; }
  u64 iv = lk_ctor_get(ci, 0u);
  if (iv == 0ULL || lk_is_scalar(iv) != 0u ||
      lk_ctor_get_uint8(iv, LK_INDVAL_IS_UNSAFE_OFF) != 0u ||
      lk_ctor_get(iv, 1u) != 3ULL || lk_ctor_get(iv, 2u) != 1ULL ||
      lk_ctor_get(iv, 5u) != 1ULL) { return 0u; }
  u64 all = lk_ctor_get(iv, 3u);
  if (all == 0ULL || lk_is_scalar(all) != 0u || lk_ctor_get(all, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(all, 0u), 5ULL, 0x000000007473694CULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 cs = lk_ctor_get(iv, 4u);
  if (cs == 0ULL || lk_is_scalar(cs) != 0u) { return 0u; }
  u64 nil_nm = lk_ctor_get(cs, 0u);
  u64 cs1 = lk_ctor_get(cs, 1u);
  if (cs1 == 0ULL || lk_is_scalar(cs1) != 0u || lk_ctor_get(cs1, 1u) != LK_LIST_NIL) { return 0u; }
  u64 cons_nm = lk_ctor_get(cs1, 0u);
  if (lk_sc_name_is_str2(
        nil_nm, 5ULL, 0x000000007473694CULL, 0ULL, 4ULL, 0x00000000006C696EULL) == 0u ||
      lk_sc_name_is_str2(
        cons_nm, 5ULL, 0x000000007473694CULL, 0ULL, 5ULL, 0x00000000736E6F63ULL) == 0u) {
    return 0u;
  }
  u64 cv = lk_ctor_get(iv, 0u);
  if (cv == 0ULL || lk_is_scalar(cv) != 0u) { return 0u; }
  u64 lps = lk_ctor_get(cv, 1u);
  if (lps == 0ULL || lk_is_scalar(lps) != 0u || lk_ctor_get(lps, 1u) != LK_LIST_NIL) { return 0u; }
  u64 u_nm = lk_ctor_get(lps, 0u);
  u64 ty = lk_ctor_get(cv, 2u);
  if (ty == 0ULL || lk_is_scalar(ty) != 0u || lk_obj_tag(ty) != LK_EXPR_FORALLE ||
      lk_v3n_is_type_param(pool, lk_ctor_get(ty, 1u), u_nm) == 0u ||
      lk_v3n_is_type_param(pool, lk_ctor_get(ty, 2u), u_nm) == 0u) { return 0u; }
  u64 nci = lk_sc_env_find_local(pool, env, nil_nm);
  if (nci == 0ULL || lk_is_scalar(nci) != 0u || lk_obj_tag(nci) != LK_CINFO_CTOR) { return 0u; }
  u64 nv = lk_ctor_get(nci, 0u);
  if (nv == 0ULL || lk_is_scalar(nv) != 0u ||
      lk_ctor_get_uint8(nv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u ||
      lk_ctor_get(nv, 2u) != 1ULL || lk_ctor_get(nv, 3u) != 3ULL ||
      lk_ctor_get(nv, 4u) != 1ULL) { return 0u; }
  u64 ncv = lk_ctor_get(nv, 0u);
  u64 nlps = lk_ctor_get(ncv, 1u);
  if (nlps == 0ULL || lk_is_scalar(nlps) != 0u || lk_ctor_get(nlps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 nu = lk_ctor_get(nlps, 0u);
  u64 nty = lk_ctor_get(ncv, 2u);
  if (nty == 0ULL || lk_is_scalar(nty) != 0u || lk_obj_tag(nty) != LK_EXPR_FORALLE ||
      lk_v3n_is_type_param(pool, lk_ctor_get(nty, 1u), nu) == 0u ||
      lk_v3n_is_c1_bvar(pool, lk_ctor_get(nty, 2u), 5ULL, 0x000000007473694CULL, nu, 0ULL) == 0u) {
    return 0u;
  }
  u64 cci = lk_sc_env_find_local(pool, env, cons_nm);
  if (cci == 0ULL || lk_is_scalar(cci) != 0u || lk_obj_tag(cci) != LK_CINFO_CTOR) { return 0u; }
  u64 kv = lk_ctor_get(cci, 0u);
  if (kv == 0ULL || lk_is_scalar(kv) != 0u ||
      lk_ctor_get_uint8(kv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u ||
      lk_ctor_get(kv, 2u) != 3ULL || lk_ctor_get(kv, 3u) != 3ULL ||
      lk_ctor_get(kv, 4u) != 5ULL) { return 0u; }
  u64 kcv = lk_ctor_get(kv, 0u);
  u64 klps = lk_ctor_get(kcv, 1u);
  if (klps == 0ULL || lk_is_scalar(klps) != 0u || lk_ctor_get(klps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 ku = lk_ctor_get(klps, 0u);
  u64 kty = lk_ctor_get(kcv, 2u);
  if (kty == 0ULL || lk_is_scalar(kty) != 0u || lk_obj_tag(kty) != LK_EXPR_FORALLE ||
      lk_v3n_is_type_param(pool, lk_ctor_get(kty, 1u), ku) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(kty, 2u);
  if (b1 == 0ULL || lk_is_scalar(b1) != 0u || lk_obj_tag(b1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(b1, 1u), 0ULL) == 0u) { return 0u; }
  u64 b2 = lk_ctor_get(b1, 2u);
  if (b2 == 0ULL || lk_is_scalar(b2) != 0u || lk_obj_tag(b2) != LK_EXPR_FORALLE ||
      lk_v3n_is_c1_bvar(pool, lk_ctor_get(b2, 1u), 5ULL, 0x000000007473694CULL, ku, 1ULL) == 0u) {
    return 0u;
  }
  return lk_v3n_is_c1_bvar(pool, lk_ctor_get(b2, 2u), 5ULL, 0x000000007473694CULL, ku, 2ULL);
}

/* Verify `env` binds canonical `Array.{u}` (`Type u -> Type u`, `Array.mk : List a -> Array a`). */
extern \"C\" u32 lk_v3n_env_has_canon_array(
    BiPool *pool, LkEnv *env, u64 array_nm, u64 list_nm) {
  if (lk_v3n_env_has_canon_list(pool, env, list_nm) == 0u) { return 0u; }
  u64 ci = lk_sc_env_find_local(pool, env, array_nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_INDUCT) { return 0u; }
  u64 iv = lk_ctor_get(ci, 0u);
  if (iv == 0ULL || lk_is_scalar(iv) != 0u ||
      lk_ctor_get_uint8(iv, LK_INDVAL_IS_UNSAFE_OFF) != 0u ||
      lk_ctor_get(iv, 1u) != 3ULL || lk_ctor_get(iv, 2u) != 1ULL ||
      lk_ctor_get(iv, 5u) != 1ULL) { return 0u; }
  u64 all = lk_ctor_get(iv, 3u);
  if (all == 0ULL || lk_is_scalar(all) != 0u || lk_ctor_get(all, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(all, 0u), 6ULL, 0x0000007961727241ULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 cs = lk_ctor_get(iv, 4u);
  if (cs == 0ULL || lk_is_scalar(cs) != 0u || lk_ctor_get(cs, 1u) != LK_LIST_NIL) { return 0u; }
  u64 mk_nm = lk_ctor_get(cs, 0u);
  if (lk_sc_name_is_str2(
        mk_nm, 6ULL, 0x0000007961727241ULL, 0ULL, 3ULL, 0x0000000000006B6DULL) == 0u) {
    return 0u;
  }
  u64 cv = lk_ctor_get(iv, 0u);
  if (cv == 0ULL || lk_is_scalar(cv) != 0u) { return 0u; }
  u64 lps = lk_ctor_get(cv, 1u);
  if (lps == 0ULL || lk_is_scalar(lps) != 0u || lk_ctor_get(lps, 1u) != LK_LIST_NIL) { return 0u; }
  u64 u_nm = lk_ctor_get(lps, 0u);
  u64 ty = lk_ctor_get(cv, 2u);
  if (ty == 0ULL || lk_is_scalar(ty) != 0u || lk_obj_tag(ty) != LK_EXPR_FORALLE ||
      lk_v3n_is_type_param(pool, lk_ctor_get(ty, 1u), u_nm) == 0u ||
      lk_v3n_is_type_param(pool, lk_ctor_get(ty, 2u), u_nm) == 0u) { return 0u; }
  u64 mci = lk_sc_env_find_local(pool, env, mk_nm);
  if (mci == 0ULL || lk_is_scalar(mci) != 0u || lk_obj_tag(mci) != LK_CINFO_CTOR) { return 0u; }
  u64 mv = lk_ctor_get(mci, 0u);
  if (mv == 0ULL || lk_is_scalar(mv) != 0u ||
      lk_ctor_get_uint8(mv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u ||
      lk_ctor_get(mv, 2u) != 1ULL || lk_ctor_get(mv, 3u) != 3ULL ||
      lk_ctor_get(mv, 4u) != 3ULL) { return 0u; }
  u64 mcv = lk_ctor_get(mv, 0u);
  u64 mlps = lk_ctor_get(mcv, 1u);
  if (mlps == 0ULL || lk_is_scalar(mlps) != 0u || lk_ctor_get(mlps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 mu = lk_ctor_get(mlps, 0u);
  u64 mty = lk_ctor_get(mcv, 2u);
  if (mty == 0ULL || lk_is_scalar(mty) != 0u || lk_obj_tag(mty) != LK_EXPR_FORALLE ||
      lk_v3n_is_type_param(pool, lk_ctor_get(mty, 1u), mu) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(mty, 2u);
  if (b1 == 0ULL || lk_is_scalar(b1) != 0u || lk_obj_tag(b1) != LK_EXPR_FORALLE ||
      lk_v3n_is_c1_bvar(pool, lk_ctor_get(b1, 1u), 5ULL, 0x000000007473694CULL, mu, 0ULL) == 0u) {
    return 0u;
  }
  return lk_v3n_is_c1_bvar(pool, lk_ctor_get(b1, 2u), 6ULL, 0x0000007961727241ULL, mu, 1ULL);
}

/* Initialize `List`/`Array` names, container level `c_lvl`, and `I`/`Array I`/`List I` exprs. */
extern \"C\" u32 lk_v3n_init_containers(LkNestedIndSt *nst) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  if (st->nindices != 0ULL || st->is_not_zero == 0u || st->is_impred != 0u || st->is_k != 0u ||
      st->has_projs != 0u || st->has_eta != 0u || st->has_large_elim == 0u ||
      st->nctors == 0ULL || st->nctors > LK_V3N_MAX_CTORS) { return LK_V2_AD_OTHER; }
  if (lk_is_scalar(st->result_level) != 0u ||
      lk_obj_tag(st->result_level) != LK_LEVEL_TAG_SUCC) { return LK_V2_AD_OTHER; }
  u64 cl = lk_ctor_get(st->result_level, 0u);
  lk_inc(cl);
  nst->c_lvl = cl;
  lk_inc(cl);
  nst->c_lvls = lk_list_cons(rt, cl, lk_list_nil());
  nst->list_nm = lk_v2_ind_mk_short_name(rt, 0x000000007473694CULL, 4ULL);
  nst->array_nm = lk_v2_ind_mk_short_name(rt, 0x0000007961727241ULL, 5ULL);
  if (nst->c_lvls == 0ULL || nst->list_nm == 0ULL || nst->array_nm == 0ULL) {
    return LK_V2_AD_OOM;
  }
  u64 s_nil = lk_v2_ind_mk_short_str(rt, 0x00000000006C696EULL, 3ULL);
  u64 s_cons = lk_v2_ind_mk_short_str(rt, 0x00000000736E6F63ULL, 4ULL);
  u64 s_mk = lk_v2_ind_mk_short_str(rt, 0x0000000000006B6DULL, 2ULL);
  if (s_nil == 0ULL || s_cons == 0ULL || s_mk == 0ULL) {
    if (s_nil != 0ULL) { lk_dec(rt, s_nil); }
    if (s_cons != 0ULL) { lk_dec(rt, s_cons); }
    if (s_mk != 0ULL) { lk_dec(rt, s_mk); }
    return LK_V2_AD_OOM;
  }
  lk_inc(nst->list_nm);
  nst->list_nil_nm = lk_name_mk_str(rt, nst->list_nm, s_nil);
  lk_inc(nst->list_nm);
  nst->list_cons_nm = lk_name_mk_str(rt, nst->list_nm, s_cons);
  lk_inc(nst->array_nm);
  nst->array_mk_nm = lk_name_mk_str(rt, nst->array_nm, s_mk);
  lk_inc(st->ind_const);
  nst->i_app = lk_v2_ind_mk_app_n(rt, st->ind_const, st->nparams, st->params);
  if (nst->list_nil_nm == 0ULL || nst->list_cons_nm == 0ULL ||
      nst->array_mk_nm == 0ULL || nst->i_app == 0ULL) { return LK_V2_AD_OOM; }
  lk_inc(nst->array_nm); lk_inc(nst->c_lvls);
  u64 ac = lk_expr_mk_const(rt, nst->array_nm, nst->c_lvls);
  if (ac != 0ULL) { lk_inc(nst->i_app); nst->arr_app = lk_expr_mk_app(rt, ac, nst->i_app); }
  lk_inc(nst->list_nm); lk_inc(nst->c_lvls);
  u64 lc = lk_expr_mk_const(rt, nst->list_nm, nst->c_lvls);
  if (lc != 0ULL) { lk_inc(nst->i_app); nst->lst_app = lk_expr_mk_app(rt, lc, nst->i_app); }
  nst->rec_names[0] = st->rec_name;
  nst->rec_names[1] = lk_name_append_index_after(rt, st->rec_name, 1ULL);
  nst->rec_names[2] = lk_name_append_index_after(rt, st->rec_name, 2ULL);
  if (nst->arr_app == 0ULL || nst->lst_app == 0ULL ||
      nst->rec_names[1] == 0ULL || nst->rec_names[2] == 0ULL) { return LK_V2_AD_OOM; }
  return LK_V2_AD_OK;
}

/* Classify a constructor field `t`: 0=non-rec, 1=direct-rec, 2=Array I, 3=List I, 4=bad, 5=OOM. */
extern \"C\" u32 lk_v3n_classify_field(LkNestedIndSt *nst, u64 t) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  u64 w = lk_v2_ind_tc_whnf(st, t);
  if (w == 0ULL) { return (st->tmp_err == LK_V2_AD_OOM) ? 5u : 4u; }
  u32 ho = lk_v2_ind_has_occ(rt, st->pool, st->ind_name, w);
  if (ho == LK_V2_RES_OOM) { lk_dec(rt, w); return 5u; }
  if (ho == 0u) { lk_dec(rt, w); return 0u; }
  u32 ea = lk_expr_eqv(rt, st->pool, w, nst->arr_app);
  if (ea == LK_V2_RES_OOM) { lk_dec(rt, w); return 5u; }
  if (ea != 0u) { lk_dec(rt, w); return 2u; }
  u32 el = lk_expr_eqv(rt, st->pool, w, nst->lst_app);
  if (el == LK_V2_RES_OOM) { lk_dec(rt, w); return 5u; }
  if (el != 0u) { lk_dec(rt, w); return 3u; }
  u32 prc = lk_v2_ind_check_positivity(st, w);
  lk_dec(rt, w);
  if (prc == LK_V2_AD_OOM) { return 5u; }
  if (prc != LK_V2_AD_OK) { return 4u; }
  u32 isr = lk_v2_ind_is_rec_arg(st, t);
  if (st->tmp_err != LK_V2_AD_OK) { return (st->tmp_err == LK_V2_AD_OOM) ? 5u : 4u; }
  return (isr != 0u) ? 1u : 4u;
}

/* Validate constructors allowing `Array`/`List`-nested fields and check canonical containers. */
extern \"C\" u32 lk_v3n_check_ctors(LkNestedIndSt *nst) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  lk_inc(st->ind_name); lk_inc(st->lparams); lk_inc(st->orig_ty);
  u64 acv = lk_cval_mk(rt, st->ind_name, st->lparams, st->orig_ty);
  u64 axv = (acv != 0ULL) ? lk_ax_val_mk(rt, acv, 0u) : 0ULL;
  u64 aci = (axv != 0ULL) ? lk_cinfo_mk_ax(rt, axv) : 0ULL;
  if (aci == 0ULL) { return LK_V2_AD_OOM; }
  u32 arc = lk_env_add_const(rt, st->pool, st->env, aci);
  lk_dec(rt, aci);
  if (arc != LK_V2_ENV_OK) {
    return (arc == LK_V2_ENV_DUP) ? LK_V2_AD_ALREADY_DECL : LK_V2_AD_OOM;
  }
  u32 rc = LK_V2_AD_OK;
  u64 seen_n = 0ULL;
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u && rc == LK_V2_AD_OK) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 t0 = lk_ctor_decl_type(cnstr);
    u64 sj = 0ULL;
    while (sj < seen_n) {
      if (lk_name_eq(st->pool, st->seen_ctors[sj], cnm) != 0u) { rc = LK_V2_AD_OTHER; break; }
      sj = sj + 1ULL;
    }
    if (rc != LK_V2_AD_OK) { break; }
    if (lk_env_contains(st->pool, st->env, cnm) != 0u ||
        lk_name_eq(st->pool, cnm, st->rec_name) != 0u ||
        lk_name_eq(st->pool, cnm, nst->rec_names[1]) != 0u ||
        lk_name_eq(st->pool, cnm, nst->rec_names[2]) != 0u) {
      rc = LK_V2_AD_ALREADY_DECL; break;
    }
    st->seen_ctors[seen_n] = cnm;
    seen_n = seen_n + 1ULL;
    u32 sr = lk_expr_check_structural(rt, t0);
    if (sr != 0u) { rc = (sr == 15u) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; break; }
    if (lk_expr_has_loose_bvars(t0) != 0u) { rc = LK_V2_AD_OTHER; break; }
    rc = lk_v2_ind_check_no_mvar_fvar(t0);
    if (rc != LK_V2_AD_OK) { break; }
    u64 chk = lk_v2_ind_tc_check(st, t0, st->lparams);
    if (chk == 0ULL) { rc = st->tmp_err; break; }
    lk_dec(rt, chk);
    u64 saved_head = st->lctx.head;
    u64 saved_num = st->lctx.num_indices;
    lk_inc(saved_head);
    lk_inc(t0);
    u64 cur = t0;
    u64 i = 0ULL;
    while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      u64 dom = lk_ctor_get(cur, 1u);
      if (i < st->nparams) {
        u64 pty = lk_lctx_get_type(&st->lctx, lk_ctor_get(st->params[i], 0u));
        u32 deq = lk_v2_ind_tc_is_def_eq(st, dom, pty);
        if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
        if (deq == 0u) { rc = LK_V2_AD_OTHER; break; }
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      } else {
        if (i - st->nparams >= LK_V2_IND_MAX_FIELDS) { rc = LK_V2_AD_OTHER; break; }
        u64 dty = lk_v2_ind_tc_infer(st, dom);
        if (dty == 0ULL) { rc = st->tmp_err; break; }
        u64 ds = lk_v2_ind_tc_ensure_sort(st, dty);
        lk_dec(rt, dty);
        if (ds == 0ULL) { rc = st->tmp_err; break; }
        u32 geq = lk_level_is_geq(rt, st->pool, st->result_level, lk_ctor_get(ds, 0u));
        lk_dec(rt, ds);
        if (geq == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; break; }
        if (geq == 0u) { rc = LK_V2_AD_OTHER; break; }
        u32 fk = lk_v3n_classify_field(nst, dom);
        if (fk == 5u) { rc = LK_V2_AD_OOM; break; }
        if (fk == 4u) { rc = LK_V2_AD_OTHER; break; }
        if (fk == 2u) { nst->use_array = 1u; nst->use_list = 1u; }
        if (fk == 3u) { nst->use_list = 1u; }
        u64 loc = lk_v2_ind_mk_local_for(st, cur);
        if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
        lk_dec(rt, loc); lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      }
      i = i + 1ULL;
    }
    if (rc == LK_V2_AD_OK && i < st->nparams) { rc = LK_V2_AD_OTHER; }
    if (rc == LK_V2_AD_OK) {
      u32 vid = lk_v2_ind_is_valid_app(st, cur, (u64 *)0ULL);
      if (vid != 1u) { rc = (vid == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (cur != 0ULL) { lk_dec(rt, cur); }
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head; st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
    cs = lk_ctor_get(cs, 1u);
  }
  (void)lk_env_erase(rt, st->pool, st->env, st->ind_name);
  if (rc != LK_V2_AD_OK) { return rc; }
  if (nst->use_list == 0u) { return LK_V2_AD_OTHER; }
  if (nst->use_array != 0u) {
    if (lk_v3n_env_has_canon_array(st->pool, st->env, nst->array_nm, nst->list_nm) == 0u) {
      return LK_V2_AD_OTHER;
    }
    if (lk_env_contains(st->pool, st->env, nst->rec_names[1]) != 0u ||
        lk_env_contains(st->pool, st->env, nst->rec_names[2]) != 0u) {
      return LK_V2_AD_ALREADY_DECL;
    }
    nst->nmotives = 3ULL;
    nst->lst_m_idx = 2ULL;
  } else {
    if (lk_v3n_env_has_canon_list(st->pool, st->env, nst->list_nm) == 0u) {
      return LK_V2_AD_OTHER;
    }
    if (lk_env_contains(st->pool, st->env, nst->rec_names[1]) != 0u) {
      return LK_V2_AD_ALREADY_DECL;
    }
    nst->nmotives = 2ULL;
    nst->lst_m_idx = 1ULL;
  }
  return LK_V2_AD_OK;
}

/* Declare nested `InductiveVal` (`numNested = 2` for `Array`, `1` for `List`) and its ctors. */
extern \"C\" u32 lk_v3n_declare_ind_ctors(LkNestedIndSt *nst) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  lk_inc(st->ind_name);
  u64 all = lk_list_cons(rt, st->ind_name, lk_list_nil());
  if (all == 0ULL) { return LK_V2_AD_OOM; }
  u64 cn_list = lk_list_nil();
  u64 ci_idx = st->nctors;
  while (ci_idx > 0ULL) {
    ci_idx = ci_idx - 1ULL;
    u64 cnm = st->seen_ctors[ci_idx];
    lk_inc(cnm);
    u64 node = lk_list_cons(rt, cnm, cn_list);
    if (node == 0ULL) { lk_dec(rt, all); return LK_V2_AD_OOM; }
    cn_list = node;
  }
  lk_inc(st->ind_name); lk_inc(st->lparams); lk_inc(st->orig_ty);
  u64 cval = lk_cval_mk(rt, st->ind_name, st->lparams, st->orig_ty);
  if (cval == 0ULL) { lk_dec(rt, all); lk_dec(rt, cn_list); return LK_V2_AD_OOM; }
  u32 flags = (st->is_rec & 1u) | ((st->has_large_elim & 1u) << 6u);
  u64 nnested = (nst->use_array != 0u) ? 2ULL : 1ULL;
  u64 ival0 = lk_induct_val_mk(
      rt, cval, lk_box(st->nparams), lk_box(0ULL), all, cn_list);
  u64 ival = lk_induct_val_finish(rt, ival0, lk_box(nnested), flags);
  u64 ici = (ival != 0ULL) ? lk_cinfo_mk_induct(rt, ival) : 0ULL;
  if (ici == 0ULL) { return LK_V2_AD_OOM; }
  u32 rc = lk_v2_ind_add_const(st, ici, st->ind_name);
  lk_dec(rt, ici);
  if (rc != LK_V2_AD_OK) { return rc; }
  u64 cidx = 0ULL;
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 cty = lk_ctor_decl_type(cnstr);
    u64 arity = 0ULL;
    u64 t = cty;
    while (lk_is_scalar(t) == 0u && lk_obj_tag(t) == LK_EXPR_FORALLE) {
      t = lk_ctor_get(t, 2u); arity = arity + 1ULL;
    }
    if (arity < st->nparams) { return LK_V2_AD_OTHER; }
    lk_inc(cnm); lk_inc(st->lparams); lk_inc(cty);
    u64 ccval = lk_cval_mk(rt, cnm, st->lparams, cty);
    if (ccval == 0ULL) { return LK_V2_AD_OOM; }
    lk_inc(st->ind_name);
    u64 ctorv = lk_ctor_val_mk(
        rt, ccval, st->ind_name, lk_box(cidx), lk_box(st->nparams), lk_box(arity - st->nparams));
    ctorv = lk_ctor_val_set_unsafe(ctorv, 0u);
    u64 cci = (ctorv != 0ULL) ? lk_cinfo_mk_ctor(rt, ctorv) : 0ULL;
    if (cci == 0ULL) { return LK_V2_AD_OOM; }
    rc = lk_v2_ind_add_const(st, cci, cnm);
    lk_dec(rt, cci);
    if (rc != LK_V2_AD_OK) { return rc; }
    cidx = cidx + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  return LK_V2_AD_OK;
}
"

/-! ## 3a. Restored Multi-Motive Recursor Helpers & Minor Premise Builders -/

lk_cpp0! lkSfV3nMinorSrc "
#include \"lk_sf_v3_nested.hpp\"

extern \"C\" u64 lk_v3n_mk_rec_pre(LkNestedIndSt *nst, u64 r_idx, u64 rec_lvls) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  lk_inc(nst->rec_names[r_idx]); lk_inc(rec_lvls);
  u64 r0 = lk_expr_mk_const(rt, nst->rec_names[r_idx], rec_lvls);
  u64 r1 = (r0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r0, st->nparams, st->params) : 0ULL;
  u64 r2 = (r1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r1, nst->nmotives, nst->motives) : 0ULL;
  return (r2 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r2, st->nminors, st->minors) : 0ULL;
}

extern \"C\" u64 lk_v3n_wrap_rhs(LkNestedIndSt *nst, u64 nf, u64 *flds, u64 body_owned) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  if (body_owned == 0ULL) { return 0ULL; }
  u64 e1 = (nf > 0ULL) ? lk_lctx_mk_lambda(rt, &st->lctx, nf, flds, body_owned, 0u) : body_owned;
  if (nf > 0ULL) { lk_dec(rt, body_owned); }
  u64 e2 = (e1 != 0ULL)
    ? lk_lctx_mk_lambda(rt, &st->lctx, st->nminors, st->minors, e1, 0u) : 0ULL;
  if (e1 != 0ULL) { lk_dec(rt, e1); }
  u64 e3 = (e2 != 0ULL)
    ? lk_lctx_mk_lambda(rt, &st->lctx, nst->nmotives, nst->motives, e2, 0u) : 0ULL;
  if (e2 != 0ULL) { lk_dec(rt, e2); }
  u64 e4 = (e3 != 0ULL)
    ? lk_lctx_mk_lambda(rt, &st->lctx, st->nparams, st->params, e3, 0u) : 0ULL;
  if (e3 != 0ULL) { lk_dec(rt, e3); }
  return e4;
}

extern \"C\" u64 lk_v3n_build_ctor_minor(LkNestedIndSt *nst, u64 cnstr, u64 ih_str) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 saved_h = st->lctx.head; u64 saved_n = st->lctx.num_indices;
  lk_inc(saved_h);
  u64 cur = lk_ctor_decl_type(cnstr); lk_inc(cur);
  u64 n_bu = 0ULL; u64 n_u = 0ULL; u64 n_v = 0ULL; u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v2_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc; n_bu = n_bu + 1ULL;
      u32 fk = lk_v3n_classify_field(nst, lk_ctor_get(cur, 1u));
      if (fk == 5u) { rc = LK_V2_AD_OOM; break; }
      if (fk == 4u) { rc = LK_V2_AD_OTHER; break; }
      if (fk != 0u) {
        st->u_vec[n_u] = loc; nst->u_kind[n_u] = (u64)fk; n_u = n_u + 1ULL;
      }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    }
    i = i + 1ULL;
  }
  u64 c_app = 0ULL;
  if (rc == LK_V2_AD_OK) {
    lk_inc(cnm); lk_inc(st->levels);
    u64 c0 = lk_expr_mk_const(rt, cnm, st->levels);
    u64 c1 = (c0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, c0, st->nparams, st->params) : 0ULL;
    u64 c2 = (c1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, c1, n_bu, st->b_u) : 0ULL;
    if (c2 == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      lk_inc(nst->motives[0]);
      c_app = lk_expr_mk_app(rt, nst->motives[0], c2);
      if (c_app == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  u64 ui = 0ULL;
  while (ui < n_u && rc == LK_V2_AD_OK) {
    u64 u_i = st->u_vec[ui];
    u64 fk = nst->u_kind[ui];
    u64 vi_ty = 0ULL;
    if (fk == 2ULL || fk == 3ULL) {
      u64 m_idx = (fk == 2ULL) ? 1ULL : nst->lst_m_idx;
      lk_inc(nst->motives[m_idx]); lk_inc(u_i);
      vi_ty = lk_expr_mk_app(rt, nst->motives[m_idx], u_i);
      if (vi_ty == 0ULL) { rc = LK_V2_AD_OOM; }
    } else {
      u64 xs_h = st->lctx.head; u64 xs_n = st->lctx.num_indices; lk_inc(xs_h);
      u64 u_ty = lk_v2_ind_tc_whnf(st, lk_lctx_get_type(&st->lctx, lk_ctor_get(u_i, 0u)));
      if (u_ty == 0ULL) { rc = st->tmp_err; }
      u64 n_xs = 0ULL;
      while (rc == LK_V2_AD_OK && lk_obj_tag(u_ty) == LK_EXPR_FORALLE) {
        if (n_xs >= LK_V2_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
        u64 xfv = lk_v2_ind_mk_local_for(st, u_ty);
        if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
        st->xs[n_xs] = xfv; n_xs = n_xs + 1ULL;
        u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
        lk_dec(rt, u_ty);
        if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
        u_ty = lk_v2_ind_tc_whnf(st, inst); lk_dec(rt, inst);
        if (u_ty == 0ULL) { rc = st->tmp_err; break; }
      }
      if (rc == LK_V2_AD_OK) {
        lk_inc(u_i);
        u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
        if (ua == 0ULL) { rc = LK_V2_AD_OOM; }
        else {
          lk_inc(nst->motives[0]);
          u64 uc = lk_expr_mk_app(rt, nst->motives[0], ua);
          if (uc == 0ULL) { rc = LK_V2_AD_OOM; }
          else {
            vi_ty = lk_lctx_mk_pi(rt, &st->lctx, n_xs, st->xs, uc, 0u);
            lk_dec(rt, uc);
            if (vi_ty == 0ULL) { rc = LK_V2_AD_OOM; }
          }
        }
      }
      if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
      lk_v2_ind_dec_arr(rt, st->xs, n_xs);
      u64 old_xh = st->lctx.head;
      st->lctx.head = xs_h; st->lctx.num_indices = xs_n; lk_dec(rt, old_xh);
    }
    if (rc == LK_V2_AD_OK) {
      u64 udecl = lk_lctx_find_decl(&st->lctx, lk_ctor_get(u_i, 0u));
      u64 vnm = lk_name_append_after(rt, lk_ldecl_user_name(udecl), ih_str);
      if (vnm == 0ULL) { lk_dec(rt, vi_ty); rc = LK_V2_AD_OOM; break; }
      u64 v_i = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, vnm, vi_ty, LK_BI_DEFAULT);
      lk_dec(rt, vnm); lk_dec(rt, vi_ty);
      if (v_i == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->v_vec[n_v] = v_i; n_v = n_v + 1ULL;
    }
    ui = ui + 1ULL;
  }
  u64 minor_ty = 0ULL;
  if (rc == LK_V2_AD_OK) {
    u64 mt1 = lk_lctx_mk_pi(rt, &st->lctx, n_v, st->v_vec, c_app, 0u);
    if (mt1 == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      minor_ty = lk_lctx_mk_pi(rt, &st->lctx, n_bu, st->b_u, mt1, 0u);
      lk_dec(rt, mt1);
      if (minor_ty == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  if (c_app != 0ULL) { lk_dec(rt, c_app); }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  lk_v2_ind_dec_arr(rt, st->v_vec, n_v);
  lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_h; st->lctx.num_indices = saved_n; lk_dec(rt, old_h);
  if (rc != LK_V2_AD_OK) {
    if (minor_ty != 0ULL) { lk_dec(rt, minor_ty); }
    st->tmp_err = rc; return 0ULL;
  }
  u64 mnm = lk_name_replace_prefix(rt, st->pool, cnm, st->ind_name, lk_name_anon());
  if (mnm == 0ULL) { lk_dec(rt, minor_ty); st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 mfv = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, mnm, minor_ty, LK_BI_DEFAULT);
  lk_dec(rt, mnm); lk_dec(rt, minor_ty);
  if (mfv == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return mfv;
}

extern \"C\" u32 lk_v3n_build_aux_minors(LkNestedIndSt *nst) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  u64 lm = nst->lst_m_idx;
  if (nst->use_array != 0u) {
    u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
    u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x00007473694C6F74ULL, 6ULL);
    u64 nm_ih = lk_v2_ind_mk_short_name(rt, 0x0000000000006869ULL, 2ULL);
    u64 nm_mk = lk_v2_ind_mk_short_name(rt, 0x0000000000006B6DULL, 2ULL);
    u64 f_tl = (nm_tl != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT) : 0ULL;
    u64 ih_ty = 0ULL;
    if (f_tl != 0ULL) {
      lk_inc(nst->motives[2]); lk_inc(f_tl);
      ih_ty = lk_expr_mk_app(rt, nst->motives[2], f_tl);
    }
    u64 f_ih = (ih_ty != 0ULL && nm_ih != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_ih, ih_ty, LK_BI_DEFAULT) : 0ULL;
    u64 mty = 0ULL;
    if (f_ih != 0ULL) {
      lk_inc(nst->array_mk_nm); lk_inc(nst->c_lvls);
      u64 c0 = lk_expr_mk_const(rt, nst->array_mk_nm, nst->c_lvls);
      u64 c1 = 0ULL;
      if (c0 != 0ULL) { lk_inc(nst->i_app); c1 = lk_expr_mk_app(rt, c0, nst->i_app); }
      u64 c2 = 0ULL;
      if (c1 != 0ULL) { lk_inc(f_tl); c2 = lk_expr_mk_app(rt, c1, f_tl); }
      u64 ret = 0ULL;
      if (c2 != 0ULL) { lk_inc(nst->motives[1]); ret = lk_expr_mk_app(rt, nst->motives[1], c2); }
      nst->aux_fvs[0] = f_tl; nst->aux_fvs[1] = f_ih;
      if (ret != 0ULL) {
        mty = lk_lctx_mk_pi(rt, &st->lctx, 2ULL, nst->aux_fvs, ret, 0u);
        lk_dec(rt, ret);
      }
    }
    if (ih_ty != 0ULL) { lk_dec(rt, ih_ty); }
    if (f_ih != 0ULL) { lk_dec(rt, f_ih); }
    if (f_tl != 0ULL) { lk_dec(rt, f_tl); }
    if (nm_ih != 0ULL) { lk_dec(rt, nm_ih); }
    if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
    u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
    u64 mfv = (mty != 0ULL && nm_mk != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_mk, mty, LK_BI_DEFAULT) : 0ULL;
    if (mty != 0ULL) { lk_dec(rt, mty); }
    if (nm_mk != 0ULL) { lk_dec(rt, nm_mk); }
    if (mfv == 0ULL) { return LK_V2_AD_OOM; }
    st->minors[st->nminors] = mfv; st->nminors = st->nminors + 1ULL;
  }
  lk_inc(nst->list_nil_nm); lk_inc(nst->c_lvls);
  u64 n0 = lk_expr_mk_const(rt, nst->list_nil_nm, nst->c_lvls);
  u64 n1 = 0ULL;
  if (n0 != 0ULL) { lk_inc(nst->i_app); n1 = lk_expr_mk_app(rt, n0, nst->i_app); }
  u64 nty = 0ULL;
  if (n1 != 0ULL) { lk_inc(nst->motives[lm]); nty = lk_expr_mk_app(rt, nst->motives[lm], n1); }
  u64 nm_nil = lk_v2_ind_mk_short_name(rt, 0x00000000006C696EULL, 3ULL);
  u64 mn = (nty != 0ULL && nm_nil != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_nil, nty, LK_BI_DEFAULT) : 0ULL;
  if (nty != 0ULL) { lk_dec(rt, nty); }
  if (nm_nil != 0ULL) { lk_dec(rt, nm_nil); }
  if (mn == 0ULL) { return LK_V2_AD_OOM; }
  st->minors[st->nminors] = mn; st->nminors = st->nminors + 1ULL;
  u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
  u64 nm_hd = lk_v2_ind_mk_short_name(rt, 0x0000000064616568ULL, 4ULL);
  u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x000000006C696174ULL, 4ULL);
  u64 nm_ih = lk_v2_ind_mk_short_name(rt, 0x0000000000006869ULL, 2ULL);
  u64 nm_cs = lk_v2_ind_mk_short_name(rt, 0x00000000736E6F63ULL, 4ULL);
  u64 f_hd = (nm_hd != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_hd, nst->i_app, LK_BI_DEFAULT) : 0ULL;
  u64 f_tl = (f_hd != 0ULL && nm_tl != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT) : 0ULL;
  u64 ih1_ty = 0ULL; u64 ih2_ty = 0ULL;
  if (f_tl != 0ULL) {
    lk_inc(nst->motives[0]); lk_inc(f_hd);
    ih1_ty = lk_expr_mk_app(rt, nst->motives[0], f_hd);
    lk_inc(nst->motives[lm]); lk_inc(f_tl);
    ih2_ty = lk_expr_mk_app(rt, nst->motives[lm], f_tl);
  }
  u64 f_ih1 = (ih1_ty != 0ULL && nm_ih != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_ih, ih1_ty, LK_BI_DEFAULT) : 0ULL;
  u64 f_ih2 = (f_ih1 != 0ULL && ih2_ty != 0ULL && nm_ih != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_ih, ih2_ty, LK_BI_DEFAULT) : 0ULL;
  u64 cty = 0ULL;
  if (f_ih2 != 0ULL) {
    lk_inc(nst->list_cons_nm); lk_inc(nst->c_lvls);
    u64 k0 = lk_expr_mk_const(rt, nst->list_cons_nm, nst->c_lvls);
    u64 k1 = 0ULL;
    if (k0 != 0ULL) { lk_inc(nst->i_app); k1 = lk_expr_mk_app(rt, k0, nst->i_app); }
    u64 k2 = 0ULL;
    if (k1 != 0ULL) { lk_inc(f_hd); k2 = lk_expr_mk_app(rt, k1, f_hd); }
    u64 k3 = 0ULL;
    if (k2 != 0ULL) { lk_inc(f_tl); k3 = lk_expr_mk_app(rt, k2, f_tl); }
    u64 ret = 0ULL;
    if (k3 != 0ULL) { lk_inc(nst->motives[lm]); ret = lk_expr_mk_app(rt, nst->motives[lm], k3); }
    nst->aux_fvs[0] = f_hd; nst->aux_fvs[1] = f_tl;
    nst->aux_fvs[2] = f_ih1; nst->aux_fvs[3] = f_ih2;
    if (ret != 0ULL) {
      cty = lk_lctx_mk_pi(rt, &st->lctx, 4ULL, nst->aux_fvs, ret, 0u);
      lk_dec(rt, ret);
    }
  }
  if (ih2_ty != 0ULL) { lk_dec(rt, ih2_ty); }
  if (ih1_ty != 0ULL) { lk_dec(rt, ih1_ty); }
  if (f_ih2 != 0ULL) { lk_dec(rt, f_ih2); }
  if (f_ih1 != 0ULL) { lk_dec(rt, f_ih1); }
  if (f_tl != 0ULL) { lk_dec(rt, f_tl); }
  if (f_hd != 0ULL) { lk_dec(rt, f_hd); }
  if (nm_ih != 0ULL) { lk_dec(rt, nm_ih); }
  if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
  if (nm_hd != 0ULL) { lk_dec(rt, nm_hd); }
  u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
  u64 mc = (cty != 0ULL && nm_cs != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_cs, cty, LK_BI_DEFAULT) : 0ULL;
  if (cty != 0ULL) { lk_dec(rt, cty); }
  if (nm_cs != 0ULL) { lk_dec(rt, nm_cs); }
  if (mc == 0ULL) { return LK_V2_AD_OOM; }
  st->minors[st->nminors] = mc; st->nminors = st->nminors + 1ULL;
  return LK_V2_AD_OK;
}
"

/-! ## 3b. Restored Recursor Rule Builders (`I.rec`, `Array.mk`, `List.nil`/`cons`) -/

lk_cpp0! lkSfV3nRuleSrc "
#include \"lk_sf_v3_nested.hpp\"

extern \"C\" u64 lk_v3n_build_ctor_rule(LkNestedIndSt *nst, u64 cnstr, u64 cidx, u64 rec_lvls) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
  u64 cur = lk_ctor_decl_type(cnstr); lk_inc(cur);
  u64 n_bu = 0ULL; u64 n_u = 0ULL; u64 n_v = 0ULL; u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v2_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc; n_bu = n_bu + 1ULL;
      u32 fk = lk_v3n_classify_field(nst, lk_ctor_get(cur, 1u));
      if (fk == 5u) { rc = LK_V2_AD_OOM; break; }
      if (fk == 4u) { rc = LK_V2_AD_OTHER; break; }
      if (fk != 0u) {
        st->u_vec[n_u] = loc; nst->u_kind[n_u] = (u64)fk; n_u = n_u + 1ULL;
      }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    }
    i = i + 1ULL;
  }
  u64 ui = 0ULL;
  while (ui < n_u && rc == LK_V2_AD_OK) {
    u64 u_i = st->u_vec[ui];
    u64 fk = nst->u_kind[ui];
    u64 v_lam = 0ULL;
    if (fk == 2ULL || fk == 3ULL) {
      u64 r_idx = (fk == 2ULL) ? 1ULL : nst->lst_m_idx;
      u64 rp = lk_v3n_mk_rec_pre(nst, r_idx, rec_lvls);
      if (rp == 0ULL) { rc = LK_V2_AD_OOM; }
      else {
        lk_inc(u_i);
        v_lam = lk_expr_mk_app(rt, rp, u_i);
        if (v_lam == 0ULL) { rc = LK_V2_AD_OOM; }
      }
    } else {
      u64 xs_h = st->lctx.head; u64 xs_n = st->lctx.num_indices; lk_inc(xs_h);
      u64 u_ty = lk_v2_ind_tc_whnf(st, lk_lctx_get_type(&st->lctx, lk_ctor_get(u_i, 0u)));
      if (u_ty == 0ULL) { rc = st->tmp_err; }
      u64 n_xs = 0ULL;
      while (rc == LK_V2_AD_OK && lk_obj_tag(u_ty) == LK_EXPR_FORALLE) {
        if (n_xs >= LK_V2_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
        u64 xfv = lk_v2_ind_mk_local_for(st, u_ty);
        if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
        st->xs[n_xs] = xfv; n_xs = n_xs + 1ULL;
        u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
        lk_dec(rt, u_ty);
        if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
        u_ty = lk_v2_ind_tc_whnf(st, inst); lk_dec(rt, inst);
        if (u_ty == 0ULL) { rc = st->tmp_err; break; }
      }
      if (rc == LK_V2_AD_OK) {
        u64 rp = lk_v3n_mk_rec_pre(nst, 0ULL, rec_lvls);
        lk_inc(u_i);
        u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
        u64 rf = (rp != 0ULL && ua != 0ULL) ? lk_expr_mk_app(rt, rp, ua) : 0ULL;
        if (rf == 0ULL) {
          if (rp != 0ULL && ua == 0ULL) { lk_dec(rt, rp); }
          if (ua != 0ULL && rp == 0ULL) { lk_dec(rt, ua); }
          rc = LK_V2_AD_OOM;
        } else {
          v_lam = lk_lctx_mk_lambda(rt, &st->lctx, n_xs, st->xs, rf, 0u);
          lk_dec(rt, rf);
          if (v_lam == 0ULL) { rc = LK_V2_AD_OOM; }
        }
      }
      if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
      lk_v2_ind_dec_arr(rt, st->xs, n_xs);
      u64 old_xh = st->lctx.head;
      st->lctx.head = xs_h; st->lctx.num_indices = xs_n; lk_dec(rt, old_xh);
    }
    if (rc == LK_V2_AD_OK) { st->v_vec[n_v] = v_lam; n_v = n_v + 1ULL; }
    ui = ui + 1ULL;
  }
  u64 rhs = 0ULL;
  if (rc == LK_V2_AD_OK) {
    lk_inc(st->minors[cidx]);
    u64 e0 = lk_v2_ind_mk_app_n(rt, st->minors[cidx], n_bu, st->b_u);
    u64 e1 = (e0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, e0, n_v, st->v_vec) : 0ULL;
    rhs = lk_v3n_wrap_rhs(nst, n_bu, st->b_u, e1);
    if (rhs == 0ULL) { rc = LK_V2_AD_OOM; }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  lk_v2_ind_dec_arr(rt, st->v_vec, n_v);
  lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
  u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
  if (rc != LK_V2_AD_OK) {
    if (rhs != 0ULL) { lk_dec(rt, rhs); }
    st->tmp_err = rc; return 0ULL;
  }
  lk_inc(cnm);
  u64 rule = lk_rec_rule_mk(rt, cnm, lk_box(n_bu), rhs);
  if (rule == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return rule;
}

extern \"C\" u64 lk_v3n_build_aux_rules(LkNestedIndSt *nst, u64 is_list, u64 rec_lvls) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  if (is_list == 0ULL) {
    u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
    u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x00007473694C6F74ULL, 6ULL);
    u64 f_tl = (nm_tl != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT) : 0ULL;
    if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
    u64 rhs = 0ULL;
    if (f_tl != 0ULL) {
      u64 rp = lk_v3n_mk_rec_pre(nst, 2ULL, rec_lvls);
      u64 ih = 0ULL;
      if (rp != 0ULL) { lk_inc(f_tl); ih = lk_expr_mk_app(rt, rp, f_tl); }
      lk_inc(st->minors[st->nctors]); lk_inc(f_tl);
      u64 e0 = lk_expr_mk_app(rt, st->minors[st->nctors], f_tl);
      u64 e1 = (e0 != 0ULL && ih != 0ULL) ? lk_expr_mk_app(rt, e0, ih) : 0ULL;
      if (e1 == 0ULL) {
        if (e0 != 0ULL && ih == 0ULL) { lk_dec(rt, e0); }
        if (ih != 0ULL && e0 == 0ULL) { lk_dec(rt, ih); }
      }
      nst->aux_fvs[0] = f_tl;
      rhs = lk_v3n_wrap_rhs(nst, 1ULL, nst->aux_fvs, e1);
      lk_dec(rt, f_tl);
    }
    u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
    if (rhs == 0ULL) { return 0ULL; }
    lk_inc(nst->array_mk_nm);
    u64 rule = lk_rec_rule_mk(rt, nst->array_mk_nm, lk_box(1ULL), rhs);
    if (rule == 0ULL) { return 0ULL; }
    return lk_list_cons(rt, rule, lk_list_nil());
  }
  u64 lm = nst->lst_m_idx;
  u64 nil_mi = st->nctors + ((nst->use_array != 0u) ? 1ULL : 0ULL);
  lk_inc(st->minors[nil_mi]);
  u64 nrhs = lk_v3n_wrap_rhs(nst, 0ULL, (u64 *)0ULL, st->minors[nil_mi]);
  if (nrhs == 0ULL) { return 0ULL; }
  lk_inc(nst->list_nil_nm);
  u64 r_nil = lk_rec_rule_mk(rt, nst->list_nil_nm, lk_box(0ULL), nrhs);
  if (r_nil == 0ULL) { return 0ULL; }
  u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
  u64 nm_hd = lk_v2_ind_mk_short_name(rt, 0x0000000064616568ULL, 4ULL);
  u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x000000006C696174ULL, 4ULL);
  u64 f_hd = (nm_hd != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_hd, nst->i_app, LK_BI_DEFAULT) : 0ULL;
  u64 f_tl = (f_hd != 0ULL && nm_tl != 0ULL)
    ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT) : 0ULL;
  if (nm_hd != 0ULL) { lk_dec(rt, nm_hd); }
  if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
  u64 crhs = 0ULL;
  if (f_tl != 0ULL) {
    u64 rp0 = lk_v3n_mk_rec_pre(nst, 0ULL, rec_lvls);
    u64 ih1 = 0ULL;
    if (rp0 != 0ULL) { lk_inc(f_hd); ih1 = lk_expr_mk_app(rt, rp0, f_hd); }
    u64 rpl = lk_v3n_mk_rec_pre(nst, lm, rec_lvls);
    u64 ih2 = 0ULL;
    if (rpl != 0ULL) { lk_inc(f_tl); ih2 = lk_expr_mk_app(rt, rpl, f_tl); }
    lk_inc(st->minors[nil_mi + 1ULL]); lk_inc(f_hd);
    u64 e0 = lk_expr_mk_app(rt, st->minors[nil_mi + 1ULL], f_hd);
    u64 e1 = 0ULL;
    if (e0 != 0ULL) { lk_inc(f_tl); e1 = lk_expr_mk_app(rt, e0, f_tl); }
    u64 e2 = (e1 != 0ULL && ih1 != 0ULL) ? lk_expr_mk_app(rt, e1, ih1) : 0ULL;
    if (e2 == 0ULL) {
      if (e1 != 0ULL && ih1 == 0ULL) { lk_dec(rt, e1); }
      if (ih1 != 0ULL && e1 == 0ULL) { lk_dec(rt, ih1); }
    }
    u64 e3 = (e2 != 0ULL && ih2 != 0ULL) ? lk_expr_mk_app(rt, e2, ih2) : 0ULL;
    if (e3 == 0ULL) {
      if (e2 != 0ULL && ih2 == 0ULL) { lk_dec(rt, e2); }
      if (ih2 != 0ULL && e2 == 0ULL) { lk_dec(rt, ih2); }
    }
    nst->aux_fvs[0] = f_hd; nst->aux_fvs[1] = f_tl;
    crhs = lk_v3n_wrap_rhs(nst, 2ULL, nst->aux_fvs, e3);
  }
  if (f_tl != 0ULL) { lk_dec(rt, f_tl); }
  if (f_hd != 0ULL) { lk_dec(rt, f_hd); }
  u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
  if (crhs == 0ULL) { lk_dec(rt, r_nil); return 0ULL; }
  lk_inc(nst->list_cons_nm);
  u64 r_cons = lk_rec_rule_mk(rt, nst->list_cons_nm, lk_box(2ULL), crhs);
  if (r_cons == 0ULL) { lk_dec(rt, r_nil); return 0ULL; }
  u64 rl1 = lk_list_cons(rt, r_cons, lk_list_nil());
  if (rl1 == 0ULL) { lk_dec(rt, r_nil); return 0ULL; }
  return lk_list_cons(rt, r_nil, rl1);
}
"

/-! ## 3c. Restored Recursor Registration & Defensive Self-Checks -/

lk_cpp0! lkSfV3nRecDeclSrc "
#include \"lk_sf_v3_nested.hpp\"

extern \"C\" u32 lk_v3n_add_one_rec(LkNestedIndSt *nst, u64 r_idx, u64 rec_lps, u64 rules) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  lk_inc(nst->motives[r_idx]); lk_inc(nst->majors[r_idx]);
  u64 capp = lk_expr_mk_app(rt, nst->motives[r_idx], nst->majors[r_idx]);
  if (capp == 0ULL) { lk_dec(rt, rules); return LK_V2_AD_OOM; }
  st->tmp_fvar = nst->majors[r_idx];
  u64 rt1 = lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, capp, 0u);
  lk_dec(rt, capp);
  u64 rt2 = (rt1 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, st->nminors, st->minors, rt1, 0u) : 0ULL;
  if (rt1 != 0ULL) { lk_dec(rt, rt1); }
  u64 rt3 = (rt2 != 0ULL)
    ? lk_lctx_mk_pi(rt, &st->lctx, nst->nmotives, nst->motives, rt2, 0u) : 0ULL;
  if (rt2 != 0ULL) { lk_dec(rt, rt2); }
  u64 rt4 = (rt3 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, st->nparams, st->params, rt3, 0u) : 0ULL;
  if (rt3 != 0ULL) { lk_dec(rt, rt3); }
  u64 rty = (rt4 != 0ULL) ? lk_expr_infer_implicit(rt, rt4, 1u) : 0ULL;
  if (rt4 != 0ULL) { lk_dec(rt, rt4); }
  if (rty == 0ULL) { lk_dec(rt, rules); return LK_V2_AD_OOM; }
  lk_inc(st->ind_name);
  u64 all = lk_list_cons(rt, st->ind_name, lk_list_nil());
  if (all == 0ULL) { lk_dec(rt, rty); lk_dec(rt, rules); return LK_V2_AD_OOM; }
  lk_inc(nst->rec_names[r_idx]); lk_inc(rec_lps);
  u64 rcval = lk_cval_mk(rt, nst->rec_names[r_idx], rec_lps, rty);
  if (rcval == 0ULL) { lk_dec(rt, all); lk_dec(rt, rules); return LK_V2_AD_OOM; }
  u64 rv0 = lk_rec_val_mk(
      rt, rcval, all, lk_box(st->nparams), lk_box(0ULL), lk_box(nst->nmotives));
  u64 rval = lk_rec_val_finish(rt, rv0, lk_box(st->nminors), rules, 0u);
  u64 rci = (rval != 0ULL) ? lk_cinfo_mk_rec(rt, rval) : 0ULL;
  if (rci == 0ULL) { return LK_V2_AD_OOM; }
  u32 rc = lk_v2_ind_add_const(st, rci, nst->rec_names[r_idx]);
  lk_dec(rt, rci);
  return rc;
}

extern \"C\" u32 lk_v3n_check_one_lhs(LkSimpleIndSt *st, u64 lhs) {
  LkRuntime *rt = st->rt;
  if (lhs == 0ULL) { return LK_V2_AD_OOM; }
  u64 exp_ty = lk_v2_ind_tc_infer(st, lhs);
  u64 red = (exp_ty != 0ULL) ? lk_v2_ind_tc_whnf(st, lhs) : 0ULL;
  u64 act_ty = (red != 0ULL) ? lk_v2_ind_tc_infer(st, red) : 0ULL;
  u32 rc = LK_V2_AD_OK;
  if (exp_ty == 0ULL || red == 0ULL || act_ty == 0ULL) { rc = st->tmp_err; }
  else {
    u32 eq = lk_v2_ind_tc_is_def_eq(st, act_ty, exp_ty);
    if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; }
    else if (eq == 0u) { rc = LK_V2_AD_OTHER; }
  }
  if (act_ty != 0ULL) { lk_dec(rt, act_ty); }
  if (red != 0ULL) { lk_dec(rt, red); }
  if (exp_ty != 0ULL) { lk_dec(rt, exp_ty); }
  lk_dec(rt, lhs);
  return rc;
}

/* Declare all restored recursors (`I.rec`, `I.rec_1`, `I.rec_2`) and run defensive self-checks. */
extern \"C\" u32 lk_v3n_declare_and_check_recs(LkNestedIndSt *nst) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  u64 nm_t = lk_v2_ind_mk_short_name(rt, 0x74ULL, 1ULL);
  u64 nm_m = lk_v2_ind_mk_short_name(rt, 0x0000657669746F6DULL, 6ULL);
  if (nm_t == 0ULL || nm_m == 0ULL) {
    if (nm_t != 0ULL) { lk_dec(rt, nm_t); }
    if (nm_m != 0ULL) { lk_dec(rt, nm_m); }
    return LK_V2_AD_OOM;
  }
  u64 r = 0ULL;
  while (r < nst->nmotives) {
    u64 dom = (r == 0ULL) ? nst->i_app
      : ((nst->use_array != 0u && r == 1ULL) ? nst->arr_app : nst->lst_app);
    u64 maj = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_t, dom, LK_BI_DEFAULT);
    if (maj == 0ULL) { lk_dec(rt, nm_t); lk_dec(rt, nm_m); return LK_V2_AD_OOM; }
    nst->majors[r] = maj;
    lk_inc(st->elim_level);
    u64 s0 = lk_expr_mk_sort(rt, st->elim_level);
    st->tmp_fvar = maj;
    u64 mty = (s0 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, s0, 0u) : 0ULL;
    if (s0 != 0ULL) { lk_dec(rt, s0); }
    u64 mnm = lk_name_append_index_after(rt, nm_m, r + 1ULL);
    u64 mfv = (mty != 0ULL && mnm != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, mnm, mty, LK_BI_DEFAULT) : 0ULL;
    if (mnm != 0ULL) { lk_dec(rt, mnm); }
    if (mty != 0ULL) { lk_dec(rt, mty); }
    if (mfv == 0ULL) { lk_dec(rt, nm_t); lk_dec(rt, nm_m); return LK_V2_AD_OOM; }
    nst->motives[r] = mfv;
    r = r + 1ULL;
  }
  lk_dec(rt, nm_t); lk_dec(rt, nm_m);
  u64 ih_str = lk_v2_ind_mk_short_str(rt, 0x000000000068695FULL, 3ULL);
  if (ih_str == 0ULL) { return LK_V2_AD_OOM; }
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u) {
    u64 mfv = lk_v3n_build_ctor_minor(nst, lk_ctor_get(cs, 0u), ih_str);
    if (mfv == 0ULL) { lk_dec(rt, ih_str); return st->tmp_err; }
    st->minors[st->nminors] = mfv; st->nminors = st->nminors + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  lk_dec(rt, ih_str);
  u32 rc = lk_v3n_build_aux_minors(nst);
  if (rc != LK_V2_AD_OK) { return rc; }
  u64 pid = lk_ctor_get(st->elim_level, 0u);
  lk_inc(pid); lk_inc(st->lparams);
  u64 rec_lps = lk_list_cons(rt, pid, st->lparams);
  lk_inc(st->elim_level); lk_inc(st->levels);
  u64 rec_lvls = lk_list_cons(rt, st->elim_level, st->levels);
  if (rec_lps == 0ULL || rec_lvls == 0ULL) {
    if (rec_lps != 0ULL) { lk_dec(rt, rec_lps); }
    if (rec_lvls != 0ULL) { lk_dec(rt, rec_lvls); }
    return LK_V2_AD_OOM;
  }
  u64 cidx = 0ULL; cs = st->ctors;
  while (lk_is_scalar(cs) == 0u && rc == LK_V2_AD_OK) {
    u64 rule = lk_v3n_build_ctor_rule(nst, lk_ctor_get(cs, 0u), cidx, rec_lvls);
    if (rule == 0ULL) { rc = st->tmp_err; break; }
    st->rules_arr[cidx] = rule; cidx = cidx + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  u64 rules0 = lk_list_nil();
  u64 rj = cidx;
  while (rc == LK_V2_AD_OK && rj > 0ULL) {
    rj = rj - 1ULL;
    u64 node = lk_list_cons(rt, st->rules_arr[rj], rules0);
    st->rules_arr[rj] = 0ULL;
    if (node == 0ULL) { rules0 = lk_list_nil(); rc = LK_V2_AD_OOM; break; }
    rules0 = node;
  }
  if (rc != LK_V2_AD_OK) {
    lk_v2_ind_dec_arr(rt, st->rules_arr, rj);
    lk_dec(rt, rules0); lk_dec(rt, rec_lps); lk_dec(rt, rec_lvls);
    return rc;
  }
  rc = lk_v3n_add_one_rec(nst, 0ULL, rec_lps, rules0);
  if (rc == LK_V2_AD_OK && nst->use_array != 0u) {
    u64 arules = lk_v3n_build_aux_rules(nst, 0ULL, rec_lvls);
    rc = (arules != 0ULL) ? lk_v3n_add_one_rec(nst, 1ULL, rec_lps, arules) : LK_V2_AD_OOM;
  }
  if (rc == LK_V2_AD_OK) {
    u64 lrules = lk_v3n_build_aux_rules(nst, 1ULL, rec_lvls);
    rc = (lrules != 0ULL)
      ? lk_v3n_add_one_rec(nst, nst->lst_m_idx, rec_lps, lrules) : LK_V2_AD_OOM;
  }
  r = 0ULL;
  while (rc == LK_V2_AD_OK && r < nst->nmotives) {
    u64 rci = lk_env_find_rt(rt, st->pool, st->env, nst->rec_names[r]);
    if (rci == 0ULL) { rc = LK_V2_AD_OTHER; break; }
    u64 chk = lk_v2_ind_tc_check(st, lk_cinfo_type(rci), lk_cinfo_lparams(rci));
    if (chk == 0ULL) { rc = st->tmp_err; break; }
    lk_dec(rt, chk);
    r = r + 1ULL;
  }
  if (rc == LK_V2_AD_OK) {
    u64 rp0 = lk_v3n_mk_rec_pre(nst, 0ULL, rec_lvls);
    if (rp0 == 0ULL) { rc = LK_V2_AD_OOM; }
    cs = st->ctors;
    while (rc == LK_V2_AD_OK && lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u); u64 cnm = lk_ctor_decl_name(cnstr);
      u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
      u64 cur = lk_ctor_decl_type(cnstr); lk_inc(cur);
      u64 n_bu = 0ULL; u64 i = 0ULL;
      while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
        u64 arg = (i < st->nparams) ? st->params[i] : lk_v2_ind_mk_local_for(st, cur);
        if (arg == 0ULL) { rc = LK_V2_AD_OOM; break; }
        if (i >= st->nparams) { st->b_u[n_bu] = arg; n_bu = n_bu + 1ULL; }
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), arg);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt; i = i + 1ULL;
      }
      if (rc == LK_V2_AD_OK) {
        lk_inc(cnm); lk_inc(st->levels);
        u64 in0 = lk_expr_mk_const(rt, cnm, st->levels);
        u64 in1 = (in0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in0, st->nparams, st->params) : 0ULL;
        u64 intro = (in1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in1, n_bu, st->b_u) : 0ULL;
        u64 lhs = 0ULL;
        if (intro != 0ULL) { lk_inc(rp0); lhs = lk_expr_mk_app(rt, rp0, intro); }
        rc = lk_v3n_check_one_lhs(st, lhs);
      }
      if (cur != 0ULL) { lk_dec(rt, cur); }
      lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
      u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
      cs = lk_ctor_get(cs, 1u);
    }
    if (rp0 != 0ULL) { lk_dec(rt, rp0); }
  }
  if (rc == LK_V2_AD_OK && nst->use_array != 0u) {
    u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
    u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x00007473694C6F74ULL, 6ULL);
    u64 f_tl = (nm_tl != 0ULL)
      ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT) : 0ULL;
    if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
    u64 rp1 = (f_tl != 0ULL) ? lk_v3n_mk_rec_pre(nst, 1ULL, rec_lvls) : 0ULL;
    u64 lhs = 0ULL;
    if (rp1 != 0ULL) {
      lk_inc(nst->array_mk_nm); lk_inc(nst->c_lvls);
      u64 c0 = lk_expr_mk_const(rt, nst->array_mk_nm, nst->c_lvls);
      u64 c1 = 0ULL;
      if (c0 != 0ULL) { lk_inc(nst->i_app); c1 = lk_expr_mk_app(rt, c0, nst->i_app); }
      u64 c2 = 0ULL;
      if (c1 != 0ULL) { lk_inc(f_tl); c2 = lk_expr_mk_app(rt, c1, f_tl); }
      lhs = (c2 != 0ULL) ? lk_expr_mk_app(rt, rp1, c2) : 0ULL;
      if (c2 == 0ULL) { lk_dec(rt, rp1); }
    }
    rc = lk_v3n_check_one_lhs(st, lhs);
    if (f_tl != 0ULL) { lk_dec(rt, f_tl); }
    u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
  }
  if (rc == LK_V2_AD_OK) {
    u64 rpl = lk_v3n_mk_rec_pre(nst, nst->lst_m_idx, rec_lvls);
    if (rpl == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      lk_inc(nst->list_nil_nm); lk_inc(nst->c_lvls);
      u64 n0 = lk_expr_mk_const(rt, nst->list_nil_nm, nst->c_lvls);
      u64 n1 = 0ULL;
      if (n0 != 0ULL) { lk_inc(nst->i_app); n1 = lk_expr_mk_app(rt, n0, nst->i_app); }
      u64 lhs0 = 0ULL;
      if (n1 != 0ULL) { lk_inc(rpl); lhs0 = lk_expr_mk_app(rt, rpl, n1); }
      rc = lk_v3n_check_one_lhs(st, lhs0);
      if (rc == LK_V2_AD_OK) {
        u64 sh = st->lctx.head; u64 sn = st->lctx.num_indices; lk_inc(sh);
        u64 nm_hd = lk_v2_ind_mk_short_name(rt, 0x0000000064616568ULL, 4ULL);
        u64 nm_tl = lk_v2_ind_mk_short_name(rt, 0x000000006C696174ULL, 4ULL);
        u64 f_hd = (nm_hd != 0ULL)
          ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_hd, nst->i_app, LK_BI_DEFAULT)
          : 0ULL;
        u64 f_tl = (f_hd != 0ULL && nm_tl != 0ULL)
          ? lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_tl, nst->lst_app, LK_BI_DEFAULT)
          : 0ULL;
        if (nm_hd != 0ULL) { lk_dec(rt, nm_hd); }
        if (nm_tl != 0ULL) { lk_dec(rt, nm_tl); }
        u64 lhs1 = 0ULL;
        if (f_tl != 0ULL) {
          lk_inc(nst->list_cons_nm); lk_inc(nst->c_lvls);
          u64 k0 = lk_expr_mk_const(rt, nst->list_cons_nm, nst->c_lvls);
          u64 k1 = 0ULL;
          if (k0 != 0ULL) { lk_inc(nst->i_app); k1 = lk_expr_mk_app(rt, k0, nst->i_app); }
          u64 k2 = 0ULL;
          if (k1 != 0ULL) { lk_inc(f_hd); k2 = lk_expr_mk_app(rt, k1, f_hd); }
          u64 k3 = 0ULL;
          if (k2 != 0ULL) { lk_inc(f_tl); k3 = lk_expr_mk_app(rt, k2, f_tl); }
          if (k3 != 0ULL) { lk_inc(rpl); lhs1 = lk_expr_mk_app(rt, rpl, k3); }
        }
        rc = lk_v3n_check_one_lhs(st, lhs1);
        if (f_tl != 0ULL) { lk_dec(rt, f_tl); }
        if (f_hd != 0ULL) { lk_dec(rt, f_hd); }
        u64 oh = st->lctx.head; st->lctx.head = sh; st->lctx.num_indices = sn; lk_dec(rt, oh);
      }
      lk_dec(rt, rpl);
    }
  }
  lk_dec(rt, rec_lps); lk_dec(rt, rec_lvls);
  return rc;
}
"

/-! ## 4. Cleanup & Top-Level `lk_sf_v3n_add_inductive_budget` Entrypoint -/

lk_cpp0! lkSfV3nEntrySrc "
#include \"lk_sf_v3_nested.hpp\"

extern \"C\" void lk_v3n_destroy(LkNestedIndSt *nst, u32 do_rollback) {
  LkSimpleIndSt *st = &nst->base;
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    u64 k = st->n_added;
    while (k > 0ULL) {
      k = k - 1ULL;
      (void)lk_env_erase(rt, st->pool, st->env, st->added[k]);
    }
  }
  u64 i = 0ULL;
  while (i < 3ULL) {
    if (nst->motives[i] != 0ULL) { lk_dec(rt, nst->motives[i]); }
    if (nst->majors[i] != 0ULL) { lk_dec(rt, nst->majors[i]); }
    i = i + 1ULL;
  }
  if (nst->rec_names[1] != 0ULL) { lk_dec(rt, nst->rec_names[1]); }
  if (nst->rec_names[2] != 0ULL) { lk_dec(rt, nst->rec_names[2]); }
  if (nst->lst_app != 0ULL) { lk_dec(rt, nst->lst_app); }
  if (nst->arr_app != 0ULL) { lk_dec(rt, nst->arr_app); }
  if (nst->i_app != 0ULL) { lk_dec(rt, nst->i_app); }
  if (nst->c_lvls != 0ULL) { lk_dec(rt, nst->c_lvls); }
  if (nst->c_lvl != 0ULL) { lk_dec(rt, nst->c_lvl); }
  if (nst->array_mk_nm != 0ULL) { lk_dec(rt, nst->array_mk_nm); }
  if (nst->list_cons_nm != 0ULL) { lk_dec(rt, nst->list_cons_nm); }
  if (nst->list_nil_nm != 0ULL) { lk_dec(rt, nst->list_nil_nm); }
  if (nst->array_nm != 0ULL) { lk_dec(rt, nst->array_nm); }
  if (nst->list_nm != 0ULL) { lk_dec(rt, nst->list_nm); }
  lk_v2_ind_destroy(st, 0u);
}

extern \"C\" u32 lk_sf_v3n_add_inductive_budget(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  u32 rc0 = lk_sf_v3_add_inductive_budget(tc_ctx, rt, pool, env, decl, out_err);
  if (rc0 == LK_V2_AD_OK || rc0 == LK_V2_AD_OOM) { return rc0; }
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL ||
      decl == 0ULL || lk_is_scalar(decl) != 0u || lk_decl_kind(decl) != LK_DECL_INDUCT ||
      lk_decl_is_unsafe_induct(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = rc0; }
    return rc0;
  }
  u64 lparams = lk_decl_induct_lparams(decl);
  u64 np_box = lk_decl_induct_nparams(decl);
  u64 types = lk_decl_induct_types(decl);
  if (lk_is_scalar(np_box) == 0u || lk_is_scalar(types) != 0u ||
      lk_is_scalar(lk_ctor_get(types, 1u)) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = rc0; }
    return rc0;
  }
  u64 nparams = np_box >> 1ULL;
  if (nparams > LK_V2_IND_MAX_PARAMS ||
      lk_v2_ind_check_dup_lparams((BiPool *)pool, lparams) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = rc0; }
    return rc0;
  }
  u64 ind_type = lk_ctor_get(types, 0u);
  u64 ctors = lk_indtype_ctors(ind_type);
  u64 nctors = lk_list_len(ctors);
  if (nctors == 0ULL || nctors > LK_V3N_MAX_CTORS) {
    if ((u64)out_err != 0ULL) { *out_err = rc0; }
    return rc0;
  }
  LkSfCtx *parent = (LkSfCtx *)tc_ctx;
  if ((u64)parent->st == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = rc0; }
    return rc0;
  }
  u64 nst_raw = c0_mheap_malloc(&rt->mh, sizeof(LkNestedIndSt));
  if (nst_raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  LkNestedIndSt *nst = (LkNestedIndSt *)nst_raw;
  LkSimpleIndSt *st = &nst->base;
  st->rt = rt; st->pool = (BiPool *)pool; st->env = env;
  st->tc_st = parent->st; st->hooks = parent->hooks;
  st->lparams = lparams; st->nparams = nparams;
  st->ind_type = ind_type; st->ind_name = lk_indtype_name(ind_type);
  st->orig_ty = lk_indtype_type(ind_type); st->ctors = ctors; st->nctors = nctors;
  st->levels = 0ULL; st->ind_const = 0ULL; st->result_level = 0ULL;
  st->elim_level = 0ULL; st->rec_name = 0ULL;
  st->is_not_zero = 0u; st->is_impred = 0u; st->is_k = 0u;
  st->has_projs = 0u; st->has_eta = 0u; st->has_large_elim = 0u;
  st->is_rec = 0u; st->tmp_err = 0u;
  st->n_params_init = 0ULL; st->nindices = 0ULL; st->n_indices_init = 0ULL;
  st->m_major = 0ULL; st->m_C = 0ULL; st->nminors = 0ULL; st->n_added = 0ULL;
  st->tmp_fvar = 0ULL;
  u64 max_rd = parent->max_rec_depth;
  if (max_rd == 0ULL || max_rd > LK_SF_V3_IND_MAX_REC_DEPTH) {
    max_rd = LK_SF_V3_IND_MAX_REC_DEPTH;
  }
  u64 fuel = parent->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V3_IND_DEFAULT_FUEL; }
  if (fuel > LK_SF_V3_IND_MAX_FUEL) { fuel = LK_SF_V3_IND_MAX_FUEL; }
  st->tc_ctx.st = parent->st;
  st->tc_ctx.hooks = (lean::AccelHooks *)0ULL;
  st->tc_ctx.max_rec_depth = max_rd;
  st->tc_ctx.fuel = fuel;
  st->tc_ctx.last_err = 0u; st->tc_ctx._pad = 0u;
  nst->list_nm = 0ULL; nst->array_nm = 0ULL;
  nst->list_nil_nm = 0ULL; nst->list_cons_nm = 0ULL; nst->array_mk_nm = 0ULL;
  nst->c_lvl = 0ULL; nst->c_lvls = 0ULL;
  nst->i_app = 0ULL; nst->arr_app = 0ULL; nst->lst_app = 0ULL;
  nst->rec_names[0] = 0ULL; nst->rec_names[1] = 0ULL; nst->rec_names[2] = 0ULL;
  nst->motives[0] = 0ULL; nst->motives[1] = 0ULL; nst->motives[2] = 0ULL;
  nst->majors[0] = 0ULL; nst->majors[1] = 0ULL; nst->majors[2] = 0ULL;
  nst->nmotives = 0ULL; nst->lst_m_idx = 0ULL;
  nst->use_array = 0u; nst->use_list = 0u;
  lk_lctx_init(&st->lctx, (BiPool *)pool);
  if (lk_ngen_init_kernel_fresh(rt, &st->ngen) == 0u) {
    lk_lctx_destroy(rt, &st->lctx);
    c0_mheap_free(&rt->mh, nst_raw);
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  u32 rc = lk_v2_ind_check_type(st);
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_flags_and_elim(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v3n_init_containers(nst); }
  if (rc == LK_V2_AD_OK) { rc = lk_v3n_check_ctors(nst); }
  if (rc == LK_V2_AD_OK) { rc = lk_v3n_declare_ind_ctors(nst); }
  if (rc == LK_V2_AD_OK) { rc = lk_v3n_declare_and_check_recs(nst); }
  if (rc == LK_V2_AD_OK) {
    (void)lk_env_update_clean_induct_block(rt, st->pool, env, st->added, st->n_added);
    lk_v3n_destroy(nst, 0u);
  } else {
    lk_v3n_destroy(nst, 1u);
  }
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}
"

/-! ## 5. Acyclic Module Packaging & Zero-Layer-3a Guards -/

/-- Newly authored `19` V3-nested inductive functions (`8+4+2+3+2`). -/
@[expose] def lkSfSimpleInductV3NestedSrc_fns : List Fn :=
  lkSfV3nCanonSrc_fns ++ lkSfV3nMinorSrc_fns ++ lkSfV3nRuleSrc_fns ++
  lkSfV3nRecDeclSrc_fns ++ lkSfV3nEntrySrc_fns

/-- Topologically ordered Stage-3 inductive functions (`34` `SimpleInductV3` + `19` nested). -/
@[expose] def lkSfV3NestedInd_fns : List Fn :=
  lkSfV3SimpleInd_fns ++ lkSfSimpleInductV3NestedSrc_fns

/-- Exact external callees of `lkSfV3NestedInd_fns` resolved strictly from Layer 1 + Layer 2. -/
@[expose] def lkSfV3NestedIndExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3NestedInd_fns
        (lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns))

/-- Closed acyclic `DirectCertGen`-compatible Stage-3 nested-inductive module (`53` fns). -/
@[expose] def lkSfV3NestedIndMod : LeanQbe.T.Module :=
  { fns := lkSfV3NestedInd_fns, externs := lkSfV3NestedIndExterns, exits := [] }

end

#guard lkSfV3nCanonSrc_fns.length == 8
#guard lkSfV3nMinorSrc_fns.length == 4
#guard lkSfV3nRuleSrc_fns.length == 2
#guard lkSfV3nRecDeclSrc_fns.length == 3
#guard lkSfV3nEntrySrc_fns.length == 2
#guard lkSfSimpleInductV3NestedSrc_fns.length == 19
#guard lkSfV3NestedInd_fns.length == 53
#guard lkSfSimpleInductV3NestedSrc_fns.all Fn.noStackAlloc
#guard lkSfSimpleInductV3NestedSrc_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3NestedInd_fns.all Fn.noStackAlloc
#guard lkSfV3NestedInd_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3NestedInd_fns.all (fun f => f.checkCallsOk f.callees [])
#guard (lkSfV3NestedInd_fns.map Fn.name).eraseDups.length == lkSfV3NestedInd_fns.length
#guard lkSfV3NestedIndMod.checkAcyclicTrie == true
#guard lkSfV3NestedIndExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name)
#guard lkSfV3NestedIndExterns.all (fun e => !(lkSfIndLayer_fns.map Fn.name).contains e.name)

public section

theorem lkSfSimpleInductV3NestedSrc_fns_wf : ∀ f ∈ lkSfSimpleInductV3NestedSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfSimpleInductV3NestedSrc_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfV3nCanonSrc_fns_wf f h1
  · exact lkSfV3nMinorSrc_fns_wf f h2
  · exact lkSfV3nRuleSrc_fns_wf f h3
  · exact lkSfV3nRecDeclSrc_fns_wf f h4
  · exact lkSfV3nEntrySrc_fns_wf f h5

theorem lkSfV3NestedInd_fns_wf : ∀ f ∈ lkSfV3NestedInd_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3NestedInd_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3SimpleInd_fns_wf f h1
  · exact lkSfSimpleInductV3NestedSrc_fns_wf f h2

theorem lkSfV3NestedIndMod_checkAcyclic : lkSfV3NestedIndMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV3NestedInd_names_nodup : (lkSfV3NestedInd_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3NestedInd_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3nCanonSrc_fns_wf
#assert_std3 lkSfV3nMinorSrc_fns_wf
#assert_std3 lkSfV3nRuleSrc_fns_wf
#assert_std3 lkSfV3nRecDeclSrc_fns_wf
#assert_std3 lkSfV3nEntrySrc_fns_wf
#assert_std3 lkSfSimpleInductV3NestedSrc_fns_wf
#assert_std3 lkSfV3NestedInd_fns_wf
#assert_std3 lkSfV3NestedIndMod_checkAcyclic
#assert_std3 lkSfV3NestedInd_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
