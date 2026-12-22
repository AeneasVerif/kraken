/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 Big Single & 2-Type Mutual Inductive Core (`SingleFile/SimpleInductV4Core`)

Part 1 of the standalone Stage-4 inductive checker (`SimpleInductV4Core` + `SimpleInductV4`):
100% architecture-free (`0` ISA imports, `0` stack allocations, `<= 6` args/fn, acyclic DAG,
`0` Layer-3a `Inductive` dependencies).

Contains:
- C++0 ABI header `lk_sf_v4_ind.hpp` and unified heap-allocated `LkV4IndSt` supporting
  `ntypes in {1, 2}`, `nparams <= 32`, `nindices <= 16`, total `ctors <= 80`, `fields <= 192`,
  and high-fuel budgets `(max_rec_depth <= 512, fuel <= 0x3FFFFFFF)`.
- High-fuel TC wrappers, mutual occurrence DFS (`DFS_CAP = 2048`), mutual `is_valid_app_i`,
  mutual strict positivity across both `I_0` and `I_1`, and recursive-argument classifier.
- Steps 1–4: type header/param/sort/flag validation, constructor checking with temporary axioms,
  and `.inductInfo` (`all = [I_0, ...]`) / `.ctorInfo` registration with atomic rollback.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.SimpleInductV4Core leaked arch imports: {arch.toList}"

public section

/-! ## 1. C++0 ABI Header (`lk_sf_v4_ind.hpp`) -/

cpp0_header! "lk_sf_v4_ind.hpp" "
#ifndef LK_SF_V4_IND_HPP
#define LK_SF_V4_IND_HPP

#include \"lk_sf_v3_ind.hpp\"

/* Stage-4 finite TC budgets matching `KernelV3HighFuel`/`KernelV4`: default `(128, 256)`,
   probe caps `(512, 0x3FFFFFFF)`. */
#define LK_SF_V4_IND_DEFAULT_REC_DEPTH 128ULL
#define LK_SF_V4_IND_MAX_REC_DEPTH     512ULL
#define LK_SF_V4_IND_DEFAULT_FUEL      256ULL
#define LK_SF_V4_IND_MAX_FUEL          1073741823ULL

/* Static Stage-4 capacities (0 dynamic realloc, 0 stackalloc): handles big single inductives
   (`np <= 32`, `ni <= 16`, `ctors <= 80`, `fields <= 192`) and 2-type mutual inductives. */
#define LK_V4_IND_MAX_TYPES     2ULL
#define LK_V4_IND_MAX_PARAMS    32ULL
#define LK_V4_IND_MAX_INDICES   16ULL
#define LK_V4_IND_MAX_ARGS      64ULL
#define LK_V4_IND_MAX_CTORS     80ULL
#define LK_V4_IND_MAX_FIELDS    192ULL
#define LK_V4_IND_MAX_XS        32ULL
#define LK_V4_IND_MAX_ADDED     88ULL
#define LK_V4_IND_DFS_CAP       2048ULL

/* Unified heap-allocated state for Stage-4 big single (`ntypes == 1`) and 2-type mutual
   (`ntypes == 2`) non-nested Phase-1 inductive checking. */
struct LkV4IndSt {
  LkRuntime        *rt;
  BiPool           *pool;
  LkEnv            *env;
  LkTcState        *tc_st;
  lean::AccelHooks *hooks;
  u64               lparams;
  u64               nparams;
  u64               ntypes;
  u64               total_ctors;
  u64               levels;
  u64               result_level;
  u64               elim_level;
  u32               is_not_zero;
  u32               is_impred;
  u32               is_k;
  u32               has_large_elim;
  u32               is_rec;
  u32               tmp_err;
  u64               ind_type[2];
  u64               ind_name[2];
  u64               orig_ty[2];
  u64               ctors[2];
  u64               nctors[2];
  u64               minor_off[2];
  u64               ind_const[2];
  u64               rec_name[2];
  u64               nindices[2];
  u64               n_indices_init[2];
  u64               m_major[2];
  u64               m_C[2];
  u32               has_projs[2];
  u32               has_eta[2];
  LkLocalCtx        lctx;
  LkNameGen         ngen;
  u64               n_params_init;
  u64               nminors;
  u64               n_added;
  u64               tmp_fvar;
  u64               params[32];
  u64               indices[32];
  u64               minors[80];
  u64               added[88];
  u64               seen_ctors[80];
  u64               tmp_args[64];
  u64               tmp_idxs[16];
  u64               u_idxs[16];
  u64               b_u[192];
  u64               u_vec[192];
  u64               u_tidx[192];
  u64               v_vec[192];
  u64               xs[32];
  u64               rules_arr[80];
  LkSfCtx           tc_ctx;
};

extern \"C\" {
  u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
  void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n);
  u64 lk_v2_ind_mk_short_str(LkRuntime *rt, u64 w_le, u64 len);
  u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len);
  u32 lk_v2_ind_name_in_list(BiPool *pool, u64 xs, u64 target);
  u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  u32 lk_v2_ind_check_no_mvar_fvar(u64 e);
  u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u32 lk_sf_v3n_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
}

#endif
"

/-! ## 2. High-Fuel TC Wrappers, Mutual Occurrences, Positivity & Rec-Arg Helpers -/

lk_cpp0! lkSfV4IndHelperSrc "
#include \"lk_sf_v4_ind.hpp\"

/* Stage-4 budgeted TC allocator (`rec_depth in [1, 512]`, `fuel in [1, 0x3FFFFFFF]`,
   defaults `(128, 256)`). */
extern \"C\" LkTypeChecker * lk_sf_v4_ind_alloc_tc_budget(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) { return (LkTypeChecker *)0ULL; }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) { return (LkTypeChecker *)0ULL; }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL) { max_rd = LK_SF_V4_IND_DEFAULT_REC_DEPTH; }
  if (max_rd > LK_SF_V4_IND_MAX_REC_DEPTH) { max_rd = LK_SF_V4_IND_MAX_REC_DEPTH; }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V4_IND_DEFAULT_FUEL; }
  if (fuel > LK_SF_V4_IND_MAX_FUEL) { fuel = LK_SF_V4_IND_MAX_FUEL; }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, max_rd, fuel, ctx->hooks);
  if ((u64)lctx != 0ULL) {
    lk_inc(lctx->head);
    tc->lctx.head = lctx->head;
    tc->lctx.num_indices = lctx->num_indices;
    tc->lctx.pool = lctx->pool;
  }
  return tc;
}

extern \"C\" u64 lk_v4_ind_tc_whnf(LkV4IndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v4_ind_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_whnf(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v4_ind_tc_infer(LkV4IndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v4_ind_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_infer(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v4_ind_tc_check(LkV4IndSt *st, u64 e, u64 lparams) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v4_ind_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v4_ind_tc_ensure_sort(LkV4IndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v4_ind_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_TYPE_EXPECTED;
    return 0ULL;
  }
  return r;
}

extern \"C\" u32 lk_v4_ind_tc_is_def_eq(LkV4IndSt *st, u64 t, u64 s) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v4_ind_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0u; }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == LK_TC_ERR || te != LK_ERR_OK) {
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0u;
  }
  return (r == LK_TC_TRUE) ? 1u : 0u;
}

extern \"C\" u64 lk_v4_ind_mk_local_for(LkV4IndSt *st, u64 pi_expr) {
  u64 uname = lk_ctor_get(pi_expr, 0u);
  u64 dom = lk_ctor_get(pi_expr, 1u);
  u32 bi = lk_expr_binder_info(pi_expr);
  return lk_lctx_mk_cdecl_fresh(st->rt, &st->lctx, &st->ngen, uname, dom, bi);
}

/* Iterative DFS checking whether ANY inductive `ind_name[0..ntypes)` occurs in `e`.
   Returns `0u` (absent), `1u` (present), or `2u` (OOM / DFS cap exceeded). */
extern \"C\" u32 lk_v4_ind_has_any_occ(LkV4IndSt *st, u64 e) {
  if (e == 0ULL || lk_is_scalar(e) != 0u) { return 0u; }
  LkRuntime *rt = st->rt;
  u64 raw = c0_mheap_malloc(&rt->mh, LK_V4_IND_DFS_CAP << 3ULL);
  if (raw == 0ULL) { return LK_V2_RES_OOM; }
  u64 *stk = (u64 *)raw;
  u64 sp = 1ULL;
  stk[0ULL] = e;
  u32 res = 0u;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 cur = stk[sp];
    if (cur == 0ULL || lk_is_scalar(cur) != 0u) { continue; }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_CONST) {
      u64 nm = lk_ctor_get(cur, 0u);
      if (lk_name_eq(st->pool, nm, st->ind_name[0ULL]) != 0u ||
          (st->ntypes > 1ULL && lk_name_eq(st->pool, nm, st->ind_name[1ULL]) != 0u)) {
        res = 1u;
        break;
      }
    } else if (tag == LK_EXPR_APP) {
      if (sp + 2ULL > LK_V4_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 0u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 1u);
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (sp + 2ULL > LK_V4_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 2u);
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LETE) {
      if (sp + 3ULL > LK_V4_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 2u);
      stk[sp + 2ULL] = lk_ctor_get(cur, 3u);
      sp = sp + 3ULL;
    } else if (tag == LK_EXPR_MDATA) {
      if (sp + 1ULL > LK_V4_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      if (sp + 1ULL > LK_V4_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 2u);
      sp = sp + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw);
  return res;
}

/* Check `t` is exact `I[tidx] params[0..nparams) idx[0..nindices[tidx])` with NO occurrence
   of ANY `I[0..ntypes)` in any index arg. If `out_idxs != 0`, stores borrowed indices. */
extern \"C\" u32 lk_v4_ind_is_valid_app_i(LkV4IndSt *st, u64 t, u64 tidx, u64 *out_idxs) {
  if (tidx >= st->ntypes) { return 0u; }
  u64 need = st->nparams + st->nindices[tidx];
  u64 cur = t;
  u64 cnt = 0ULL;
  while (lk_is_scalar(cur) == 0u && lk_obj_tag(cur) == LK_EXPR_APP) {
    if (cnt >= LK_V4_IND_MAX_ARGS) { return 0u; }
    st->tmp_args[cnt] = lk_ctor_get(cur, 1u);
    cnt = cnt + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  if (cnt != need) { return 0u; }
  u64 lo = 0ULL;
  u64 hi = cnt;
  while (lo + 1ULL < hi) {
    hi = hi - 1ULL;
    u64 sw = st->tmp_args[lo];
    st->tmp_args[lo] = st->tmp_args[hi];
    st->tmp_args[hi] = sw;
    lo = lo + 1ULL;
  }
  u32 heq = lk_expr_eqv(st->rt, st->pool, cur, st->ind_const[tidx]);
  if (heq == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
  if (heq == 0u) { return 0u; }
  u64 i = 0ULL;
  while (i < st->nparams) {
    u32 peq = lk_expr_eqv(st->rt, st->pool, st->params[i], st->tmp_args[i]);
    if (peq == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
    if (peq == 0u) { return 0u; }
    i = i + 1ULL;
  }
  while (i < cnt) {
    u32 ho = lk_v4_ind_has_any_occ(st, st->tmp_args[i]);
    if (ho == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
    if (ho != 0u) { return 0u; }
    if ((u64)out_idxs != 0ULL) { out_idxs[i - st->nparams] = st->tmp_args[i]; }
    i = i + 1ULL;
  }
  return 1u;
}

/* Mutual strict positivity & non-nestedness check across ALL `I[0..ntypes)`. */
extern \"C\" u32 lk_v4_ind_check_positivity(LkV4IndSt *st, u64 t) {
  LkRuntime *rt = st->rt;
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  lk_inc(t);
  u64 cur = t;
  u32 rc = LK_V2_AD_OK;
  u64 steps = 0ULL;
  while (steps < 256ULL) {
    u64 w = lk_v4_ind_tc_whnf(st, cur);
    lk_dec(rt, cur);
    if (w == 0ULL) { cur = 0ULL; rc = st->tmp_err; break; }
    cur = w;
    u32 ho = lk_v4_ind_has_any_occ(st, cur);
    if (ho == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; break; }
    if (ho == 0u) { rc = LK_V2_AD_OK; break; }
    if (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
      u32 dho = lk_v4_ind_has_any_occ(st, lk_ctor_get(cur, 1u));
      if (dho == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; break; }
      if (dho != 0u) { rc = LK_V2_AD_OTHER; break; }
      u64 loc = lk_v4_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
      steps = steps + 1ULL;
    } else {
      u32 matched = 0u;
      u64 j = 0ULL;
      while (j < st->ntypes) {
        u32 vid = lk_v4_ind_is_valid_app_i(st, cur, j, (u64 *)0ULL);
        if (vid == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; matched = 1u; break; }
        if (vid != 0u) { matched = 1u; break; }
        j = j + 1ULL;
      }
      if (matched == 0u) { rc = LK_V2_AD_OTHER; }
      break;
    }
  }
  if (steps >= 256ULL && rc == LK_V2_AD_OK) { rc = LK_V2_AD_OTHER; }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  return rc;
}

/* Returns `0u` if non-recursive (or error in `st->tmp_err`), or `tidx + 1u` (`1u`/`2u`). */
extern \"C\" u32 lk_v4_ind_is_rec_arg(LkV4IndSt *st, u64 t) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_v4_ind_tc_whnf(st, t);
  if (cur == 0ULL) {
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head;
    st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
    return 0u;
  }
  u64 steps = 0ULL;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && steps < 256ULL) {
    u64 loc = lk_v4_ind_mk_local_for(st, cur);
    if (loc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; break; }
    u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
    lk_dec(rt, loc);
    lk_dec(rt, cur);
    if (inst == 0ULL) { cur = 0ULL; st->tmp_err = LK_V2_AD_OOM; break; }
    cur = lk_v4_ind_tc_whnf(st, inst);
    lk_dec(rt, inst);
    if (cur == 0ULL) { break; }
    steps = steps + 1ULL;
  }
  u32 ret = 0u;
  if (st->tmp_err == LK_V2_AD_OK && cur != 0ULL && steps < 256ULL) {
    u64 j = 0ULL;
    while (j < st->ntypes) {
      u32 vid = lk_v4_ind_is_valid_app_i(st, cur, j, (u64 *)0ULL);
      if (vid == LK_V2_RES_OOM) { st->tmp_err = LK_V2_AD_OOM; break; }
      if (vid != 0u) { ret = (u32)(j + 1ULL); break; }
      j = j + 1ULL;
    }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  return ret;
}
"

/-! ## 3. Steps 1-2: Cleanup, Tracked Env Add, Type Headers & Flags (`ntypes in {1, 2}`) -/

lk_cpp0! lkSfV4IndCheckTypesSrc "
#include \"lk_sf_v4_ind.hpp\"

extern \"C\" {
  u64 lk_v4_ind_tc_whnf(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_tc_check(LkV4IndSt *st, u64 e, u64 lparams);
  u64 lk_v4_ind_tc_ensure_sort(LkV4IndSt *st, u64 e);
  u32 lk_v4_ind_tc_is_def_eq(LkV4IndSt *st, u64 t, u64 s);
  u64 lk_v4_ind_mk_local_for(LkV4IndSt *st, u64 pi_expr);
  u32 lk_v4_ind_has_any_occ(LkV4IndSt *st, u64 e);
}

extern \"C\" void lk_v4_ind_destroy(LkV4IndSt *st, u32 do_rollback) {
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    u64 k = st->n_added;
    while (k > 0ULL) {
      k = k - 1ULL;
      (void)lk_env_erase(rt, st->pool, st->env, st->added[k]);
    }
  }
  lk_v2_ind_dec_arr(rt, st->minors, st->nminors);
  u64 t = st->ntypes;
  while (t > 0ULL) {
    t = t - 1ULL;
    lk_v2_ind_dec_arr(rt, &st->indices[t * LK_V4_IND_MAX_INDICES], st->n_indices_init[t]);
    if (st->m_C[t] != 0ULL) { lk_dec(rt, st->m_C[t]); }
    if (st->m_major[t] != 0ULL) { lk_dec(rt, st->m_major[t]); }
    if (st->rec_name[t] != 0ULL) { lk_dec(rt, st->rec_name[t]); }
    if (st->ind_const[t] != 0ULL) { lk_dec(rt, st->ind_const[t]); }
  }
  lk_v2_ind_dec_arr(rt, st->params, st->n_params_init);
  if (st->elim_level != 0ULL) { lk_dec(rt, st->elim_level); }
  if (st->result_level != 0ULL) { lk_dec(rt, st->result_level); }
  if (st->levels != 0ULL) { lk_dec(rt, st->levels); }
  lk_lctx_destroy(rt, &st->lctx);
  lk_ngen_destroy(rt, &st->ngen);
  c0_mheap_free(&rt->mh, (u64)st);
}

extern \"C\" u32 lk_v4_ind_add_const(LkV4IndSt *st, u64 ci, u64 nm) {
  if (st->n_added >= LK_V4_IND_MAX_ADDED) { return LK_V2_AD_OTHER; }
  u32 arc = lk_env_add_const(st->rt, st->pool, st->env, ci);
  if (arc == LK_V2_ENV_DUP) { return LK_V2_AD_ALREADY_DECL; }
  if (arc != LK_V2_ENV_OK) { return LK_V2_AD_OOM; }
  st->added[st->n_added] = nm;
  st->n_added = st->n_added + 1ULL;
  return LK_V2_AD_OK;
}

/* Step 1: Validate all inductive type headers, shared params, indices, sorts & mutual flags. */
extern \"C\" u32 lk_v4_ind_check_types(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u64 lvls = lk_level_lparams_to_levels(rt, st->lparams);
  if (lvls == 0ULL) { return LK_V2_AD_OOM; }
  st->levels = lvls;
  u64 d = 0ULL;
  while (d < st->ntypes) {
    u64 nm = st->ind_name[d];
    u64 orig = st->orig_ty[d];
    if (lk_env_contains(st->pool, st->env, nm) != 0u) { return LK_V2_AD_ALREADY_DECL; }
    u64 rnm = lk_mk_rec_name(rt, nm);
    if (rnm == 0ULL) { return LK_V2_AD_OOM; }
    st->rec_name[d] = rnm;
    if (lk_env_contains(st->pool, st->env, rnm) != 0u) { return LK_V2_AD_ALREADY_DECL; }
    if (d == 1ULL) {
      if (lk_name_eq(st->pool, nm, st->ind_name[0ULL]) != 0u ||
          lk_name_eq(st->pool, nm, st->rec_name[0ULL]) != 0u ||
          lk_name_eq(st->pool, rnm, st->ind_name[0ULL]) != 0u ||
          lk_name_eq(st->pool, rnm, st->rec_name[0ULL]) != 0u) {
        return LK_V2_AD_ALREADY_DECL;
      }
    }
    u32 sr = lk_expr_check_structural(rt, orig);
    if (sr != 0u) { return (sr == 15u) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    if (lk_expr_has_loose_bvars(orig) != 0u) { return LK_V2_AD_OTHER; }
    u32 nf = lk_v2_ind_check_no_mvar_fvar(orig);
    if (nf != LK_V2_AD_OK) { return nf; }
    u64 chk = lk_v4_ind_tc_check(st, orig, st->lparams);
    if (chk == 0ULL) { return st->tmp_err; }
    lk_dec(rt, chk);
    u64 cur = lk_v4_ind_tc_whnf(st, orig);
    if (cur == 0ULL) { return st->tmp_err; }
    u64 i = 0ULL;
    u64 nidx = 0ULL;
    u64 saved_head = 0ULL;
    u64 saved_num = 0ULL;
    u32 have_saved = 0u;
    u32 rc = LK_V2_AD_OK;
    while (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
      if (i < st->nparams) {
        u64 pfv = 0ULL;
        if (d == 0ULL) {
          pfv = lk_v4_ind_mk_local_for(st, cur);
          if (pfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
          st->params[i] = pfv;
          st->n_params_init = i + 1ULL;
        } else {
          u64 pty = lk_lctx_get_type(&st->lctx, lk_ctor_get(st->params[i], 0u));
          u32 deq = lk_v4_ind_tc_is_def_eq(st, lk_ctor_get(cur, 1u), pty);
          if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
          if (deq == 0u) { rc = LK_V2_AD_OTHER; break; }
          pfv = st->params[i];
        }
        u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), pfv);
        lk_dec(rt, cur);
        if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = lk_v4_ind_tc_whnf(st, inst);
        lk_dec(rt, inst);
        if (cur == 0ULL) { rc = st->tmp_err; break; }
        i = i + 1ULL;
      } else {
        if (have_saved == 0u) {
          saved_head = st->lctx.head;
          saved_num = st->lctx.num_indices;
          lk_inc(saved_head);
          have_saved = 1u;
        }
        if (nidx >= LK_V4_IND_MAX_INDICES) { rc = LK_V2_AD_OTHER; break; }
        u64 lfv = lk_v4_ind_mk_local_for(st, cur);
        if (lfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
        u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), lfv);
        lk_dec(rt, lfv);
        lk_dec(rt, cur);
        if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = lk_v4_ind_tc_whnf(st, inst);
        lk_dec(rt, inst);
        if (cur == 0ULL) { rc = st->tmp_err; break; }
        nidx = nidx + 1ULL;
      }
    }
    if (rc == LK_V2_AD_OK && i != st->nparams) { rc = LK_V2_AD_OTHER; }
    if (rc == LK_V2_AD_OK) {
      u64 se = lk_v4_ind_tc_ensure_sort(st, cur);
      if (se == 0ULL) {
        rc = st->tmp_err;
      } else {
        u64 rl = lk_ctor_get(se, 0u);
        u32 it_impred = (lk_indtype_is_impredicative(st->ind_type[d]) != 0u) ? 1u : 0u;
        u32 it_le = (lk_indtype_has_large_elim(st->ind_type[d]) != 0u) ? 1u : 0u;
        if (d == 0ULL) {
          lk_inc(rl);
          st->result_level = rl;
          st->is_impred = it_impred;
          st->has_large_elim = it_le;
          u32 nz = lk_level_is_never_zero(rt, rl);
          if (nz == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
          else { st->is_not_zero = nz; }
          if (rc == LK_V2_AD_OK && st->is_impred != 0u) {
            u32 z = lk_level_normalizes_to_zero(rt, rl);
            if (z == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
            else if (z == 0u) { rc = LK_V2_AD_OTHER; }
          }
        } else {
          u32 leq = lk_level_is_equivalent(rt, st->pool, rl, st->result_level);
          if (leq == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
          else if (leq == 0u || it_impred != st->is_impred || it_le != st->has_large_elim) {
            rc = LK_V2_AD_OTHER;
          }
        }
        lk_dec(rt, se);
      }
    }
    if (cur != 0ULL) { lk_dec(rt, cur); }
    if (have_saved != 0u) {
      u64 old_h = st->lctx.head;
      st->lctx.head = saved_head;
      st->lctx.num_indices = saved_num;
      lk_dec(rt, old_h);
    }
    if (rc != LK_V2_AD_OK) { return rc; }
    st->nindices[d] = nidx;
    lk_inc(nm);
    lk_inc(st->levels);
    u64 ic = lk_expr_mk_const(rt, nm, st->levels);
    if (ic == 0ULL) { return LK_V2_AD_OOM; }
    st->ind_const[d] = ic;
    d = d + 1ULL;
  }
  return LK_V2_AD_OK;
}

/* Step 2: Compute `is_rec`, validate Lean 4.38 flags (`is_k`, `projs`, `eta`, `large_elim`),
   and initialize `elim_level`. */
extern \"C\" u32 lk_v4_ind_check_flags_and_elim(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u64 d = 0ULL;
  while (d < st->ntypes && st->is_rec == 0u) {
    u64 cs = st->ctors[d];
    while (lk_is_scalar(cs) == 0u && st->is_rec == 0u) {
      u64 t = lk_ctor_decl_type(lk_ctor_get(cs, 0u));
      while (lk_is_scalar(t) == 0u && lk_obj_tag(t) == LK_EXPR_FORALLE) {
        u32 ho = lk_v4_ind_has_any_occ(st, lk_ctor_get(t, 1u));
        if (ho == LK_V2_RES_OOM) { return LK_V2_AD_OOM; }
        if (ho != 0u) { st->is_rec = 1u; break; }
        t = lk_ctor_get(t, 2u);
      }
      cs = lk_ctor_get(cs, 1u);
    }
    d = d + 1ULL;
  }
  st->is_k = (lk_indtype_is_k(st->ind_type[0ULL]) != 0u) ? 1u : 0u;
  if (st->ntypes > 1ULL) {
    if (st->is_k != 0u || lk_indtype_is_k(st->ind_type[1ULL]) != 0u) { return LK_V2_AD_OTHER; }
  } else if (st->is_k != 0u) {
    u32 nz = lk_level_normalizes_to_zero(rt, st->result_level);
    if (nz == LK_V2_RES_OOM) { return LK_V2_AD_OOM; }
    if (nz == 0u || st->nctors[0ULL] != 1ULL) { return LK_V2_AD_OTHER; }
    u64 ct = lk_ctor_decl_type(lk_ctor_get(st->ctors[0ULL], 0u));
    u64 k = 0ULL;
    while (lk_is_scalar(ct) == 0u && lk_obj_tag(ct) == LK_EXPR_FORALLE) {
      if (k >= st->nparams) { return LK_V2_AD_OTHER; }
      ct = lk_ctor_get(ct, 2u);
      k = k + 1ULL;
    }
  }
  d = 0ULL;
  while (d < st->ntypes) {
    u32 hp = (lk_indtype_has_projections(st->ind_type[d]) != 0u) ? 1u : 0u;
    u32 he = (lk_indtype_has_eta(st->ind_type[d]) != 0u) ? 1u : 0u;
    if (hp == 0u) {
      if (he != 0u) { return LK_V2_AD_OTHER; }
    } else {
      if (st->nctors[d] != 1ULL || st->nindices[d] != 0ULL || st->is_impred != 0u) {
        return LK_V2_AD_OTHER;
      }
      if (he != 0u && st->is_rec != 0u) { return LK_V2_AD_OTHER; }
    }
    st->has_projs[d] = hp;
    st->has_eta[d] = he;
    d = d + 1ULL;
  }
  if (st->has_large_elim != 0u) {
    if (st->is_impred != 0u) { return LK_V2_AD_OTHER; }
    if (st->is_not_zero == 0u) {
      if (st->ntypes > 1ULL || st->nctors[0ULL] > 1ULL) { return LK_V2_AD_OTHER; }
      if (st->nctors[0ULL] == 1ULL && st->has_eta[0ULL] == 0u && st->is_k == 0u) {
        return LK_V2_AD_OTHER;
      }
    }
    u64 u_base = lk_v2_ind_mk_short_name(rt, 0x75ULL, 1ULL);
    if (u_base == 0ULL) { return LK_V2_AD_OOM; }
    lk_inc(u_base);
    u64 u_cur = u_base;
    u64 idx = 1ULL;
    while (lk_v2_ind_name_in_list(st->pool, st->lparams, u_cur) != 0u) {
      u64 nu = lk_name_append_index_after(rt, u_base, idx);
      lk_dec(rt, u_cur);
      if (nu == 0ULL) { lk_dec(rt, u_base); return LK_V2_AD_OOM; }
      u_cur = nu;
      idx = idx + 1ULL;
    }
    lk_dec(rt, u_base);
    u64 el = lk_level_mk_param(rt, u_cur);
    if (el == 0ULL) { return LK_V2_AD_OOM; }
    st->elim_level = el;
  } else {
    st->elim_level = lk_level_zero();
  }
  return LK_V2_AD_OK;
}
"

/-! ## 4. Steps 3-4: Constructor Validation & Induct/Ctor Registration -/

lk_cpp0! lkSfV4IndCheckCtorsSrc "
#include \"lk_sf_v4_ind.hpp\"

extern \"C\" {
  u64 lk_v4_ind_tc_infer(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_tc_check(LkV4IndSt *st, u64 e, u64 lparams);
  u64 lk_v4_ind_tc_ensure_sort(LkV4IndSt *st, u64 e);
  u32 lk_v4_ind_tc_is_def_eq(LkV4IndSt *st, u64 t, u64 s);
  u64 lk_v4_ind_mk_local_for(LkV4IndSt *st, u64 pi_expr);
  u32 lk_v4_ind_is_valid_app_i(LkV4IndSt *st, u64 t, u64 tidx, u64 *out_idxs);
  u32 lk_v4_ind_check_positivity(LkV4IndSt *st, u64 t);
  u32 lk_v4_ind_add_const(LkV4IndSt *st, u64 ci, u64 nm);
}

/* Step 3: Temporarily add all `I[0..ntypes)` as axioms and check every constructor's type,
   universe, mutual strict positivity, and return type. */
extern \"C\" u32 lk_v4_ind_check_ctors(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u64 n_tmp = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (n_tmp < st->ntypes) {
    lk_inc(st->ind_name[n_tmp]);
    lk_inc(st->lparams);
    lk_inc(st->orig_ty[n_tmp]);
    u64 cval = lk_cval_mk(rt, st->ind_name[n_tmp], st->lparams, st->orig_ty[n_tmp]);
    u64 aval = (cval != 0ULL) ? lk_ax_val_mk(rt, cval, 0u) : 0ULL;
    u64 aci = (aval != 0ULL) ? lk_cinfo_mk_ax(rt, aval) : 0ULL;
    if (aci == 0ULL) { rc = LK_V2_AD_OOM; break; }
    u32 arc = lk_env_add_const(rt, st->pool, st->env, aci);
    lk_dec(rt, aci);
    if (arc != LK_V2_ENV_OK) {
      rc = (arc == LK_V2_ENV_DUP) ? LK_V2_AD_ALREADY_DECL : LK_V2_AD_OOM;
      break;
    }
    n_tmp = n_tmp + 1ULL;
  }
  u64 seen_n = 0ULL;
  u64 d = 0ULL;
  while (d < st->ntypes && rc == LK_V2_AD_OK) {
    st->minor_off[d] = seen_n;
    u64 cs = st->ctors[d];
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
          lk_name_eq(st->pool, cnm, st->rec_name[0ULL]) != 0u ||
          (st->ntypes > 1ULL && lk_name_eq(st->pool, cnm, st->rec_name[1ULL]) != 0u)) {
        rc = LK_V2_AD_ALREADY_DECL;
        break;
      }
      st->seen_ctors[seen_n] = cnm;
      seen_n = seen_n + 1ULL;
      u32 sr = lk_expr_check_structural(rt, t0);
      if (sr != 0u) { rc = (sr == 15u) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; break; }
      if (lk_expr_has_loose_bvars(t0) != 0u) { rc = LK_V2_AD_OTHER; break; }
      rc = lk_v2_ind_check_no_mvar_fvar(t0);
      if (rc != LK_V2_AD_OK) { break; }
      u64 chk = lk_v4_ind_tc_check(st, t0, st->lparams);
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
          u32 deq = lk_v4_ind_tc_is_def_eq(st, dom, pty);
          if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
          if (deq == 0u) { rc = LK_V2_AD_OTHER; break; }
          u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
          lk_dec(rt, cur);
          if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
          cur = nxt;
        } else {
          if (i - st->nparams >= LK_V4_IND_MAX_FIELDS) { rc = LK_V2_AD_OTHER; break; }
          u64 dty = lk_v4_ind_tc_infer(st, dom);
          if (dty == 0ULL) { rc = st->tmp_err; break; }
          u64 ds = lk_v4_ind_tc_ensure_sort(st, dty);
          lk_dec(rt, dty);
          if (ds == 0ULL) { rc = st->tmp_err; break; }
          if (st->is_impred == 0u) {
            u32 geq = lk_level_is_geq(rt, st->pool, st->result_level, lk_ctor_get(ds, 0u));
            if (geq == LK_V2_RES_OOM) { lk_dec(rt, ds); rc = LK_V2_AD_OOM; break; }
            if (geq == 0u) {
              u32 prop_ok = 0u;
              u32 any_projs = st->has_projs[0ULL] |
                ((st->ntypes > 1ULL) ? st->has_projs[1ULL] : 0u);
              if (st->has_large_elim == 0u && any_projs == 0u) {
                u32 z0 = lk_level_normalizes_to_zero(rt, st->result_level);
                if (z0 == LK_V2_RES_OOM) { lk_dec(rt, ds); rc = LK_V2_AD_OOM; break; }
                prop_ok = z0;
              }
              if (prop_ok == 0u) { lk_dec(rt, ds); rc = LK_V2_AD_OTHER; break; }
            }
          }
          lk_dec(rt, ds);
          rc = lk_v4_ind_check_positivity(st, dom);
          if (rc != LK_V2_AD_OK) { break; }
          u64 loc = lk_v4_ind_mk_local_for(st, cur);
          if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
          u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
          lk_dec(rt, loc);
          lk_dec(rt, cur);
          if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
          cur = nxt;
        }
        i = i + 1ULL;
      }
      if (rc == LK_V2_AD_OK && i < st->nparams) { rc = LK_V2_AD_OTHER; }
      if (rc == LK_V2_AD_OK) {
        u32 vid = lk_v4_ind_is_valid_app_i(st, cur, d, (u64 *)0ULL);
        if (vid == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
        else if (vid == 0u) { rc = LK_V2_AD_OTHER; }
      }
      if (cur != 0ULL) { lk_dec(rt, cur); }
      u64 old_h = st->lctx.head;
      st->lctx.head = saved_head;
      st->lctx.num_indices = saved_num;
      lk_dec(rt, old_h);
      cs = lk_ctor_get(cs, 1u);
    }
    d = d + 1ULL;
  }
  while (n_tmp > 0ULL) {
    n_tmp = n_tmp - 1ULL;
    (void)lk_env_erase(rt, st->pool, st->env, st->ind_name[n_tmp]);
  }
  return rc;
}

/* Step 4: Declare `.inductInfo` (`all = [I_0, ...]`) and all `.ctorInfo` constants. */
extern \"C\" u32 lk_v4_ind_declare_ind_ctors(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u64 all = lk_list_nil();
  u64 t = st->ntypes;
  while (t > 0ULL) {
    t = t - 1ULL;
    lk_inc(st->ind_name[t]);
    u64 node = lk_list_cons(rt, st->ind_name[t], all);
    if (node == 0ULL) { return LK_V2_AD_OOM; }
    all = node;
  }
  u64 d = 0ULL;
  while (d < st->ntypes) {
    u64 cn_list = lk_list_nil();
    u64 ci_idx = st->nctors[d];
    while (ci_idx > 0ULL) {
      ci_idx = ci_idx - 1ULL;
      u64 cnm = st->seen_ctors[st->minor_off[d] + ci_idx];
      lk_inc(cnm);
      u64 node = lk_list_cons(rt, cnm, cn_list);
      if (node == 0ULL) { lk_dec(rt, all); return LK_V2_AD_OOM; }
      cn_list = node;
    }
    lk_inc(st->ind_name[d]);
    lk_inc(st->lparams);
    lk_inc(st->orig_ty[d]);
    u64 cval = lk_cval_mk(rt, st->ind_name[d], st->lparams, st->orig_ty[d]);
    if (cval == 0ULL) { lk_dec(rt, cn_list); lk_dec(rt, all); return LK_V2_AD_OOM; }
    u32 flags = (st->is_rec & 1u) | ((st->is_impred & 1u) << 2u) | ((st->is_k & 1u) << 3u) |
      ((st->has_projs[d] & 1u) << 4u) | ((st->has_eta[d] & 1u) << 5u) |
      ((st->has_large_elim & 1u) << 6u);
    lk_inc(all);
    u64 ival0 = lk_induct_val_mk(
        rt, cval, lk_box(st->nparams), lk_box(st->nindices[d]), all, cn_list);
    u64 ival = lk_induct_val_finish(rt, ival0, lk_box(0ULL), flags);
    if (ival == 0ULL) { lk_dec(rt, all); return LK_V2_AD_OOM; }
    u64 ici = lk_cinfo_mk_induct(rt, ival);
    if (ici == 0ULL) { lk_dec(rt, all); return LK_V2_AD_OOM; }
    u32 rc = lk_v4_ind_add_const(st, ici, st->ind_name[d]);
    lk_dec(rt, ici);
    if (rc != LK_V2_AD_OK) { lk_dec(rt, all); return rc; }
    d = d + 1ULL;
  }
  lk_dec(rt, all);
  d = 0ULL;
  while (d < st->ntypes) {
    u64 cidx = 0ULL;
    u64 cs = st->ctors[d];
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 cnm = lk_ctor_decl_name(cnstr);
      u64 cty = lk_ctor_decl_type(cnstr);
      u64 arity = 0ULL;
      u64 e = cty;
      while (lk_is_scalar(e) == 0u && lk_obj_tag(e) == LK_EXPR_FORALLE) {
        e = lk_ctor_get(e, 2u);
        arity = arity + 1ULL;
      }
      if (arity < st->nparams) { return LK_V2_AD_OTHER; }
      lk_inc(cnm);
      lk_inc(st->lparams);
      lk_inc(cty);
      u64 ccval = lk_cval_mk(rt, cnm, st->lparams, cty);
      if (ccval == 0ULL) { return LK_V2_AD_OOM; }
      lk_inc(st->ind_name[d]);
      u64 ctorv = lk_ctor_val_mk(
          rt, ccval, st->ind_name[d], lk_box(cidx), lk_box(st->nparams),
          lk_box(arity - st->nparams));
      ctorv = lk_ctor_val_set_unsafe(ctorv, 0u);
      if (ctorv == 0ULL) { return LK_V2_AD_OOM; }
      u64 cci = lk_cinfo_mk_ctor(rt, ctorv);
      if (cci == 0ULL) { return LK_V2_AD_OOM; }
      u32 rc = lk_v4_ind_add_const(st, cci, cnm);
      lk_dec(rt, cci);
      if (rc != LK_V2_AD_OK) { return rc; }
      cidx = cidx + 1ULL;
      cs = lk_ctor_get(cs, 1u);
    }
    d = d + 1ULL;
  }
  return LK_V2_AD_OK;
}
"

/-! ## 5. Core Function List & Machine-Checked `Fn.Wf` (`<= std3`, `#assert_std3`) -/

/-- Part-1 Stage-4 inductive core functions (`11` helpers + `4` type/flag + `2` ctor/decl). -/
@[expose] def lkSfV4IndCoreSrc_fns : List Fn :=
  lkSfV4IndHelperSrc_fns ++ lkSfV4IndCheckTypesSrc_fns ++ lkSfV4IndCheckCtorsSrc_fns

end

#guard lkSfV4IndHelperSrc_fns.length == 11
#guard lkSfV4IndCheckTypesSrc_fns.length == 4
#guard lkSfV4IndCheckCtorsSrc_fns.length == 2
#guard lkSfV4IndCoreSrc_fns.length == 17
#guard lkSfV4IndCoreSrc_fns.all Fn.noStackAlloc
#guard lkSfV4IndCoreSrc_fns.all (fun f => f.as.length <= 6)

public section

theorem lkSfV4IndCoreSrc_fns_wf : ∀ f ∈ lkSfV4IndCoreSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfV4IndCoreSrc_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3
  · exact lkSfV4IndHelperSrc_fns_wf f h1
  · exact lkSfV4IndCheckTypesSrc_fns_wf f h2
  · exact lkSfV4IndCheckCtorsSrc_fns_wf f h3

end

#assert_std3 lkSfV4IndHelperSrc_fns_wf
#assert_std3 lkSfV4IndCheckTypesSrc_fns_wf
#assert_std3 lkSfV4IndCheckCtorsSrc_fns_wf
#assert_std3 lkSfV4IndCoreSrc_fns_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
