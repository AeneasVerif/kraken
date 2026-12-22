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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 Big Single & 2-Type Mutual Inductive Handler (`SingleFile/SimpleInductV4`)

Part 2 of the standalone Stage-4 inductive checker (`SimpleInductV4Core` + `SimpleInductV4`):
100% additive, architecture-free (`0` ISA imports, `0` stack allocations, `<= 6` args/fn,
acyclic call DAG, `0` Layer-3a `Inductive` dependencies).

Contains:
1. **Minor premise & iota rule builders (`lkSfV4IndBuildSrc`):** generalized across
   `ntypes in {1, 2}` routing each recursive field to its exact target motive `m_C[r_tidx]` and
   recursor `rec_name[r_tidx]` with all `ntypes` motives and all `nminors` minors.
2. **Recursor declaration & defensive TC self-checks (`lkSfV4IndRecSrc`):** emits exact Lean 4.38
   `RecursorVal`s (`I_0.rec`, plus `I_1.rec` for mutuals) with `motive` / `motive_1` + `motive_2`,
   `MR 146` `idx_k == nindices[d]` validation, and defensive TC type + iota-reduction self-checks.
3. **Public entrypoints (`lkSfV4IndEntrySrc`):**
   - `lk_sf_v4_add_big_inductive_budget` (`numTypes == 1`, `np <= 32`, `ni <= 16`, `ctors <= 80`,
     `fields <= 192`),
   - `lk_sf_v4_add_mut2_inductive_budget` (`numTypes == 2`, `np <= 32`, `ni <= 16`, total
     `ctors <= 80`, `fields <= 192`),
   - `lk_sf_v4_add_inductive_budget` (fast-path delegates standard small single & `List`/`Array`
     nested inductives to unchanged `lk_sf_v3n_add_inductive_budget`, falling through cleanly to
     `big` for `fields > 64` or high-fuel budgets, and dispatching `nt == 2` to `mut2`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.SimpleInductV4 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Step 5a/5b: Mutual Minor Premise & Recursor Rule Builders -/

lk_cpp0! lkSfV4IndBuildSrc "
#include \"lk_sf_v4_ind.hpp\"

extern \"C\" {
  u64 lk_v4_ind_tc_whnf(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_tc_infer(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_mk_local_for(LkV4IndSt *st, u64 pi_expr);
  u32 lk_v4_ind_is_valid_app_i(LkV4IndSt *st, u64 t, u64 tidx, u64 *out_idxs);
  u32 lk_v4_ind_is_rec_arg(LkV4IndSt *st, u64 t);
}

/* Build one constructor minor premise fvar for type `d_idx` (`0` or `1`). */
extern \"C\" u64 lk_v4_ind_build_minor(LkV4IndSt *st, u64 d_idx, u64 cnstr, u64 ih_str) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_ctor_decl_type(cnstr);
  lk_inc(cur);
  u64 n_bu = 0ULL;
  u64 n_u = 0ULL;
  u64 n_v = 0ULL;
  u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v4_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc;
      n_bu = n_bu + 1ULL;
      u32 is_r = lk_v4_ind_is_rec_arg(st, lk_ctor_get(cur, 1u));
      if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
      if (is_r != 0u) {
        st->u_vec[n_u] = loc;
        st->u_tidx[n_u] = (u64)(is_r - 1u);
        n_u = n_u + 1ULL;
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
    u32 vid = lk_v4_ind_is_valid_app_i(st, cur, d_idx, st->tmp_idxs);
    if (vid != 1u) { rc = (vid == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
  }
  if (rc == LK_V2_AD_OK) {
    lk_inc(st->m_C[d_idx]);
    u64 ca0 = lk_v2_ind_mk_app_n(rt, st->m_C[d_idx], st->nindices[d_idx], st->tmp_idxs);
    lk_inc(cnm);
    lk_inc(st->levels);
    u64 in0 = lk_expr_mk_const(rt, cnm, st->levels);
    u64 in1 = (in0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in0, st->nparams, st->params) : 0ULL;
    u64 intro = (in1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in1, n_bu, st->b_u) : 0ULL;
    if (ca0 == 0ULL || intro == 0ULL) {
      if (ca0 != 0ULL) { lk_dec(rt, ca0); }
      if (intro != 0ULL) { lk_dec(rt, intro); }
      rc = LK_V2_AD_OOM;
    } else {
      c_app = lk_expr_mk_app(rt, ca0, intro);
      if (c_app == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  u64 ui = 0ULL;
  while (ui < n_u && rc == LK_V2_AD_OK) {
    u64 u_i = st->u_vec[ui];
    u64 r_tidx = st->u_tidx[ui];
    u64 u_inf = lk_v4_ind_tc_infer(st, u_i);
    if (u_inf == 0ULL) { rc = st->tmp_err; break; }
    u64 u_ty = lk_v4_ind_tc_whnf(st, u_inf);
    lk_dec(rt, u_inf);
    if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    u64 xs_h = st->lctx.head;
    u64 xs_num = st->lctx.num_indices;
    lk_inc(xs_h);
    u64 n_xs = 0ULL;
    while (lk_obj_tag(u_ty) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      if (n_xs >= LK_V4_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
      u64 xfv = lk_v4_ind_mk_local_for(st, u_ty);
      if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->xs[n_xs] = xfv;
      n_xs = n_xs + 1ULL;
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
      lk_dec(rt, u_ty);
      if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
      u_ty = lk_v4_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    }
    u64 vi_ty = 0ULL;
    if (rc == LK_V2_AD_OK) {
      u32 uv = lk_v4_ind_is_valid_app_i(st, u_ty, r_tidx, st->u_idxs);
      if (uv != 1u) { rc = (uv == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (rc == LK_V2_AD_OK) {
      lk_inc(st->m_C[r_tidx]);
      u64 uc0 = lk_v2_ind_mk_app_n(rt, st->m_C[r_tidx], st->nindices[r_tidx], st->u_idxs);
      lk_inc(u_i);
      u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
      if (uc0 == 0ULL || ua == 0ULL) {
        if (uc0 != 0ULL) { lk_dec(rt, uc0); }
        if (ua != 0ULL) { lk_dec(rt, ua); }
        rc = LK_V2_AD_OOM;
      } else {
        u64 uc2 = lk_expr_mk_app(rt, uc0, ua);
        if (uc2 == 0ULL) {
          rc = LK_V2_AD_OOM;
        } else {
          vi_ty = lk_lctx_mk_pi(rt, &st->lctx, n_xs, st->xs, uc2, 0u);
          lk_dec(rt, uc2);
          if (vi_ty == 0ULL) { rc = LK_V2_AD_OOM; }
        }
      }
    }
    if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
    lk_v2_ind_dec_arr(rt, st->xs, n_xs);
    u64 old_xh = st->lctx.head;
    st->lctx.head = xs_h;
    st->lctx.num_indices = xs_num;
    lk_dec(rt, old_xh);
    if (rc == LK_V2_AD_OK) {
      u64 udecl = lk_lctx_find_decl(&st->lctx, lk_ctor_get(u_i, 0u));
      u64 vnm = lk_name_append_after(rt, lk_ldecl_user_name(udecl), ih_str);
      if (vnm == 0ULL) { lk_dec(rt, vi_ty); rc = LK_V2_AD_OOM; break; }
      u64 v_i = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, vnm, vi_ty, LK_BI_DEFAULT);
      lk_dec(rt, vnm);
      lk_dec(rt, vi_ty);
      if (v_i == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->v_vec[n_v] = v_i;
      n_v = n_v + 1ULL;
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
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  if (rc != LK_V2_AD_OK) {
    if (minor_ty != 0ULL) { lk_dec(rt, minor_ty); }
    st->tmp_err = rc;
    return 0ULL;
  }
  u64 mnm = lk_name_replace_prefix(rt, st->pool, cnm, st->ind_name[d_idx], lk_name_anon());
  if (mnm == 0ULL) { lk_dec(rt, minor_ty); st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 mfv = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, mnm, minor_ty, LK_BI_DEFAULT);
  lk_dec(rt, mnm);
  lk_dec(rt, minor_ty);
  if (mfv == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return mfv;
}

/* Build one `LkRecRule` for global minor index `g_cidx`, routing each recursive arg to its
   exact target recursor `rec_name[r_tidx]` with all `m_C[0..ntypes)` motives. */
extern \"C\" u64 lk_v4_ind_build_rule(LkV4IndSt *st, u64 cnstr, u64 g_cidx, u64 rec_lvls) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_ctor_decl_type(cnstr);
  lk_inc(cur);
  u64 n_bu = 0ULL;
  u64 n_u = 0ULL;
  u64 n_v = 0ULL;
  u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v4_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc;
      n_bu = n_bu + 1ULL;
      u32 is_r = lk_v4_ind_is_rec_arg(st, lk_ctor_get(cur, 1u));
      if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
      if (is_r != 0u) {
        st->u_vec[n_u] = loc;
        st->u_tidx[n_u] = (u64)(is_r - 1u);
        n_u = n_u + 1ULL;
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
    u64 r_tidx = st->u_tidx[ui];
    u64 u_inf = lk_v4_ind_tc_infer(st, u_i);
    if (u_inf == 0ULL) { rc = st->tmp_err; break; }
    u64 u_ty = lk_v4_ind_tc_whnf(st, u_inf);
    lk_dec(rt, u_inf);
    if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    u64 xs_h = st->lctx.head;
    u64 xs_num = st->lctx.num_indices;
    lk_inc(xs_h);
    u64 n_xs = 0ULL;
    while (lk_obj_tag(u_ty) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      if (n_xs >= LK_V4_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
      u64 xfv = lk_v4_ind_mk_local_for(st, u_ty);
      if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->xs[n_xs] = xfv;
      n_xs = n_xs + 1ULL;
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
      lk_dec(rt, u_ty);
      if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
      u_ty = lk_v4_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    }
    u64 v_lam = 0ULL;
    if (rc == LK_V2_AD_OK) {
      u32 uv = lk_v4_ind_is_valid_app_i(st, u_ty, r_tidx, st->u_idxs);
      if (uv != 1u) { rc = (uv == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (rc == LK_V2_AD_OK) {
      lk_inc(st->rec_name[r_tidx]);
      lk_inc(rec_lvls);
      u64 r0 = lk_expr_mk_const(rt, st->rec_name[r_tidx], rec_lvls);
      u64 r1 = (r0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r0, st->nparams, st->params) : 0ULL;
      u64 r2 = (r1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r1, st->ntypes, st->m_C) : 0ULL;
      u64 r3 = (r2 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r2, st->nminors, st->minors) : 0ULL;
      u64 r4 = (r3 != 0ULL)
        ? lk_v2_ind_mk_app_n(rt, r3, st->nindices[r_tidx], st->u_idxs) : 0ULL;
      lk_inc(u_i);
      u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
      if (r4 == 0ULL || ua == 0ULL) {
        if (r4 != 0ULL) { lk_dec(rt, r4); }
        if (ua != 0ULL) { lk_dec(rt, ua); }
        rc = LK_V2_AD_OOM;
      } else {
        u64 rf = lk_expr_mk_app(rt, r4, ua);
        if (rf == 0ULL) {
          rc = LK_V2_AD_OOM;
        } else {
          v_lam = lk_lctx_mk_lambda(rt, &st->lctx, n_xs, st->xs, rf, 0u);
          lk_dec(rt, rf);
          if (v_lam == 0ULL) { rc = LK_V2_AD_OOM; }
        }
      }
    }
    if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
    lk_v2_ind_dec_arr(rt, st->xs, n_xs);
    u64 old_xh = st->lctx.head;
    st->lctx.head = xs_h;
    st->lctx.num_indices = xs_num;
    lk_dec(rt, old_xh);
    if (rc == LK_V2_AD_OK) {
      st->v_vec[n_v] = v_lam;
      n_v = n_v + 1ULL;
    }
    ui = ui + 1ULL;
  }
  u64 rhs = 0ULL;
  if (rc == LK_V2_AD_OK) {
    lk_inc(st->minors[g_cidx]);
    u64 e0 = lk_v2_ind_mk_app_n(rt, st->minors[g_cidx], n_bu, st->b_u);
    u64 ea = (e0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, e0, n_v, st->v_vec) : 0ULL;
    if (ea == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      u64 l1 = lk_lctx_mk_lambda(rt, &st->lctx, n_bu, st->b_u, ea, 0u);
      lk_dec(rt, ea);
      u64 l2 = (l1 != 0ULL)
        ? lk_lctx_mk_lambda(rt, &st->lctx, st->nminors, st->minors, l1, 0u) : 0ULL;
      if (l1 != 0ULL) { lk_dec(rt, l1); }
      u64 l3 = (l2 != 0ULL)
        ? lk_lctx_mk_lambda(rt, &st->lctx, st->ntypes, st->m_C, l2, 0u) : 0ULL;
      if (l2 != 0ULL) { lk_dec(rt, l2); }
      rhs = (l3 != 0ULL)
        ? lk_lctx_mk_lambda(rt, &st->lctx, st->nparams, st->params, l3, 0u) : 0ULL;
      if (l3 != 0ULL) { lk_dec(rt, l3); }
      if (rhs == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  lk_v2_ind_dec_arr(rt, st->v_vec, n_v);
  lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  if (rc != LK_V2_AD_OK) { st->tmp_err = rc; return 0ULL; }
  lk_inc(cnm);
  u64 rule = lk_rec_rule_mk(rt, cnm, lk_box(n_bu), rhs);
  if (rule == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return rule;
}
"

/-! ## 2. Steps 5c-6: Recursor Registration & Defensive Type/Reduction Self-Checks -/

lk_cpp0! lkSfV4IndRecSrc "
#include \"lk_sf_v4_ind.hpp\"

extern \"C\" {
  u64 lk_v4_ind_tc_whnf(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_tc_infer(LkV4IndSt *st, u64 e);
  u64 lk_v4_ind_tc_check(LkV4IndSt *st, u64 e, u64 lparams);
  u32 lk_v4_ind_tc_is_def_eq(LkV4IndSt *st, u64 t, u64 s);
  u64 lk_v4_ind_mk_local_for(LkV4IndSt *st, u64 pi_expr);
  u32 lk_v4_ind_is_valid_app_i(LkV4IndSt *st, u64 t, u64 tidx, u64 *out_idxs);
  u32 lk_v4_ind_add_const(LkV4IndSt *st, u64 ci, u64 nm);
  u64 lk_v4_ind_build_minor(LkV4IndSt *st, u64 d_idx, u64 cnstr, u64 ih_str);
  u64 lk_v4_ind_build_rule(LkV4IndSt *st, u64 cnstr, u64 g_cidx, u64 rec_lvls);
}

/* Step 5: Build indices, majors, motives (`motive` or `motive_1`/`motive_2`), all minors,
   recursor types, iota rules, and declare `I_0.rec` (and `I_1.rec` for mutuals). */
extern \"C\" u32 lk_v4_ind_declare_recs(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u64 nm_t = lk_v2_ind_mk_short_name(rt, 0x74ULL, 1ULL);
  u64 nm_mot = lk_v2_ind_mk_short_name(rt, 0x0000657669746F6DULL, 6ULL);
  if (nm_t == 0ULL || nm_mot == 0ULL) {
    if (nm_t != 0ULL) { lk_dec(rt, nm_t); }
    if (nm_mot != 0ULL) { lk_dec(rt, nm_mot); }
    return LK_V2_AD_OOM;
  }
  /* Pass 5a: Build per-type indices, majors, and motives. */
  u32 rc = LK_V2_AD_OK;
  u64 d = 0ULL;
  while (d < st->ntypes && rc == LK_V2_AD_OK) {
    u64 *idxs = &st->indices[d * LK_V4_IND_MAX_INDICES];
    u64 cur = lk_v4_ind_tc_whnf(st, st->orig_ty[d]);
    if (cur == 0ULL) { rc = st->tmp_err; break; }
    u64 i = 0ULL;
    u64 idx_k = 0ULL;
    while (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
      u64 arg_fv = 0ULL;
      if (i < st->nparams) {
        arg_fv = st->params[i];
      } else {
        if (idx_k >= st->nindices[d]) { rc = LK_V2_AD_OTHER; break; }
        u64 ifv = lk_v4_ind_mk_local_for(st, cur);
        if (ifv == 0ULL) { rc = LK_V2_AD_OOM; break; }
        idxs[idx_k] = ifv;
        idx_k = idx_k + 1ULL;
        st->n_indices_init[d] = idx_k;
        arg_fv = ifv;
      }
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), arg_fv);
      lk_dec(rt, cur);
      if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = lk_v4_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (cur == 0ULL) { rc = st->tmp_err; break; }
      i = i + 1ULL;
    }
    if (cur != 0ULL) { lk_dec(rt, cur); }
    if (rc != LK_V2_AD_OK) { break; }
    if (idx_k != st->nindices[d]) { rc = LK_V2_AD_OTHER; break; }
    lk_inc(st->ind_const[d]);
    u64 mty0 = lk_v2_ind_mk_app_n(rt, st->ind_const[d], st->nparams, st->params);
    u64 mty = (mty0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, mty0, st->nindices[d], idxs) : 0ULL;
    if (mty == 0ULL) { rc = LK_V2_AD_OOM; break; }
    u64 maj = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_t, mty, LK_BI_DEFAULT);
    lk_dec(rt, mty);
    if (maj == 0ULL) { rc = LK_V2_AD_OOM; break; }
    st->m_major[d] = maj;
    lk_inc(st->elim_level);
    u64 cty0 = lk_expr_mk_sort(rt, st->elim_level);
    st->tmp_fvar = maj;
    u64 cty1 = (cty0 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, cty0, 0u) : 0ULL;
    if (cty0 != 0ULL) { lk_dec(rt, cty0); }
    u64 cty2 = (cty1 != 0ULL)
      ? lk_lctx_mk_pi(rt, &st->lctx, st->nindices[d], idxs, cty1, 0u) : 0ULL;
    if (cty1 != 0ULL) { lk_dec(rt, cty1); }
    if (cty2 == 0ULL) { rc = LK_V2_AD_OOM; break; }
    u64 cnm = 0ULL;
    if (st->ntypes > 1ULL) {
      cnm = lk_name_append_index_after(rt, nm_mot, d + 1ULL);
    } else {
      lk_inc(nm_mot);
      cnm = nm_mot;
    }
    if (cnm == 0ULL) { lk_dec(rt, cty2); rc = LK_V2_AD_OOM; break; }
    u64 cfv = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, cnm, cty2, LK_BI_DEFAULT);
    lk_dec(rt, cnm);
    lk_dec(rt, cty2);
    if (cfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
    st->m_C[d] = cfv;
    d = d + 1ULL;
  }
  lk_dec(rt, nm_t);
  lk_dec(rt, nm_mot);
  if (rc != LK_V2_AD_OK) { return rc; }
  /* Pass 5b: Build all constructor minor premise fvars across all types in order. */
  u64 ih_str = lk_v2_ind_mk_short_str(rt, 0x000000000068695FULL, 3ULL);
  if (ih_str == 0ULL) { return LK_V2_AD_OOM; }
  d = 0ULL;
  while (d < st->ntypes && rc == LK_V2_AD_OK) {
    u64 cs = st->ctors[d];
    while (lk_is_scalar(cs) == 0u) {
      u64 mfv = lk_v4_ind_build_minor(st, d, lk_ctor_get(cs, 0u), ih_str);
      if (mfv == 0ULL) { rc = st->tmp_err; break; }
      st->minors[st->nminors] = mfv;
      st->nminors = st->nminors + 1ULL;
      cs = lk_ctor_get(cs, 1u);
    }
    d = d + 1ULL;
  }
  lk_dec(rt, ih_str);
  if (rc != LK_V2_AD_OK) { return rc; }
  /* Pass 5c: Build `rec_lps`, `rec_lvls`, `all`, and declare each `I_d.rec`. */
  u64 rec_lps = 0ULL;
  u64 rec_lvls = 0ULL;
  if (lk_is_scalar(st->elim_level) == 0u && lk_obj_tag(st->elim_level) == LK_LEVEL_TAG_PARAM) {
    u64 pid = lk_ctor_get(st->elim_level, 0u);
    lk_inc(pid);
    lk_inc(st->lparams);
    rec_lps = lk_list_cons(rt, pid, st->lparams);
    lk_inc(st->elim_level);
    lk_inc(st->levels);
    rec_lvls = lk_list_cons(rt, st->elim_level, st->levels);
  } else {
    lk_inc(st->lparams);
    rec_lps = st->lparams;
    lk_inc(st->levels);
    rec_lvls = st->levels;
  }
  if (rec_lps == 0ULL || rec_lvls == 0ULL) {
    if (rec_lps != 0ULL) { lk_dec(rt, rec_lps); }
    if (rec_lvls != 0ULL) { lk_dec(rt, rec_lvls); }
    return LK_V2_AD_OOM;
  }
  u64 all = lk_list_nil();
  u64 t = st->ntypes;
  while (t > 0ULL) {
    t = t - 1ULL;
    lk_inc(st->ind_name[t]);
    u64 node = lk_list_cons(rt, st->ind_name[t], all);
    if (node == 0ULL) { lk_dec(rt, rec_lps); lk_dec(rt, rec_lvls); return LK_V2_AD_OOM; }
    all = node;
  }
  d = 0ULL;
  while (d < st->ntypes && rc == LK_V2_AD_OK) {
    u64 *idxs = &st->indices[d * LK_V4_IND_MAX_INDICES];
    lk_inc(st->m_C[d]);
    u64 ca0 = lk_v2_ind_mk_app_n(rt, st->m_C[d], st->nindices[d], idxs);
    if (ca0 == 0ULL) { rc = LK_V2_AD_OOM; break; }
    lk_inc(st->m_major[d]);
    u64 capp = lk_expr_mk_app(rt, ca0, st->m_major[d]);
    if (capp == 0ULL) { rc = LK_V2_AD_OOM; break; }
    st->tmp_fvar = st->m_major[d];
    u64 rt1 = lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, capp, 0u);
    lk_dec(rt, capp);
    u64 rt2 = (rt1 != 0ULL)
      ? lk_lctx_mk_pi(rt, &st->lctx, st->nindices[d], idxs, rt1, 0u) : 0ULL;
    if (rt1 != 0ULL) { lk_dec(rt, rt1); }
    u64 rt3 = (rt2 != 0ULL)
      ? lk_lctx_mk_pi(rt, &st->lctx, st->nminors, st->minors, rt2, 0u) : 0ULL;
    if (rt2 != 0ULL) { lk_dec(rt, rt2); }
    u64 rt4 = (rt3 != 0ULL)
      ? lk_lctx_mk_pi(rt, &st->lctx, st->ntypes, st->m_C, rt3, 0u) : 0ULL;
    if (rt3 != 0ULL) { lk_dec(rt, rt3); }
    u64 rt5 = (rt4 != 0ULL)
      ? lk_lctx_mk_pi(rt, &st->lctx, st->nparams, st->params, rt4, 0u) : 0ULL;
    if (rt4 != 0ULL) { lk_dec(rt, rt4); }
    u64 rec_ty = (rt5 != 0ULL) ? lk_expr_infer_implicit(rt, rt5, 1u) : 0ULL;
    if (rt5 != 0ULL) { lk_dec(rt, rt5); }
    if (rec_ty == 0ULL) { rc = LK_V2_AD_OOM; break; }
    u64 rules = lk_list_nil();
    if (st->has_large_elim != 0u) {
      u64 cidx = 0ULL;
      u64 cs = st->ctors[d];
      while (lk_is_scalar(cs) == 0u) {
        u64 rule = lk_v4_ind_build_rule(
            st, lk_ctor_get(cs, 0u), st->minor_off[d] + cidx, rec_lvls);
        if (rule == 0ULL) {
          lk_v2_ind_dec_arr(rt, st->rules_arr, cidx);
          lk_dec(rt, rec_ty);
          rc = st->tmp_err;
          break;
        }
        st->rules_arr[cidx] = rule;
        cidx = cidx + 1ULL;
        cs = lk_ctor_get(cs, 1u);
      }
      if (rc != LK_V2_AD_OK) { break; }
      u64 rj = cidx;
      while (rj > 0ULL) {
        rj = rj - 1ULL;
        u64 node = lk_list_cons(rt, st->rules_arr[rj], rules);
        st->rules_arr[rj] = 0ULL;
        if (node == 0ULL) {
          rules = lk_list_nil();
          lk_v2_ind_dec_arr(rt, st->rules_arr, rj);
          lk_dec(rt, rec_ty);
          rc = LK_V2_AD_OOM;
          break;
        }
        rules = node;
      }
      if (rc != LK_V2_AD_OK) { break; }
    }
    lk_inc(st->rec_name[d]);
    lk_inc(rec_lps);
    u64 rcval = lk_cval_mk(rt, st->rec_name[d], rec_lps, rec_ty);
    if (rcval == 0ULL) { lk_dec(rt, rules); rc = LK_V2_AD_OOM; break; }
    lk_inc(all);
    u64 rv0 = lk_rec_val_mk(
        rt, rcval, all, lk_box(st->nparams), lk_box(st->nindices[d]), lk_box(st->ntypes));
    u64 rval = lk_rec_val_finish(rt, rv0, lk_box(st->nminors), rules, st->is_k & 1u);
    if (rval == 0ULL) { rc = LK_V2_AD_OOM; break; }
    u64 rci = lk_cinfo_mk_rec(rt, rval);
    if (rci == 0ULL) { rc = LK_V2_AD_OOM; break; }
    rc = lk_v4_ind_add_const(st, rci, st->rec_name[d]);
    lk_dec(rt, rci);
    d = d + 1ULL;
  }
  lk_dec(rt, all);
  lk_dec(rt, rec_lps);
  lk_dec(rt, rec_lvls);
  return rc;
}

/* Step 6: Defensive Lean 4.38 recursor type & iota-reduction self-check on all `I_d.rec`. */
extern \"C\" u32 lk_v4_ind_check_recs(LkV4IndSt *st) {
  LkRuntime *rt = st->rt;
  u32 rc = LK_V2_AD_OK;
  u64 d = 0ULL;
  while (d < st->ntypes && rc == LK_V2_AD_OK) {
    u64 rec_ci = lk_env_find_rt(rt, st->pool, st->env, st->rec_name[d]);
    if (rec_ci == 0ULL) { rc = LK_V2_AD_OTHER; break; }
    u64 rec_lps = lk_cinfo_lparams(rec_ci);
    u64 chk = lk_v4_ind_tc_check(st, lk_cinfo_type(rec_ci), rec_lps);
    if (chk == 0ULL) { rc = st->tmp_err; break; }
    lk_dec(rt, chk);
    if (st->has_large_elim != 0u) {
      u64 rec_lvls = lk_level_lparams_to_levels(rt, rec_lps);
      if (rec_lvls == 0ULL) { rc = LK_V2_AD_OOM; break; }
      lk_inc(st->rec_name[d]);
      u64 rp0 = lk_expr_mk_const(rt, st->rec_name[d], rec_lvls);
      u64 rp1 = (rp0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, rp0, st->nparams, st->params) : 0ULL;
      u64 rp2 = (rp1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, rp1, st->ntypes, st->m_C) : 0ULL;
      u64 rec_pre = (rp2 != 0ULL) ? lk_v2_ind_mk_app_n(rt, rp2, st->nminors, st->minors) : 0ULL;
      if (rec_pre == 0ULL) { rc = LK_V2_AD_OOM; break; }
      u64 cs = st->ctors[d];
      while (lk_is_scalar(cs) == 0u && rc == LK_V2_AD_OK) {
        u64 cnstr = lk_ctor_get(cs, 0u);
        u64 cnm = lk_ctor_decl_name(cnstr);
        u64 saved_head = st->lctx.head;
        u64 saved_num = st->lctx.num_indices;
        lk_inc(saved_head);
        u64 cur = lk_ctor_decl_type(cnstr);
        lk_inc(cur);
        u64 n_bu = 0ULL;
        u64 i = 0ULL;
        while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
          if (i < st->nparams) {
            u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
            lk_dec(rt, cur);
            if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
            cur = nxt;
          } else {
            u64 loc = lk_v4_ind_mk_local_for(st, cur);
            if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
            st->b_u[n_bu] = loc;
            n_bu = n_bu + 1ULL;
            u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
            lk_dec(rt, cur);
            if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
            cur = nxt;
          }
          i = i + 1ULL;
        }
        if (rc == LK_V2_AD_OK) {
          u32 vid = lk_v4_ind_is_valid_app_i(st, cur, d, st->tmp_idxs);
          if (vid != 1u) { rc = (vid == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
        }
        if (rc == LK_V2_AD_OK) {
          lk_inc(cnm);
          lk_inc(st->levels);
          u64 in0 = lk_expr_mk_const(rt, cnm, st->levels);
          u64 in1 = (in0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in0, st->nparams, st->params) : 0ULL;
          u64 intro = (in1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in1, n_bu, st->b_u) : 0ULL;
          lk_inc(rec_pre);
          u64 l0 = lk_v2_ind_mk_app_n(rt, rec_pre, st->nindices[d], st->tmp_idxs);
          if (l0 == 0ULL || intro == 0ULL) {
            if (l0 != 0ULL) { lk_dec(rt, l0); }
            if (intro != 0ULL) { lk_dec(rt, intro); }
            rc = LK_V2_AD_OOM;
          } else {
            u64 lhs = lk_expr_mk_app(rt, l0, intro);
            if (lhs == 0ULL) {
              rc = LK_V2_AD_OOM;
            } else {
              u64 exp_ty = lk_v4_ind_tc_infer(st, lhs);
              u64 red = (exp_ty != 0ULL) ? lk_v4_ind_tc_whnf(st, lhs) : 0ULL;
              u64 act_ty = (red != 0ULL) ? lk_v4_ind_tc_infer(st, red) : 0ULL;
              if (exp_ty == 0ULL || red == 0ULL || act_ty == 0ULL) {
                rc = st->tmp_err;
              } else {
                u32 eq = lk_v4_ind_tc_is_def_eq(st, act_ty, exp_ty);
                if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; }
                else if (eq == 0u) { rc = LK_V2_AD_OTHER; }
              }
              if (act_ty != 0ULL) { lk_dec(rt, act_ty); }
              if (red != 0ULL) { lk_dec(rt, red); }
              if (exp_ty != 0ULL) { lk_dec(rt, exp_ty); }
              lk_dec(rt, lhs);
            }
          }
        }
        if (cur != 0ULL) { lk_dec(rt, cur); }
        lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
        u64 old_h = st->lctx.head;
        st->lctx.head = saved_head;
        st->lctx.num_indices = saved_num;
        lk_dec(rt, old_h);
        cs = lk_ctor_get(cs, 1u);
      }
      lk_dec(rt, rec_pre);
    }
    d = d + 1ULL;
  }
  return rc;
}
"

/-! ## 3. Stage-4 Entrypoints (`big`, `mut2`, & Unified Dispatcher) -/

lk_cpp0! lkSfV4IndEntrySrc "
#include \"lk_sf_v4_ind.hpp\"

extern \"C\" {
  void lk_v4_ind_destroy(LkV4IndSt *st, u32 do_rollback);
  u32 lk_v4_ind_check_types(LkV4IndSt *st);
  u32 lk_v4_ind_check_flags_and_elim(LkV4IndSt *st);
  u32 lk_v4_ind_check_ctors(LkV4IndSt *st);
  u32 lk_v4_ind_declare_ind_ctors(LkV4IndSt *st);
  u32 lk_v4_ind_declare_recs(LkV4IndSt *st);
  u32 lk_v4_ind_check_recs(LkV4IndSt *st);
}

/* Shared core for Stage-4 big single (`req_ntypes == 1`) & 2-type mutual (`req_ntypes == 2`). */
extern \"C\" u32 lk_v4_ind_run_core(
    LkSfCtx *parent, LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, u64 req_ntypes) {
  if ((u64)parent == 0ULL || (u64)parent->st == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL ||
      decl == 0ULL || lk_is_scalar(decl) != 0u || req_ntypes == 0ULL ||
      req_ntypes > LK_V4_IND_MAX_TYPES) {
    return LK_V2_AD_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT || lk_decl_is_unsafe_induct(decl) != 0u) {
    return LK_V2_AD_OTHER;
  }
  u64 np_box = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_box) == 0u) { return LK_V2_AD_OTHER; }
  u64 nparams = np_box >> 1ULL;
  u64 types = lk_decl_induct_types(decl);
  if (nparams > LK_V4_IND_MAX_PARAMS || lk_list_len(types) != req_ntypes) {
    return LK_V2_AD_OTHER;
  }
  u64 lparams = lk_decl_induct_lparams(decl);
  u32 drc = lk_v2_ind_check_dup_lparams(pool, lparams);
  if (drc != LK_V2_AD_OK) { return drc; }
  u64 it0 = lk_ctor_get(types, 0u);
  u64 cs0 = lk_indtype_ctors(it0);
  u64 nc0 = lk_list_len(cs0);
  u64 it1 = 0ULL;
  u64 cs1 = lk_list_nil();
  u64 nc1 = 0ULL;
  if (req_ntypes == 2ULL) {
    u64 tl = lk_ctor_get(types, 1u);
    it1 = lk_ctor_get(tl, 0u);
    cs1 = lk_indtype_ctors(it1);
    nc1 = lk_list_len(cs1);
  }
  u64 total_ctors = nc0 + nc1;
  if (total_ctors > LK_V4_IND_MAX_CTORS) { return LK_V2_AD_OTHER; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, sizeof(LkV4IndSt));
  if (st_raw == 0ULL) { return LK_V2_AD_OOM; }
  LkV4IndSt *st = (LkV4IndSt *)st_raw;
  st->rt = rt; st->pool = pool; st->env = env;
  st->tc_st = parent->st; st->hooks = parent->hooks;
  st->lparams = lparams; st->nparams = nparams;
  st->ntypes = req_ntypes; st->total_ctors = total_ctors;
  st->levels = 0ULL; st->result_level = 0ULL; st->elim_level = 0ULL;
  st->is_not_zero = 0u; st->is_impred = 0u; st->is_k = 0u;
  st->has_large_elim = 0u; st->is_rec = 0u; st->tmp_err = 0u;
  st->ind_type[0ULL] = it0; st->ind_name[0ULL] = lk_indtype_name(it0);
  st->orig_ty[0ULL] = lk_indtype_type(it0); st->ctors[0ULL] = cs0; st->nctors[0ULL] = nc0;
  st->minor_off[0ULL] = 0ULL; st->ind_const[0ULL] = 0ULL; st->rec_name[0ULL] = 0ULL;
  st->nindices[0ULL] = 0ULL; st->n_indices_init[0ULL] = 0ULL;
  st->m_major[0ULL] = 0ULL; st->m_C[0ULL] = 0ULL;
  st->has_projs[0ULL] = 0u; st->has_eta[0ULL] = 0u;
  st->ind_type[1ULL] = it1;
  st->ind_name[1ULL] = (req_ntypes == 2ULL) ? lk_indtype_name(it1) : 0ULL;
  st->orig_ty[1ULL] = (req_ntypes == 2ULL) ? lk_indtype_type(it1) : 0ULL;
  st->ctors[1ULL] = cs1; st->nctors[1ULL] = nc1;
  st->minor_off[1ULL] = nc0; st->ind_const[1ULL] = 0ULL; st->rec_name[1ULL] = 0ULL;
  st->nindices[1ULL] = 0ULL; st->n_indices_init[1ULL] = 0ULL;
  st->m_major[1ULL] = 0ULL; st->m_C[1ULL] = 0ULL;
  st->has_projs[1ULL] = 0u; st->has_eta[1ULL] = 0u;
  st->n_params_init = 0ULL; st->nminors = 0ULL; st->n_added = 0ULL; st->tmp_fvar = 0ULL;
  u64 max_rd = parent->max_rec_depth;
  if (max_rd == 0ULL) { max_rd = LK_SF_V4_IND_DEFAULT_REC_DEPTH; }
  if (max_rd > LK_SF_V4_IND_MAX_REC_DEPTH) { max_rd = LK_SF_V4_IND_MAX_REC_DEPTH; }
  u64 fuel = parent->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V4_IND_DEFAULT_FUEL; }
  if (fuel > LK_SF_V4_IND_MAX_FUEL) { fuel = LK_SF_V4_IND_MAX_FUEL; }
  st->tc_ctx.st = parent->st;
  st->tc_ctx.hooks = (lean::AccelHooks *)0ULL;
  st->tc_ctx.max_rec_depth = max_rd;
  st->tc_ctx.fuel = fuel;
  st->tc_ctx.last_err = 0u;
  st->tc_ctx._pad = 0u;
  lk_lctx_init(&st->lctx, pool);
  if (lk_ngen_init_kernel_fresh(rt, &st->ngen) == 0u) {
    lk_lctx_destroy(rt, &st->lctx);
    c0_mheap_free(&rt->mh, st_raw);
    return LK_V2_AD_OOM;
  }
  u32 rc = lk_v4_ind_check_types(st);
  if (rc == LK_V2_AD_OK) { rc = lk_v4_ind_check_flags_and_elim(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v4_ind_check_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v4_ind_declare_ind_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v4_ind_declare_recs(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v4_ind_check_recs(st); }
  if (rc == LK_V2_AD_OK) {
    (void)lk_env_update_clean_induct_block(rt, pool, env, st->added, st->n_added);
    lk_v4_ind_destroy(st, 0u);
  } else {
    lk_v4_ind_destroy(st, 1u);
  }
  return rc;
}

/* Stage-4 big single-inductive handler (`ntypes == 1`, `np <= 32`, `ni <= 16`, `ctors <= 80`,
   `fields <= 192`). */
extern \"C\" u32 lk_sf_v4_add_big_inductive_budget(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  u32 rc = lk_v4_ind_run_core((LkSfCtx *)tc_ctx, rt, (BiPool *)pool, env, decl, 1ULL);
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}

/* Stage-4 sound 2-type mutual inductive handler (`ntypes == 2`, `np <= 32`, `ni <= 16`,
   total `ctors <= 80`, `fields <= 192`). */
extern \"C\" u32 lk_sf_v4_add_mut2_inductive_budget(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  u32 rc = lk_v4_ind_run_core((LkSfCtx *)tc_ctx, rt, (BiPool *)pool, env, decl, 2ULL);
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}

/* Unified Stage-4 `LkSfAddIndCb` entrypoint: fast-path delegates small single inductives
   (including `List`/`Array`-nested) to `lk_sf_v3n_add_inductive_budget`, routing big single
   inductives (`np > 16`, `ctors > 64`, `fields > 64`, or high-fuel) to `big` and 2-type
   mutual inductives to `mut2`. */
extern \"C\" u32 lk_sf_v4_add_inductive_budget(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL ||
      decl == 0ULL || lk_is_scalar(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT || lk_decl_is_unsafe_induct(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 np_box = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_box) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 nparams = np_box >> 1ULL;
  u64 types = lk_decl_induct_types(decl);
  u64 nt = lk_list_len(types);
  if (nt == 1ULL) {
    u64 nctors = lk_list_len(lk_indtype_ctors(lk_ctor_get(types, 0u)));
    if (nparams <= LK_V2_IND_MAX_PARAMS && nctors <= LK_V2_IND_MAX_CTORS) {
      u32 rc0 = lk_sf_v3n_add_inductive_budget(tc_ctx, rt, pool, env, decl, out_err);
      if (rc0 == LK_V2_AD_OK || rc0 == LK_V2_AD_OOM ||
          rc0 == LK_V2_AD_ALREADY_DECL || rc0 == LK_V2_AD_DUP_UNIV) {
        return rc0;
      }
    }
    return lk_sf_v4_add_big_inductive_budget(tc_ctx, rt, pool, env, decl, out_err);
  }
  if (nt == 2ULL) {
    return lk_sf_v4_add_mut2_inductive_budget(tc_ctx, rt, pool, env, decl, out_err);
  }
  if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
  return LK_V2_AD_OTHER;
}
"

/-! ## 4. Acyclic Module Packaging & Zero-Layer-3a Structural Guards -/

/-- Newly authored `25` Stage-4 inductive functions (`17` core + `8` rec/entry). -/
@[expose] def lkSfSimpleInductV4Src_fns : List Fn :=
  lkSfV4IndCoreSrc_fns ++ lkSfV4IndBuildSrc_fns ++ lkSfV4IndRecSrc_fns ++ lkSfV4IndEntrySrc_fns

/-- Topologically ordered Stage-4 inductive functions (`53` `SimpleInductV3Nested` + `25` V4). -/
@[expose] def lkSfV4Ind_fns : List Fn :=
  lkSfV3NestedInd_fns ++ lkSfSimpleInductV4Src_fns

/-- Exact external callees of `lkSfV4Ind_fns` resolved strictly from Layer 1 + Layer 2. -/
@[expose] def lkSfV4IndExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV4Ind_fns
        (lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns))

/-- Closed acyclic `DirectCertGen`-compatible Stage-4 inductive module (`78` fns). -/
@[expose] def lkSfV4IndMod : LeanQbe.T.Module :=
  { fns := lkSfV4Ind_fns, externs := lkSfV4IndExterns, exits := [] }

end

#guard lkSfV4IndBuildSrc_fns.length == 2
#guard lkSfV4IndRecSrc_fns.length == 2
#guard lkSfV4IndEntrySrc_fns.length == 4
#guard lkSfSimpleInductV4Src_fns.length == 25
#guard lkSfV4Ind_fns.length == 78
#guard lkSfSimpleInductV4Src_fns.all Fn.noStackAlloc
#guard lkSfSimpleInductV4Src_fns.all (fun f => f.as.length <= 6)
#guard lkSfV4Ind_fns.all Fn.noStackAlloc
#guard lkSfV4Ind_fns.all (fun f => f.as.length <= 6)
#guard lkSfV4Ind_fns.all (fun f => f.checkCallsOk f.callees [])
#guard (lkSfV4Ind_fns.map Fn.name).eraseDups.length == lkSfV4Ind_fns.length
#guard lkSfV4IndMod.checkAcyclicTrie == true
#guard lkSfV4IndExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name)
#guard lkSfV4IndExterns.all (fun e => !(lkSfIndLayer_fns.map Fn.name).contains e.name)

public section

theorem lkSfSimpleInductV4Src_fns_wf : ∀ f ∈ lkSfSimpleInductV4Src_fns, f.Wf := by
  intro f hf
  simp only [lkSfSimpleInductV4Src_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4
  · exact lkSfV4IndCoreSrc_fns_wf f h1
  · exact lkSfV4IndBuildSrc_fns_wf f h2
  · exact lkSfV4IndRecSrc_fns_wf f h3
  · exact lkSfV4IndEntrySrc_fns_wf f h4

theorem lkSfV4Ind_fns_wf : ∀ f ∈ lkSfV4Ind_fns, f.Wf := by
  intro f hf
  simp only [lkSfV4Ind_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3NestedInd_fns_wf f h1
  · exact lkSfSimpleInductV4Src_fns_wf f h2

theorem lkSfV4IndMod_checkAcyclic : lkSfV4IndMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV4Ind_names_nodup : (lkSfV4Ind_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV4Ind_fns.map Fn.name) = true)

end

#assert_std3 lkSfV4IndBuildSrc_fns_wf
#assert_std3 lkSfV4IndRecSrc_fns_wf
#assert_std3 lkSfV4IndEntrySrc_fns_wf
#assert_std3 lkSfSimpleInductV4Src_fns_wf
#assert_std3 lkSfV4Ind_fns_wf
#assert_std3 lkSfV4IndMod_checkAcyclic
#assert_std3 lkSfV4Ind_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
