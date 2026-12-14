/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Native.Std3Guard

/-!
# Cyclic C++0 `whnf_core`, `whnf` (+ Mode-V `AccelHook`), `reduce_proj`, & `reduce_nat` (`Whnf`)

100% architecture-free (`0` ISA imports, `<= std3`) faithful C++0 port of Lean `4.38.0`
`type_checker::{whnf_fvar, reduce_proj_core, reduce_proj, whnf_core_cached, whnf_core,
reduce_nat, whnf, ensure_sort_core, ensure_pi_core, ensure_sort, ensure_pi, ensure_type,
is_prop}` (`src/kernel/type_checker.cpp:62-83, 367-378, 398-555, 596-732`):
- `lk_tc_whnf_core_cached` / `lk_tc_whnf_core`: `mdata`, `letE`, `fvar` (`whnf_fvar` ζ-reduction,
  skipping `whnf_core_cache` insert), `proj` (`cheap_proj` calls `whnf_core` else `whnf`), `app`
  (multi-lambda β-peel + `reduce_recursor` when `f == f0`), passing `cache = 0u` on the 5
  tail-recursive reduction steps and caching in `st->whnf_core_cache` iff `cache && !cheap_rec &&
  !cheap_proj`.
- `lk_tc_reduce_nat`: all `15` upstream `Nat.*` reductions with `whnf` on arguments and exact
  `UINT_MAX` + `nat_max_size` (128 MB) bounds.
- `lk_tc_whnf`: easy-case bypass, `lk_tc_sync_env`, `st->whnf_cache` lookup, optional Mode-V
  `AccelHook` dispatch (`lk_tc_accel_dispatch`) at `whnf` entry (NEVER `whnf_core`!), and
  `whnf_core` → `reduce_nat` → `unfold_definition` loop.
- `lk_tc_is_prop`: uses `lk_level_normalizes_to_zero` (catching `imax 1 0`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.Whnf leaked arch imports: {arch.toList}"

private meta def lkTcWhnfCppSrc1 : String := "
#include \"lk_tc_engine.hpp\"

/* Upstream `reduce_proj_core` (`type_checker.cpp:409-430`). */
extern \"C\" u64 lk_tc_reduce_proj_core(LkTypeChecker *tc, u64 c, u64 sname, u64 idx) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  lean::scoped_obj_ref own_c(rt, 1ULL);
  u64 cur = c;
  if (lk_obj_tag(cur) == LK_EXPR_LIT && lk_obj_tag(lk_ctor_get(cur, 0u)) == LK_LIT_STR) {
    u64 sc = lk_str_lit_to_ctor(rt, cur);
    if (sc == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_sc(rt, sc);
    u64 wc = lk_tc_whnf(tc, own_sc.raw());
    if (wc == 0ULL) {
      return 0ULL;
    }
    own_c.reset(wc);
    cur = own_c.raw();
  }
  lean::ScopedU64Vec args(&rt->mh);
  u64 mk = args.collect_app_args(cur);
  if (mk == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (lk_obj_tag(mk) != LK_EXPR_CONST) {
    return 0ULL;
  }
  LkEnv *env = st->env;
  if ((u64)env == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, 0ULL, 0ULL, lk_ctor_get(mk, 0u));
    return 0ULL;
  }
  u64 mk_nm = lk_ctor_get(mk, 0u);
  u64 mk_info = lk_env_find(pool, env, mk_nm);
  if (mk_info == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, 0ULL, 0ULL, mk_nm);
    return 0ULL;
  }
  if (lk_cinfo_is_ctor(mk_info) == 0u) {
    return 0ULL;
  }
  u64 mk_val = lk_cinfo_val(mk_info);
  if (lk_name_eq(pool, lk_ctor_val_induct(mk_val), sname) == 0u) {
    return 0ULL;
  }
  u64 nparams = lk_nat_to_u64_sat(lk_ctor_val_nparams(mk_val));
  if (idx < args.size() && nparams < args.size() - idx) {
    u64 field = args.get(nparams + idx);
    lk_inc(field);
    return field;
  }
  return 0ULL;
}

/* Upstream `reduce_proj` (`type_checker.cpp:433-443`). */
extern \"C\" u64 lk_tc_reduce_proj(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  u64 idx = lk_tc_to_proj_idx(lk_ctor_get(e, 1u));
  if (idx == 0xFFFFFFFFFFFFFFFFULL) {
    return 0ULL;
  }
  u64 inner = lk_ctor_get(e, 2u);
  u64 c = (cheap_proj != 0u)
    ? lk_tc_whnf_core(tc, inner, cheap_rec, cheap_proj)
    : lk_tc_whnf(tc, inner);
  if (c == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_c(tc->st->rt, c);
  return lk_tc_reduce_proj_core(tc, own_c.raw(), lk_ctor_get(e, 0u), idx);
}

/* Upstream `whnf_fvar` (`type_checker.cpp:398-406`): ζ-reduces let-bound fvars. */
extern \"C\" u64 lk_tc_whnf_fvar(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  u64 v = lk_lctx_whnf_fvar(&tc->lctx, e);
  if (v != 0ULL) {
    lean::scoped_obj_ref own_v(tc->st->rt, v);
    return lk_tc_whnf_core(tc, own_v.raw(), cheap_rec, cheap_proj);
  }
  lk_inc(e);
  return e;
}

/* Helper: beta-reduce lambda spine `(fun x1..xm => body) a1..an` and tail-call uncached. */
extern \"C\" u64 lk_tc_whnf_core_beta(
    LkTypeChecker *tc, u64 f_lam, u64 *rev_args, u64 num_args, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *rt = tc->st->rt;
  u64 cur_f = f_lam;
  u64 m = 1ULL;
  while (lk_obj_tag(lk_ctor_get(cur_f, 2u)) == LK_EXPR_LAM && m < num_args) {
    cur_f = lk_ctor_get(cur_f, 2u);
    m = m + 1ULL;
  }
  u64 inst = lk_expr_instantiate(rt, lk_ctor_get(cur_f, 2u), m, rev_args + (num_args - m));
  if (inst == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 app_e = lk_apply_rev_args(rt, inst, rev_args, num_args - m);
  if (app_e == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_app(rt, app_e);
  return lk_tc_whnf_core_cached(tc, own_app.raw(), cheap_rec, cheap_proj, 0u);
}

/* Helper: `LK_EXPR_APP` branch of `whnf_core_cached` (incl. gated `whnf_core_cache` insert). */
extern \"C\" u64 lk_tc_whnf_core_app(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj, u32 cache) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  lean::ScopedU64Vec args(&rt->mh);
  u64 f0 = args.collect_app_rev_args(e);
  if (f0 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 f = lk_tc_whnf_core(tc, f0, cheap_rec, cheap_proj);
  if (f == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_f(rt, f);
  u64 r = 0ULL;
  if (lk_obj_tag(own_f.raw()) == LK_EXPR_LAM) {
    r = lk_tc_whnf_core_beta(tc, own_f.raw(), args.data(), args.size(), cheap_rec, cheap_proj);
  } else {
    u32 same = (own_f.raw() == f0) ? 1u : lk_expr_eqv(rt, pool, own_f.raw(), f0);
    if (same == LK_RES_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (same != 0u) {
      u64 rr = lk_tc_reduce_recursor(tc, e, cheap_rec, cheap_proj);
      if (tc->diag.err != LK_ERR_OK) {
        if (rr != 0ULL) { lk_dec(rt, rr); }
        return 0ULL;
      }
      if (rr != 0ULL) {
        lean::scoped_obj_ref own_rr(rt, rr);
        return lk_tc_whnf_core_cached(tc, own_rr.raw(), cheap_rec, cheap_proj, 0u);
      }
      lk_inc(e);
      return e;
    }
    u64 app_e = lk_apply_rev_args(rt, own_f.steal(), args.data(), args.size());
    if (app_e == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_app(rt, app_e);
    r = lk_tc_whnf_core_cached(tc, own_app.raw(), cheap_rec, cheap_proj, 0u);
  }
  if (r == 0ULL) {
    return 0ULL;
  }
  if (cache != 0u && cheap_rec == 0u && cheap_proj == 0u) {
    u32 ins = lk_expr_map_insert(rt, pool, &st->whnf_core_cache, e, r);
    if (ins == 2u) {
      lk_dec(rt, r);
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
  }
  return r;
}

/* Upstream `whnf_core_cached` (`type_checker.cpp:462-550`). */
extern \"C\" u64 lk_tc_whnf_core_cached(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj, u32 cache) {
  lean::ScopedRecDepth guard(tc);
  if (guard.ok() == 0u) {
    return 0ULL;
  }
  u32 tag = lk_obj_tag(e);
  if (tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT || tag == LK_EXPR_MVAR ||
      tag == LK_EXPR_FORALLE || tag == LK_EXPR_CONST || tag == LK_EXPR_LAM ||
      tag == LK_EXPR_LIT) {
    lk_inc(e);
    return e;
  }
  if (tag == LK_EXPR_MDATA) {
    return lk_tc_whnf_core_cached(tc, lk_ctor_get(e, 1u), cheap_rec, cheap_proj, cache);
  }
  if (tag == LK_EXPR_FVAR) {
    if (lk_lctx_is_let_fvar(&tc->lctx, e) == 0u) {
      lk_inc(e);
      return e;
    }
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  if (cache != 0u) {
    lk_tc_sync_env(tc);
    u64 hit = lk_expr_map_find(rt, pool, &st->whnf_core_cache, e);
    if (hit == LK_EMAP_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (hit != 0ULL) {
      lk_inc(hit);
      return hit;
    }
  }
  if (tag == LK_EXPR_FVAR) {
    return lk_tc_whnf_fvar(tc, e, cheap_rec, cheap_proj);
  }
  if (tag == LK_EXPR_APP) {
    return lk_tc_whnf_core_app(tc, e, cheap_rec, cheap_proj, cache);
  }
  u64 r = 0ULL;
  if (tag == LK_EXPR_PROJ) {
    u64 m = lk_tc_reduce_proj(tc, e, cheap_rec, cheap_proj);
    if (tc->diag.err != LK_ERR_OK) {
      if (m != 0ULL) { lk_dec(rt, m); }
      return 0ULL;
    }
    if (m != 0ULL) {
      lean::scoped_obj_ref own_m(rt, m);
      r = lk_tc_whnf_core_cached(tc, own_m.raw(), cheap_rec, cheap_proj, 0u);
    } else {
      lk_inc(e);
      r = e;
    }
  } else {
    /* LK_EXPR_LETE */
    u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(e, 3u), lk_ctor_get(e, 2u));
    if (inst == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_inst(rt, inst);
    r = lk_tc_whnf_core_cached(tc, own_inst.raw(), cheap_rec, cheap_proj, 0u);
  }
  if (r == 0ULL) {
    return 0ULL;
  }
  if (cache != 0u && cheap_rec == 0u && cheap_proj == 0u) {
    u32 ins = lk_expr_map_insert(rt, pool, &st->whnf_core_cache, e, r);
    if (ins == 2u) {
      lk_dec(rt, r);
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
  }
  return r;
}

/* Upstream `whnf_core` (`type_checker.cpp:458-460`). */
extern \"C\" u64 lk_tc_whnf_core(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  return lk_tc_whnf_core_cached(tc, e, cheap_rec, cheap_proj, 1u);
}
"

private meta def lkTcWhnfCppSrc2 : String := "
/* Helper: binary kernel `Nat.*` reduction (`add..shiftRight`, `beq`, `ble`). */
extern \"C\" u64 lk_tc_reduce_nat_binop(LkTypeChecker *tc, u64 e) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 f1 = lk_ctor_get(e, 0u);
  u64 f = lk_ctor_get(f1, 0u);
  if (lk_obj_tag(f) != LK_EXPR_CONST || (lk_ctor_get(f, 1u) & LK_SCALAR_MASK) == 0ULL) {
    return 0ULL;
  }
  u32 op = lk_name_is_nat_op(lk_ctor_get(f, 0u));
  if (op < LK_NAT_OP_ADD || op > LK_NAT_OP_SHR) {
    return 0ULL;
  }
  u64 a1 = lk_tc_whnf(tc, lk_ctor_get(f1, 1u));
  if (a1 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_a1(rt, a1);
  u64 na = lk_expr_to_nat_val(own_a1.raw());
  if (na == 0ULL) {
    return 0ULL;
  }
  u64 a2 = lk_tc_whnf(tc, lk_ctor_get(e, 1u));
  if (a2 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_a2(rt, a2);
  u64 nb = lk_expr_to_nat_val(own_a2.raw());
  if (nb == 0ULL) {
    return 0ULL;
  }
  if (op == LK_NAT_OP_POW) {
    u64 k = lk_tc_get_count_arg(tc, nb);
    if (k == 0xFFFFFFFFFFFFFFFFULL) {
      return 0ULL;
    }
    if (na != 1ULL && na != 3ULL && k != 0ULL &&
        lk_nat_size_in_bytes(na) > tc->nat_max_size / k) {
      lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
  } else if (op == LK_NAT_OP_SHL) {
    if (na != 1ULL) {
      u64 k = lk_tc_get_count_arg(tc, nb);
      if (k == 0xFFFFFFFFFFFFFFFFULL) {
        return 0ULL;
      }
      u64 bsz = lk_nat_size_in_bytes(na);
      u64 extra = (k >> 3ULL) + 1ULL;
      if (bsz > tc->nat_max_size || extra > tc->nat_max_size - bsz) {
        lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
    }
  }
  u64 res = lk_reduce_nat_binop(rt, pool, op, na, nb);
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (op == LK_NAT_OP_ADD || op == LK_NAT_OP_SUB || op == LK_NAT_OP_MUL) {
    u64 rnat = lk_ctor_get(lk_ctor_get(res, 0u), 0u);
    if (lk_tc_check_nat_size(tc, lk_nat_size_in_bytes(rnat)) == 0u) {
      lk_dec(rt, res);
      return 0ULL;
    }
  }
  return res;
}

/* Upstream `reduce_nat` (`type_checker.cpp:603-692`): all 15 kernel `Nat.*` reductions. */
extern \"C\" u64 lk_tc_reduce_nat(LkTypeChecker *tc, u64 e) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 nargs = lk_expr_get_app_num_args(e);
  if (nargs == 1ULL) {
    u64 f = lk_ctor_get(e, 0u);
    if (lk_obj_tag(f) != LK_EXPR_CONST || (lk_ctor_get(f, 1u) & LK_SCALAR_MASK) == 0ULL) {
      return 0ULL;
    }
    if (lk_name_is_nat_op(lk_ctor_get(f, 0u)) != LK_NAT_OP_SUCC) {
      return 0ULL;
    }
    u64 arg = lk_tc_whnf(tc, lk_ctor_get(e, 1u));
    if (arg == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_arg(rt, arg);
    u64 v0 = lk_expr_to_nat_val(own_arg.raw());
    if (v0 == 0ULL) {
      return 0ULL;
    }
    u64 v1 = lk_nat_succ(rt, pool, v0);
    if (v1 == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_v1(rt, v1);
    if (lk_tc_check_nat_size(tc, lk_nat_size_in_bytes(own_v1.raw())) == 0u) {
      return 0ULL;
    }
    u64 lit = lk_lit_mk_nat(rt, own_v1.steal());
    if (lit == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 re = lk_expr_mk_lit(rt, lit);
    if (re == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return re;
  }
  if (nargs == 2ULL) {
    return lk_tc_reduce_nat_binop(tc, e);
  }
  return 0ULL;
}

/* Upstream `whnf` (`type_checker.cpp:695-732`) with optional Mode-V `AccelHook` at `whnf` entry. */
extern \"C\" u64 lk_tc_whnf(LkTypeChecker *tc, u64 e) {
  if (tc->diag.err != LK_ERR_OK) {
    return 0ULL;
  }
  u32 tag = lk_obj_tag(e);
  if (tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT || tag == LK_EXPR_MVAR ||
      tag == LK_EXPR_FORALLE || tag == LK_EXPR_LIT) {
    lk_inc(e);
    return e;
  }
  if (tag == LK_EXPR_MDATA) {
    return lk_tc_whnf(tc, lk_ctor_get(e, 1u));
  }
  if (tag == LK_EXPR_FVAR) {
    if (lk_lctx_is_let_fvar(&tc->lctx, e) == 0u) {
      lk_inc(e);
      return e;
    }
  }
  lk_tc_sync_env(tc);
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 hit = lk_expr_map_find(rt, pool, &st->whnf_cache, e);
  if (hit == LK_EMAP_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (hit != 0ULL) {
    lk_inc(hit);
    return hit;
  }
  /* Mode-V native acceleration hook at `whnf` entry (NEVER in `whnf_core`!). */
  if ((u64)tc->hooks != 0ULL) {
    u64 ar = lk_tc_accel_dispatch(tc, e);
    if (tc->diag.err != LK_ERR_OK) {
      if (ar != 0ULL) { lk_dec(rt, ar); }
      return 0ULL;
    }
    if (ar != 0ULL) {
      u32 ins = lk_expr_map_insert(rt, pool, &st->whnf_cache, e, ar);
      if (ins == 2u) {
        lk_dec(rt, ar);
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      return ar;
    }
  }
  lk_inc(e);
  lean::scoped_obj_ref t(rt, e);
  while (1) {
    u64 t1 = lk_tc_whnf_core(tc, t.raw(), 0u, 0u);
    if (t1 == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_t1(rt, t1);
    u64 v = lk_tc_reduce_nat(tc, own_t1.raw());
    if (tc->diag.err != LK_ERR_OK) {
      if (v != 0ULL) { lk_dec(rt, v); }
      return 0ULL;
    }
    if (v != 0ULL) {
      u32 ins = lk_expr_map_insert(rt, pool, &st->whnf_cache, e, v);
      if (ins == 2u) {
        lk_dec(rt, v);
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      return v;
    }
    u64 next_t = lk_tc_unfold_definition(tc, own_t1.raw());
    if (tc->diag.err != LK_ERR_OK) {
      if (next_t != 0ULL) { lk_dec(rt, next_t); }
      return 0ULL;
    }
    if (next_t != 0ULL) {
      if (tc->fuel == 0ULL) {
        lk_dec(rt, next_t);
        lk_tc_set_err(tc, LK_ERR_FUEL, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      tc->fuel = tc->fuel - 1ULL;
      t.reset(next_t);
    } else {
      u32 ins = lk_expr_map_insert(rt, pool, &st->whnf_cache, e, own_t1.raw());
      if (ins == 2u) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      return own_t1.steal();
    }
  }
  return 0ULL;
}

/* Upstream `ensure_sort_core` / `ensure_pi_core` (`type_checker.cpp:62-83`). */
extern \"C\" u64 lk_tc_ensure_sort_core(LkTypeChecker *tc, u64 e, u64 s) {
  if (lk_obj_tag(e) == LK_EXPR_SORT) {
    lk_inc(e);
    return e;
  }
  u64 nw = lk_tc_whnf(tc, e);
  if (nw == 0ULL) {
    return 0ULL;
  }
  if (lk_obj_tag(nw) == LK_EXPR_SORT) {
    return nw;
  }
  lk_dec(tc->st->rt, nw);
  lk_tc_set_err(tc, LK_ERR_TYPE_EXPECTED, s, 0ULL, 0ULL);
  return 0ULL;
}

extern \"C\" u64 lk_tc_ensure_pi_core(LkTypeChecker *tc, u64 e, u64 s) {
  if (lk_obj_tag(e) == LK_EXPR_FORALLE) {
    lk_inc(e);
    return e;
  }
  u64 nw = lk_tc_whnf(tc, e);
  if (nw == 0ULL) {
    return 0ULL;
  }
  if (lk_obj_tag(nw) == LK_EXPR_FORALLE) {
    return nw;
  }
  lk_dec(tc->st->rt, nw);
  lk_tc_set_err(tc, LK_ERR_FUN_EXPECTED, s, 0ULL, 0ULL);
  return 0ULL;
}

extern \"C\" u64 lk_tc_ensure_sort(LkTypeChecker *tc, u64 e, u64 s) {
  return lk_tc_ensure_sort_core(tc, e, s);
}

extern \"C\" u64 lk_tc_ensure_pi(LkTypeChecker *tc, u64 e, u64 s) {
  return lk_tc_ensure_pi_core(tc, e, s);
}

extern \"C\" u64 lk_tc_ensure_type(LkTypeChecker *tc, u64 e) {
  u64 ty = lk_tc_infer(tc, e);
  if (ty == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_ty(tc->st->rt, ty);
  return lk_tc_ensure_sort_core(tc, own_ty.raw(), e);
}

/* Upstream `is_prop` (`type_checker.cpp:372-378`): tests `normalizes_to_zero`! */
extern \"C\" u32 lk_tc_is_prop(LkTypeChecker *tc, u64 e) {
  u64 ty = lk_tc_infer(tc, e);
  if (ty == 0ULL) {
    return LK_TC_ERR;
  }
  LkRuntime *rt = tc->st->rt;
  lean::scoped_obj_ref own_ty(rt, ty);
  u64 s = lk_tc_ensure_sort_core(tc, own_ty.raw(), own_ty.raw());
  if (s == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_s(rt, s);
  u32 z = lk_level_normalizes_to_zero(rt, lk_ctor_get(own_s.raw(), 0u));
  if (z == LK_RES_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  return (z != 0u) ? LK_TC_TRUE : LK_TC_FALSE;
}
"

public section

run_cmd
  elabCpp0Module (some `lkTcWhnfSrc) (lkTcWhnfCppSrc1 ++ lkTcWhnfCppSrc2) (forceExpose := true)
    (emitWf := true) (pruneInline := true) (cyclic := true)

/-- All `16` C++0 WHNF / Nat / projection / sort-ensure functions. -/
@[expose] def lkTcWhnf_fns : List Fn :=
  lkTcWhnfSrc_fns

end

#guard lkTcWhnf_fns.length == 16
#guard lkTcWhnf_fns.all (fun f => f.as.length <= 6)

public section

theorem lkTcWhnf_fns_wf : ∀ f ∈ lkTcWhnf_fns, f.Wf :=
  lkTcWhnfSrc_fns_wf

end

private theorem lkTcWhnf_std3_bundle : True := by
  let _ := @lkTcWhnf_fns_wf
  trivial

#assert_std3 lkTcWhnf_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
