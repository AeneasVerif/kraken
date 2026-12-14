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
# Cyclic C++0 Type Inference & Checking (`TypeChecker/Infer`)

100% architecture-free (`0` ISA imports, `<= std3`) faithful C++0 port of Lean `4.37.0`
`type_checker::{infer_fvar, infer_lit, infer_constant, infer_lambda, infer_pi, infer_app,
infer_let, infer_proj, infer_type_core, infer, check}` (`src/kernel/type_checker.cpp:93-365`):
- All 12 `Expr` constructors with exact upstream checks, `st->infer_type_{chk,inf}` dual
  caching (`infer_only = 0` vs `1`), `ScopedRecDepth`, `ScopedLctx`, `ScopedEagerReduce`,
  and `ScopedLparams`.
- `infer_constant`: lparam count, `is_unsafe` vs `def_safety`, `partial` in `safe`, and
  `check_level` (`get_undef_param`).
- `infer_lambda` / `infer_let`: `cheap_beta_reduce` + `lk_lctx_mk_pi` (`remove_dead_let = 1u`
  for `let`), extending `lctx` strictly AFTER domain/value checking.
- `infer_app`: `eagerReduce` scope (`ScopedEagerReduce`) in check mode; batched `infer_only`
  spine with lazy `instantiate_rev`.
- `infer_proj`: exact `is_prop` Prop-elimination checks on BOTH dependent intermediate fields
  AND the target field (`type_checker.cpp:267-284`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer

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
    throwError "TypeChecker.Infer leaked arch imports: {arch.toList}"

private meta def lkTcInferCppSrc1 : String := "
#include \"lk_tc_engine.hpp\"

/* Upstream `infer_fvar` (`type_checker.cpp:93-99`). */
extern \"C\" u64 lk_tc_infer_fvar(LkTypeChecker *tc, u64 e) {
  u64 decl = lk_lctx_find_decl_fvar(&tc->lctx, e);
  if (decl == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 ty = lk_ctor_get(decl, 3u);
  lk_inc(ty);
  return ty;
}

/* Upstream `infer_lit` (`type_checker.cpp:308-314`). */
extern \"C\" u64 lk_tc_infer_lit(LkTypeChecker *tc, u64 e) {
  u64 lit = lk_ctor_get(e, 0u);
  if (lk_obj_tag(lit) == LK_LIT_NAT) {
    if (lk_tc_check_nat_size(tc, lk_nat_size_in_bytes(lk_ctor_get(lit, 0u))) == 0u) {
      return 0ULL;
    }
  }
  u64 ty = lk_lit_type(tc->st->rt, lit);
  if (ty == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return ty;
}

/* Upstream `infer_constant` (`type_checker.cpp:101-123`). */
extern \"C\" u64 lk_tc_infer_constant(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  LkEnv *env = st->env;
  u64 nm = lk_ctor_get(e, 0u);
  u64 ls = lk_ctor_get(e, 1u);
  u64 ci = ((u64)env != 0ULL) ? lk_env_find(pool, env, nm) : 0ULL;
  if (ci == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, e, 0ULL, nm);
    return 0ULL;
  }
  u64 ps = lk_cinfo_lparams(ci);
  if (lk_list_length(ps) != lk_list_length(ls)) {
    lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, nm);
    return 0ULL;
  }
  if (infer_only == 0u) {
    if (lk_cinfo_is_unsafe(ci) != 0u && tc->def_safety != LK_SAFETY_UNSAFE) {
      lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, nm);
      return 0ULL;
    }
    if (lk_cinfo_is_defn(ci) != 0u &&
        lk_defn_val_safety(lk_cinfo_val(ci)) == LK_SAFETY_PARTIAL &&
        tc->def_safety == LK_SAFETY_SAFE) {
      lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, nm);
      return 0ULL;
    }
    u64 cur = ls;
    while ((cur & LK_SCALAR_MASK) == 0ULL) {
      if (lk_tc_check_level(tc, lk_list_head(cur)) == 0u) {
        return 0ULL;
      }
      cur = lk_list_tail(cur);
    }
  }
  u64 res = lk_expr_instantiate_lparams(rt, pool, lk_cinfo_type(ci), ps, ls);
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return res;
}

/* Upstream `infer_lambda` (`type_checker.cpp:125-142`). */
extern \"C\" u64 lk_tc_infer_lambda(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  lean::ScopedObjVec fvars(rt);
  u64 e = e0;
  while (lk_obj_tag(e) == LK_EXPR_LAM) {
    u64 d = lk_expr_instantiate_rev(rt, lk_ctor_get(e, 1u), fvars.size(), fvars.data());
    if (d == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_d(rt, d);
    if (infer_only == 0u) {
      u64 dt = lk_tc_infer_type_core(tc, own_d.raw(), 0u);
      if (dt == 0ULL) {
        return 0ULL;
      }
      lean::scoped_obj_ref own_dt(rt, dt);
      u64 ds = lk_tc_ensure_sort_core(tc, own_dt.raw(), own_d.raw());
      if (ds == 0ULL) {
        return 0ULL;
      }
      lk_dec(rt, ds);
    }
    u64 fv = lk_lctx_mk_cdecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(e, 0u), own_d.raw(), lk_expr_binder_info(e));
    if (fv == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (fvars.push_owned(fv) == 0u) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    e = lk_ctor_get(e, 2u);
  }
  u64 body = lk_expr_instantiate_rev(rt, e, fvars.size(), fvars.data());
  if (body == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_body(rt, body);
  u64 r0 = lk_tc_infer_type_core(tc, own_body.raw(), infer_only);
  if (r0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_r0(rt, r0);
  u64 r1 = lk_expr_cheap_beta_reduce(rt, own_r0.raw());
  if (r1 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_r1(rt, r1);
  u64 res = lk_lctx_mk_pi(rt, &tc->lctx, fvars.size(), fvars.data(), own_r1.raw(), 0u);
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return res;
}

/* Helper: finish `infer_pi` by inferring body sort and right-folding `imax`. */
extern \"C\" u64 lk_tc_infer_pi_finish(
    LkTypeChecker *tc, u64 e, u64 *us_data, u64 *fvars_data, u64 n, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 body = lk_expr_instantiate_rev(rt, e, n, fvars_data);
  if (body == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_body(rt, body);
  u64 bt = lk_tc_infer_type_core(tc, own_body.raw(), infer_only);
  if (bt == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_bt(rt, bt);
  u64 s = lk_tc_ensure_sort_core(tc, own_bt.raw(), own_body.raw());
  if (s == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_s(rt, s);
  u64 r0 = lk_ctor_get(own_s.raw(), 0u);
  lk_inc(r0);
  lean::scoped_obj_ref r_lvl(rt, r0);
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    /* `lk_level_mk_imax` borrows both arguments and returns an owned `Level`. */
    u64 nxt = lk_level_mk_imax(rt, pool, us_data[i], r_lvl.raw());
    if (nxt == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    r_lvl.reset(nxt);
  }
  u64 res = lk_expr_mk_sort(rt, r_lvl.steal());
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return res;
}

/* Upstream `infer_pi` (`type_checker.cpp:144-166`). */
extern \"C\" u64 lk_tc_infer_pi(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  lean::ScopedObjVec fvars(rt);
  lean::ScopedObjVec us(rt);
  u64 e = e0;
  while (lk_obj_tag(e) == LK_EXPR_FORALLE) {
    u64 d = lk_expr_instantiate_rev(rt, lk_ctor_get(e, 1u), fvars.size(), fvars.data());
    if (d == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_d(rt, d);
    u64 dt = lk_tc_infer_type_core(tc, own_d.raw(), infer_only);
    if (dt == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_dt(rt, dt);
    u64 t1 = lk_tc_ensure_sort_core(tc, own_dt.raw(), own_d.raw());
    if (t1 == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_t1(rt, t1);
    if (us.push_borrowed(lk_ctor_get(own_t1.raw(), 0u)) == 0u) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 fv = lk_lctx_mk_cdecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(e, 0u), own_d.raw(), lk_expr_binder_info(e));
    if (fv == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (fvars.push_owned(fv) == 0u) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    e = lk_ctor_get(e, 2u);
  }
  return lk_tc_infer_pi_finish(tc, e, us.data(), fvars.data(), fvars.size(), infer_only);
}

/* Upstream `infer_app` (`type_checker.cpp:173-206`). */
extern \"C\" u64 lk_tc_infer_app(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *rt = tc->st->rt;
  if (infer_only == 0u) {
    u64 ft0 = lk_tc_infer_type_core(tc, lk_ctor_get(e, 0u), 0u);
    if (ft0 == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_ft0(rt, ft0);
    u64 f_type = lk_tc_ensure_pi_core(tc, own_ft0.raw(), e);
    if (f_type == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_ft(rt, f_type);
    u64 arg = lk_ctor_get(e, 1u);
    u64 a_type = lk_tc_infer_type_core(tc, arg, 0u);
    if (a_type == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_at(rt, a_type);
    u64 d_type = lk_ctor_get(own_ft.raw(), 1u);
    u32 eq = LK_TC_FALSE;
    if (lk_tc_is_eager_reduce(arg) != 0u) {
      lean::ScopedEagerReduce er(tc, 1u);
      eq = lk_tc_is_def_eq(tc, own_at.raw(), d_type);
    } else {
      eq = lk_tc_is_def_eq(tc, own_at.raw(), d_type);
    }
    if (eq == LK_TC_ERR) {
      return 0ULL;
    }
    if (eq == LK_TC_FALSE) {
      lk_tc_set_err(tc, LK_ERR_APP_TYPE_MISMATCH, e, own_at.raw(), 0ULL);
      return 0ULL;
    }
    u64 res = lk_expr_instantiate1(rt, lk_ctor_get(own_ft.raw(), 2u), arg);
    if (res == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return res;
  }
  lean::ScopedU64Vec args(&rt->mh);
  u64 f = args.collect_app_args(e);
  if (f == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 ft0 = lk_tc_infer_type_core(tc, f, 1u);
  if (ft0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref f_type(rt, ft0);
  u64 j = 0ULL;
  u64 nargs = args.size();
  u64 i = 0ULL;
  while (i < nargs) {
    if (lk_obj_tag(f_type.raw()) == LK_EXPR_FORALLE) {
      u64 bd = lk_ctor_get(f_type.raw(), 2u);
      lk_inc(bd);
      f_type.reset(bd);
    } else {
      u64 inst = lk_expr_instantiate_rev(rt, f_type.raw(), i - j, args.data() + j);
      if (inst == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      f_type.reset(inst);
      u64 pi = lk_tc_ensure_pi_core(tc, f_type.raw(), e);
      if (pi == 0ULL) {
        return 0ULL;
      }
      f_type.reset(pi);
      u64 bd = lk_ctor_get(f_type.raw(), 2u);
      lk_inc(bd);
      f_type.reset(bd);
      j = i;
    }
    i = i + 1ULL;
  }
  u64 res = lk_expr_instantiate_rev(rt, f_type.raw(), nargs - j, args.data() + j);
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return res;
}

/* Helper: check a single `let` binding type and value (`infer_only == 0`). */
extern \"C\" u32 lk_tc_infer_let_check_one(
    LkTypeChecker *tc, u64 decl_name, u64 ty, u64 val) {
  LkRuntime *rt = tc->st->rt;
  u64 tt = lk_tc_infer_type_core(tc, ty, 0u);
  if (tt == 0ULL) {
    return 0u;
  }
  lean::scoped_obj_ref own_tt(rt, tt);
  u64 ts = lk_tc_ensure_sort_core(tc, own_tt.raw(), ty);
  if (ts == 0ULL) {
    return 0u;
  }
  lk_dec(rt, ts);
  u64 vt = lk_tc_infer_type_core(tc, val, 0u);
  if (vt == 0ULL) {
    return 0u;
  }
  lean::scoped_obj_ref own_vt(rt, vt);
  u32 eq = lk_tc_is_def_eq(tc, own_vt.raw(), ty);
  if (eq == LK_TC_ERR) {
    return 0u;
  }
  if (eq == LK_TC_FALSE) {
    lk_tc_set_err(tc, LK_ERR_LET_TYPE_MISMATCH, own_vt.raw(), ty, decl_name);
    return 0u;
  }
  return 1u;
}
"

private meta def lkTcInferCppSrc2 : String := "
/* Upstream `infer_let` (`type_checker.cpp:208-230`): `remove_dead_let = true`. */
extern \"C\" u64 lk_tc_infer_let(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  lean::ScopedObjVec fvars(rt);
  u64 e = e0;
  while (lk_obj_tag(e) == LK_EXPR_LETE) {
    u64 ty = lk_expr_instantiate_rev(rt, lk_ctor_get(e, 1u), fvars.size(), fvars.data());
    if (ty == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_ty(rt, ty);
    u64 val = lk_expr_instantiate_rev(rt, lk_ctor_get(e, 2u), fvars.size(), fvars.data());
    if (val == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_val(rt, val);
    if (infer_only == 0u) {
      if (lk_tc_infer_let_check_one(tc, lk_ctor_get(e, 0u), own_ty.raw(), own_val.raw()) == 0u) {
        return 0ULL;
      }
    }
    u64 fv = lk_lctx_mk_ldecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(e, 0u), own_ty.raw(), own_val.raw());
    if (fv == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (fvars.push_owned(fv) == 0u) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    e = lk_ctor_get(e, 3u);
  }
  u64 body = lk_expr_instantiate_rev(rt, e, fvars.size(), fvars.data());
  if (body == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_body(rt, body);
  u64 r0 = lk_tc_infer_type_core(tc, own_body.raw(), infer_only);
  if (r0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_r0(rt, r0);
  u64 r1 = lk_expr_cheap_beta_reduce(rt, own_r0.raw());
  if (r1 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_r1(rt, r1);
  u64 res = lk_lctx_mk_pi(rt, &tc->lctx, fvars.size(), fvars.data(), own_r1.raw(), 1u);
  if (res == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return res;
}

/* Helper: step through `idx` structure fields & enforce exact Prop-elimination guards. */
extern \"C\" u64 lk_tc_infer_proj_fields(
    LkTypeChecker *tc, u64 e, u64 r_init, u64 idx, u32 is_prop_type) {
  LkRuntime *rt = tc->st->rt;
  u64 sname = lk_ctor_get(e, 0u);
  u64 pe = lk_ctor_get(e, 2u);
  lk_inc(r_init);
  lean::scoped_obj_ref r(rt, r_init);
  u64 i = 0ULL;
  while (i < idx) {
    u64 wr = lk_tc_whnf(tc, r.raw());
    if (wr == 0ULL) {
      return 0ULL;
    }
    r.reset(wr);
    if (lk_obj_tag(r.raw()) != LK_EXPR_FORALLE) {
      lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
      return 0ULL;
    }
    u64 body = lk_ctor_get(r.raw(), 2u);
    if (lk_expr_has_loose_bvars(body) != 0u) {
      if (is_prop_type == LK_TC_TRUE) {
        u32 dp = lk_tc_is_prop(tc, lk_ctor_get(r.raw(), 1u));
        if (dp == LK_TC_ERR) {
          return 0ULL;
        }
        if (dp == LK_TC_FALSE) {
          lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
          return 0ULL;
        }
      }
      lk_inc(sname);
      lk_inc(pe);
      u64 pr = lk_expr_mk_proj(rt, sname, lk_box(i), pe);
      if (pr == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      lean::scoped_obj_ref own_pr(rt, pr);
      u64 nxt = lk_expr_instantiate1(rt, body, own_pr.raw());
      if (nxt == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      r.reset(nxt);
    } else {
      lk_inc(body);
      r.reset(body);
    }
    i = i + 1ULL;
  }
  u64 wr = lk_tc_whnf(tc, r.raw());
  if (wr == 0ULL) {
    return 0ULL;
  }
  r.reset(wr);
  if (lk_obj_tag(r.raw()) != LK_EXPR_FORALLE) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  u64 dom = lk_ctor_get(r.raw(), 1u);
  lk_inc(dom);
  r.reset(dom);
  if (is_prop_type == LK_TC_TRUE) {
    u32 fp = lk_tc_is_prop(tc, r.raw());
    if (fp == LK_TC_ERR) {
      return 0ULL;
    }
    if (fp == LK_TC_FALSE) {
      lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
      return 0ULL;
    }
  }
  return r.steal();
}

/* Upstream `infer_proj` (`type_checker.cpp:240-285`): exact Prop-elim guards! */
extern \"C\" u64 lk_tc_infer_proj(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 sname = lk_ctor_get(e, 0u);
  u64 idx_nat = lk_ctor_get(e, 1u);
  u64 pe = lk_ctor_get(e, 2u);
  u64 ty0 = lk_tc_infer_type_core(tc, pe, infer_only);
  if (ty0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_ty0(rt, ty0);
  u64 type = lk_tc_whnf(tc, own_ty0.raw());
  if (type == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_type(rt, type);
  u64 idx = lk_tc_to_proj_idx(idx_nat);
  if (idx == 0xFFFFFFFFFFFFFFFFULL) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  lean::ScopedU64Vec args(&rt->mh);
  u64 ind = args.collect_app_args(own_type.raw());
  if (ind == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (lk_obj_tag(ind) != LK_EXPR_CONST) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  u64 ind_name = lk_ctor_get(ind, 0u);
  if (lk_name_eq(pool, ind_name, sname) == 0u) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  LkEnv *env = st->env;
  u64 i_info = ((u64)env != 0ULL) ? lk_env_find(pool, env, ind_name) : 0ULL;
  if (i_info == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, e, 0ULL, ind_name);
    return 0ULL;
  }
  if (lk_cinfo_is_induct(i_info) == 0u) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  u64 i_val = lk_cinfo_val(i_info);
  u64 np_raw = lk_induct_val_nparams(i_val);
  u64 ni_raw = lk_induct_val_nindices(i_val);
  if (lk_induct_val_num_ctors(i_val) != 1ULL ||
      (np_raw & LK_SCALAR_MASK) == 0ULL || (ni_raw & LK_SCALAR_MASK) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  u64 nparams = np_raw >> 1ULL;
  u64 nindices = ni_raw >> 1ULL;
  if (args.size() != nparams + nindices) {
    lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
    return 0ULL;
  }
  u64 ctor_nm = lk_list_head(lk_induct_val_ctors(i_val));
  u64 c_info = lk_env_find(pool, env, ctor_nm);
  if (c_info == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, e, 0ULL, ctor_nm);
    return 0ULL;
  }
  u64 r0 = lk_expr_instantiate_lparams(
    rt, pool, lk_cinfo_type(c_info), lk_cinfo_lparams(c_info), lk_ctor_get(ind, 1u));
  if (r0 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref r(rt, r0);
  u64 i = 0ULL;
  while (i < nparams) {
    u64 wr = lk_tc_whnf(tc, r.raw());
    if (wr == 0ULL) {
      return 0ULL;
    }
    r.reset(wr);
    if (lk_obj_tag(r.raw()) != LK_EXPR_FORALLE) {
      lk_tc_set_err(tc, LK_ERR_INVALID_PROJ, e, 0ULL, sname);
      return 0ULL;
    }
    u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(r.raw(), 2u), args.get(i));
    if (nxt == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    r.reset(nxt);
    i = i + 1ULL;
  }
  u32 is_prop_type = lk_tc_is_prop(tc, own_type.raw());
  if (is_prop_type == LK_TC_ERR) {
    return 0ULL;
  }
  return lk_tc_infer_proj_fields(tc, e, r.raw(), idx, is_prop_type);
}

/* Helper: tag dispatch of `infer_type_core` across all 12 `Expr` constructors. */
extern \"C\" u64 lk_tc_infer_type_dispatch(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *rt = tc->st->rt;
  u32 tag = lk_obj_tag(e);
  if (tag == LK_EXPR_LIT) {
    return lk_tc_infer_lit(tc, e);
  } else if (tag == LK_EXPR_MDATA) {
    return lk_tc_infer_type_core(tc, lk_ctor_get(e, 1u), infer_only);
  } else if (tag == LK_EXPR_PROJ) {
    return lk_tc_infer_proj(tc, e, infer_only);
  } else if (tag == LK_EXPR_FVAR) {
    return lk_tc_infer_fvar(tc, e);
  } else if (tag == LK_EXPR_MVAR || tag == LK_EXPR_BVAR) {
    lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, 0ULL);
    return 0ULL;
  } else if (tag == LK_EXPR_SORT) {
    u64 u = lk_ctor_get(e, 0u);
    if (infer_only == 0u && lk_tc_check_level(tc, u) == 0u) {
      return 0ULL;
    }
    lk_inc(u);
    u64 su = lk_level_mk_succ(rt, u);
    if (su == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 r = lk_expr_mk_sort(rt, su);
    if (r == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return r;
  } else if (tag == LK_EXPR_CONST) {
    return lk_tc_infer_constant(tc, e, infer_only);
  } else if (tag == LK_EXPR_LAM) {
    return lk_tc_infer_lambda(tc, e, infer_only);
  } else if (tag == LK_EXPR_FORALLE) {
    return lk_tc_infer_pi(tc, e, infer_only);
  } else if (tag == LK_EXPR_APP) {
    return lk_tc_infer_app(tc, e, infer_only);
  } else if (tag == LK_EXPR_LETE) {
    return lk_tc_infer_let(tc, e, infer_only);
  }
  lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, 0ULL);
  return 0ULL;
}

/* Upstream `infer_type_core` (`type_checker.cpp:318-351`). */
extern \"C\" u64 lk_tc_infer_type_core(LkTypeChecker *tc, u64 e, u32 infer_only) {
  if (lk_expr_has_loose_bvars(e) != 0u) {
    lk_tc_set_err(tc, LK_ERR_OTHER, e, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::ScopedRecDepth guard(tc);
  if (guard.ok() == 0u) {
    return 0ULL;
  }
  lk_tc_sync_env(tc);
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  LkExprMap *cache = (infer_only != 0u) ? &st->infer_type_inf : &st->infer_type_chk;
  u64 hit = lk_expr_map_find(rt, pool, cache, e);
  if (hit == LK_EMAP_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (hit != 0ULL) {
    lk_inc(hit);
    return hit;
  }
  u64 r = lk_tc_infer_type_dispatch(tc, e, infer_only);
  if (r == 0ULL) {
    return 0ULL;
  }
  u32 ins = lk_expr_map_insert(rt, pool, cache, e, r);
  if (ins == 2u) {
    lk_dec(rt, r);
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_tc_infer(LkTypeChecker *tc, u64 e) {
  return lk_tc_infer_type_core(tc, e, 1u);
}

/* Upstream `check(e, lps)` (when `lparams != 0ULL`) and `check(e)` (`lparams == 0ULL`). */
extern \"C\" u64 lk_tc_check(LkTypeChecker *tc, u64 e, u64 lparams) {
  lean::ScopedLparams slp(tc, lparams);
  return lk_tc_infer_type_core(tc, e, 0u);
}
"

public section

run_cmd
  elabCpp0Module (some `lkTcInferSrc) (lkTcInferCppSrc1 ++ lkTcInferCppSrc2) (forceExpose := true)
    (emitWf := true) (pruneInline := true) (cyclic := true)

/-- All `15` C++0 type inference & checking functions. -/
@[expose] def lkTcInfer_fns : List Fn :=
  lkTcInferSrc_fns

end

#guard lkTcInfer_fns.length == 15
#guard lkTcInfer_fns.all (fun f => f.as.length <= 6)

public section

theorem lkTcInfer_fns_wf : ∀ f ∈ lkTcInfer_fns, f.Wf :=
  lkTcInferSrc_fns_wf

end

private theorem lkTcInfer_std3_bundle : True := by
  let _ := @lkTcInfer_fns_wf
  trivial

#assert_std3 lkTcInfer_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
