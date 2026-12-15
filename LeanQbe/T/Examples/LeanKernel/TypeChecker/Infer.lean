/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Scc
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.Scc
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Native.Std3Guard

/-!
# Cyclic `c0++1` Type Inference & Checking (`TypeChecker/Infer`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`) 1:1 `c0++1` port of
Lean `4.38.0` (`6cb9bf8b09`) `type_checker::{infer_fvar, infer_lit, infer_constant, infer_lambda,
infer_pi, infer_app, infer_let, infer_proj, infer_type_core, infer_type, check}`
(`src/kernel/type_checker.cpp:93-362`):
- Compiled via `elabLkC0pp1 (cyclic := true)` with `#include "lk_tc_c0pp1.hpp"`, 8-byte borrowed
  views (`bexpr`/`bname`/`blevel`/`bcinfo`/`binduct_val`/`blist`), 8-byte owned RAII handles
  (`expr`/`level`), `expected<expr, KernelErr>` + `TRY`/`TRY_VOID`, `.sroa` guards
  (`ScopedLctxCtx`, `ScopedObjVec`, `ScopedU64Vec`, `ScopedRecDepth`, `ScopedEagerReduce`,
  `ScopedLparams`), `Fn.noStackAlloc = true`, and `<= 6` param slots on every function.
- Collapses all 4 legacy artificial split helpers (`infer_pi_finish`, `infer_let_check_one`,
  `infer_proj_fields`, `infer_type_dispatch`) back into their exact 1:1 upstream `namespace lean`
  functions (`11` upstream functions + `11` thin pinned `extern "C"` adapters = `22` fns).
- Preserves `WT16` **P0-B6** (`infer_proj` uses `has_projections()` + `args.size() == nparams`)
  and uses `lk_lctx_validate_fvars` to cleanly distinguish unknown-fvar (`LK_ERR_OTHER`) from
  OOM (`LK_ERR_OOM`) when `lk_lctx_mk_pi` fails.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "TypeChecker.Infer leaked forbidden imports: {bad.toList}"

private meta def lkTcInferCppSrc1 : String := "
#include \"lk_tc_c0pp1.hpp\"

extern \"C\" {
  u32 lk_lctx_validate_fvars(LkLocalCtx *lctx, u64 num, u64 *fvars);
}

namespace lean {

/* ---- Peer-TU `extern \"C\"` Bridge Helpers (trivial <=5-instr `static inline`) ---- */

static inline expected<expr, KernelErr> tc_whnf_call(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_whnf(tc, e.raw()));
}

static inline expected<expr, KernelErr> tc_ensure_sort_core_call(
    LkTypeChecker *tc, bexpr e, bexpr s) {
  return adopt_tc_res(tc, lk_tc_ensure_sort_core(tc, e.raw(), s.raw()));
}

static inline expected<expr, KernelErr> tc_ensure_pi_core_call(
    LkTypeChecker *tc, bexpr e, bexpr s) {
  return adopt_tc_res(tc, lk_tc_ensure_pi_core(tc, e.raw(), s.raw()));
}

static inline expected<bool, KernelErr> tc_is_def_eq_call(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  u32 r = lk_tc_is_def_eq(tc, t.raw(), s.raw());
  if (r == LK_TC_ERR) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
    return expected<bool, KernelErr>::err(code);
  }
  return expected<bool, KernelErr>::ok(r == LK_TC_TRUE);
}

static inline expected<expr, KernelErr> tc_lctx_mk_pi_call(
    LkTypeChecker *tc, u64 num, u64 *fvars, bexpr body, u32 remove_dead_let) {
  u64 res = lk_lctx_mk_pi(__lk_rt, &tc->lctx, num, fvars, body.raw(), remove_dead_let);
  if (res == 0ULL) {
    if (lk_lctx_validate_fvars(&tc->lctx, num, fvars) == 0u) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_OTHER, body.raw(), 0ULL, 0ULL));
    }
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<expr, KernelErr>::ok(expr::adopt(res));
}

/* Forward declaration for mutually recursive `infer_type_core`. */
expected<expr, KernelErr> tc_infer_type_core(
    LkTypeChecker *tc, bexpr e, bool infer_only);

/* Upstream: src/kernel/type_checker.cpp:93-99 @ 6cb9bf8b09 (type_checker::infer_fvar) [DIV-EXN] */
expected<expr, KernelErr> tc_infer_fvar(LkTypeChecker *tc, bexpr e) {
  u64 decl = lk_lctx_find_decl_fvar(&tc->lctx, e.raw());
  if (decl == 0ULL) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, 0ULL));
  }
  return expected<expr, KernelErr>::ok(expr::borrow(lk_ctor_get(decl, 3u)));
}

/* Upstream: src/kernel/type_checker.cpp:306-312 @ 6cb9bf8b09 (type_checker::infer_lit)
   [DIV-EXN] [DIV-NOGLOB] */
expected<expr, KernelErr> tc_infer_lit(LkTypeChecker *tc, bexpr e) {
  bobj lit = e.lit_val();
  if (lit.tag() == LK_LIT_NAT) {
    u64 nbytes = lk_nat_size_in_bytes(lit.ctor_get(0u).raw());
    if (lk_tc_check_nat_size(tc, nbytes) == 0u) {
      KernelErr code = (tc->diag.err != LK_ERR_OK)
        ? tc->diag.err : tc_fail_code(tc, LK_ERR_NAT_TOO_BIG);
      return expected<expr, KernelErr>::err(code);
    }
  }
  return adopt_tc_expr(tc, lk_lit_type(__lk_rt, lit.raw()));
}

/* Upstream: src/kernel/type_checker.cpp:101-123 @ 6cb9bf8b09 (type_checker::infer_constant)
   [DIV-EXN] */
expected<expr, KernelErr> tc_infer_constant(
    LkTypeChecker *tc, bexpr e, bool infer_only) {
  BiPool *pool = tc->st->pool;
  bname nm = e.const_name();
  blist ls = e.const_levels();
  bcinfo ci = tc_find_cinfo(tc, nm);
  if (ci.is_null()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, e.raw(), 0ULL, nm.raw()));
  }
  blist ps = ci.lparams();
  if (ps.length() != ls.length()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, nm.raw()));
  }
  if (!infer_only) {
    if (ci.is_unsafe() && tc->def_safety != LK_SAFETY_UNSAFE) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, nm.raw()));
    }
    if (ci.is_defn() &&
        lk_defn_val_safety(ci.val().raw()) == LK_SAFETY_PARTIAL &&
        tc->def_safety == LK_SAFETY_SAFE) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, nm.raw()));
    }
    blist cur = ls;
    while (cur.is_cons()) {
      if (lk_tc_check_level(tc, cur.head_raw()) == 0u) {
        KernelErr code = (tc->diag.err != LK_ERR_OK)
          ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
        return expected<expr, KernelErr>::err(code);
      }
      cur = cur.tail();
    }
  }
  return adopt_tc_expr(tc, lk_expr_instantiate_lparams(
    __lk_rt, pool, ci.type().raw(), ps.raw(), ls.raw()));
}

/* Upstream: src/kernel/type_checker.cpp:125-142 @ 6cb9bf8b09 (type_checker::infer_lambda)
   [DIV-EXN] [DIV-ALLOC] */
expected<expr, KernelErr> tc_infer_lambda(
    LkTypeChecker *tc, bexpr e0, bool infer_only) {
  LkTcState *st = tc->st;
  ScopedLctxCtx save_lctx(&tc->lctx);
  ScopedObjVec fvars;
  bexpr e = e0;
  while (e.is_lambda()) {
    TRY(expr d, adopt_tc_expr(tc, lk_expr_instantiate_rev(
      __lk_rt, e.binding_domain().raw(), fvars.size(), fvars.data())));
    if (!infer_only) {
      TRY(expr dt, tc_infer_type_core(tc, d.ref(), false));
      TRY(expr ds, tc_ensure_sort_core_call(tc, dt.ref(), d.ref()));
      (void)ds;
    }
    TRY(expr fv, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, e.binding_name().raw(), d.raw(), e.binder_info())));
    u32 ok_fv = fvars.push_expr(std::move(fv));
    if (ok_fv == 0u) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    e = e.binding_body();
  }
  TRY(expr body, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, e.raw(), fvars.size(), fvars.data())));
  TRY(expr r0, tc_infer_type_core(tc, body.ref(), infer_only));
  TRY(expr r1, adopt_tc_expr(tc, lk_expr_cheap_beta_reduce(__lk_rt, r0.raw())));
  return tc_lctx_mk_pi_call(tc, fvars.size(), fvars.data(), r1.ref(), 0u);
}

/* Upstream: src/kernel/type_checker.cpp:144-166 @ 6cb9bf8b09 (type_checker::infer_pi)
   [DIV-EXN] [DIV-ALLOC] */
expected<expr, KernelErr> tc_infer_pi(
    LkTypeChecker *tc, bexpr e0, bool infer_only) {
  LkTcState *st = tc->st;
  ScopedLctxCtx save_lctx(&tc->lctx);
  ScopedObjVec fvars;
  ScopedObjVec us;
  bexpr e = e0;
  while (e.is_pi()) {
    TRY(expr d, adopt_tc_expr(tc, lk_expr_instantiate_rev(
      __lk_rt, e.binding_domain().raw(), fvars.size(), fvars.data())));
    TRY(expr dt, tc_infer_type_core(tc, d.ref(), infer_only));
    TRY(expr t1, tc_ensure_sort_core_call(tc, dt.ref(), d.ref()));
    u32 ok_u = us.push_borrowed(t1.sort_level().raw());
    if (ok_u == 0u) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    TRY(expr fv, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, e.binding_name().raw(), d.raw(), e.binder_info())));
    u32 ok_fv = fvars.push_expr(std::move(fv));
    if (ok_fv == 0u) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    e = e.binding_body();
  }
  TRY(expr body, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, e.raw(), fvars.size(), fvars.data())));
  TRY(expr bt, tc_infer_type_core(tc, body.ref(), infer_only));
  TRY(expr s, tc_ensure_sort_core_call(tc, bt.ref(), body.ref()));
  level r_lvl = s.sort_level().to_owned();
  u64 i = fvars.size();
  while (i > 0ULL) {
    i = i - 1ULL;
    TRY(level nxt, adopt_tc_level(tc, lk_level_mk_imax(
      __lk_rt, st->pool, us.get(i), r_lvl.raw())));
    r_lvl = std::move(nxt);
  }
  return adopt_tc_expr(tc, lk_expr_mk_sort(__lk_rt, r_lvl.steal()));
}

/* Upstream: src/kernel/type_checker.cpp:173-206 @ 6cb9bf8b09 (type_checker::infer_app)
   [DIV-EXN] [DIV-ALLOC] */
expected<expr, KernelErr> tc_infer_app(
    LkTypeChecker *tc, bexpr e, bool infer_only) {
  if (!infer_only) {
    TRY(expr ft0, tc_infer_type_core(tc, e.app_fn(), false));
    TRY(expr f_type, tc_ensure_pi_core_call(tc, ft0.ref(), e));
    bexpr arg = e.app_arg();
    TRY(expr a_type, tc_infer_type_core(tc, arg, false));
    bexpr d_type = f_type.binding_domain();
    bool eq = false;
    if (lk_tc_is_eager_reduce(arg.raw()) != 0u) {
      ScopedEagerReduce er(tc, 1u);
      TRY(bool eq_er, tc_is_def_eq_call(tc, a_type.ref(), d_type));
      eq = eq_er;
    } else {
      TRY(bool eq_norm, tc_is_def_eq_call(tc, a_type.ref(), d_type));
      eq = eq_norm;
    }
    if (!eq) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_APP_TYPE_MISMATCH, e.raw(), a_type.raw(), 0ULL));
    }
    return adopt_tc_expr(tc,
      lk_expr_instantiate1(__lk_rt, f_type.binding_body().raw(), arg.raw()));
  }
  ScopedU64Vec args;
  u64 f_raw = args.collect_app_args(e.raw());
  if (f_raw == 0ULL) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  TRY(expr f_type, tc_infer_type_core(tc, bexpr(f_raw), true));
  u64 j = 0ULL;
  u64 nargs = args.size();
  u64 i = 0ULL;
  while (i < nargs) {
    if (f_type.is_pi()) {
      f_type.reset_borrow(f_type.binding_body().raw());
    } else {
      TRY(expr inst, adopt_tc_expr(tc, lk_expr_instantiate_rev(
        __lk_rt, f_type.raw(), i - j, args.data() + j)));
      f_type = std::move(inst);
      TRY(expr pi, tc_ensure_pi_core_call(tc, f_type.ref(), e));
      f_type = std::move(pi);
      f_type.reset_borrow(f_type.binding_body().raw());
      j = i;
    }
    i = i + 1ULL;
  }
  return adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, f_type.raw(), nargs - j, args.data() + j));
}

} // namespace lean
"

private meta def lkTcInferCppSrc2 : String := "
namespace lean {

/* Upstream: src/kernel/type_checker.cpp:208-230 @ 6cb9bf8b09 (type_checker::infer_let)
   [DIV-EXN] [DIV-ALLOC] */
expected<expr, KernelErr> tc_infer_let(
    LkTypeChecker *tc, bexpr e0, bool infer_only) {
  LkTcState *st = tc->st;
  ScopedLctxCtx save_lctx(&tc->lctx);
  ScopedObjVec fvars;
  bexpr e = e0;
  while (e.is_let()) {
    TRY(expr ty, adopt_tc_expr(tc, lk_expr_instantiate_rev(
      __lk_rt, e.let_type().raw(), fvars.size(), fvars.data())));
    TRY(expr val, adopt_tc_expr(tc, lk_expr_instantiate_rev(
      __lk_rt, e.let_value().raw(), fvars.size(), fvars.data())));
    if (!infer_only) {
      TRY(expr tt, tc_infer_type_core(tc, ty.ref(), false));
      TRY(expr ts, tc_ensure_sort_core_call(tc, tt.ref(), ty.ref()));
      (void)ts;
      TRY(expr vt, tc_infer_type_core(tc, val.ref(), false));
      TRY(bool eq, tc_is_def_eq_call(tc, vt.ref(), ty.ref()));
      if (!eq) {
        return expected<expr, KernelErr>::err(tc_fail(
          tc, LK_ERR_LET_TYPE_MISMATCH, vt.raw(), ty.raw(), e.let_name().raw()));
      }
    }
    TRY(expr fv, adopt_tc_expr(tc, lk_lctx_mk_ldecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, e.let_name().raw(), ty.raw(), val.raw())));
    u32 ok_fv = fvars.push_expr(std::move(fv));
    if (ok_fv == 0u) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    e = e.let_body();
  }
  TRY(expr body, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, e.raw(), fvars.size(), fvars.data())));
  TRY(expr r0, tc_infer_type_core(tc, body.ref(), infer_only));
  TRY(expr r1, adopt_tc_expr(tc, lk_expr_cheap_beta_reduce(__lk_rt, r0.raw())));
  return tc_lctx_mk_pi_call(tc, fvars.size(), fvars.data(), r1.ref(), 1u);
}

/* Upstream: src/kernel/type_checker.cpp:240-283 @ 6cb9bf8b09 (type_checker::infer_proj)
   [DIV-EXN] [DIV-ALLOC] */
expected<expr, KernelErr> tc_infer_proj(
    LkTypeChecker *tc, bexpr e, bool infer_only) {
  BiPool *pool = tc->st->pool;
  bname sname = e.proj_sname();
  u64 idx_nat = e.proj_idx_raw();
  bexpr pe = e.proj_expr();
  TRY(expr ty0, tc_infer_type_core(tc, pe, infer_only));
  TRY(expr type, tc_whnf_call(tc, ty0.ref()));
  u64 idx = lk_tc_to_proj_idx(idx_nat);
  if (idx == 0xFFFFFFFFFFFFFFFFULL) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  ScopedU64Vec args;
  u64 ind_raw = args.collect_app_args(type.raw());
  if (ind_raw == 0ULL) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr ind(ind_raw);
  if (!ind.is_const()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  bname ind_name = ind.const_name();
  if (!ind_name.eq(pool, sname)) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  bcinfo i_info = tc_find_cinfo(tc, ind_name);
  if (i_info.is_null()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, e.raw(), 0ULL, ind_name.raw()));
  }
  if (!i_info.is_induct()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  binduct_val i_val = i_info.to_induct_val();
  if (!i_val.has_projections()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  u64 np_raw = i_val.nparams();
  if ((np_raw & LK_SCALAR_MASK) == 0ULL) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  u64 nparams = np_raw >> 1ULL;
  if (args.size() != nparams) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  blist ctors = i_val.ctors();
  if (!ctors.is_cons()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  bname ctor_nm(ctors.head_raw());
  bcinfo c_info = tc_find_cinfo(tc, ctor_nm);
  if (c_info.is_null()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, e.raw(), 0ULL, ctor_nm.raw()));
  }
  /* P1-03: upstream `instantiate_type_lparams` rejects lparam arity mismatch (tc.cpp:262). */
  if (c_info.lparams().length() != ind.const_levels().length()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  TRY(expr r, adopt_tc_expr(tc, lk_expr_instantiate_lparams(
    __lk_rt, pool, c_info.type().raw(), c_info.lparams().raw(), ind.const_levels().raw())));
  u64 i = 0ULL;
  while (i < nparams) {
    TRY(expr wr, tc_whnf_call(tc, r.ref()));
    r = std::move(wr);
    if (!r.is_pi()) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
    }
    TRY(expr nxt, adopt_tc_expr(tc,
      lk_expr_instantiate1(__lk_rt, r.binding_body().raw(), args.get(i))));
    r = std::move(nxt);
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < idx) {
    TRY(expr wr, tc_whnf_call(tc, r.ref()));
    r = std::move(wr);
    if (!r.is_pi()) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
    }
    bexpr body = r.binding_body();
    if (body.has_loose_bvars()) {
      TRY(expr pr, adopt_tc_expr(tc,
        lk_expr_mk_proj(__lk_rt, sname.inc_raw(), lk_box(i), pe.inc_raw())));
      TRY(expr nxt, adopt_tc_expr(tc,
        lk_expr_instantiate1(__lk_rt, body.raw(), pr.raw())));
      r = std::move(nxt);
    } else {
      r.reset_borrow(body.raw());
    }
    i = i + 1ULL;
  }
  TRY(expr wr, tc_whnf_call(tc, r.ref()));
  r = std::move(wr);
  if (!r.is_pi()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_INVALID_PROJ, e.raw(), 0ULL, sname.raw()));
  }
  return expected<expr, KernelErr>::ok(r.binding_domain().to_owned());
}

/* Upstream: src/kernel/type_checker.cpp:316-348 @ 6cb9bf8b09 (type_checker::infer_type_core)
   [DIV-EXN] [DIV-FUEL] [DIV-NOTRACE] */
expected<expr, KernelErr> tc_infer_type_core(
    LkTypeChecker *tc, bexpr e, bool infer_only) {
  if (e.has_loose_bvars()) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, 0ULL));
  }
  ScopedRecDepth guard(tc);
  TRY_VOID(tc_expect_guard(tc, guard.ok()));
  lk_tc_sync_env(tc);
  LkTcState *st = tc->st;
  BiPool *pool = st->pool;
  LkExprMap *cache = infer_only ? &st->infer_type_inf : &st->infer_type_chk;
  u64 hit = lk_expr_map_find(__lk_rt, pool, cache, e.raw());
  if (hit == LK_EMAP_OOM) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  if (hit != 0ULL) {
    return expected<expr, KernelErr>::ok(expr::borrow(hit));
  }
  expr r;
  u32 tag = e.kind();
  if (tag == LK_EXPR_LIT) {
    TRY(expr t, tc_infer_lit(tc, e));
    r = std::move(t);
  } else if (tag == LK_EXPR_MDATA) {
    TRY(expr t, tc_infer_type_core(tc, e.mdata_expr(), infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_PROJ) {
    TRY(expr t, tc_infer_proj(tc, e, infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_FVAR) {
    TRY(expr t, tc_infer_fvar(tc, e));
    r = std::move(t);
  } else if (tag == LK_EXPR_MVAR || tag == LK_EXPR_BVAR) {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, 0ULL));
  } else if (tag == LK_EXPR_SORT) {
    blevel u = e.sort_level();
    if (!infer_only && lk_tc_check_level(tc, u.raw()) == 0u) {
      KernelErr code = (tc->diag.err != LK_ERR_OK)
        ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
      return expected<expr, KernelErr>::err(code);
    }
    TRY(level su, adopt_tc_level(tc, lk_level_mk_succ(__lk_rt, u.inc_raw())));
    TRY(expr t, adopt_tc_expr(tc, lk_expr_mk_sort(__lk_rt, su.steal())));
    r = std::move(t);
  } else if (tag == LK_EXPR_CONST) {
    TRY(expr t, tc_infer_constant(tc, e, infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_LAM) {
    TRY(expr t, tc_infer_lambda(tc, e, infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_FORALLE) {
    TRY(expr t, tc_infer_pi(tc, e, infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_APP) {
    TRY(expr t, tc_infer_app(tc, e, infer_only));
    r = std::move(t);
  } else if (tag == LK_EXPR_LETE) {
    TRY(expr t, tc_infer_let(tc, e, infer_only));
    r = std::move(t);
  } else {
    return expected<expr, KernelErr>::err(
      tc_fail(tc, LK_ERR_OTHER, e.raw(), 0ULL, 0ULL));
  }
  u32 ins = lk_expr_map_insert(__lk_rt, pool, cache, e.raw(), r.raw());
  if (ins == 2u) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<expr, KernelErr>::ok(std::move(r));
}

/* Upstream: src/kernel/type_checker.cpp:350-352 @ 6cb9bf8b09 (type_checker::infer_type)
   [DIV-EXN] */
expected<expr, KernelErr> tc_infer(LkTypeChecker *tc, bexpr e) {
  return tc_infer_type_core(tc, e, true);
}

/* Upstream: src/kernel/type_checker.cpp:354-362 @ 6cb9bf8b09
   (type_checker::check / check_ignore_undefined_universes) [DIV-EXN] */
expected<expr, KernelErr> tc_check(LkTypeChecker *tc, bexpr e, u64 lparams) {
  ScopedLparams slp(tc, lparams);
  return tc_infer_type_core(tc, e, false);
}

} // namespace lean

/* ---- Pinned `extern \"C\"` C-ABI Entrypoint Adapters (11 fns, <=15 LOC each) ---- */

extern \"C\" u64 lk_tc_infer_fvar(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_infer_fvar(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_lit(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_infer_lit(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_constant(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_constant(tc, lean::bexpr(e), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_lambda(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_lambda(tc, lean::bexpr(e0), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_pi(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_pi(tc, lean::bexpr(e0), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_app(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_app(tc, lean::bexpr(e), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_let(LkTypeChecker *tc, u64 e0, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_let(tc, lean::bexpr(e0), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_proj(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_proj(tc, lean::bexpr(e), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer_type_core(LkTypeChecker *tc, u64 e, u32 infer_only) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_infer_type_core(tc, lean::bexpr(e), infer_only != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_infer(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_infer(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_check(LkTypeChecker *tc, u64 e, u64 lparams) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_check(tc, lean::bexpr(e), lparams);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}
"

public section

run_cmd elabLkC0pp1 `lkTcInferSrc (lkTcInferCppSrc1 ++ lkTcInferCppSrc2) (cyclic := true)

/-- All `22` `c0++1` type inference & checking functions (`11` upstream `namespace lean` + `11`
thin `extern "C"` C-ABI adapters). -/
@[expose] def lkTcInfer_fns : List Fn :=
  lkTcInferSrc_fns

end

#guard lkTcInfer_fns.length == 22
#guard lkTcInfer_fns.all Fn.noStackAlloc
#guard lkTcInfer_fns.all (fun f => f.as.length <= 6)
#guard lkTcInfer_fns.all (fun f => f.checkCallsOk f.callees [])

public section

theorem lkTcInfer_fns_wf : ∀ f ∈ lkTcInfer_fns, f.Wf :=
  lkTcInferSrc_fns_wf

end

private theorem lkTcInfer_std3_bundle : True := by
  let _ := @lkTcInfer_fns_wf
  trivial

#assert_std3 lkTcInfer_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
