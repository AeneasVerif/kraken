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
# Cyclic `c0++1` Definitional Equality (`TypeChecker/DefEq`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`) 1:1 `c0++1` port of
Lean `4.38.0` (`6cb9bf8b09`) `type_checker::{is_def_eq_binding, quick_is_def_eq, is_def_eq_args,
eta_expand_iota_reduce_recursor, try_eta_expansion_core, try_eta_struct_core, is_def_eq_app,
is_def_eq_proof_irrel, try_unfold_proj_app, lazy_delta_reduction_step, is_def_eq_offset,
lazy_delta_reduction, lazy_delta_proj_reduction, try_string_lit_expansion_core, is_unit_like,
is_def_eq_unit_like, is_def_eq_core, is_def_eq}` (`src/kernel/type_checker.cpp:751-1300`):
- Compiled via `elabLkC0pp1 (cyclic := true)` with `#include "lk_tc_c0pp1.hpp"`, 8-byte borrowed
  views (`bexpr`/`bname`/`blevel`/`bcinfo`/`binduct_val`/`bctor_val`/`brec_val`/`blist`), 8-byte
  owned RAII handles (`expr`), `expected<..., KernelErr>` + `TRY`/`TRY_VOID`, `.sroa` guards
  (`ExprPair`, `DeltaRes`, `ScopedLctxCtx`, `ScopedObjVec`, `ScopedU64Vec`, `ScopedRecDepth`),
  `Fn.noStackAlloc = true`, and `<= 6` param slots on every function.
- Preserves `WT16` **P0-B7** (`eta_expand_iota_reduce_recursor`) and **P0-B8** (`has_eta` in
  `try_eta_struct_core` & `is_unit_like`).
- Closes **P1-7** via 3-valued `lean::tc_has_eta(tc, name)` (`expected<bool, KernelErr>`) in
  `try_eta_struct_core`, `is_unit_like`, and `eta_expand_iota_reduce_recursor`, propagating
  `LK_ERR_UNKNOWN_CONSTANT` on missing constants (matching upstream `env.get`).
- Closes **P1-8** by deleting heap-allocated `ScopedExprPair` / `lk_tc_expr_pair_free`
  (`c0_mheap_malloc(16)`) and replacing it with zero-heap, zero-`stackalloc` `.sroa`
  `lean::ExprPair` + `lean::DeltaRes` across `lazy_delta_reduction_step`,
  `lazy_delta_reduction`, `lazy_delta_proj_reduction`, and `is_def_eq_core`.
- Collapses all artificial split helpers (`is_def_eq_binding_finish`, `eta_struct_cmp_fields`,
  `lazy_delta_same_head`, `unit_like_{peel,check_ctor}`, `is_def_eq_core_{pre,fallbacks,post}`,
  `expr_pair_free`) back into their exact 1:1 upstream `namespace lean` functions (`18` upstream
  functions + `18` thin pinned `extern "C"` adapters = `36` fns).
- Keeps `lk_tc_unfold_definition` as an `extern "C"` call (via `lean::tc_unfold_whnf_core`),
  preserving the Layer 2 <-> Layer 3 hook boundary.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq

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
    throwError "TypeChecker.DefEq leaked forbidden imports: {bad.toList}"

private meta def lkTcDefEqCppSrc1 : String := "
#include \"lk_tc_c0pp1.hpp\"

extern \"C\" {
  u32 lk_lctx_validate_fvars(LkLocalCtx *lctx, u64 num, u64 *fvars);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
}

namespace lean {

/* ---- 0. Zero-Heap `.sroa` Pair-Result & Trivial Peer-TU Bridge Helpers ---- */

/* 24B (4-reg) `.sroa` return bundle for `lazy_delta_reduction{,_step}` (closes P1-8:
   0 `c0_mheap_malloc`, 0 `stackalloc`, automatic `~ExprPair()` unwinding). */
class DeltaRes {
private:
  ExprPair  m_pair;
  u32       m_status;
  KernelErr m_err;
public:
  inline DeltaRes(u64 a_owned, u64 b_owned, u32 status, KernelErr err)
    : m_pair(a_owned, b_owned), m_status(status), m_err(err) {}
  DeltaRes(const DeltaRes &) = delete;
  DeltaRes & operator=(const DeltaRes &) = delete;
  inline DeltaRes(DeltaRes && o)
    : m_pair(std::move(o.m_pair)), m_status(o.m_status), m_err(o.m_err) {}
  static inline DeltaRes ok(ExprPair p, u32 status) {
    expr a = p.take_first();
    expr b = p.take_second();
    return DeltaRes(a.steal(), b.steal(), status, KERR_OK);
  }
  static inline DeltaRes fail(ExprPair p, u32 err_status, KernelErr err) {
    expr a = p.take_first();
    expr b = p.take_second();
    return DeltaRes(a.steal(), b.steal(), err_status, err);
  }
  inline ExprPair take_pair(void) {
    expr a = m_pair.take_first();
    expr b = m_pair.take_second();
    return ExprPair::adopt_raw(a.steal(), b.steal());
  }
  inline u32 status(void) const { return m_status; }
  inline KernelErr err_code(void) const { return m_err; }
  inline bool has_err(void) const { return m_err != KERR_OK; }
};

static_assert(sizeof(DeltaRes) == 24ULL, \"DeltaRes must be 24B .sroa\");

static inline expected<expr, KernelErr> tc_whnf_call(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_whnf(tc, e.raw()));
}

static inline expected<expr, KernelErr> tc_whnf_core_call(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  return adopt_tc_res(tc, lk_tc_whnf_core(
    tc, e.raw(), cheap_rec ? 1u : 0u, cheap_proj ? 1u : 0u));
}

static inline expected<expr, KernelErr> tc_infer_call(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_infer(tc, e.raw()));
}

static inline expected<bool, KernelErr> tc_is_prop_call(LkTypeChecker *tc, bexpr e) {
  u32 p = lk_tc_is_prop(tc, e.raw());
  if (p == LK_TC_ERR) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
    return expected<bool, KernelErr>::err(code);
  }
  return expected<bool, KernelErr>::ok(p == LK_TC_TRUE);
}

static inline expected<optional<expr>, KernelErr> tc_reduce_nat_call(
    LkTypeChecker *tc, bexpr e) {
  return adopt_tc_opt_res(tc, lk_tc_reduce_nat(tc, e.raw()));
}

static inline expected<optional<expr>, KernelErr> tc_reduce_proj_core_call(
    LkTypeChecker *tc, bexpr c, bname sname, u64 idx) {
  return adopt_tc_opt_res(tc, lk_tc_reduce_proj_core(tc, c.raw(), sname.raw(), idx));
}

static inline expected<optional<expr>, KernelErr> tc_inductive_reduce_rec_call(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  return adopt_tc_opt_res(tc, lk_tc_inductive_reduce_rec(
    tc, e.raw(), cheap_rec ? 1u : 0u, cheap_proj ? 1u : 0u));
}

static inline expected<optional<expr>, KernelErr> tc_is_nat_succ_call(
    LkTypeChecker *tc, bexpr e) {
  return adopt_tc_opt_res(tc, lk_tc_is_nat_succ(tc, e.raw()));
}

static inline expected<bool, KernelErr> tc_level_list_equiv_call(
    LkTypeChecker *tc, blist ls1, blist ls2) {
  u32 r = lk_tc_level_list_equiv(tc, ls1.raw(), ls2.raw());
  if (r == LK_TC_ERR) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_OOM);
    return expected<bool, KernelErr>::err(code);
  }
  return expected<bool, KernelErr>::ok(r == LK_TC_TRUE);
}

static inline expected<bool, KernelErr> tc_expr_eqv_call(
    LkTypeChecker *tc, bexpr a, bexpr b) {
  if (a.is_eqp(b)) {
    return expected<bool, KernelErr>::ok(true);
  }
  u32 eqv = lk_expr_eqv(__lk_rt, tc->st->pool, a.raw(), b.raw());
  if (eqv == LK_RES_OOM) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<bool, KernelErr>::ok(eqv != 0u);
}

static inline expected<bool, KernelErr> tc_pset_contains_call(
    LkTypeChecker *tc, LkExprPairSet *ps, bexpr a, bexpr b) {
  u32 r = lk_expr_pset_contains(__lk_rt, tc->st->pool, ps, a.raw(), b.raw());
  if (r == LK_RES_OOM) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<bool, KernelErr>::ok(r != 0u);
}

static inline expected<void, KernelErr> tc_pset_insert_call(
    LkTypeChecker *tc, LkExprPairSet *ps, bexpr a, bexpr b) {
  u32 r = lk_expr_pset_insert(__lk_rt, tc->st->pool, ps, a.raw(), b.raw());
  if (r == LK_RES_OOM) {
    return expected<void, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<void, KernelErr>::ok();
}

static inline expected<expr, KernelErr> tc_lctx_mk_lambda_call(
    LkTypeChecker *tc, u64 num, u64 *fvars, bexpr body) {
  u64 lam = lk_lctx_mk_lambda(__lk_rt, &tc->lctx, num, fvars, body.raw(), 0u);
  if (lam == 0ULL) {
    if (lk_lctx_validate_fvars(&tc->lctx, num, fvars) == 0u) {
      return expected<expr, KernelErr>::err(
        tc_fail(tc, LK_ERR_OTHER, body.raw(), 0ULL, 0ULL));
    }
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<expr, KernelErr>::ok(expr::adopt(lam));
}

/* Forward declarations for mutually recursive `DefEq` engine. */
expected<bool, KernelErr> tc_is_def_eq_core(LkTypeChecker *tc, bexpr t, bexpr s);
expected<bool, KernelErr> tc_is_def_eq(LkTypeChecker *tc, bexpr t, bexpr s);

/* Upstream: src/kernel/type_checker.cpp:751-778 @ 6cb9bf8b09 (type_checker::is_def_eq_binding)
   [DIV-EXN] [DIV-ALLOC] */
expected<bool, KernelErr> tc_is_def_eq_binding(LkTypeChecker *tc, bexpr t0, bexpr s0) {
  LkTcState *st = tc->st;
  ScopedLctxCtx save_lctx(&tc->lctx);
  ScopedObjVec subst;
  u32 k = t0.kind();
  bexpr t = t0;
  bexpr s = s0;
  bool first = true;
  while (first || (t.kind() == k && s.kind() == k)) {
    first = false;
    bexpr td = t.binding_domain();
    bexpr sd = s.binding_domain();
    expr var_s_type;
    bool has_vst = false;
    TRY(bool same_d, tc_expr_eqv_call(tc, td, sd));
    if (!same_d) {
      TRY(expr vst, adopt_tc_expr(tc, lk_expr_instantiate_rev(
        __lk_rt, sd.raw(), subst.size(), subst.data())));
      var_s_type = std::move(vst);
      has_vst = true;
      TRY(expr vtt, adopt_tc_expr(tc, lk_expr_instantiate_rev(
        __lk_rt, td.raw(), subst.size(), subst.data())));
      TRY(bool eq, tc_is_def_eq(tc, vtt.ref(), var_s_type.ref()));
      if (!eq) {
        return expected<bool, KernelErr>::ok(false);
      }
    }
    bexpr tb = t.binding_body();
    bexpr sb = s.binding_body();
    if (tb.has_loose_bvars() || sb.has_loose_bvars()) {
      if (!has_vst) {
        TRY(expr vst, adopt_tc_expr(tc, lk_expr_instantiate_rev(
          __lk_rt, sd.raw(), subst.size(), subst.data())));
        var_s_type = std::move(vst);
      }
      TRY(expr fv, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
        __lk_rt, &tc->lctx, &st->ngen, s.binding_name().raw(),
        var_s_type.raw(), s.binder_info())));
      u32 ok_fv = subst.push_expr(std::move(fv));
      if (ok_fv == 0u) {
        return expected<bool, KernelErr>::err(tc_fail_oom(tc));
      }
    } else {
      TRY(expr dc, adopt_tc_expr(tc, lk_tc_mk_dont_care(__lk_rt)));
      u32 ok_dc = subst.push_expr(std::move(dc));
      if (ok_dc == 0u) {
        return expected<bool, KernelErr>::err(tc_fail_oom(tc));
      }
    }
    t = tb;
    s = sb;
  }
  TRY(expr ti, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, t.raw(), subst.size(), subst.data())));
  TRY(expr si, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, s.raw(), subst.size(), subst.data())));
  return tc_is_def_eq(tc, ti.ref(), si.ref());
}

/* Upstream: src/kernel/type_checker.cpp:801-825 @ 6cb9bf8b09 (type_checker::quick_is_def_eq)
   [DIV-EXN] */
expected<u32, KernelErr> tc_quick_is_def_eq(LkTypeChecker *tc, bexpr t, bexpr s) {
  TRY(bool eqv, tc_expr_eqv_call(tc, t, s));
  if (eqv) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_TRUE);
  }
  TRY(bool succ, tc_pset_contains_call(tc, &tc->st->defeq_success, t, s));
  if (succ) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_TRUE);
  }
  u32 tk = t.kind();
  if (tk == s.kind()) {
    if (tk == LK_EXPR_LAM || tk == LK_EXPR_FORALLE) {
      TRY(bool r, tc_is_def_eq_binding(tc, t, s));
      return expected<u32, KernelErr>::ok(r ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
    }
    if (tk == LK_EXPR_SORT) {
      u32 r = lk_level_is_equivalent(
        __lk_rt, tc->st->pool, t.sort_level().raw(), s.sort_level().raw());
      if (r == LK_RES_OOM) {
        return expected<u32, KernelErr>::err(tc_fail_oom(tc));
      }
      return expected<u32, KernelErr>::ok((r != 0u) ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
    }
    if (tk == LK_EXPR_MDATA) {
      TRY(bool r, tc_is_def_eq(tc, t.mdata_expr(), s.mdata_expr()));
      return expected<u32, KernelErr>::ok(r ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
    }
    if (tk == LK_EXPR_LIT) {
      u32 leq = lk_lit_eq(tc->st->pool, t.lit_val().raw(), s.lit_val().raw());
      return expected<u32, KernelErr>::ok((leq != 0u) ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
    }
  }
  return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
}

/* Upstream: src/kernel/type_checker.cpp:829-837 @ 6cb9bf8b09 (type_checker::is_def_eq_args)
   [DIV-EXN] */
expected<bool, KernelErr> tc_is_def_eq_args(LkTypeChecker *tc, bexpr t0, bexpr s0) {
  bexpr t = t0;
  bexpr s = s0;
  while (t.is_app() && s.is_app()) {
    TRY(bool eq, tc_is_def_eq(tc, t.app_arg(), s.app_arg()));
    if (!eq) {
      return expected<bool, KernelErr>::ok(false);
    }
    t = t.app_fn();
    s = s.app_fn();
  }
  return expected<bool, KernelErr>::ok(!t.is_app() && !s.is_app());
}

/* Upstream: src/kernel/type_checker.cpp:842-868 @ 6cb9bf8b09
   (type_checker::eta_expand_iota_reduce_recursor) [DIV-EXN] [DIV-ALLOC] */
expected<optional<expr>, KernelErr> tc_eta_expand_iota_reduce_recursor(
    LkTypeChecker *tc, bexpr s) {
  LkTcState *st = tc->st;
  ScopedU64Vec s_args;
  u64 s_fn_raw = s_args.collect_app_args(s.raw());
  if (s_fn_raw == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr s_fn(s_fn_raw);
  if (!s_fn.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bname s_fn_name = s_fn.const_name();
  bcinfo s_info = tc_find_cinfo(tc, s_fn_name);
  if (s_info.is_null()) {
    return expected<optional<expr>, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, s.raw(), 0ULL, s_fn_name.raw()));
  }
  if (!s_info.is_rec()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  brec_val rec_val = s_info.to_rec_val();
  u64 major_idx = rec_val.major_idx();
  if (s_args.size() > major_idx || major_idx == 0xFFFFFFFFFFFFFFFFULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  if (!rec_val.is_k()) {
    TRY(bool has_e, tc_has_eta(tc, rec_val.major_induct()));
    if (!has_e) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
  }
  u64 n_exps = (major_idx - s_args.size()) + 1ULL;
  TRY(expr s_ty0, tc_infer_call(tc, s));
  TRY(expr s_type, tc_whnf_call(tc, s_ty0.ref()));
  ScopedLctxCtx save_lctx(&tc->lctx);
  ScopedObjVec fvars;
  u64 i = 0ULL;
  while (i < n_exps) {
    if (!s_type.is_pi()) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    TRY(expr fv, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, s_type.binding_name().raw(),
      s_type.binding_domain().raw(), s_type.binder_info())));
    u32 ok_fv = fvars.push_expr(std::move(fv));
    if (ok_fv == 0u) {
      return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
    }
    TRY(expr inst, adopt_tc_expr(tc, lk_expr_instantiate1(
      __lk_rt, s_type.binding_body().raw(), fvars.get(fvars.size() - 1ULL))));
    TRY(expr nxt, tc_whnf_call(tc, inst.ref()));
    s_type = std::move(nxt);
    i = i + 1ULL;
  }
  TRY(expr app_s, adopt_tc_expr(tc, lk_tc_mk_app_slice(
    __lk_rt, s.inc_raw(), fvars.data(), 0ULL, fvars.size())));
  TRY(optional<expr> opt_r, tc_inductive_reduce_rec_call(tc, app_s.ref(), false, false));
  if (opt_r.has_value()) {
    expr r = std::move(opt_r).value_unchecked();
    TRY(expr lam, tc_lctx_mk_lambda_call(tc, fvars.size(), fvars.data(), r.ref()));
    return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(lam)));
  }
  return expected<optional<expr>, KernelErr>::ok(std::nullopt);
}

/* Upstream: src/kernel/type_checker.cpp:871-881 @ 6cb9bf8b09
   (type_checker::try_eta_expansion_core) [DIV-EXN] */
expected<bool, KernelErr> tc_try_eta_expansion_core(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  if (t.is_lambda() && !s.is_lambda()) {
    TRY(expr st0, tc_infer_call(tc, s));
    TRY(expr s_type, tc_whnf_call(tc, st0.ref()));
    if (!s_type.is_pi()) {
      return expected<bool, KernelErr>::ok(false);
    }
    TRY(expr b0, adopt_tc_expr(tc, lk_expr_mk_bvar(__lk_rt, lk_box(0ULL))));
    TRY(expr app_sb, adopt_tc_expr(tc, lk_expr_mk_app(__lk_rt, s.inc_raw(), b0.steal())));
    TRY(expr new_s, adopt_tc_expr(tc, lk_expr_mk_lam(
      __lk_rt, s_type.binding_name().inc_raw(), s_type.binding_domain().inc_raw(),
      app_sb.steal(), s_type.binder_info())));
    return tc_is_def_eq(tc, t, new_s.ref());
  }
  TRY(optional<expr> opt_ns, tc_eta_expand_iota_reduce_recursor(tc, s));
  if (opt_ns.has_value()) {
    expr new_s = std::move(opt_ns).value_unchecked();
    return tc_is_def_eq(tc, t, new_s.ref());
  }
  return expected<bool, KernelErr>::ok(false);
}

} // namespace lean
"

private meta def lkTcDefEqCppSrc2 : String := "
namespace lean {

/* Upstream: src/kernel/type_checker.cpp:884-919 @ 6cb9bf8b09
   (type_checker::try_eta_struct_core) [DIV-EXN] [DIV-ALLOC] */
expected<bool, KernelErr> tc_try_eta_struct_core(
    LkTypeChecker *tc, bexpr t0, bexpr s0) {
  bexpr sf = s0.get_app_fn();
  if (!sf.is_const()) {
    return expected<bool, KernelErr>::ok(false);
  }
  LkTcState *st = tc->st;
  bname sf_nm = sf.const_name();
  bcinfo sf_info = tc_find_cinfo(tc, sf_nm);
  if (sf_info.is_null()) {
    return expected<bool, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, s0.raw(), 0ULL, sf_nm.raw()));
  }
  if (!sf_info.is_ctor()) {
    return expected<bool, KernelErr>::ok(false);
  }
  bctor_val sf_val = sf_info.to_ctor_val();
  bname induct_nm = sf_val.induct();
  TRY(bool has_e, tc_has_eta(tc, induct_nm));
  if (!has_e) {
    return expected<bool, KernelErr>::ok(false);
  }
  TRY(expr t_type, tc_infer_call(tc, t0));
  TRY(expr s_type, tc_infer_call(tc, s0));
  TRY(bool tyeq, tc_is_def_eq(tc, t_type.ref(), s_type.ref()));
  if (!tyeq) {
    return expected<bool, KernelErr>::ok(false);
  }
  ScopedLctxCtx save_lctx(&tc->lctx);
  u64 nparams = sf_val.nparams_u64();
  u64 nfields = sf_val.nfields_u64();
  u64 num_ctor_args = nparams + nfields;
  expr own_t = t0.to_owned();
  expr own_s = s0.to_owned();
  if (own_s.get_app_num_args() < num_ctor_args) {
    ScopedObjVec fvars;
    while (s_type.is_pi()) {
      TRY(expr x, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
        __lk_rt, &tc->lctx, &st->ngen, s_type.binding_name().raw(),
        s_type.binding_domain().raw(), s_type.binder_info())));
      u32 ok_x = fvars.push_expr(std::move(x));
      if (ok_x == 0u) {
        return expected<bool, KernelErr>::err(tc_fail_oom(tc));
      }
      TRY(expr nxt, adopt_tc_expr(tc, lk_expr_instantiate1(
        __lk_rt, s_type.binding_body().raw(), fvars.get(fvars.size() - 1ULL))));
      s_type = std::move(nxt);
    }
    TRY(expr nt, adopt_tc_expr(tc, lk_tc_mk_app_slice(
      __lk_rt, own_t.steal(), fvars.data(), 0ULL, fvars.size())));
    own_t = std::move(nt);
    TRY(expr ns, adopt_tc_expr(tc, lk_tc_mk_app_slice(
      __lk_rt, own_s.steal(), fvars.data(), 0ULL, fvars.size())));
    own_s = std::move(ns);
  }
  ScopedU64Vec s_args;
  u64 s_hd = s_args.collect_app_args(own_s.raw());
  if (s_hd == 0ULL) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  u64 i = nparams;
  while (i < s_args.size()) {
    TRY(expr pr, adopt_tc_expr(tc, lk_expr_mk_proj(
      __lk_rt, induct_nm.inc_raw(), lk_box(i - nparams), own_t.inc_raw())));
    TRY(bool eq, tc_is_def_eq(tc, pr.ref(), s_args.get_expr(i)));
    if (!eq) {
      return expected<bool, KernelErr>::ok(false);
    }
    i = i + 1ULL;
  }
  return expected<bool, KernelErr>::ok(true);
}

/* Upstream: src/kernel/type_checker.cpp:925-942 @ 6cb9bf8b09 (type_checker::is_def_eq_app)
   [DIV-EXN] [DIV-ALLOC] */
expected<bool, KernelErr> tc_is_def_eq_app(LkTypeChecker *tc, bexpr t, bexpr s) {
  if (!t.is_app() || !s.is_app()) {
    return expected<bool, KernelErr>::ok(false);
  }
  ScopedU64Vec t_args;
  ScopedU64Vec s_args;
  u64 t_fn = t_args.collect_app_args(t.raw());
  if (t_fn == 0ULL) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  u64 s_fn = s_args.collect_app_args(s.raw());
  if (s_fn == 0ULL) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  TRY(bool feq, tc_is_def_eq(tc, bexpr(t_fn), bexpr(s_fn)));
  if (!feq) {
    return expected<bool, KernelErr>::ok(false);
  }
  if (t_args.size() != s_args.size()) {
    return expected<bool, KernelErr>::ok(false);
  }
  u64 i = 0ULL;
  while (i < t_args.size()) {
    TRY(bool aeq, tc_is_def_eq(tc, t_args.get_expr(i), s_args.get_expr(i)));
    if (!aeq) {
      return expected<bool, KernelErr>::ok(false);
    }
    i = i + 1ULL;
  }
  return expected<bool, KernelErr>::ok(true);
}

/* Upstream: src/kernel/type_checker.cpp:946-953 @ 6cb9bf8b09
   (type_checker::is_def_eq_proof_irrel) [DIV-EXN] */
expected<u32, KernelErr> tc_is_def_eq_proof_irrel(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  TRY(expr t_type, tc_infer_call(tc, t));
  TRY(bool ip, tc_is_prop_call(tc, t_type.ref()));
  if (!ip) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
  }
  TRY(expr s_type, tc_infer_call(tc, s));
  TRY(bool eq, tc_is_def_eq(tc, t_type.ref(), s_type.ref()));
  return expected<u32, KernelErr>::ok(eq ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
}

/* Upstream: src/kernel/type_checker.cpp:997-1004 @ 6cb9bf8b09
   (type_checker::try_unfold_proj_app) [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_try_unfold_proj_app(
    LkTypeChecker *tc, bexpr e) {
  if (!e.get_app_fn().is_proj()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr e_new, tc_whnf_core_call(tc, e, false, false));
  TRY(bool same, tc_expr_eqv_call(tc, e_new.ref(), e));
  if (!same) {
    return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(e_new)));
  }
  return expected<optional<expr>, KernelErr>::ok(std::nullopt);
}

/* Upstream: src/kernel/type_checker.cpp:1013-1070 @ 6cb9bf8b09
   (type_checker::lazy_delta_reduction_step) [DIV-EXN] [DIV-ALLOC] */
DeltaRes tc_lazy_delta_reduction_step(LkTypeChecker *tc, ExprPair p) {
  LkTcState *st = tc->st;
  BiPool *pool = st->pool;
  bcinfo d_t(lk_tc_is_delta(tc, p.first_raw()));
  bcinfo d_s(lk_tc_is_delta(tc, p.second_raw()));
  if (d_t.is_null() && d_s.is_null()) {
    return DeltaRes::ok(std::move(p), LK_RED_UNKNOWN);
  }
  if (!d_t.is_null() && d_s.is_null()) {
    expected<optional<expr>, KernelErr> sn_res = tc_try_unfold_proj_app(tc, p.second());
    if (!sn_res.has_value()) {
      return DeltaRes::fail(std::move(p), LK_RED_ERR, sn_res.error_unchecked());
    }
    optional<expr> sn_opt = std::move(sn_res).value_unchecked();
    if (sn_opt.has_value()) {
      expr sn_new = std::move(sn_opt).value_unchecked();
      p.set_second(std::move(sn_new));
    } else {
      expected<expr, KernelErr> wt_res = tc_unfold_whnf_core(tc, p.first());
      if (!wt_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, wt_res.error_unchecked());
      }
      expr wt = std::move(wt_res).value_unchecked();
      p.set_first(std::move(wt));
    }
  } else if (d_t.is_null() && !d_s.is_null()) {
    expected<optional<expr>, KernelErr> tn_res = tc_try_unfold_proj_app(tc, p.first());
    if (!tn_res.has_value()) {
      return DeltaRes::fail(std::move(p), LK_RED_ERR, tn_res.error_unchecked());
    }
    optional<expr> tn_opt = std::move(tn_res).value_unchecked();
    if (tn_opt.has_value()) {
      expr tn_new = std::move(tn_opt).value_unchecked();
      p.set_first(std::move(tn_new));
    } else {
      expected<expr, KernelErr> ws_res = tc_unfold_whnf_core(tc, p.second());
      if (!ws_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, ws_res.error_unchecked());
      }
      expr ws = std::move(ws_res).value_unchecked();
      p.set_second(std::move(ws));
    }
  } else {
    u32 c = lk_rh_compare(d_t.hints().raw(), d_s.hints().raw());
    if (c == LK_ORD_LT) {
      expected<expr, KernelErr> wt_res = tc_unfold_whnf_core(tc, p.first());
      if (!wt_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, wt_res.error_unchecked());
      }
      expr wt = std::move(wt_res).value_unchecked();
      p.set_first(std::move(wt));
    } else if (c == LK_ORD_GT) {
      expected<expr, KernelErr> ws_res = tc_unfold_whnf_core(tc, p.second());
      if (!ws_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, ws_res.error_unchecked());
      }
      expr ws = std::move(ws_res).value_unchecked();
      p.set_second(std::move(ws));
    } else {
      bexpr t_n = p.first();
      bexpr s_n = p.second();
      bool same_decl = d_t.is_eqp(d_s) || d_t.name().eq(pool, d_s.name());
      if (t_n.is_app() && s_n.is_app() && same_decl &&
          lk_rh_is_regular(d_t.hints().raw()) != 0u) {
        expected<bool, KernelErr> f_res =
          tc_pset_contains_call(tc, &st->defeq_failure, t_n, s_n);
        if (!f_res.has_value()) {
          return DeltaRes::fail(std::move(p), LK_RED_ERR, f_res.error_unchecked());
        }
        if (!f_res.value_unchecked()) {
          bexpr ft = t_n.get_app_fn();
          bexpr fs = s_n.get_app_fn();
          expected<bool, KernelErr> l_res =
            tc_level_list_equiv_call(tc, ft.const_levels(), fs.const_levels());
          if (!l_res.has_value()) {
            return DeltaRes::fail(std::move(p), LK_RED_ERR, l_res.error_unchecked());
          }
          bool ok_args = false;
          if (l_res.value_unchecked()) {
            expected<bool, KernelErr> a_res = tc_is_def_eq_args(tc, t_n, s_n);
            if (!a_res.has_value()) {
              return DeltaRes::fail(std::move(p), LK_RED_ERR, a_res.error_unchecked());
            }
            ok_args = a_res.value_unchecked();
          }
          if (ok_args) {
            return DeltaRes::ok(std::move(p), LK_RED_EQUAL);
          }
          expected<void, KernelErr> ins_res =
            tc_pset_insert_call(tc, &st->defeq_failure, t_n, s_n);
          if (!ins_res.has_value()) {
            return DeltaRes::fail(std::move(p), LK_RED_ERR, ins_res.error_unchecked());
          }
        }
      }
      expected<expr, KernelErr> wt_res = tc_unfold_whnf_core(tc, p.first());
      if (!wt_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, wt_res.error_unchecked());
      }
      expr wt = std::move(wt_res).value_unchecked();
      p.set_first(std::move(wt));
      expected<expr, KernelErr> ws_res = tc_unfold_whnf_core(tc, p.second());
      if (!ws_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_RED_ERR, ws_res.error_unchecked());
      }
      expr ws = std::move(ws_res).value_unchecked();
      p.set_second(std::move(ws));
    }
  }
  expected<u32, KernelErr> q_res = tc_quick_is_def_eq(tc, p.first(), p.second());
  if (!q_res.has_value()) {
    return DeltaRes::fail(std::move(p), LK_RED_ERR, q_res.error_unchecked());
  }
  u32 q = q_res.value_unchecked();
  if (q == LK_LBOOL_TRUE) { return DeltaRes::ok(std::move(p), LK_RED_EQUAL); }
  if (q == LK_LBOOL_FALSE) { return DeltaRes::ok(std::move(p), LK_RED_DIFF); }
  return DeltaRes::ok(std::move(p), LK_RED_CONTINUE);
}

/* Upstream: src/kernel/type_checker.cpp:1090-1099 @ 6cb9bf8b09
   (type_checker::is_def_eq_offset) [DIV-EXN] */
expected<u32, KernelErr> tc_is_def_eq_offset(LkTypeChecker *tc, bexpr t, bexpr s) {
  if (lk_tc_is_nat_zero(t.raw()) != 0u && lk_tc_is_nat_zero(s.raw()) != 0u) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_TRUE);
  }
  TRY(optional<expr> pred_t, tc_is_nat_succ_call(tc, t));
  TRY(optional<expr> pred_s, tc_is_nat_succ_call(tc, s));
  if (pred_t.has_value() && pred_s.has_value()) {
    expr pt = std::move(pred_t).value_unchecked();
    expr ps = std::move(pred_s).value_unchecked();
    TRY(bool eq, tc_is_def_eq_core(tc, pt.ref(), ps.ref()));
    return expected<u32, KernelErr>::ok(eq ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
  }
  return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
}

/* Upstream: src/kernel/type_checker.cpp:1102-1122 @ 6cb9bf8b09
   (type_checker::lazy_delta_reduction) [DIV-EXN] [DIV-FUEL] [DIV-ALLOC] */
DeltaRes tc_lazy_delta_reduction(LkTypeChecker *tc, ExprPair p) {
  while (1) {
    if (tc->fuel == 0ULL) {
      return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, tc_fail_code(tc, LK_ERR_FUEL));
    }
    tc->fuel = tc->fuel - 1ULL;
    expected<u32, KernelErr> r_res = tc_is_def_eq_offset(tc, p.first(), p.second());
    if (!r_res.has_value()) {
      return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, r_res.error_unchecked());
    }
    u32 r_off = r_res.value_unchecked();
    if (r_off != LK_LBOOL_UNDEF) {
      return DeltaRes::ok(std::move(p), r_off);
    }
    if ((!p.first().has_fvar() && !p.second().has_fvar()) || tc->eager_reduce != 0u) {
      expected<optional<expr>, KernelErr> tv_res = tc_reduce_nat_call(tc, p.first());
      if (!tv_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, tv_res.error_unchecked());
      }
      optional<expr> tv_opt = std::move(tv_res).value_unchecked();
      if (tv_opt.has_value()) {
        expr tv = std::move(tv_opt).value_unchecked();
        expected<bool, KernelErr> eq_res = tc_is_def_eq_core(tc, tv.ref(), p.second());
        if (!eq_res.has_value()) {
          return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, eq_res.error_unchecked());
        }
        return DeltaRes::ok(
          std::move(p), eq_res.value_unchecked() ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
      }
      expected<optional<expr>, KernelErr> sv_res = tc_reduce_nat_call(tc, p.second());
      if (!sv_res.has_value()) {
        return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, sv_res.error_unchecked());
      }
      optional<expr> sv_opt = std::move(sv_res).value_unchecked();
      if (sv_opt.has_value()) {
        expr sv = std::move(sv_opt).value_unchecked();
        expected<bool, KernelErr> eq_res = tc_is_def_eq_core(tc, p.first(), sv.ref());
        if (!eq_res.has_value()) {
          return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, eq_res.error_unchecked());
        }
        return DeltaRes::ok(
          std::move(p), eq_res.value_unchecked() ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
      }
    }
    DeltaRes sr = tc_lazy_delta_reduction_step(tc, std::move(p));
    p = sr.take_pair();
    if (sr.has_err()) {
      return DeltaRes::fail(std::move(p), LK_LBOOL_ERR, sr.err_code());
    }
    u32 st_r = sr.status();
    if (st_r == LK_RED_UNKNOWN) { return DeltaRes::ok(std::move(p), LK_LBOOL_UNDEF); }
    if (st_r == LK_RED_EQUAL)   { return DeltaRes::ok(std::move(p), LK_LBOOL_TRUE); }
    if (st_r == LK_RED_DIFF)    { return DeltaRes::ok(std::move(p), LK_LBOOL_FALSE); }
  }
  return DeltaRes::ok(std::move(p), LK_LBOOL_UNDEF);
}

} // namespace lean
"

private meta def lkTcDefEqCppSrc3 : String := "
namespace lean {

/* Upstream: src/kernel/type_checker.cpp:1131-1148 @ 6cb9bf8b09
   (type_checker::lazy_delta_proj_reduction) [DIV-EXN] [DIV-FUEL] [DIV-ALLOC] */
expected<bool, KernelErr> tc_lazy_delta_proj_reduction(
    LkTypeChecker *tc, bexpr t_c0, bexpr s_c0, bname sname, u64 idx_nat) {
  ExprPair p = ExprPair::borrow(t_c0, s_c0);
  while (1) {
    if (tc->fuel == 0ULL) {
      return expected<bool, KernelErr>::err(tc_fail_code(tc, LK_ERR_FUEL));
    }
    tc->fuel = tc->fuel - 1ULL;
    DeltaRes sr = tc_lazy_delta_reduction_step(tc, std::move(p));
    p = sr.take_pair();
    if (sr.has_err()) {
      return expected<bool, KernelErr>::err(sr.err_code());
    }
    u32 st_r = sr.status();
    if (st_r == LK_RED_EQUAL) {
      return expected<bool, KernelErr>::ok(true);
    }
    if (st_r == LK_RED_UNKNOWN || st_r == LK_RED_DIFF) {
      u64 idx = lk_tc_to_proj_idx(idx_nat);
      if (idx != 0xFFFFFFFFFFFFFFFFULL) {
        TRY(optional<expr> opt_pt, tc_reduce_proj_core_call(tc, p.first(), sname, idx));
        if (opt_pt.has_value()) {
          expr pt = std::move(opt_pt).value_unchecked();
          TRY(optional<expr> opt_ps, tc_reduce_proj_core_call(tc, p.second(), sname, idx));
          if (opt_ps.has_value()) {
            expr ps = std::move(opt_ps).value_unchecked();
            return tc_is_def_eq_core(tc, pt.ref(), ps.ref());
          }
        }
      }
      return tc_is_def_eq_core(tc, p.first(), p.second());
    }
  }
  return expected<bool, KernelErr>::ok(false);
}

/* Upstream: src/kernel/type_checker.cpp:1153-1158 @ 6cb9bf8b09
   (type_checker::try_string_lit_expansion_core) [DIV-EXN] */
expected<u32, KernelErr> tc_try_string_lit_expansion_core(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  if (!t.is_lit() || t.lit_val().tag() != LK_LIT_STR) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
  }
  if (lk_is_str_oflist_app(s.raw()) == 0u) {
    return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
  }
  TRY(expr sc, adopt_tc_expr(tc, lk_str_lit_to_ctor(__lk_rt, t.raw())));
  TRY(expr wsc, tc_whnf_call(tc, sc.ref()));
  TRY(bool eq, tc_is_def_eq_core(tc, wsc.ref(), s));
  return expected<u32, KernelErr>::ok(eq ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
}

/* Upstream: src/kernel/type_checker.cpp:1167-1205 @ 6cb9bf8b09
   (type_checker::is_unit_like) [DIV-EXN] [DIV-FUEL] [DIV-ALLOC] */
expected<bool, KernelErr> tc_is_unit_like(LkTypeChecker *tc, bexpr t) {
  ScopedRecDepth guard(tc);
  TRY_VOID(tc_expect_guard(tc, guard.ok()));
  LkTcState *st = tc->st;
  BiPool *pool = st->pool;
  ScopedLctxCtx save_lctx(&tc->lctx);
  TRY(expr ind, tc_whnf_call(tc, t));
  while (ind.is_pi()) {
    TRY(expr x, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, ind.binding_name().raw(),
      ind.binding_domain().raw(), ind.binder_info())));
    TRY(expr nxt0, adopt_tc_expr(tc, lk_expr_instantiate1(
      __lk_rt, ind.binding_body().raw(), x.raw())));
    TRY(expr nxt, tc_whnf_call(tc, nxt0.ref()));
    ind = std::move(nxt);
  }
  ScopedU64Vec args;
  u64 head_raw = args.collect_app_args(ind.raw());
  if (head_raw == 0ULL) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr head_i(head_raw);
  if (!head_i.is_const()) {
    return expected<bool, KernelErr>::ok(false);
  }
  bname i_name = head_i.const_name();
  TRY(bool has_e, tc_has_eta(tc, i_name));
  if (!has_e) {
    return expected<bool, KernelErr>::ok(false);
  }
  TRY(bcinfo i_info, tc_get_cinfo(tc, i_name));
  if (!i_info.is_induct()) {
    return expected<bool, KernelErr>::ok(false);
  }
  blist ctors = i_info.to_induct_val().ctors();
  if (!ctors.is_cons()) {
    return expected<bool, KernelErr>::ok(false);
  }
  bname ctor_name(ctors.head_raw());
  bcinfo ctor_ci = tc_find_cinfo(tc, ctor_name);
  if (ctor_ci.is_null()) {
    return expected<bool, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, t.raw(), 0ULL, ctor_name.raw()));
  }
  TRY(expr ctor_ty, adopt_tc_expr(tc, lk_expr_instantiate_lparams(
    __lk_rt, pool, ctor_ci.type().raw(), ctor_ci.lparams().raw(),
    head_i.const_levels().raw())));
  u64 i = 0ULL;
  while (i < args.size()) {
    if (!ctor_ty.is_pi()) {
      return expected<bool, KernelErr>::ok(false);
    }
    ctor_ty.reset_borrow(ctor_ty.binding_body().raw());
    i = i + 1ULL;
  }
  TRY(expr cty1, adopt_tc_expr(tc, lk_expr_instantiate_rev(
    __lk_rt, ctor_ty.raw(), args.size(), args.data())));
  ctor_ty = std::move(cty1);
  while (ctor_ty.is_pi()) {
    bexpr hd = ctor_ty.binding_domain();
    TRY(bool hp, tc_is_prop_call(tc, hd));
    if (!hp) {
      TRY(bool hu, tc_is_unit_like(tc, hd));
      if (!hu) {
        return expected<bool, KernelErr>::ok(false);
      }
    }
    TRY(expr x, adopt_tc_expr(tc, lk_lctx_mk_cdecl_fresh(
      __lk_rt, &tc->lctx, &st->ngen, ctor_ty.binding_name().raw(),
      hd.raw(), ctor_ty.binder_info())));
    TRY(expr nxt0, adopt_tc_expr(tc, lk_expr_instantiate1(
      __lk_rt, ctor_ty.binding_body().raw(), x.raw())));
    TRY(expr nxt, tc_whnf_call(tc, nxt0.ref()));
    ctor_ty = std::move(nxt);
  }
  return expected<bool, KernelErr>::ok(true);
}

/* Upstream: src/kernel/type_checker.cpp:1211-1216 @ 6cb9bf8b09
   (type_checker::is_def_eq_unit_like) [DIV-EXN] */
expected<bool, KernelErr> tc_is_def_eq_unit_like(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  TRY(expr tt0, tc_infer_call(tc, t));
  TRY(expr t_type, tc_whnf_call(tc, tt0.ref()));
  TRY(bool ul, tc_is_unit_like(tc, t_type.ref()));
  if (!ul) {
    return expected<bool, KernelErr>::ok(false);
  }
  TRY(expr s_type, tc_infer_call(tc, s));
  return tc_is_def_eq_core(tc, t_type.ref(), s_type.ref());
}

/* Upstream: src/kernel/type_checker.cpp:1218-1293 @ 6cb9bf8b09
   (type_checker::is_def_eq_core) [DIV-EXN] [DIV-FUEL] [DIV-ALLOC] [DIV-NOTRACE] */
expected<bool, KernelErr> tc_is_def_eq_core(LkTypeChecker *tc, bexpr t, bexpr s) {
  ScopedRecDepth guard(tc);
  TRY_VOID(tc_expect_guard(tc, guard.ok()));
  lk_tc_sync_env(tc);
  TRY(u32 r, tc_quick_is_def_eq(tc, t, s));
  if (r != LK_LBOOL_UNDEF) {
    return expected<bool, KernelErr>::ok(r == LK_LBOOL_TRUE);
  }
  if ((!t.has_fvar() || tc->eager_reduce != 0u) && lk_tc_is_bool_true(s.raw()) != 0u) {
    TRY(expr wt, tc_whnf_call(tc, t));
    if (lk_tc_is_bool_true(wt.raw()) != 0u) {
      return expected<bool, KernelErr>::ok(true);
    }
  }
  TRY(u32 pi_r, tc_is_def_eq_proof_irrel(tc, t, s));
  if (pi_r != LK_LBOOL_UNDEF) {
    return expected<bool, KernelErr>::ok(pi_r == LK_LBOOL_TRUE);
  }
  TRY(expr t_n0, tc_whnf_core_call(tc, t, false, true));
  TRY(expr s_n0, tc_whnf_core_call(tc, s, false, true));
  ExprPair pair = ExprPair::adopt_raw(t_n0.steal(), s_n0.steal());
  if (!pair.first().is_eqp(t) || !pair.second().is_eqp(s)) {
    TRY(u32 qr, tc_quick_is_def_eq(tc, pair.first(), pair.second()));
    if (qr != LK_LBOOL_UNDEF) {
      return expected<bool, KernelErr>::ok(qr == LK_LBOOL_TRUE);
    }
  }
  DeltaRes dr = tc_lazy_delta_reduction(tc, std::move(pair));
  pair = dr.take_pair();
  if (dr.has_err()) {
    return expected<bool, KernelErr>::err(dr.err_code());
  }
  if (dr.status() != LK_LBOOL_UNDEF) {
    return expected<bool, KernelErr>::ok(dr.status() == LK_LBOOL_TRUE);
  }
  bexpr t_n = pair.first();
  bexpr s_n = pair.second();
  BiPool *pool = tc->st->pool;
  if (t_n.is_const() && s_n.is_const() &&
      t_n.const_name().eq(pool, s_n.const_name())) {
    TRY(bool leq, tc_level_list_equiv_call(tc, t_n.const_levels(), s_n.const_levels()));
    if (leq) {
      return expected<bool, KernelErr>::ok(true);
    }
  } else if (t_n.is_fvar() && s_n.is_fvar() &&
      t_n.fvar_name().eq(pool, s_n.fvar_name())) {
    return expected<bool, KernelErr>::ok(true);
  } else if (t_n.is_proj() && s_n.is_proj() &&
      t_n.proj_sname().eq(pool, s_n.proj_sname()) &&
      lk_nat_beq(pool, t_n.proj_idx_raw(), s_n.proj_idx_raw()) != 0ULL) {
    TRY(bool pr, tc_lazy_delta_proj_reduction(
      tc, t_n.proj_expr(), s_n.proj_expr(), t_n.proj_sname(), t_n.proj_idx_raw()));
    if (pr) {
      return expected<bool, KernelErr>::ok(true);
    }
  }
  {
    TRY(expr t_nn, tc_whnf_core_call(tc, t_n, false, false));
    TRY(expr s_nn, tc_whnf_core_call(tc, s_n, false, false));
    if (!t_nn.ref().is_eqp(t_n) || !s_nn.ref().is_eqp(s_n)) {
      return tc_is_def_eq_core(tc, t_nn.ref(), s_nn.ref());
    }
  }
  TRY(bool a, tc_is_def_eq_app(tc, t_n, s_n));
  if (a) { return expected<bool, KernelErr>::ok(true); }
  TRY(bool e1, tc_try_eta_expansion_core(tc, t_n, s_n));
  if (e1) { return expected<bool, KernelErr>::ok(true); }
  TRY(bool e2, tc_try_eta_expansion_core(tc, s_n, t_n));
  if (e2) { return expected<bool, KernelErr>::ok(true); }
  TRY(bool es1, tc_try_eta_struct_core(tc, t_n, s_n));
  if (es1) { return expected<bool, KernelErr>::ok(true); }
  TRY(bool es2, tc_try_eta_struct_core(tc, s_n, t_n));
  if (es2) { return expected<bool, KernelErr>::ok(true); }
  TRY(u32 sl1, tc_try_string_lit_expansion_core(tc, t_n, s_n));
  if (sl1 != LK_LBOOL_UNDEF) {
    return expected<bool, KernelErr>::ok(sl1 == LK_LBOOL_TRUE);
  }
  TRY(u32 sl2, tc_try_string_lit_expansion_core(tc, s_n, t_n));
  if (sl2 != LK_LBOOL_UNDEF) {
    return expected<bool, KernelErr>::ok(sl2 == LK_LBOOL_TRUE);
  }
  return tc_is_def_eq_unit_like(tc, t_n, s_n);
}

/* Upstream: src/kernel/type_checker.cpp:1295-1300 @ 6cb9bf8b09 (type_checker::is_def_eq)
   [DIV-EXN] */
expected<bool, KernelErr> tc_is_def_eq(LkTypeChecker *tc, bexpr t, bexpr s) {
  TRY(bool r, tc_is_def_eq_core(tc, t, s));
  if (r) {
    TRY_VOID(tc_pset_insert_call(tc, &tc->st->defeq_success, t, s));
  }
  return expected<bool, KernelErr>::ok(r);
}

} // namespace lean
"

private meta def lkTcDefEqCppSrc4 : String := "
/* ---- Pinned `extern \"C\"` C-ABI Entrypoint Adapters (18 fns, <=15 LOC each) ---- */

extern \"C\" u32 lk_tc_is_def_eq_binding(LkTypeChecker *tc, u64 t0, u64 s0) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq_binding(tc, lean::bexpr(t0), lean::bexpr(s0));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_quick_is_def_eq(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<u32, lean::KernelErr> res =
    lean::tc_quick_is_def_eq(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_LBOOL_ERR;
  }
  return res.value_unchecked();
}

extern \"C\" u32 lk_tc_is_def_eq_args(LkTypeChecker *tc, u64 t0, u64 s0) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq_args(tc, lean::bexpr(t0), lean::bexpr(s0));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u64 lk_tc_eta_expand_iota_reduce_recursor(LkTypeChecker *tc, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_eta_expand_iota_reduce_recursor(tc, lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u32 lk_tc_try_eta_expansion_core(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_try_eta_expansion_core(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_try_eta_struct_core(LkTypeChecker *tc, u64 t0, u64 s0) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_try_eta_struct_core(tc, lean::bexpr(t0), lean::bexpr(s0));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_is_def_eq_app(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq_app(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_is_def_eq_proof_irrel(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<u32, lean::KernelErr> res =
    lean::tc_is_def_eq_proof_irrel(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_LBOOL_ERR;
  }
  return res.value_unchecked();
}

extern \"C\" u64 lk_tc_try_unfold_proj_app(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_try_unfold_proj_app(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u32 lk_tc_lazy_delta_reduction_step(LkTypeChecker *tc, u64 *pair) {
  LkRuntime *__lk_rt = tc->st->rt;
  lean::ExprPair ep = lean::ExprPair::adopt_raw(pair[0ULL], pair[1ULL]);
  pair[0ULL] = 1ULL;
  pair[1ULL] = 1ULL;
  lean::DeltaRes dr = lean::tc_lazy_delta_reduction_step(tc, std::move(ep));
  ep = dr.take_pair();
  lean::expr a = ep.take_first();
  lean::expr b = ep.take_second();
  pair[0ULL] = a.steal();
  pair[1ULL] = b.steal();
  if (dr.has_err()) { lean::tc_ensure_err(tc, dr.err_code()); return LK_RED_ERR; }
  return dr.status();
}

extern \"C\" u32 lk_tc_is_def_eq_offset(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<u32, lean::KernelErr> res =
    lean::tc_is_def_eq_offset(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_LBOOL_ERR;
  }
  return res.value_unchecked();
}

extern \"C\" u32 lk_tc_lazy_delta_reduction(LkTypeChecker *tc, u64 *pair) {
  LkRuntime *__lk_rt = tc->st->rt;
  lean::ExprPair ep = lean::ExprPair::adopt_raw(pair[0ULL], pair[1ULL]);
  pair[0ULL] = 1ULL;
  pair[1ULL] = 1ULL;
  lean::DeltaRes dr = lean::tc_lazy_delta_reduction(tc, std::move(ep));
  ep = dr.take_pair();
  lean::expr a = ep.take_first();
  lean::expr b = ep.take_second();
  pair[0ULL] = a.steal();
  pair[1ULL] = b.steal();
  if (dr.has_err()) { lean::tc_ensure_err(tc, dr.err_code()); return LK_LBOOL_ERR; }
  return dr.status();
}

extern \"C\" u32 lk_tc_lazy_delta_proj_reduction(
    LkTypeChecker *tc, u64 t_c0, u64 s_c0, u64 sname, u64 idx_nat) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res = lean::tc_lazy_delta_proj_reduction(
    tc, lean::bexpr(t_c0), lean::bexpr(s_c0), lean::bname(sname), idx_nat);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_try_string_lit_expansion_core(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<u32, lean::KernelErr> res =
    lean::tc_try_string_lit_expansion_core(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_LBOOL_ERR;
  }
  return res.value_unchecked();
}

extern \"C\" u32 lk_tc_is_unit_like(LkTypeChecker *tc, u64 t) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res = lean::tc_is_unit_like(tc, lean::bexpr(t));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_is_def_eq_unit_like(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq_unit_like(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_is_def_eq_core(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq_core(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}

extern \"C\" u32 lk_tc_is_def_eq(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res =
    lean::tc_is_def_eq(tc, lean::bexpr(t), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}
"

public section

run_cmd
  elabLkC0pp1 `lkTcDefEqSrc
    (lkTcDefEqCppSrc1 ++ lkTcDefEqCppSrc2 ++ lkTcDefEqCppSrc3 ++ lkTcDefEqCppSrc4)
    (cyclic := true)

/-- All `36` `c0++1` definitional-equality functions (`18` upstream `namespace lean` + `18` thin
`extern "C"` C-ABI adapters). -/
@[expose] def lkTcDefEq_fns : List Fn :=
  lkTcDefEqSrc_fns

end

#guard lkTcDefEq_fns.length == 36
#guard lkTcDefEq_fns.all Fn.noStackAlloc
#guard lkTcDefEq_fns.all (fun f => f.as.length <= 6)
#guard lkTcDefEq_fns.all (fun f => f.checkCallsOk f.callees [])

public section

theorem lkTcDefEq_fns_wf : ∀ f ∈ lkTcDefEq_fns, f.Wf :=
  lkTcDefEqSrc_fns_wf

end

private theorem lkTcDefEq_std3_bundle : True := by
  let _ := @lkTcDefEq_fns_wf
  trivial

#assert_std3 lkTcDefEq_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
