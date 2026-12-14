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
# Cyclic C++0 Definitional Equality (`TypeChecker/DefEq`)

100% architecture-free (`0` ISA imports, `<= std3`) faithful C++0 port of Lean `4.38.0`
`type_checker::{is_def_eq_binding, quick_is_def_eq, is_def_eq_args,
eta_expand_iota_reduce_recursor, try_eta_expansion_core, try_eta_struct_core, is_def_eq_app,
is_def_eq_proof_irrel, try_unfold_proj_app, lazy_delta_reduction_step, is_def_eq_offset,
lazy_delta_reduction, lazy_delta_proj_reduction, try_string_lit_expansion_core, is_unit_like,
is_def_eq_unit_like, is_def_eq_core, is_def_eq}` (`src/kernel/type_checker.cpp:741-1295`):
- `quick_is_def_eq`: structural `lk_expr_eqv`, symmetric `defeq_success` cache, `Sort`, `Lit`,
  `MData`, and `is_def_eq_binding` (with `ScopedLctx` & `dontcare` unused-binder optimization).
- `Bool.true` reflection (`!has_fvar || eager_reduce`) and pre-`whnf_core` general
  `is_def_eq_proof_irrel` (`is_prop` + `is_def_eq`).
- `whnf_core(..., 0, 1)` (`cheap_proj = true`) → `lazy_delta_reduction` (`is_def_eq_offset`,
  `has_fvar`-gated `reduce_nat`, `try_unfold_proj_app`, `ReducibilityHints` order, `is_regular`
  speculative same-head argument check + `defeq_failure` cache).
- `lazy_delta_proj_reduction`, non-cheap `whnf_core(..., 0, 0)`, `is_def_eq_app`,
  `try_eta_expansion`, `try_eta_struct` (incl. partial ctor applications),
  `try_string_lit_expansion` (`String.ofList`), and `is_def_eq_unit_like` / `is_unit_like`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq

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
    throwError "TypeChecker.DefEq leaked arch imports: {arch.toList}"

private meta def lkTcDefEqCppSrc1 : String := "
#include \"lk_tc_engine.hpp\"

extern \"C\" {
  void lk_tc_expr_pair_free(LkRuntime *rt, u64 *pair);
  u32 lk_tc_is_def_eq_binding_finish(
      LkTypeChecker *tc, u64 t, u64 s, u64 *subst_data, u64 subst_n);
  u32 lk_tc_is_def_eq_binding(LkTypeChecker *tc, u64 t0, u64 s0);
  u32 lk_tc_quick_is_def_eq(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_is_def_eq_args(LkTypeChecker *tc, u64 t0, u64 s0);
  u32 lk_tc_try_eta_expansion_core(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_eta_struct_cmp_fields(
      LkTypeChecker *tc, u64 induct_nm, u64 nparams, u64 own_t, u64 own_s);
  u32 lk_tc_try_eta_struct_core(LkTypeChecker *tc, u64 t0, u64 s0);
  u32 lk_tc_is_def_eq_app(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_is_def_eq_proof_irrel(LkTypeChecker *tc, u64 t, u64 s);
  u64 lk_tc_try_unfold_proj_app(LkTypeChecker *tc, u64 e);
  u32 lk_tc_lazy_delta_same_head(LkTypeChecker *tc, u64 *pair, u64 d_t, u64 d_s);
  u32 lk_tc_lazy_delta_reduction_step(LkTypeChecker *tc, u64 *pair);
  u32 lk_tc_is_def_eq_offset(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_lazy_delta_reduction(LkTypeChecker *tc, u64 *pair);
  u32 lk_tc_lazy_delta_proj_reduction(
      LkTypeChecker *tc, u64 t_c0, u64 s_c0, u64 sname, u64 idx_nat);
  u32 lk_tc_try_string_lit_expansion_core(LkTypeChecker *tc, u64 t, u64 s);
  u64 lk_tc_unit_like_peel(LkTypeChecker *tc, u64 t);
  u32 lk_tc_unit_like_check_ctor(LkTypeChecker *tc, u64 ctor_ty0);
  u32 lk_tc_is_unit_like(LkTypeChecker *tc, u64 t);
  u32 lk_tc_is_def_eq_unit_like(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_is_def_eq_core_pre(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_is_def_eq_core_fallbacks(LkTypeChecker *tc, u64 t_n, u64 s_n);
  u32 lk_tc_is_def_eq_core_post(LkTypeChecker *tc, u64 t_n, u64 s_n);
}

namespace lean {
  class ScopedExprPair {
private:
  LkRuntime *m_rt;
  u64       *m_pair;
public:
  inline ScopedExprPair(LkRuntime *rt, u64 a_owned, u64 b_owned)
    : m_rt(rt), m_pair(nullptr) {
    u64 raw = c0_mheap_malloc(&rt->mh, 16ULL);
    if (raw == 0ULL) {
      lk_dec(rt, a_owned);
      lk_dec(rt, b_owned);
      return;
    }
    m_pair = reinterpret_cast<u64 *>(raw);
    m_pair[0ULL] = a_owned;
    m_pair[1ULL] = b_owned;
  }
  ScopedExprPair(const ScopedExprPair &) = delete;
  ScopedExprPair & operator=(const ScopedExprPair &) = delete;
  inline ~ScopedExprPair() {
    lk_tc_expr_pair_free(m_rt, m_pair);
    m_pair = nullptr;
  }
  inline u64 *ptr(void) const { return m_pair; }
  inline u64 first(void) const { return m_pair[0ULL]; }
  inline u64 second(void) const { return m_pair[1ULL]; }
};
} // namespace lean

extern \"C\" void lk_tc_expr_pair_free(LkRuntime *rt, u64 *pair) {
  if ((u64)pair != 0ULL) {
    lk_dec(rt, pair[0ULL]);
    lk_dec(rt, pair[1ULL]);
    c0_mheap_free(&rt->mh, (u64)pair);
  }
}

extern \"C\" u32 lk_tc_is_def_eq_binding_finish(
    LkTypeChecker *tc, u64 t, u64 s, u64 *subst_data, u64 subst_n) {
  LkRuntime *rt = tc->st->rt;
  u64 ti = lk_expr_instantiate_rev(rt, t, subst_n, subst_data);
  if (ti == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_ti(rt, ti);
  u64 si = lk_expr_instantiate_rev(rt, s, subst_n, subst_data);
  if (si == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_si(rt, si);
  return lk_tc_is_def_eq(tc, own_ti.raw(), own_si.raw());
}

/* Upstream `is_def_eq_binding` (`type_checker.cpp:741-768`). */
extern \"C\" u32 lk_tc_is_def_eq_binding(LkTypeChecker *tc, u64 t0, u64 s0) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  lean::ScopedObjVec subst(rt);
  u32 k = lk_obj_tag(t0);
  u64 t = t0;
  u64 s = s0;
  u32 first = 1u;
  while (first != 0u || (lk_obj_tag(t) == k && lk_obj_tag(s) == k)) {
    first = 0u;
    u64 td = lk_ctor_get(t, 1u);
    u64 sd = lk_ctor_get(s, 1u);
    lean::scoped_obj_ref var_s_type(rt, 1ULL);
    u32 has_vst = 0u;
    u32 same_d = (td == sd) ? 1u : lk_expr_eqv(rt, pool, td, sd);
    if (same_d == LK_RES_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    if (same_d == 0u) {
      u64 vst = lk_expr_instantiate_rev(rt, sd, subst.size(), subst.data());
      if (vst == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      var_s_type.reset(vst);
      has_vst = 1u;
      u64 vtt = lk_expr_instantiate_rev(rt, td, subst.size(), subst.data());
      if (vtt == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      lean::scoped_obj_ref own_vtt(rt, vtt);
      u32 eq = lk_tc_is_def_eq(tc, own_vtt.raw(), var_s_type.raw());
      if (eq != LK_TC_TRUE) {
        return eq;
      }
    }
    u64 tb = lk_ctor_get(t, 2u);
    u64 sb = lk_ctor_get(s, 2u);
    if (lk_expr_has_loose_bvars(tb) != 0u || lk_expr_has_loose_bvars(sb) != 0u) {
      if (has_vst == 0u) {
        u64 vst = lk_expr_instantiate_rev(rt, sd, subst.size(), subst.data());
        if (vst == 0ULL) {
          lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
          return LK_TC_ERR;
        }
        var_s_type.reset(vst);
      }
      u64 fv = lk_lctx_mk_cdecl_fresh(
        rt, &tc->lctx, &st->ngen, lk_ctor_get(s, 0u), var_s_type.raw(), lk_expr_binder_info(s));
      if (fv == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      if (subst.push_owned(fv) == 0u) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
    } else {
      u64 dc = lk_tc_mk_dont_care(rt);
      if (dc == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      if (subst.push_owned(dc) == 0u) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
    }
    t = tb;
    s = sb;
  }
  return lk_tc_is_def_eq_binding_finish(tc, t, s, subst.data(), subst.size());
}

/* Upstream `quick_is_def_eq` (`type_checker.cpp:791-815`). */
extern \"C\" u32 lk_tc_quick_is_def_eq(LkTypeChecker *tc, u64 t, u64 s) {
  if (t == s) {
    return LK_LBOOL_TRUE;
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u32 eqv = lk_expr_eqv(rt, pool, t, s);
  if (eqv == LK_RES_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_LBOOL_ERR;
  }
  if (eqv != 0u) {
    return LK_LBOOL_TRUE;
  }
  u32 succ = lk_expr_pset_contains(rt, pool, &st->defeq_success, t, s);
  if (succ == LK_RES_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_LBOOL_ERR;
  }
  if (succ != 0u) {
    return LK_LBOOL_TRUE;
  }
  u32 tk = lk_obj_tag(t);
  u32 sk = lk_obj_tag(s);
  if (tk == sk) {
    if (tk == LK_EXPR_LAM || tk == LK_EXPR_FORALLE) {
      u32 r = lk_tc_is_def_eq_binding(tc, t, s);
      return (r == LK_TC_ERR) ? LK_LBOOL_ERR : r;
    }
    if (tk == LK_EXPR_SORT) {
      u32 r = lk_level_is_equivalent(rt, pool, lk_ctor_get(t, 0u), lk_ctor_get(s, 0u));
      if (r == LK_RES_OOM) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_LBOOL_ERR;
      }
      return (r != 0u) ? LK_LBOOL_TRUE : LK_LBOOL_FALSE;
    }
    if (tk == LK_EXPR_MDATA) {
      u32 r = lk_tc_is_def_eq(tc, lk_ctor_get(t, 1u), lk_ctor_get(s, 1u));
      return (r == LK_TC_ERR) ? LK_LBOOL_ERR : r;
    }
    if (tk == LK_EXPR_LIT) {
      return (lk_lit_eq(pool, lk_ctor_get(t, 0u), lk_ctor_get(s, 0u)) != 0u)
        ? LK_LBOOL_TRUE : LK_LBOOL_FALSE;
    }
  }
  return LK_LBOOL_UNDEF;
}

/* Upstream `is_def_eq_args` (`type_checker.cpp:819-827`). */
extern \"C\" u32 lk_tc_is_def_eq_args(LkTypeChecker *tc, u64 t0, u64 s0) {
  u64 t = t0;
  u64 s = s0;
  while (lk_obj_tag(t) == LK_EXPR_APP && lk_obj_tag(s) == LK_EXPR_APP) {
    u32 eq = lk_tc_is_def_eq(tc, lk_ctor_get(t, 1u), lk_ctor_get(s, 1u));
    if (eq != LK_TC_TRUE) {
      return eq;
    }
    t = lk_ctor_get(t, 0u);
    s = lk_ctor_get(s, 0u);
  }
  return (lk_obj_tag(t) != LK_EXPR_APP && lk_obj_tag(s) != LK_EXPR_APP)
    ? LK_TC_TRUE : LK_TC_FALSE;
}

/* Upstream `eta_expand_iota_reduce_recursor` (`type_checker.cpp:842-868`). */
extern \"C\" u64 lk_tc_eta_expand_iota_reduce_recursor(LkTypeChecker *tc, u64 s) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  lean::ScopedU64Vec s_args(&rt->mh);
  u64 s_fn = s_args.collect_app_args(s);
  if (s_fn == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (lk_obj_tag(s_fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 s_fn_name = lk_ctor_get(s_fn, 0u);
  u64 s_info = ((u64)st->env != 0ULL) ? lk_env_find(pool, st->env, s_fn_name) : 0ULL;
  if (s_info == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, s, 0ULL, s_fn_name);
    return 0ULL;
  }
  if (lk_cinfo_is_rec(s_info) == 0u) {
    return 0ULL;
  }
  u64 rec_val = lk_cinfo_val(s_info);
  u64 major_idx = lk_rec_val_get_major_idx(rec_val);
  if (s_args.size() > major_idx || major_idx == 0xFFFFFFFFFFFFFFFFULL) {
    return 0ULL;
  }
  if (lk_rec_val_k(rec_val) == 0u &&
      lk_tc_has_eta(tc, lk_rec_val_get_major_induct(rec_val)) == 0u) {
    return 0ULL;
  }
  u64 n_exps = (major_idx - s_args.size()) + 1ULL;
  u64 s_ty0 = lk_tc_infer(tc, s);
  if (s_ty0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_sty0(rt, s_ty0);
  u64 s_ty1 = lk_tc_whnf(tc, own_sty0.raw());
  if (s_ty1 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref s_type(rt, s_ty1);
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  lean::ScopedObjVec fvars(rt);
  u64 i = 0ULL;
  while (i < n_exps) {
    if (lk_obj_tag(s_type.raw()) != LK_EXPR_FORALLE) {
      return 0ULL;
    }
    u64 fv = lk_lctx_mk_cdecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(s_type.raw(), 0u),
      lk_ctor_get(s_type.raw(), 1u), lk_expr_binder_info(s_type.raw()));
    if (fv == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (fvars.push_owned(fv) == 0u) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 inst = lk_expr_instantiate1(
      rt, lk_ctor_get(s_type.raw(), 2u), fvars.get(fvars.size() - 1ULL));
    if (inst == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_inst(rt, inst);
    u64 nxt = lk_tc_whnf(tc, own_inst.raw());
    if (nxt == 0ULL) {
      return 0ULL;
    }
    s_type.reset(nxt);
    i = i + 1ULL;
  }
  lk_inc(s);
  u64 app_s = lk_tc_mk_app_slice(rt, s, fvars.data(), 0ULL, fvars.size());
  if (app_s == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_app_s(rt, app_s);
  u64 r = lk_tc_inductive_reduce_rec(tc, own_app_s.raw(), 0u, 0u);
  if (tc->diag.err != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(rt, r); }
    return 0ULL;
  }
  if (r != 0ULL) {
    lean::scoped_obj_ref own_r(rt, r);
    u64 lam = lk_lctx_mk_lambda(rt, &tc->lctx, fvars.size(), fvars.data(), own_r.raw(), 0u);
    if (lam == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return lam;
  }
  return 0ULL;
}

/* Upstream `try_eta_expansion_core` (`type_checker.cpp:871-881`). */
extern \"C\" u32 lk_tc_try_eta_expansion_core(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *rt = tc->st->rt;
  if (lk_obj_tag(t) == LK_EXPR_LAM && lk_obj_tag(s) != LK_EXPR_LAM) {
    u64 st0 = lk_tc_infer(tc, s);
    if (st0 == 0ULL) {
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_st0(rt, st0);
    u64 s_type = lk_tc_whnf(tc, own_st0.raw());
    if (s_type == 0ULL) {
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_st(rt, s_type);
    if (lk_obj_tag(own_st.raw()) != LK_EXPR_FORALLE) {
      return LK_TC_FALSE;
    }
    u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
    if (b0 == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    lk_inc(s);
    u64 app_sb = lk_expr_mk_app(rt, s, b0);
    if (app_sb == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    u64 bnm = lk_ctor_get(own_st.raw(), 0u);
    u64 bdom = lk_ctor_get(own_st.raw(), 1u);
    lk_inc(bnm);
    lk_inc(bdom);
    u64 new_s = lk_expr_mk_lam(rt, bnm, bdom, app_sb, lk_expr_binder_info(own_st.raw()));
    if (new_s == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_ns(rt, new_s);
    return lk_tc_is_def_eq(tc, t, own_ns.raw());
  }
  u64 new_s = lk_tc_eta_expand_iota_reduce_recursor(tc, s);
  if (new_s == 0ULL) {
    return (tc->diag.err != LK_ERR_OK) ? LK_TC_ERR : LK_TC_FALSE;
  }
  lean::scoped_obj_ref own_ns(rt, new_s);
  return lk_tc_is_def_eq(tc, t, own_ns.raw());
}
"

private meta def lkTcDefEqCppSrc2 : String := "
/* Helper: compare projected fields of `own_t` against constructor arguments of `own_s`. */
extern \"C\" u32 lk_tc_eta_struct_cmp_fields(
    LkTypeChecker *tc, u64 induct_nm, u64 nparams, u64 own_t, u64 own_s) {
  LkRuntime *rt = tc->st->rt;
  lean::ScopedU64Vec s_args(&rt->mh);
  if (s_args.collect_app_args(own_s) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  u64 i = nparams;
  while (i < s_args.size()) {
    lk_inc(induct_nm);
    lk_inc(own_t);
    u64 pr = lk_expr_mk_proj(rt, induct_nm, lk_box(i - nparams), own_t);
    if (pr == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_pr(rt, pr);
    u32 eq = lk_tc_is_def_eq(tc, own_pr.raw(), s_args.get(i));
    if (eq != LK_TC_TRUE) {
      return eq;
    }
    i = i + 1ULL;
  }
  return LK_TC_TRUE;
}

/* Upstream `try_eta_struct_core` (`type_checker.cpp:884-919`), incl. partial ctor apps. */
extern \"C\" u32 lk_tc_try_eta_struct_core(LkTypeChecker *tc, u64 t0, u64 s0) {
  u64 sf = lk_expr_get_app_fn(s0);
  if (lk_obj_tag(sf) != LK_EXPR_CONST) {
    return LK_TC_FALSE;
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 sf_nm = lk_ctor_get(sf, 0u);
  u64 sf_info = ((u64)st->env != 0ULL) ? lk_env_find(pool, st->env, sf_nm) : 0ULL;
  if (sf_info == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, s0, 0ULL, sf_nm);
    return LK_TC_ERR;
  }
  if (lk_cinfo_is_ctor(sf_info) == 0u) {
    return LK_TC_FALSE;
  }
  u64 sf_val = lk_cinfo_val(sf_info);
  u64 induct_nm = lk_ctor_val_induct(sf_val);
  if (lk_tc_has_eta(tc, induct_nm) == 0u) {
    return LK_TC_FALSE;
  }
  u64 t_ty = lk_tc_infer(tc, t0);
  if (t_ty == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_tty(rt, t_ty);
  u64 s_ty0 = lk_tc_infer(tc, s0);
  if (s_ty0 == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref s_type(rt, s_ty0);
  u32 tyeq = lk_tc_is_def_eq(tc, own_tty.raw(), s_type.raw());
  if (tyeq != LK_TC_TRUE) {
    return tyeq;
  }
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  u64 nparams = lk_nat_to_u64_sat(lk_ctor_val_nparams(sf_val));
  u64 nfields = lk_nat_to_u64_sat(lk_ctor_val_nfields(sf_val));
  u64 num_ctor_args = nparams + nfields;
  lk_inc(t0);
  lean::scoped_obj_ref own_t(rt, t0);
  lk_inc(s0);
  lean::scoped_obj_ref own_s(rt, s0);
  if (lk_expr_get_app_num_args(own_s.raw()) < num_ctor_args) {
    lean::ScopedObjVec fvars(rt);
    while (lk_obj_tag(s_type.raw()) == LK_EXPR_FORALLE) {
      u64 hd = lk_ctor_get(s_type.raw(), 1u);
      u64 x = lk_lctx_mk_cdecl_fresh(
        rt, &tc->lctx, &st->ngen, lk_ctor_get(s_type.raw(), 0u), hd,
        lk_expr_binder_info(s_type.raw()));
      if (x == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      if (fvars.push_owned(x) == 0u) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      u64 nxt = lk_expr_instantiate1(
        rt, lk_ctor_get(s_type.raw(), 2u), fvars.get(fvars.size() - 1ULL));
      if (nxt == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_TC_ERR;
      }
      s_type.reset(nxt);
    }
    u64 nt = lk_tc_mk_app_slice(rt, own_t.steal(), fvars.data(), 0ULL, fvars.size());
    if (nt == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    own_t.reset(nt);
    u64 ns = lk_tc_mk_app_slice(rt, own_s.steal(), fvars.data(), 0ULL, fvars.size());
    if (ns == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    own_s.reset(ns);
  }
  return lk_tc_eta_struct_cmp_fields(tc, induct_nm, nparams, own_t.raw(), own_s.raw());
}

/* Upstream `is_def_eq_app` (`type_checker.cpp:886-903`). */
extern \"C\" u32 lk_tc_is_def_eq_app(LkTypeChecker *tc, u64 t, u64 s) {
  if (lk_obj_tag(t) != LK_EXPR_APP || lk_obj_tag(s) != LK_EXPR_APP) {
    return LK_TC_FALSE;
  }
  LkRuntime *rt = tc->st->rt;
  lean::ScopedU64Vec t_args(&rt->mh);
  lean::ScopedU64Vec s_args(&rt->mh);
  u64 t_fn = t_args.collect_app_args(t);
  if (t_fn == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  u64 s_fn = s_args.collect_app_args(s);
  if (s_fn == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  u32 feq = lk_tc_is_def_eq(tc, t_fn, s_fn);
  if (feq != LK_TC_TRUE) {
    return feq;
  }
  if (t_args.size() != s_args.size()) {
    return LK_TC_FALSE;
  }
  u64 i = 0ULL;
  while (i < t_args.size()) {
    u32 aeq = lk_tc_is_def_eq(tc, t_args.get(i), s_args.get(i));
    if (aeq != LK_TC_TRUE) {
      return aeq;
    }
    i = i + 1ULL;
  }
  return LK_TC_TRUE;
}

/* Upstream `is_def_eq_proof_irrel` (`type_checker.cpp:907-914`). */
extern \"C\" u32 lk_tc_is_def_eq_proof_irrel(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *rt = tc->st->rt;
  u64 tt = lk_tc_infer(tc, t);
  if (tt == 0ULL) {
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_tt(rt, tt);
  u32 p = lk_tc_is_prop(tc, own_tt.raw());
  if (p == LK_TC_ERR) {
    return LK_LBOOL_ERR;
  }
  if (p == LK_TC_FALSE) {
    return LK_LBOOL_UNDEF;
  }
  u64 st0 = lk_tc_infer(tc, s);
  if (st0 == 0ULL) {
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_st(rt, st0);
  u32 eq = lk_tc_is_def_eq(tc, own_tt.raw(), own_st.raw());
  return (eq == LK_TC_ERR) ? LK_LBOOL_ERR : eq;
}

/* Upstream `try_unfold_proj_app` (`type_checker.cpp:958-965`). */
extern \"C\" u64 lk_tc_try_unfold_proj_app(LkTypeChecker *tc, u64 e) {
  u64 f = lk_expr_get_app_fn(e);
  if (lk_obj_tag(f) != LK_EXPR_PROJ) {
    return 0ULL;
  }
  u64 en = lk_tc_whnf_core(tc, e, 0u, 0u);
  if (en == 0ULL) {
    return 0ULL;
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  u32 same = (en == e) ? 1u : lk_expr_eqv(rt, st->pool, en, e);
  if (same == LK_RES_OOM) {
    lk_dec(rt, en);
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (same == 0u) {
    return en;
  }
  lk_dec(rt, en);
  return 0ULL;
}

/* Upstream `lazy_delta_reduction_step` (`type_checker.cpp:974-1031`). */
extern \"C\" u32 lk_tc_lazy_delta_reduction_step(LkTypeChecker *tc, u64 *pair) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 t_n = pair[0ULL];
  u64 s_n = pair[1ULL];
  u64 d_t = lk_tc_is_delta(tc, t_n);
  u64 d_s = lk_tc_is_delta(tc, s_n);
  if (d_t == 0ULL && d_s == 0ULL) {
    return LK_RED_UNKNOWN;
  }
  if (d_t != 0ULL && d_s == 0ULL) {
    u64 sn_new = lk_tc_try_unfold_proj_app(tc, s_n);
    if (tc->diag.err != LK_ERR_OK) {
      if (sn_new != 0ULL) { lk_dec(rt, sn_new); }
      return LK_RED_ERR;
    }
    if (sn_new != 0ULL) {
      pair[1ULL] = sn_new;
      lk_dec(rt, s_n);
    } else {
      u64 ut = lk_tc_unfold_definition(tc, t_n);
      if (ut == 0ULL) {
        return LK_RED_ERR;
      }
      lean::scoped_obj_ref own_ut(rt, ut);
      u64 wt = lk_tc_whnf_core(tc, own_ut.raw(), 0u, 1u);
      if (wt == 0ULL) {
        return LK_RED_ERR;
      }
      pair[0ULL] = wt;
      lk_dec(rt, t_n);
    }
  } else if (d_t == 0ULL && d_s != 0ULL) {
    u64 tn_new = lk_tc_try_unfold_proj_app(tc, t_n);
    if (tc->diag.err != LK_ERR_OK) {
      if (tn_new != 0ULL) { lk_dec(rt, tn_new); }
      return LK_RED_ERR;
    }
    if (tn_new != 0ULL) {
      pair[0ULL] = tn_new;
      lk_dec(rt, t_n);
    } else {
      u64 us = lk_tc_unfold_definition(tc, s_n);
      if (us == 0ULL) {
        return LK_RED_ERR;
      }
      lean::scoped_obj_ref own_us(rt, us);
      u64 ws = lk_tc_whnf_core(tc, own_us.raw(), 0u, 1u);
      if (ws == 0ULL) {
        return LK_RED_ERR;
      }
      pair[1ULL] = ws;
      lk_dec(rt, s_n);
    }
  } else {
    u32 c = lk_rh_compare(lk_cinfo_hints(d_t), lk_cinfo_hints(d_s));
    if (c == LK_ORD_LT) {
      u64 ut = lk_tc_unfold_definition(tc, t_n);
      if (ut == 0ULL) {
        return LK_RED_ERR;
      }
      lean::scoped_obj_ref own_ut(rt, ut);
      u64 wt = lk_tc_whnf_core(tc, own_ut.raw(), 0u, 1u);
      if (wt == 0ULL) {
        return LK_RED_ERR;
      }
      pair[0ULL] = wt;
      lk_dec(rt, t_n);
    } else if (c == LK_ORD_GT) {
      u64 us = lk_tc_unfold_definition(tc, s_n);
      if (us == 0ULL) {
        return LK_RED_ERR;
      }
      lean::scoped_obj_ref own_us(rt, us);
      u64 ws = lk_tc_whnf_core(tc, own_us.raw(), 0u, 1u);
      if (ws == 0ULL) {
        return LK_RED_ERR;
      }
      pair[1ULL] = ws;
      lk_dec(rt, s_n);
    } else {
      u32 sh = lk_tc_lazy_delta_same_head(tc, pair, d_t, d_s);
      if (sh != LK_RED_CONTINUE) {
        return sh;
      }
    }
  }
  u32 q = lk_tc_quick_is_def_eq(tc, pair[0ULL], pair[1ULL]);
  if (q == LK_LBOOL_TRUE) { return LK_RED_EQUAL; }
  if (q == LK_LBOOL_FALSE) { return LK_RED_DIFF; }
  if (q == LK_LBOOL_ERR) { return LK_RED_ERR; }
  return LK_RED_CONTINUE;
}

/* Helper: equal-height branch of `lazy_delta_reduction_step` (speculative args + unfold both). */
extern \"C\" u32 lk_tc_lazy_delta_same_head(
    LkTypeChecker *tc, u64 *pair, u64 d_t, u64 d_s) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 t_n = pair[0ULL];
  u64 s_n = pair[1ULL];
  u32 same_decl = (d_t == d_s) ? 1u
    : lk_name_eq(pool, lk_cinfo_name(d_t), lk_cinfo_name(d_s));
  if (lk_obj_tag(t_n) == LK_EXPR_APP && lk_obj_tag(s_n) == LK_EXPR_APP &&
      same_decl != 0u && lk_rh_is_regular(lk_cinfo_hints(d_t)) != 0u) {
    u32 failed = lk_expr_pset_contains(rt, pool, &st->defeq_failure, t_n, s_n);
    if (failed == LK_RES_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_RED_ERR;
    }
    if (failed == 0u) {
      u64 ft = lk_expr_get_app_fn(t_n);
      u64 fs = lk_expr_get_app_fn(s_n);
      u32 leq = lk_tc_level_list_equiv(tc, lk_ctor_get(ft, 1u), lk_ctor_get(fs, 1u));
      if (leq == LK_TC_ERR) {
        return LK_RED_ERR;
      }
      u32 ok_args = LK_TC_FALSE;
      if (leq == LK_TC_TRUE) {
        ok_args = lk_tc_is_def_eq_args(tc, t_n, s_n);
        if (ok_args == LK_TC_ERR) {
          return LK_RED_ERR;
        }
      }
      if (ok_args == LK_TC_TRUE) {
        return LK_RED_EQUAL;
      }
      u32 insf = lk_expr_pset_insert(rt, pool, &st->defeq_failure, t_n, s_n);
      if (insf == LK_RES_OOM) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return LK_RED_ERR;
      }
    }
  }
  u64 ut = lk_tc_unfold_definition(tc, t_n);
  if (ut == 0ULL) {
    return LK_RED_ERR;
  }
  lean::scoped_obj_ref own_ut(rt, ut);
  u64 wt = lk_tc_whnf_core(tc, own_ut.raw(), 0u, 1u);
  if (wt == 0ULL) {
    return LK_RED_ERR;
  }
  pair[0ULL] = wt;
  lk_dec(rt, t_n);
  u64 us = lk_tc_unfold_definition(tc, s_n);
  if (us == 0ULL) {
    return LK_RED_ERR;
  }
  lean::scoped_obj_ref own_us(rt, us);
  u64 ws = lk_tc_whnf_core(tc, own_us.raw(), 0u, 1u);
  if (ws == 0ULL) {
    return LK_RED_ERR;
  }
  pair[1ULL] = ws;
  lk_dec(rt, s_n);
  return LK_RED_CONTINUE;
}

/* Upstream `is_def_eq_offset` (`type_checker.cpp:1051-1060`). */
extern \"C\" u32 lk_tc_is_def_eq_offset(LkTypeChecker *tc, u64 t, u64 s) {
  if (lk_tc_is_nat_zero(t) != 0u && lk_tc_is_nat_zero(s) != 0u) {
    return LK_LBOOL_TRUE;
  }
  LkRuntime *rt = tc->st->rt;
  u64 pt = lk_tc_is_nat_succ(tc, t);
  if (tc->diag.err != LK_ERR_OK) {
    if (pt != 0ULL) { lk_dec(rt, pt); }
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_pt(rt, (pt != 0ULL) ? pt : 1ULL);
  u64 ps = lk_tc_is_nat_succ(tc, s);
  if (tc->diag.err != LK_ERR_OK) {
    if (ps != 0ULL) { lk_dec(rt, ps); }
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_ps(rt, (ps != 0ULL) ? ps : 1ULL);
  if (pt != 0ULL && ps != 0ULL) {
    u32 r = lk_tc_is_def_eq_core(tc, pt, ps);
    return (r == LK_TC_ERR) ? LK_LBOOL_ERR : r;
  }
  return LK_LBOOL_UNDEF;
}

/* Upstream `lazy_delta_reduction` (`type_checker.cpp:1063-1083`). */
extern \"C\" u32 lk_tc_lazy_delta_reduction(LkTypeChecker *tc, u64 *pair) {
  LkRuntime *rt = tc->st->rt;
  while (1) {
    if (tc->fuel == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_FUEL, 0ULL, 0ULL, 0ULL);
      return LK_LBOOL_ERR;
    }
    tc->fuel = tc->fuel - 1ULL;
    u32 r = lk_tc_is_def_eq_offset(tc, pair[0ULL], pair[1ULL]);
    if (r != LK_LBOOL_UNDEF) {
      return r;
    }
    if ((lk_expr_has_fvar(pair[0ULL]) == 0u && lk_expr_has_fvar(pair[1ULL]) == 0u) ||
        tc->eager_reduce != 0u) {
      u64 tv = lk_tc_reduce_nat(tc, pair[0ULL]);
      if (tc->diag.err != LK_ERR_OK) {
        if (tv != 0ULL) { lk_dec(rt, tv); }
        return LK_LBOOL_ERR;
      }
      if (tv != 0ULL) {
        lean::scoped_obj_ref own_tv(rt, tv);
        u32 eq = lk_tc_is_def_eq_core(tc, own_tv.raw(), pair[1ULL]);
        return (eq == LK_TC_ERR) ? LK_LBOOL_ERR : eq;
      }
      u64 sv = lk_tc_reduce_nat(tc, pair[1ULL]);
      if (tc->diag.err != LK_ERR_OK) {
        if (sv != 0ULL) { lk_dec(rt, sv); }
        return LK_LBOOL_ERR;
      }
      if (sv != 0ULL) {
        lean::scoped_obj_ref own_sv(rt, sv);
        u32 eq = lk_tc_is_def_eq_core(tc, pair[0ULL], own_sv.raw());
        return (eq == LK_TC_ERR) ? LK_LBOOL_ERR : eq;
      }
    }
    u32 st_r = lk_tc_lazy_delta_reduction_step(tc, pair);
    if (st_r == LK_RED_UNKNOWN) { return LK_LBOOL_UNDEF; }
    if (st_r == LK_RED_EQUAL) { return LK_LBOOL_TRUE; }
    if (st_r == LK_RED_DIFF) { return LK_LBOOL_FALSE; }
    if (st_r == LK_RED_ERR) { return LK_LBOOL_ERR; }
  }
  return LK_LBOOL_UNDEF;
}
"

private meta def lkTcDefEqCppSrc3 : String := "
/* Upstream `lazy_delta_proj_reduction` (`type_checker.cpp:1092-1109`). */
extern \"C\" u32 lk_tc_lazy_delta_proj_reduction(
    LkTypeChecker *tc, u64 t_c0, u64 s_c0, u64 sname, u64 idx_nat) {
  LkRuntime *rt = tc->st->rt;
  lk_inc(t_c0);
  lk_inc(s_c0);
  lean::ScopedExprPair pair(rt, t_c0, s_c0);
  if (pair.ptr() == nullptr) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  while (1) {
    if (tc->fuel == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_FUEL, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    tc->fuel = tc->fuel - 1ULL;
    u32 st_r = lk_tc_lazy_delta_reduction_step(tc, pair.ptr());
    if (st_r == LK_RED_EQUAL) {
      return LK_TC_TRUE;
    }
    if (st_r == LK_RED_ERR) {
      return LK_TC_ERR;
    }
    if (st_r == LK_RED_UNKNOWN || st_r == LK_RED_DIFF) {
      u64 idx = lk_tc_to_proj_idx(idx_nat);
      if (idx != 0xFFFFFFFFFFFFFFFFULL) {
        u64 pt = lk_tc_reduce_proj_core(tc, pair.first(), sname, idx);
        if (tc->diag.err != LK_ERR_OK) {
          if (pt != 0ULL) { lk_dec(rt, pt); }
          return LK_TC_ERR;
        }
        if (pt != 0ULL) {
          lean::scoped_obj_ref own_pt(rt, pt);
          u64 ps = lk_tc_reduce_proj_core(tc, pair.second(), sname, idx);
          if (tc->diag.err != LK_ERR_OK) {
            if (ps != 0ULL) { lk_dec(rt, ps); }
            return LK_TC_ERR;
          }
          if (ps != 0ULL) {
            lean::scoped_obj_ref own_ps(rt, ps);
            return lk_tc_is_def_eq_core(tc, own_pt.raw(), own_ps.raw());
          }
        }
      }
      return lk_tc_is_def_eq_core(tc, pair.first(), pair.second());
    }
  }
  return LK_TC_FALSE;
}

/* Upstream `try_string_lit_expansion_core` (`type_checker.cpp:1114-1119`). */
extern \"C\" u32 lk_tc_try_string_lit_expansion_core(LkTypeChecker *tc, u64 t, u64 s) {
  if (lk_obj_tag(t) != LK_EXPR_LIT || lk_obj_tag(lk_ctor_get(t, 0u)) != LK_LIT_STR) {
    return LK_LBOOL_UNDEF;
  }
  if (lk_is_str_oflist_app(s) == 0u) {
    return LK_LBOOL_UNDEF;
  }
  LkRuntime *rt = tc->st->rt;
  u64 sc = lk_str_lit_to_ctor(rt, t);
  if (sc == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_sc(rt, sc);
  u64 wsc = lk_tc_whnf(tc, own_sc.raw());
  if (wsc == 0ULL) {
    return LK_LBOOL_ERR;
  }
  lean::scoped_obj_ref own_wsc(rt, wsc);
  u32 r = lk_tc_is_def_eq_core(tc, own_wsc.raw(), s);
  return (r == LK_TC_ERR) ? LK_LBOOL_ERR : r;
}

/* Helper: peel leading `forallE` binders into `tc->lctx` (caller owns `ScopedLctx`). */
extern \"C\" u64 lk_tc_unit_like_peel(LkTypeChecker *tc, u64 t) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  u64 ind0 = lk_tc_whnf(tc, t);
  if (ind0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref ind(rt, ind0);
  while (lk_obj_tag(ind.raw()) == LK_EXPR_FORALLE) {
    u64 hd = lk_ctor_get(ind.raw(), 1u);
    u64 x = lk_lctx_mk_cdecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(ind.raw(), 0u), hd,
      lk_expr_binder_info(ind.raw()));
    if (x == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_x(rt, x);
    u64 nxt0 = lk_expr_instantiate1(rt, lk_ctor_get(ind.raw(), 2u), own_x.raw());
    if (nxt0 == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    lean::scoped_obj_ref own_nxt0(rt, nxt0);
    u64 nxt = lk_tc_whnf(tc, own_nxt0.raw());
    if (nxt == 0ULL) {
      return 0ULL;
    }
    ind.reset(nxt);
  }
  return ind.steal();
}

/* Helper: verify every constructor field in `ctor_ty0` is a `Prop` or unit-like. */
extern \"C\" u32 lk_tc_unit_like_check_ctor(LkTypeChecker *tc, u64 ctor_ty0) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  lk_inc(ctor_ty0);
  lean::scoped_obj_ref ctor_ty(rt, ctor_ty0);
  while (lk_obj_tag(ctor_ty.raw()) == LK_EXPR_FORALLE) {
    u64 hd = lk_ctor_get(ctor_ty.raw(), 1u);
    u32 hp = lk_tc_is_prop(tc, hd);
    if (hp == LK_TC_ERR) {
      return LK_TC_ERR;
    }
    if (hp == LK_TC_FALSE) {
      u32 hu = lk_tc_is_unit_like(tc, hd);
      if (hu != LK_TC_TRUE) {
        return hu;
      }
    }
    u64 x = lk_lctx_mk_cdecl_fresh(
      rt, &tc->lctx, &st->ngen, lk_ctor_get(ctor_ty.raw(), 0u), hd,
      lk_expr_binder_info(ctor_ty.raw()));
    if (x == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_x(rt, x);
    u64 nxt0 = lk_expr_instantiate1(rt, lk_ctor_get(ctor_ty.raw(), 2u), own_x.raw());
    if (nxt0 == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    lean::scoped_obj_ref own_nxt0(rt, nxt0);
    u64 nxt = lk_tc_whnf(tc, own_nxt0.raw());
    if (nxt == 0ULL) {
      return LK_TC_ERR;
    }
    ctor_ty.reset(nxt);
  }
  return LK_TC_TRUE;
}

/* Upstream `is_unit_like` (`type_checker.cpp:1128-1166`). */
extern \"C\" u32 lk_tc_is_unit_like(LkTypeChecker *tc, u64 t) {
  lean::ScopedRecDepth guard(tc);
  if (guard.ok() == 0u) {
    return LK_TC_ERR;
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  lean::ScopedLctx save_lctx(rt, &tc->lctx);
  u64 ind0 = lk_tc_unit_like_peel(tc, t);
  if (ind0 == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref ind(rt, ind0);
  lean::ScopedU64Vec args(&rt->mh);
  u64 head_i = args.collect_app_args(ind.raw());
  if (head_i == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  if (lk_obj_tag(head_i) != LK_EXPR_CONST) {
    return LK_TC_FALSE;
  }
  u64 i_name = lk_ctor_get(head_i, 0u);
  if (lk_tc_has_eta(tc, i_name) == 0u) {
    return LK_TC_FALSE;
  }
  u64 ctor_name = lk_tc_get_first_cnstr(tc, i_name);
  if (ctor_name == 0ULL) {
    return LK_TC_FALSE;
  }
  u64 ctor_ci = lk_env_find(pool, st->env, ctor_name);
  if (ctor_ci == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, t, 0ULL, ctor_name);
    return LK_TC_ERR;
  }
  u64 cty0 = lk_expr_instantiate_lparams(
    rt, pool, lk_cinfo_type(ctor_ci), lk_cinfo_lparams(ctor_ci), lk_ctor_get(head_i, 1u));
  if (cty0 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref ctor_ty(rt, cty0);
  u64 i = 0ULL;
  while (i < args.size()) {
    if (lk_obj_tag(ctor_ty.raw()) != LK_EXPR_FORALLE) {
      return LK_TC_FALSE;
    }
    u64 bd = lk_ctor_get(ctor_ty.raw(), 2u);
    lk_inc(bd);
    ctor_ty.reset(bd);
    i = i + 1ULL;
  }
  u64 cty1 = lk_expr_instantiate_rev(rt, ctor_ty.raw(), args.size(), args.data());
  if (cty1 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  ctor_ty.reset(cty1);
  return lk_tc_unit_like_check_ctor(tc, ctor_ty.raw());
}

/* Upstream `is_def_eq_unit_like` (`type_checker.cpp:1172-1177`). */
extern \"C\" u32 lk_tc_is_def_eq_unit_like(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *rt = tc->st->rt;
  u64 tt0 = lk_tc_infer(tc, t);
  if (tt0 == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_tt0(rt, tt0);
  u64 t_type = lk_tc_whnf(tc, own_tt0.raw());
  if (t_type == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_tt(rt, t_type);
  u32 ul = lk_tc_is_unit_like(tc, own_tt.raw());
  if (ul != LK_TC_TRUE) {
    return ul;
  }
  u64 s_type = lk_tc_infer(tc, s);
  if (s_type == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_st(rt, s_type);
  return lk_tc_is_def_eq_core(tc, own_tt.raw(), own_st.raw());
}

/* Helper: pre-`whnf_core` phase of `is_def_eq_core` (quick + Bool.true refl + proof_irrel). */
extern \"C\" u32 lk_tc_is_def_eq_core_pre(LkTypeChecker *tc, u64 t, u64 s) {
  LkRuntime *rt = tc->st->rt;
  u32 r = lk_tc_quick_is_def_eq(tc, t, s);
  if (r != LK_LBOOL_UNDEF) {
    return r;
  }
  /* Reflection fast path (`type_checker.cpp:1189-1193`). */
  if ((lk_expr_has_fvar(t) == 0u || tc->eager_reduce != 0u) &&
      lk_tc_is_bool_true(s) != 0u) {
    u64 wt = lk_tc_whnf(tc, t);
    if (wt == 0ULL) {
      return LK_LBOOL_ERR;
    }
    u32 bt = lk_tc_is_bool_true(wt);
    lk_dec(rt, wt);
    if (bt != 0u) {
      return LK_LBOOL_TRUE;
    }
  }
  return lk_tc_is_def_eq_proof_irrel(tc, t, s);
}

/* Helper: structural fallbacks of `is_def_eq_core` (app, eta, struct-eta, str-lit, unit-like). */
extern \"C\" u32 lk_tc_is_def_eq_core_fallbacks(LkTypeChecker *tc, u64 t_n, u64 s_n) {
  u32 a = lk_tc_is_def_eq_app(tc, t_n, s_n);
  if (a != LK_TC_FALSE) { return a; }
  u32 e1 = lk_tc_try_eta_expansion_core(tc, t_n, s_n);
  if (e1 != LK_TC_FALSE) { return e1; }
  u32 e2 = lk_tc_try_eta_expansion_core(tc, s_n, t_n);
  if (e2 != LK_TC_FALSE) { return e2; }
  u32 es1 = lk_tc_try_eta_struct_core(tc, t_n, s_n);
  if (es1 != LK_TC_FALSE) { return es1; }
  u32 es2 = lk_tc_try_eta_struct_core(tc, s_n, t_n);
  if (es2 != LK_TC_FALSE) { return es2; }
  u32 sl1 = lk_tc_try_string_lit_expansion_core(tc, t_n, s_n);
  if (sl1 != LK_LBOOL_UNDEF) {
    return (sl1 == LK_LBOOL_ERR) ? LK_TC_ERR : sl1;
  }
  u32 sl2 = lk_tc_try_string_lit_expansion_core(tc, s_n, t_n);
  if (sl2 != LK_LBOOL_UNDEF) {
    return (sl2 == LK_LBOOL_ERR) ? LK_TC_ERR : sl2;
  }
  return lk_tc_is_def_eq_unit_like(tc, t_n, s_n);
}

/* Helper: post-`lazy_delta_reduction` phase of `is_def_eq_core`. */
extern \"C\" u32 lk_tc_is_def_eq_core_post(LkTypeChecker *tc, u64 t_n, u64 s_n) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u32 tk = lk_obj_tag(t_n);
  u32 sk = lk_obj_tag(s_n);
  if (tk == LK_EXPR_CONST && sk == LK_EXPR_CONST &&
      lk_name_eq(pool, lk_ctor_get(t_n, 0u), lk_ctor_get(s_n, 0u)) != 0u) {
    u32 leq = lk_tc_level_list_equiv(tc, lk_ctor_get(t_n, 1u), lk_ctor_get(s_n, 1u));
    if (leq != LK_TC_FALSE) {
      return leq;
    }
  } else if (tk == LK_EXPR_FVAR && sk == LK_EXPR_FVAR &&
      lk_name_eq(pool, lk_ctor_get(t_n, 0u), lk_ctor_get(s_n, 0u)) != 0u) {
    return LK_TC_TRUE;
  } else if (tk == LK_EXPR_PROJ && sk == LK_EXPR_PROJ &&
      lk_name_eq(pool, lk_ctor_get(t_n, 0u), lk_ctor_get(s_n, 0u)) != 0u &&
      lk_nat_beq(pool, lk_ctor_get(t_n, 1u), lk_ctor_get(s_n, 1u)) != 0ULL) {
    u32 pr = lk_tc_lazy_delta_proj_reduction(
      tc, lk_ctor_get(t_n, 2u), lk_ctor_get(s_n, 2u),
      lk_ctor_get(t_n, 0u), lk_ctor_get(t_n, 1u));
    if (pr != LK_TC_FALSE) {
      return pr;
    }
  }
  u64 t_nn = lk_tc_whnf_core(tc, t_n, 0u, 0u);
  if (t_nn == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_tnn(rt, t_nn);
  u64 s_nn = lk_tc_whnf_core(tc, s_n, 0u, 0u);
  if (s_nn == 0ULL) {
    return LK_TC_ERR;
  }
  lean::scoped_obj_ref own_snn(rt, s_nn);
  if (own_tnn.raw() != t_n || own_snn.raw() != s_n) {
    return lk_tc_is_def_eq_core(tc, own_tnn.raw(), own_snn.raw());
  }
  return lk_tc_is_def_eq_core_fallbacks(tc, t_n, s_n);
}

/* Upstream `is_def_eq_core` (`type_checker.cpp:1179-1254`). */
extern \"C\" u32 lk_tc_is_def_eq_core(LkTypeChecker *tc, u64 t, u64 s) {
  lean::ScopedRecDepth guard(tc);
  if (guard.ok() == 0u) {
    return LK_TC_ERR;
  }
  lk_tc_sync_env(tc);
  LkRuntime *rt = tc->st->rt;
  u32 r = lk_tc_is_def_eq_core_pre(tc, t, s);
  if (r != LK_LBOOL_UNDEF) {
    return (r == LK_LBOOL_ERR) ? LK_TC_ERR : r;
  }
  u64 t_n0 = lk_tc_whnf_core(tc, t, 0u, 1u);
  if (t_n0 == 0ULL) {
    return LK_TC_ERR;
  }
  u64 s_n0 = lk_tc_whnf_core(tc, s, 0u, 1u);
  if (s_n0 == 0ULL) {
    lk_dec(rt, t_n0);
    return LK_TC_ERR;
  }
  lean::ScopedExprPair pair(rt, t_n0, s_n0);
  if (pair.ptr() == nullptr) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return LK_TC_ERR;
  }
  if (pair.first() != t || pair.second() != s) {
    r = lk_tc_quick_is_def_eq(tc, pair.first(), pair.second());
    if (r != LK_LBOOL_UNDEF) {
      return (r == LK_LBOOL_ERR) ? LK_TC_ERR : r;
    }
  }
  r = lk_tc_lazy_delta_reduction(tc, pair.ptr());
  if (r != LK_LBOOL_UNDEF) {
    return (r == LK_LBOOL_ERR) ? LK_TC_ERR : r;
  }
  return lk_tc_is_def_eq_core_post(tc, pair.first(), pair.second());
}

/* Upstream `is_def_eq` (`type_checker.cpp:1256-1261`). */
extern \"C\" u32 lk_tc_is_def_eq(LkTypeChecker *tc, u64 t, u64 s) {
  u32 r = lk_tc_is_def_eq_core(tc, t, s);
  if (r == LK_TC_TRUE) {
    LkTcState *st = tc->st;
    u32 ins = lk_expr_pset_insert(st->rt, st->pool, &st->defeq_success, t, s);
    if (ins == LK_RES_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
  }
  return r;
}
"

public section

run_cmd
  elabCpp0Module (some `lkTcDefEqSrc)
    (lkTcDefEqCppSrc1 ++ lkTcDefEqCppSrc2 ++ lkTcDefEqCppSrc3) (forceExpose := true)
    (emitWf := true) (pruneInline := true) (cyclic := true)

/-- All `27` C++0 definitional-equality functions. -/
@[expose] def lkTcDefEq_fns : List Fn :=
  lkTcDefEqSrc_fns

end

#guard lkTcDefEq_fns.length == 27
#guard lkTcDefEq_fns.all (fun f => f.as.length <= 6)

public section

theorem lkTcDefEq_fns_wf : ∀ f ∈ lkTcDefEq_fns, f.Wf :=
  lkTcDefEqSrc_fns_wf

end

private theorem lkTcDefEq_std3_bundle : True := by
  let _ := @lkTcDefEq_fns_wf
  trivial

#assert_std3 lkTcDefEq_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
