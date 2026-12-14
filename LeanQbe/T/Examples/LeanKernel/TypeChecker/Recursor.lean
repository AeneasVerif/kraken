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
# Quotient & Inductive Recursor Reduction (`TypeChecker/Recursor`)

100% architecture-free (`0` ISA imports, `<= std3`) faithful C++0 port of Lean `4.37.0`
`src/kernel/quot.h:39-70`, `src/kernel/inductive.h:28-135`, `src/kernel/inductive.cpp:68-110`,
and `type_checker::reduce_recursor` (`type_checker.cpp:382-396`):
- **`lk_tc_quot_reduce_rec`**: `Quot.lift` (`mk_pos = 5, arg_pos = 3`) & `Quot.ind`
  (`mk_pos = 4, arg_pos = 3`), gated on `lk_env_is_quot_init`, full `whnf` on major premise,
  and trailing over-applied argument forwarding.
- **`lk_tc_mk_nullary_cnstr` & `lk_tc_to_cnstr_when_k`**: K-axiom reduction (`Eq.rec`, `Acc.rec`,
  etc.) constructing the nullary constructor at the major type's parameters and verifying
  `is_def_eq(app_type, infer(new_cnstr_app))`.
- **`lk_tc_expand_eta_struct` & `lk_tc_to_cnstr_when_structure`**: structure-$\eta$ expansion
  `C.mk ps e.0 ... e.(n-1)` gated by `is_non_rec_structure`, `!is_constructor_app`, and the exact
  large-elimination check `rec_info.num_lparams != head(rec_val.all).num_lparams`.
- **`lk_tc_inductive_reduce_rec` & `lk_tc_reduce_recursor`**: `!is_prop(infer(major))` guard,
  `Nat`/`String` literal-to-constructor conversion, nested-inductive `nparams = major_args.size -
  rule.nfields`, and trailing over-applied argument forwarding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor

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
    throwError "TypeChecker.Recursor leaked arch imports: {arch.toList}"

public section

lk_cpp0! lkTcRecursorSrc "
#include \"lk_tc_engine.hpp\"

/* Upstream `quot_reduce_rec` (`src/kernel/quot.h:39-70`). */
extern \"C\" u64 lk_tc_quot_reduce_rec(LkTypeChecker *tc, u64 e) {
  u64 fn = lk_expr_get_app_fn(e);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u32 qk = lk_tc_is_quot_name(lk_ctor_get(fn, 0u));
  u64 mk_pos = 0ULL;
  if (qk == 2u) {
    mk_pos = 5ULL;
  } else if (qk == 3u) {
    mk_pos = 4ULL;
  } else {
    return 0ULL;
  }
  LkRuntime *rt = tc->st->rt;
  lean::ScopedU64Vec args(&rt->mh);
  if (args.collect_app_args(e) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (args.size() <= mk_pos) {
    return 0ULL;
  }
  /* Upstream `type_checker.cpp:384`: ALWAYS invokes full `whnf` on Quot major premise! */
  u64 mk = lk_tc_whnf(tc, args.get(mk_pos));
  if (mk == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_mk(rt, mk);
  u64 mk_fn = lk_expr_get_app_fn(own_mk.raw());
  if (lk_obj_tag(mk_fn) != LK_EXPR_CONST ||
      lk_tc_is_quot_name(lk_ctor_get(mk_fn, 0u)) != 1u ||
      lk_expr_get_app_num_args(own_mk.raw()) != 3ULL) {
    return 0ULL;
  }
  u64 f = args.get(3ULL);
  u64 a = lk_ctor_get(own_mk.raw(), 1u);
  lk_inc(f);
  lk_inc(a);
  u64 r = lk_expr_mk_app(rt, f, a);
  if (r == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 elim_arity = mk_pos + 1ULL;
  if (args.size() > elim_arity) {
    r = lk_tc_mk_app_slice(rt, r, args.data(), elim_arity, args.size() - elim_arity);
    if (r == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
  }
  return r;
}

/* Upstream `mk_nullary_cnstr` (`src/kernel/inductive.cpp:76-85`). */
extern \"C\" u64 lk_tc_mk_nullary_cnstr(LkTypeChecker *tc, u64 type, u64 num_params) {
  LkRuntime *rt = tc->st->rt;
  lean::ScopedU64Vec args(&rt->mh);
  u64 d = args.collect_app_args(type);
  if (d == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (lk_obj_tag(d) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 cnstr_name = lk_tc_get_first_cnstr(tc, lk_ctor_get(d, 0u));
  if (cnstr_name == 0ULL) {
    return 0ULL;
  }
  u64 lvls = lk_ctor_get(d, 1u);
  lk_inc(cnstr_name);
  lk_inc(lvls);
  u64 c = lk_expr_mk_const(rt, cnstr_name, lvls);
  if (c == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 cnt = (num_params < args.size()) ? num_params : args.size();
  u64 r = lk_tc_mk_app_slice(rt, c, args.data(), 0ULL, cnt);
  if (r == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  return r;
}

/* Upstream `to_cnstr_when_K` (`src/kernel/inductive.h:29-48`). Returns owned expr or `0ULL` err. */
extern \"C\" u64 lk_tc_to_cnstr_when_k(
    LkTypeChecker *tc, u64 rec_val, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 e_ty = lk_tc_infer(tc, e);
  if (e_ty == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_e_ty(rt, e_ty);
  u64 app_type = (cheap_rec != 0u)
    ? lk_tc_whnf_core(tc, own_e_ty.raw(), cheap_rec, cheap_proj)
    : lk_tc_whnf(tc, own_e_ty.raw());
  if (app_type == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_app_type(rt, app_type);
  u64 app_type_i = lk_expr_get_app_fn(own_app_type.raw());
  u64 major_ind = lk_rec_val_get_major_induct(rec_val);
  if (lk_obj_tag(app_type_i) != LK_EXPR_CONST ||
      lk_name_eq(pool, lk_ctor_get(app_type_i, 0u), major_ind) == 0u) {
    lk_inc(e);
    return e;
  }
  u64 nparams = lk_nat_to_u64_sat(lk_rec_val_nparams(rec_val));
  if (lk_expr_has_expr_mvar(own_app_type.raw()) != 0u) {
    lean::ScopedU64Vec at_args(&rt->mh);
    if (at_args.collect_app_args(own_app_type.raw()) == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 i = nparams;
    while (i < at_args.size()) {
      if (lk_expr_has_expr_mvar(at_args.get(i)) != 0u) {
        lk_inc(e);
        return e;
      }
      i = i + 1ULL;
    }
  }
  u64 new_cnstr = lk_tc_mk_nullary_cnstr(tc, own_app_type.raw(), nparams);
  if (tc->diag.err != LK_ERR_OK) {
    if (new_cnstr != 0ULL) { lk_dec(rt, new_cnstr); }
    return 0ULL;
  }
  if (new_cnstr == 0ULL) {
    lk_inc(e);
    return e;
  }
  lean::scoped_obj_ref own_new_c(rt, new_cnstr);
  u64 new_type = lk_tc_infer(tc, own_new_c.raw());
  if (new_type == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_new_ty(rt, new_type);
  u32 deq = lk_tc_is_def_eq(tc, own_app_type.raw(), own_new_ty.raw());
  if (deq == LK_TC_ERR) {
    return 0ULL;
  }
  if (deq == LK_TC_FALSE) {
    lk_inc(e);
    return e;
  }
  return own_new_c.steal();
}

/* Upstream `expand_eta_struct` (`src/kernel/inductive.cpp:87-100`). */
extern \"C\" u64 lk_tc_expand_eta_struct(LkTypeChecker *tc, u64 e_type, u64 e) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  lean::ScopedU64Vec args(&rt->mh);
  u64 ind = args.collect_app_args(e_type);
  if (ind == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (lk_obj_tag(ind) != LK_EXPR_CONST) {
    lk_inc(e);
    return e;
  }
  u64 i_name = lk_ctor_get(ind, 0u);
  u64 ctor_name = lk_tc_get_first_cnstr(tc, i_name);
  if (ctor_name == 0ULL) {
    lk_inc(e);
    return e;
  }
  u64 ctor_ci = lk_env_find(st->pool, st->env, ctor_name);
  if (ctor_ci == 0ULL || lk_cinfo_is_ctor(ctor_ci) == 0u) {
    lk_inc(e);
    return e;
  }
  u64 ctor_val = lk_cinfo_val(ctor_ci);
  u64 nparams = lk_nat_to_u64_sat(lk_ctor_val_nparams(ctor_val));
  u64 nfields = lk_nat_to_u64_sat(lk_ctor_val_nfields(ctor_val));
  u64 lvls = lk_ctor_get(ind, 1u);
  lk_inc(ctor_name);
  lk_inc(lvls);
  u64 c = lk_expr_mk_const(rt, ctor_name, lvls);
  if (c == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 cnt = (nparams < args.size()) ? nparams : args.size();
  u64 res0 = lk_tc_mk_app_slice(rt, c, args.data(), 0ULL, cnt);
  if (res0 == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  lean::scoped_obj_ref own_res(rt, res0);
  u64 i = 0ULL;
  while (i < nfields) {
    lk_inc(i_name);
    lk_inc(e);
    u64 pr = lk_expr_mk_proj(rt, i_name, lk_box(i), e);
    if (pr == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 nxt = lk_expr_mk_app(rt, own_res.steal(), pr);
    if (nxt == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    own_res.reset(nxt);
    i = i + 1ULL;
  }
  return own_res.steal();
}

/* Upstream `to_cnstr_when_structure` (`src/kernel/inductive.h:61-87`). */
extern \"C\" u64 lk_tc_to_cnstr_when_structure(
    LkTypeChecker *tc, u64 rec_info, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 rec_val = lk_cinfo_val(rec_info);
  u64 induct_name = lk_rec_val_get_major_induct(rec_val);
  if (lk_tc_is_non_rec_structure(tc, induct_name) == 0u ||
      lk_tc_is_constructor_app(tc, e) != 0u) {
    lk_inc(e);
    return e;
  }
  u64 e_ty0 = lk_tc_infer(tc, e);
  if (e_ty0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_ty0(rt, e_ty0);
  u64 e_type = (cheap_rec != 0u)
    ? lk_tc_whnf_core(tc, own_ty0.raw(), cheap_rec, cheap_proj)
    : lk_tc_whnf(tc, own_ty0.raw());
  if (e_type == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_ty(rt, e_type);
  u64 fn = lk_expr_get_app_fn(own_ty.raw());
  if (lk_obj_tag(fn) != LK_EXPR_CONST ||
      lk_name_eq(pool, lk_ctor_get(fn, 0u), induct_name) == 0u) {
    lk_inc(e);
    return e;
  }
  u64 all = lk_rec_val_all(rec_val);
  if ((all & LK_SCALAR_MASK) != 0ULL) {
    lk_inc(e);
    return e;
  }
  u64 head_ind = lk_env_find(pool, st->env, lk_list_head(all));
  if (head_ind == 0ULL) {
    lk_inc(e);
    return e;
  }
  /* Large-elimination guard (`inductive.h:84`): skip eta for non-singleton propositions. */
  if (lk_cinfo_num_lparams(rec_info) == lk_cinfo_num_lparams(head_ind)) {
    lk_inc(e);
    return e;
  }
  return lk_tc_expand_eta_struct(tc, own_ty.raw(), e);
}

/* Helper: normalize recursor major premise (K-red, whnf if !Prop, lit->ctor, struct-eta). */
extern \"C\" u64 lk_tc_induct_norm_major(
    LkTypeChecker *tc, u64 rec_info, u64 major0, u32 cheap_rec, u32 cheap_proj) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 rec_val = lk_cinfo_val(rec_info);
  lk_inc(major0);
  lean::scoped_obj_ref major(rt, major0);
  if (lk_rec_val_k(rec_val) != 0u) {
    u64 mk = lk_tc_to_cnstr_when_k(tc, rec_val, major.raw(), cheap_rec, cheap_proj);
    if (mk == 0ULL) {
      return 0ULL;
    }
    major.reset(mk);
  }
  u64 mty = lk_tc_infer(tc, major.raw());
  if (mty == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_mty(rt, mty);
  u32 is_p = lk_tc_is_prop(tc, own_mty.raw());
  if (is_p == LK_TC_ERR) {
    return 0ULL;
  }
  if (is_p == LK_TC_FALSE) {
    u64 wm = (cheap_rec != 0u)
      ? lk_tc_whnf_core(tc, major.raw(), cheap_rec, cheap_proj)
      : lk_tc_whnf(tc, major.raw());
    if (wm == 0ULL) {
      return 0ULL;
    }
    major.reset(wm);
  }
  if (lk_obj_tag(major.raw()) == LK_EXPR_LIT) {
    u64 lit = lk_ctor_get(major.raw(), 0u);
    if (lk_obj_tag(lit) == LK_LIT_NAT) {
      u64 nc = lk_nat_lit_to_ctor(rt, pool, major.raw());
      if (nc == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      major.reset(nc);
    } else {
      u64 sc = lk_str_lit_to_ctor(rt, major.raw());
      if (sc == 0ULL) {
        lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        return 0ULL;
      }
      lean::scoped_obj_ref own_sc(rt, sc);
      u64 wsc = (cheap_rec != 0u)
        ? lk_tc_whnf_core(tc, own_sc.raw(), cheap_rec, cheap_proj)
        : lk_tc_whnf(tc, own_sc.raw());
      if (wsc == 0ULL) {
        return 0ULL;
      }
      major.reset(wsc);
    }
  } else {
    u64 sm = lk_tc_to_cnstr_when_structure(tc, rec_info, major.raw(), cheap_rec, cheap_proj);
    if (sm == 0ULL) {
      return 0ULL;
    }
    major.reset(sm);
  }
  return major.steal();
}

/* Upstream `inductive_reduce_rec` (`src/kernel/inductive.h:90-135`). */
extern \"C\" u64 lk_tc_inductive_reduce_rec(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  u64 rec_fn = lk_expr_get_app_fn(e);
  if (lk_obj_tag(rec_fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  LkTcState *st = tc->st;
  LkEnv *env = st->env;
  if ((u64)env == 0ULL) {
    return 0ULL;
  }
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 rec_info = lk_env_find(pool, env, lk_ctor_get(rec_fn, 0u));
  if (rec_info == 0ULL || lk_cinfo_is_rec(rec_info) == 0u) {
    return 0ULL;
  }
  lean::ScopedU64Vec rec_args(&rt->mh);
  if (rec_args.collect_app_args(e) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 rec_val = lk_cinfo_val(rec_info);
  u64 major_idx = lk_rec_val_get_major_idx(rec_val);
  if (major_idx >= rec_args.size()) {
    return 0ULL;
  }
  u64 major_raw = lk_tc_induct_norm_major(
    tc, rec_info, rec_args.get(major_idx), cheap_rec, cheap_proj);
  if (major_raw == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref major(rt, major_raw);
  u64 rule = lk_tc_get_rec_rule_for(tc, rec_val, major.raw());
  if (rule == 0ULL) {
    return 0ULL;
  }
  lean::ScopedU64Vec major_args(&rt->mh);
  if (major_args.collect_app_args(major.raw()) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 rule_nfields = lk_nat_to_u64_sat(lk_rec_rule_nfields(rule));
  if (rule_nfields > major_args.size()) {
    return 0ULL;
  }
  u64 rec_us = lk_ctor_get(rec_fn, 1u);
  u64 rec_lps = lk_cinfo_lparams(rec_info);
  if (lk_list_length(rec_us) != lk_list_length(rec_lps)) {
    return 0ULL;
  }
  u64 rhs = lk_expr_instantiate_lparams(rt, pool, lk_rec_rule_rhs(rule), rec_lps, rec_us);
  if (rhs == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 n_pmm = lk_nat_to_u64_sat(lk_rec_val_nparams(rec_val)) +
              lk_nat_to_u64_sat(lk_rec_val_nmotives(rec_val)) +
              lk_nat_to_u64_sat(lk_rec_val_nminors(rec_val));
  rhs = lk_tc_mk_app_slice(rt, rhs, rec_args.data(), 0ULL, n_pmm);
  if (rhs == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  u64 nparams_ctor = major_args.size() - rule_nfields;
  rhs = lk_tc_mk_app_slice(rt, rhs, major_args.data(), nparams_ctor, rule_nfields);
  if (rhs == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  if (rec_args.size() > major_idx + 1ULL) {
    u64 nextra = rec_args.size() - major_idx - 1ULL;
    rhs = lk_tc_mk_app_slice(rt, rhs, rec_args.data(), major_idx + 1ULL, nextra);
    if (rhs == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
  }
  return rhs;
}

/* Upstream `type_checker::reduce_recursor` (`type_checker.cpp:382-396`). */
extern \"C\" u64 lk_tc_reduce_recursor(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkEnv *env = tc->st->env;
  if ((u64)env != 0ULL && lk_env_is_quot_init(env) != 0u) {
    u64 qr = lk_tc_quot_reduce_rec(tc, e);
    if (qr != 0ULL || tc->diag.err != LK_ERR_OK) {
      return qr;
    }
  }
  return lk_tc_inductive_reduce_rec(tc, e, cheap_rec, cheap_proj);
}
"

/-- All `8` C++0 recursor reduction functions (`Quot` + `Inductive` iota/K/struct-η). -/
@[expose] def lkTcRecursor_fns : List Fn :=
  lkTcRecursorSrc_fns

end

#guard lkTcRecursor_fns.length == 8
#guard lkTcRecursor_fns.all (fun f => f.as.length <= 6)

public section

theorem lkTcRecursor_fns_wf : ∀ f ∈ lkTcRecursor_fns, f.Wf :=
  lkTcRecursorSrc_fns_wf

end

private theorem lkTcRecursor_std3_bundle : True := by
  let _ := @lkTcRecursor_fns_wf
  trivial

#assert_std3 lkTcRecursor_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
