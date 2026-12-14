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
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Scc
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Native.Std3Guard

/-!
# Quotient & Inductive Recursor Reduction (`TypeChecker/Recursor`, `c0++1`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`) 1:1 `c0++1` port of
Lean `4.38.0` (`6cb9bf8b09`) `src/kernel/quot.h:39-70`, `src/kernel/inductive.h:27-116`,
`src/kernel/inductive.cpp:74-97`, and `type_checker::{inductive_reduce_recursor, reduce_recursor}`
(`src/kernel/type_checker.cpp:377-397`):
- **`tc_quot_reduce_rec` / `lk_tc_quot_reduce_rec`**: `Quot.lift` (`mk_pos = 5, arg_pos = 3`) &
  `Quot.ind` (`mk_pos = 4, arg_pos = 3`), full `whnf` on major premise, and trailing over-applied
  argument forwarding.
- **`tc_mk_nullary_cnstr` & `tc_to_cnstr_when_K`** (P1-6): takes `binduct_val` directly (zero
  removed 4.37 `has_expr_mvar` loop), constructs the nullary constructor at the major type's
  parameters, and checks `is_def_eq(app_type, infer(new_cnstr_app))`.
- **`tc_expand_eta_struct` & `tc_to_cnstr_when_structure`** (P0-B5, P1-6): structure-$\eta$
  expansion `C.mk ps e.0 ... e.(n-1)` gated directly by `induct_val.has_eta()` and
  `!is_constructor_app`.
- **`tc_inductive_reduce_rec` & `tc_reduce_recursor`** (P0-B4, P1-6): early `!rules.is_cons()` and
  `!induct_val.has_large_elim()` exits before normalizing `major`, inlined major normalization
  (K-reduction, `!is_prop(infer(major))`, `Nat`/`String` literal conversion, structure-$\eta$),
  nested-inductive `nparams = major_args.size - rule.nfields`, and trailing argument forwarding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "TypeChecker.Recursor leaked forbidden imports: {bad.toList}"

public section

lk_c0pp1_cyclic! lkTcRecursorSrc "
#include \"lk_tc_c0pp1.hpp\"

namespace lean {

static constexpr u32 TC_CHEAP_REC  = 1u;
static constexpr u32 TC_CHEAP_PROJ = 2u;

static inline u32 tc_pack_cheap(bool cheap_rec, bool cheap_proj) {
  return (cheap_rec ? TC_CHEAP_REC : 0u) | (cheap_proj ? TC_CHEAP_PROJ : 0u);
}

static inline expected<expr, KernelErr> tc_whnf_ext(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_whnf(tc, e.raw()));
}

static inline expected<expr, KernelErr> tc_whnf_major_ext(
    LkTypeChecker *tc, bexpr e, u32 cheap_flags) {
  u32 cr = ((cheap_flags & TC_CHEAP_REC) != 0u) ? 1u : 0u;
  u32 cp = ((cheap_flags & TC_CHEAP_PROJ) != 0u) ? 1u : 0u;
  u64 raw = (cr != 0u)
    ? lk_tc_whnf_core(tc, e.raw(), cr, cp)
    : lk_tc_whnf(tc, e.raw());
  return adopt_tc_res(tc, raw);
}

static inline expected<expr, KernelErr> tc_infer_ext(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_infer(tc, e.raw()));
}

static inline expected<bool, KernelErr> tc_is_def_eq_ext(
    LkTypeChecker *tc, bexpr t, bexpr s) {
  u32 r = lk_tc_is_def_eq(tc, t.raw(), s.raw());
  if (r == LK_TC_ERR) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
    return expected<bool, KernelErr>::err(code);
  }
  return expected<bool, KernelErr>::ok(r != LK_TC_FALSE);
}

static inline expected<bool, KernelErr> tc_is_prop_ext(LkTypeChecker *tc, bexpr e) {
  u32 r = lk_tc_is_prop(tc, e.raw());
  if (r == LK_TC_ERR) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_OTHER);
    return expected<bool, KernelErr>::err(code);
  }
  return expected<bool, KernelErr>::ok(r != LK_TC_FALSE);
}

/* Upstream: src/kernel/quot.h:39-70 @ 6cb9bf8b09 (quot_reduce_rec) [DIV-EXN, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_quot_reduce_rec(LkTypeChecker *tc, bexpr e) {
  bexpr fn = e.get_app_fn();
  if (!fn.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  u32 qk = lk_tc_is_quot_name(fn.const_name().raw());
  u64 mk_pos = 0ULL;
  u64 arg_pos = 3ULL;
  if (qk == 2u) {
    mk_pos = 5ULL;
  } else if (qk == 3u) {
    mk_pos = 4ULL;
  } else {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  ScopedU64Vec args;
  u64 head = args.collect_app_args(e.raw());
  if (head == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  if (args.size() <= mk_pos) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  /* Upstream `type_checker.cpp:389`: ALWAYS invokes full `whnf` on Quot major premise! */
  TRY(expr mk, tc_whnf_ext(tc, args.get_expr(mk_pos)));
  bexpr mk_fn = mk.get_app_fn();
  if (!mk_fn.is_const() ||
      lk_tc_is_quot_name(mk_fn.const_name().raw()) != 1u ||
      mk.get_app_num_args() != 3ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bexpr f = args.get_expr(arg_pos);
  bexpr a = mk.app_arg();
  TRY(expr r, adopt_tc_expr(tc, lk_expr_mk_app(__lk_rt, f.inc_raw(), a.inc_raw())));
  u64 elim_arity = mk_pos + 1ULL;
  if (args.size() > elim_arity) {
    u64 r2 = lk_tc_mk_app_slice(
      __lk_rt, r.steal(), args.data(), elim_arity, args.size() - elim_arity);
    if (r2 == 0ULL) {
      return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
    }
    r.reset_adopt(r2);
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(r)));
}

/* Upstream: src/kernel/inductive.cpp:74-82 @ 6cb9bf8b09 (mk_nullary_cnstr) [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_mk_nullary_cnstr(
    LkTypeChecker *tc, binduct_val induct_val, bexpr type, u64 num_params) {
  ScopedU64Vec args;
  u64 d_raw = args.collect_app_args(type.raw());
  if (d_raw == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr d(d_raw);
  if (!d.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  blist ctors = induct_val.ctors();
  if (!ctors.is_cons()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bname cnstr_name(ctors.head_raw());
  blist lvls = d.const_levels();
  TRY(expr c, adopt_tc_expr(
    tc, lk_expr_mk_const(__lk_rt, cnstr_name.inc_raw(), lvls.inc_raw())));
  args.shrink(num_params);
  u64 r = lk_tc_mk_app_slice(__lk_rt, c.steal(), args.data(), 0ULL, args.size());
  if (r == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(expr::adopt(r)));
}

/* Upstream: src/kernel/inductive.h:31-43 @ 6cb9bf8b09 (to_cnstr_when_K) [DIV-EXN] */
expected<expr, KernelErr> tc_to_cnstr_when_K(
    LkTypeChecker *tc, binduct_val induct_val, u64 num_params, bexpr e, u32 cheap_flags) {
  TRY(expr e_ty, tc_infer_ext(tc, e));
  TRY(expr app_type, tc_whnf_major_ext(tc, e_ty.ref(), cheap_flags));
  bexpr app_type_i = app_type.get_app_fn();
  if (!app_type_i.is_const() ||
      !app_type_i.const_name().eq(tc->st->pool, induct_val.name())) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  TRY(optional<expr> new_cnstr_opt,
      tc_mk_nullary_cnstr(tc, induct_val, app_type.ref(), num_params));
  if (!new_cnstr_opt.has_value()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  expr new_cnstr_app = std::move(new_cnstr_opt).value_unchecked();
  TRY(expr new_type, tc_infer_ext(tc, new_cnstr_app.ref()));
  TRY(bool deq, tc_is_def_eq_ext(tc, app_type.ref(), new_type.ref()));
  if (!deq) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  return expected<expr, KernelErr>::ok(std::move(new_cnstr_app));
}

/* Upstream: src/kernel/inductive.cpp:84-97 @ 6cb9bf8b09 (expand_eta_struct) [DIV-EXN] */
expected<expr, KernelErr> tc_expand_eta_struct(
    LkTypeChecker *tc, binduct_val induct_val, bexpr e_type, bexpr e) {
  ScopedU64Vec args;
  u64 ind_raw = args.collect_app_args(e_type.raw());
  if (ind_raw == 0ULL) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr ind(ind_raw);
  if (!ind.is_const()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  blist ctors = induct_val.ctors();
  if (!ctors.is_cons()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  bname ctor_name(ctors.head_raw());
  TRY(bcinfo ctor_ci, tc_get_cinfo(tc, ctor_name));
  if (!ctor_ci.is_ctor()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  bctor_val ctor_val = ctor_ci.to_ctor_val();
  u64 nparams = ctor_val.nparams_u64();
  u64 nfields = ctor_val.nfields_u64();
  bname i_name = ind.const_name();
  blist lvls = ind.const_levels();
  TRY(expr c, adopt_tc_expr(
    tc, lk_expr_mk_const(__lk_rt, ctor_name.inc_raw(), lvls.inc_raw())));
  args.shrink(nparams);
  TRY(expr result, adopt_tc_expr(
    tc, lk_tc_mk_app_slice(__lk_rt, c.steal(), args.data(), 0ULL, args.size())));
  u64 i = 0ULL;
  while (i < nfields) {
    TRY(expr pr, adopt_tc_expr(
      tc, lk_expr_mk_proj(__lk_rt, i_name.inc_raw(), lk_box(i), e.inc_raw())));
    u64 nxt = lk_expr_mk_app(__lk_rt, result.steal(), pr.steal());
    if (nxt == 0ULL) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    result.reset_adopt(nxt);
    i = i + 1ULL;
  }
  return expected<expr, KernelErr>::ok(std::move(result));
}

/* Upstream: src/kernel/inductive.h:55-64 @ 6cb9bf8b09 (to_cnstr_when_structure) [DIV-EXN] */
expected<expr, KernelErr> tc_to_cnstr_when_structure(
    LkTypeChecker *tc, binduct_val induct_val, bexpr e, u32 cheap_flags) {
  if (!induct_val.has_eta() || lk_tc_is_constructor_app(tc, e.raw()) != 0u) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  TRY(expr e_ty0, tc_infer_ext(tc, e));
  TRY(expr e_type, tc_whnf_major_ext(tc, e_ty0.ref(), cheap_flags));
  bexpr fn = e_type.get_app_fn();
  if (!fn.is_const() || !fn.const_name().eq(tc->st->pool, induct_val.name())) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  return tc_expand_eta_struct(tc, induct_val, e_type.ref(), e);
}

/* Upstream: src/kernel/inductive.h:66-116, src/kernel/type_checker.cpp:377-383 @ 6cb9bf8b09
   (inductive_reduce_rec / type_checker::inductive_reduce_recursor) [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_inductive_reduce_rec(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  bexpr rec_fn = e.get_app_fn();
  if (!rec_fn.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bcinfo rec_info = tc_find_cinfo(tc, rec_fn.const_name());
  if (rec_info.is_null() || !rec_info.is_rec()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  brec_val rec_val = rec_info.to_rec_val();
  if (!rec_val.rules().is_cons()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bcinfo induct_ci = tc_find_cinfo(tc, rec_val.major_induct());
  if (induct_ci.is_null() || !induct_ci.is_induct()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  binduct_val induct_val = induct_ci.to_induct_val();
  if (!induct_val.has_large_elim()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  ScopedU64Vec rec_args;
  u64 rec_hd = rec_args.collect_app_args(e.raw());
  if (rec_hd == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  u64 major_idx = rec_val.major_idx();
  if (major_idx >= rec_args.size()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  u32 cheap_flags = tc_pack_cheap(cheap_rec, cheap_proj);
  expr major = rec_args.get_expr(major_idx).to_owned();
  if (rec_val.is_k()) {
    u64 nparams = lk_nat_to_u64_sat(rec_val.nparams());
    TRY(expr mk, tc_to_cnstr_when_K(tc, induct_val, nparams, major.ref(), cheap_flags));
    major.reset_adopt(mk.steal());
  }
  {
    TRY(expr mty, tc_infer_ext(tc, major.ref()));
    TRY(bool is_p, tc_is_prop_ext(tc, mty.ref()));
    if (!is_p) {
      TRY(expr wm, tc_whnf_major_ext(tc, major.ref(), cheap_flags));
      major.reset_adopt(wm.steal());
    }
  }
  if (major.is_lit()) {
    if (major.ref().lit_val().tag() == LK_LIT_NAT) {
      TRY(expr nc, adopt_tc_expr(
        tc, lk_nat_lit_to_ctor(__lk_rt, tc->st->pool, major.raw())));
      major.reset_adopt(nc.steal());
    } else {
      TRY(expr sc, adopt_tc_expr(tc, lk_str_lit_to_ctor(__lk_rt, major.raw())));
      TRY(expr wsc, tc_whnf_major_ext(tc, sc.ref(), cheap_flags));
      major.reset_adopt(wsc.steal());
    }
  } else {
    TRY(expr sm, tc_to_cnstr_when_structure(tc, induct_val, major.ref(), cheap_flags));
    major.reset_adopt(sm.steal());
  }
  brec_rule rule(lk_tc_get_rec_rule_for(tc, rec_val.raw(), major.raw()));
  if (rule.is_null()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  ScopedU64Vec major_args;
  u64 major_hd = major_args.collect_app_args(major.raw());
  if (major_hd == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  u64 rule_nfields = rule.nfields_u64();
  if (rule_nfields > major_args.size()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  blist rec_us = rec_fn.const_levels();
  blist rec_lps = rec_info.lparams();
  if (rec_us.length() != rec_lps.length()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr rhs, adopt_tc_expr(tc, lk_expr_instantiate_lparams(
    __lk_rt, tc->st->pool, rule.rhs().raw(), rec_lps.raw(), rec_us.raw())));
  u64 n_pmm = lk_nat_to_u64_sat(rec_val.nparams()) +
              lk_nat_to_u64_sat(rec_val.nmotives()) +
              lk_nat_to_u64_sat(rec_val.nminors());
  u64 r1 = lk_tc_mk_app_slice(__lk_rt, rhs.steal(), rec_args.data(), 0ULL, n_pmm);
  if (r1 == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  rhs.reset_adopt(r1);
  u64 nparams_ctor = major_args.size() - rule_nfields;
  u64 r2 = lk_tc_mk_app_slice(
    __lk_rt, rhs.steal(), major_args.data(), nparams_ctor, rule_nfields);
  if (r2 == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  rhs.reset_adopt(r2);
  if (rec_args.size() > major_idx + 1ULL) {
    u64 nextra = rec_args.size() - major_idx - 1ULL;
    u64 r3 = lk_tc_mk_app_slice(
      __lk_rt, rhs.steal(), rec_args.data(), major_idx + 1ULL, nextra);
    if (r3 == 0ULL) {
      return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
    }
    rhs.reset_adopt(r3);
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(rhs)));
}

/* Upstream: src/kernel/type_checker.cpp:387-397 @ 6cb9bf8b09 (type_checker::reduce_recursor)
   [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_reduce_recursor(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  LkEnv *env = tc->st->env;
  if (env != nullptr && lk_env_is_quot_init(env) != 0u) {
    TRY(optional<expr> qr, tc_quot_reduce_rec(tc, e));
    if (qr.has_value()) {
      return expected<optional<expr>, KernelErr>::ok(std::move(qr));
    }
  }
  return tc_inductive_reduce_rec(tc, e, cheap_rec, cheap_proj);
}

} // namespace lean

/* ---- Pinned `extern \"C\"` C ABI Entrypoints (<= 15 lines each) ---- */

extern \"C\" u64 lk_tc_quot_reduce_rec(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_quot_reduce_rec(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_mk_nullary_cnstr(
    LkTypeChecker *tc, u64 induct_val, u64 type, u64 num_params) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_mk_nullary_cnstr(tc, lean::binduct_val(induct_val), lean::bexpr(type), num_params);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_to_cnstr_when_k(
    LkTypeChecker *tc, u64 induct_val, u64 num_params, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  u32 flags = lean::tc_pack_cheap(cheap_rec != 0u, cheap_proj != 0u);
  expected<lean::expr, lean::KernelErr> res = lean::tc_to_cnstr_when_K(
    tc, lean::binduct_val(induct_val), num_params, lean::bexpr(e), flags);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_expand_eta_struct(
    LkTypeChecker *tc, u64 induct_val, u64 e_type, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_expand_eta_struct(
    tc, lean::binduct_val(induct_val), lean::bexpr(e_type), lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_to_cnstr_when_structure(
    LkTypeChecker *tc, u64 induct_val, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  u32 flags = lean::tc_pack_cheap(cheap_rec != 0u, cheap_proj != 0u);
  expected<lean::expr, lean::KernelErr> res = lean::tc_to_cnstr_when_structure(
    tc, lean::binduct_val(induct_val), lean::bexpr(e), flags);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_inductive_reduce_rec(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_inductive_reduce_rec(tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_reduce_recursor(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_reduce_recursor(tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}
"

/-- All `14` `c0++1` recursor reduction functions (`7` `namespace lean` + `7` `extern "C"`). -/
@[expose] def lkTcRecursor_fns : List Fn :=
  lkTcRecursorSrc_fns

end

#guard lkTcRecursor_fns.length == 14
#guard lkTcRecursor_fns.all Fn.noStackAlloc
#guard lkTcRecursor_fns.all (fun f => f.as.length <= 6)
#guard lkTcRecursor_fns.all (fun f => f.checkCallsOk f.callees [])

public section

theorem lkTcRecursor_fns_wf : ∀ f ∈ lkTcRecursor_fns, f.Wf :=
  lkTcRecursorSrc_fns_wf

end

private theorem lkTcRecursor_std3_bundle : True := by
  let _ := @lkTcRecursor_fns_wf
  trivial

#assert_std3 lkTcRecursor_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
