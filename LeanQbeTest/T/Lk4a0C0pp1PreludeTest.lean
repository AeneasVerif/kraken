/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
import LeanQbe.T.Examples.LeanKernel.Env.Inductive
import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.Inductive
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

/-!
# Wave 4a.0 `c0++1` Prelude & TypeChecker Header Verification (`Lk4a0C0pp1PreludeTest`)

End-to-end verification of `Env/C0pp1Prelude.lean` (`lk_c0pp1_prelude.hpp`, `lk_c0pp1!`,
`lk_c0pp1_cyclic!`, `elabLkC0pp1`) and `TypeChecker/State.lean` (`lk_tc_c0pp1.hpp`):
1. **Structural & ABI Guards**: `Fn.noStackAlloc = true`, `<= 6` param slots, and `0` ISA imports
   across every generated `c0++1` function (acyclic, cyclic, and `elabLkC0pp1`).
2. **All Frozen Primitives Tested Live (`FlatInterp`, unfused & fused `FastInterp.RB64`, and
   `PrintC` C99 with `-fsanitize=address,undefined`)**:
   - All 12 borrowed 8B `.regHandle` views (`bobj`..`bdecl`) + Lean `4.38.0` flags
     (`is_impredicative`, `is_k`, `has_projections`, `has_eta`, `has_large_elim`,
     `has_value(allow_opaque)`, `value_or_null(allow_opaque)`).
   - All 8 owned 8B `.regHandle` RAII handles (`owned_obj`..`obj_list`), `expected<expr, E>`,
     `expected<optional<expr>, E>`, `expected<bool, E>`, `expected<u32, E>`, `expected<void, E>`,
     `TRY`/`TRY_VOID` unwinding, zero-copy `std::move(res).value()`, and `live_objs == 0`.
   - `lk_tc_c0pp1.hpp` helpers: `tc_fail`, `tc_fail_oom`, `tc_ensure_err`, `adopt_tc_expr`,
     3-valued `tc_has_eta` (`LK_ERR_UNKNOWN_CONSTANT` on missing decl, P1-7), `tc_has_large_elim`,
     `ScopedRecDepth`, `ScopedEagerReduce`, `ScopedLparams`.
   - `.sroa` RAII guards: `ExprPair` (`16B`, 0 malloc), `NamePair` (`16B`), `ScopedLctxCtx` (`24B`),
     `ScopedObjVec` (`24B`), `ScopedU64Vec` (`24B`), `ScopedAxiomDecls` (`24B`, #16649 erase on
     early `TRY`), `ScopedEnvRollback` (`32B`, both rollback and commit paths).
   - `lean::replace_expr(bexpr, fn, use_cache)` with a **`k = 3` capture lambda** (`<= 6` slots,
     `noStackAlloc`, cached & uncached & callback-error rollback, `live_objs == 0`).
   - Mutually recursive `lk_c0pp1_cyclic!` module.
3. **FrameCalc V2.9 WP Proofs (`<= std3`, `C191`-clean, `#assert_std3`)**:
   - Proves `lean__wp_mk_bvar_step_wp`, `lean__wp_try_app_wp`, and thin `extern "C"` wrapper
     `lk4a0_wp_entry_wp` directly on `lk_c0pp1!`-exposed `*_body` definitions, confirming
     `forceExpose := true`, branchless RAII unwinding, and zero redundant `lk_inc` via
     `std::move(res).value()`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4a0C0pp1PreludeTest

open _root_.Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4a0C0pp1PreludeTest leaked arch imports: {arch.toList}"

/-! ## 1. Acyclic `lk_c0pp1!` Comprehensive Primitive Test Suite -/

private meta def lk4a0TestSrc1 : String := "
#include \"lk_tc_c0pp1.hpp\"

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 len);
  u64 lk_name_anon(void);
  u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_level_zero(void);
  u64 lk_level_mk_param(LkRuntime *rt, u64 nm);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
  u64 lk_expr_mk_lam(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
  u64 lk_expr_mk_forall(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
  u64 lk_expr_mk_let(LkRuntime *rt, u64 nm, u64 ty, u64 v, u64 b, u32 nd);
  u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
  u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
  u64 lk_cval_mk(LkRuntime *rt, u64 nm, u64 lps, u64 ty);
  u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
  u64 lk_defn_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 hints, u32 safety, u64 all);
  u64 lk_thm_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 all);
  u64 lk_induct_val_mk(LkRuntime *rt, u64 cv, u64 np, u64 ni, u64 all, u64 ctors);
  u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
  u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 cidx, u64 np, u64 nf);
  u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nf, u64 rhs);
  u64 lk_rec_val_mk(LkRuntime *rt, u64 cv, u64 all, u64 np, u64 ni, u64 nm);
  u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nmin, u64 rules, u32 flags);
  u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
  u64 lk_indtype_mk_flags(LkRuntime *rt, u64 nm, u64 ty, u64 ctors, u32 flags);
  u64 lk_decl_mk_induct(LkRuntime *rt, u64 lps, u64 np, u64 types, u32 is_unsafe);
  u64 lk_rh_mk_regular(LkRuntime *rt, u32 h);
  void lk_env_init(LkEnv *env, u32 trust);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 ci);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 nm);
  void lk_env_destroy(LkRuntime *rt, LkEnv *env);
  u64 lk4a0_cyclic_peel(LkRuntime *rt, u64 e, u32 fail);
}

namespace lean {

/* Helper: allocate 1..3-char ASCII `Name.str anonymous s` with RAII `expected<name, KernelErr>`. */
expected<name, KernelErr> mk_ascii_name(u32 c0, u32 c1, u32 c2) {
  u64 len = (c2 == 0u) ? ((c1 == 0u) ? 1ULL : 2ULL) : 3ULL;
  TRY(obj s, adopt_obj_oom(lk_alloc_string(__lk_rt, len + 1ULL, len + 1ULL, len)));
  u8 *dst = reinterpret_cast<u8 *>(s.raw() + 32ULL);
  dst[0ULL] = static_cast<u8>(c0);
  if (len >= 2ULL) { dst[1ULL] = static_cast<u8>(c1); }
  if (len >= 3ULL) { dst[2ULL] = static_cast<u8>(c2); }
  dst[len] = static_cast<u8>(0u);
  return adopt_name_oom(lk_name_mk_str(__lk_rt, lk_name_anon(), s.steal()));
}

expected<expr, KernelErr> mk_bvar_e(u64 idx) {
  return adopt_expr_oom(lk_expr_mk_bvar(__lk_rt, lk_box(idx)));
}

expected<expr, KernelErr> mk_app_e(expr f, expr a) {
  return adopt_expr_oom(lk_expr_mk_app(__lk_rt, f.steal(), a.steal()));
}

expected<optional<expr>, KernelErr> maybe_bump_bvar(bexpr e, u32 mode) {
  if (mode == 2u) {
    return expected<optional<expr>, KernelErr>::err(LK_ERR_OTHER);
  }
  if (mode == 0u || !e.is_bvar()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  u64 idx = lk_unbox(e.bvar_idx());
  TRY(expr out, mk_bvar_e(idx + 1ULL));
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(out)));
}

expected<u32, KernelErr> try_void_and_lbool_test(bexpr e, u32 mode) {
  TRY(expr local_copy, mk_bvar_e(9ULL));
  (void)local_copy.is_bvar();
  TRY(optional<expr> opt, maybe_bump_bvar(e, mode));
  if (opt.has_value()) {
    expr v = std::move(opt).value();
    return expected<u32, KernelErr>::ok(v.is_bvar() ? LK_LBOOL_TRUE : LK_LBOOL_FALSE);
  }
  return expected<u32, KernelErr>::ok(LK_LBOOL_UNDEF);
}

/* Test 1: All 12 borrowed 8B views + Lean 4.38.0 flags + owned RAII copy/move/reset. */
expected<void, KernelErr> test_views_and_owned(BiPool *pool) {
  u64 live0 = __lk_rt->live_objs;
  {
    TRY(name nm_ind, mk_ascii_name(73u, 110u, 100u));
    TRY(name nm_c, mk_ascii_name(109u, 107u, 0u));
    TRY(name nm_d, mk_ascii_name(100u, 102u, 0u));
    TRY(name nm_t, mk_ascii_name(116u, 104u, 0u));
    TRY(name nm_u, mk_ascii_name(117u, 0u, 0u));
    TRY(level lu, adopt_level_oom(lk_level_mk_param(__lk_rt, nm_u.inc_raw())));
    TRY(expr s0, adopt_expr_oom(lk_expr_mk_sort(__lk_rt, lk_level_zero())));
    TRY(expr b0, mk_bvar_e(0ULL));
    TRY(expr b1, mk_bvar_e(1ULL));
    TRY(expr app0, mk_app_e(b0.ref().to_owned(), b1.ref().to_owned()));
    TRY(expr lam0, adopt_expr_oom(lk_expr_mk_lam(
      __lk_rt, nm_u.inc_raw(), s0.inc_raw(),
      b0.inc_raw(), LK_BI_IMPLICIT)));
    TRY(expr let0, adopt_expr_oom(lk_expr_mk_let(
      __lk_rt, nm_u.inc_raw(), s0.inc_raw(),
      b0.inc_raw(), b1.inc_raw(), 1u)));
    /* Verify borrowed views perform 0 RC churn */
    u64 live_mid = __lk_rt->live_objs;
    bexpr be = app0.ref();
    if (!be.is_app() || !be.app_fn().is_bvar() || be.get_app_num_args() != 1ULL) {
      return expected<void, KernelErr>::err(101u);
    }
    if (!lam0.is_lambda() || !lam0.is_binding() || lam0.binder_info() != LK_BI_IMPLICIT) {
      return expected<void, KernelErr>::err(102u);
    }
    if (!let0.is_let() || !let0.let_nondep() || !lu.has_param() || lu.is_zero()) {
      return expected<void, KernelErr>::err(103u);
    }
    if (!nm_ind.eq(pool, nm_ind.ref()) || nm_ind.is_anonymous()) {
      return expected<void, KernelErr>::err(104u);
    }
    if (__lk_rt->live_objs != live_mid) {
      return expected<void, KernelErr>::err(105u);
    }
    /* Construct 4.38.0 InductiveVal (flags: is_rec=1, is_unsafe=0, impred=1, k=0, projs=1,
       eta=1, large_elim=1 => 0b1110101 = 0x75), ConstructorVal, RecursorRule, RecursorVal,
       ConstantInfo (induct/defn/thm), InductiveType, and Declaration. */
    TRY(obj cv_i, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_ind.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj iv0, adopt_obj_oom(lk_induct_val_mk(
      __lk_rt, cv_i.steal(), lk_box(1ULL), lk_box(0ULL), lk_list_nil(), lk_list_nil())));
    TRY(obj iv, adopt_obj_oom(lk_induct_val_finish(__lk_rt, iv0.steal(), lk_box(0ULL), 0x75u)));
    TRY(constant_info ci_ind, adopt_cinfo_oom(lk_cinfo_mk_induct(__lk_rt, iv.steal())));
    bcinfo bci = ci_ind.ref();
    if (!bci.is_induct() || bci.has_value(true) || !bci.value_or_null(true).is_null()) {
      return expected<void, KernelErr>::err(106u);
    }
    binduct_val biv = bci.to_induct_val();
    if (!biv.is_rec() || biv.is_unsafe() || !biv.is_impredicative() || biv.is_k() ||
        !biv.has_projections() || !biv.has_eta() || !biv.has_large_elim() ||
        biv.nparams_u64() != 1ULL) {
      return expected<void, KernelErr>::err(107u);
    }
    TRY(obj cv_c, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_c.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj ct_v, adopt_obj_oom(lk_ctor_val_mk(
      __lk_rt, cv_c.steal(), nm_ind.inc_raw(), lk_box(0ULL),
      lk_box(1ULL), lk_box(2ULL))));
    TRY(constant_info ci_c, adopt_cinfo_oom(lk_cinfo_mk_ctor(__lk_rt, ct_v.steal())));
    bctor_val bcv = ci_c.ref().to_ctor_val();
    if (!bcv.induct().eq(pool, nm_ind.ref()) || bcv.nfields_u64() != 2ULL || bcv.is_unsafe()) {
      return expected<void, KernelErr>::err(108u);
    }
    TRY(obj rr, adopt_obj_oom(lk_rec_rule_mk(
      __lk_rt, nm_c.inc_raw(), lk_box(2ULL), b0.inc_raw())));
    brec_rule brr(rr.raw());
    if (!brr.ctor().eq(pool, nm_c.ref()) || brr.nfields_u64() != 2ULL || !brr.rhs().is_bvar()) {
      return expected<void, KernelErr>::err(109u);
    }
    TRY(obj_list rules_l, adopt_list_oom(lk_list_cons(__lk_rt, rr.steal(), lk_list_nil())));
    TRY(obj cv_r, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_ind.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj rv0, adopt_obj_oom(lk_rec_val_mk(
      __lk_rt, cv_r.steal(), lk_list_nil(), lk_box(1ULL), lk_box(0ULL), lk_box(1ULL))));
    TRY(obj rv, adopt_obj_oom(lk_rec_val_finish(
      __lk_rt, rv0.steal(), lk_box(1ULL), rules_l.steal(), 1u)));
    TRY(constant_info ci_r, adopt_cinfo_oom(lk_cinfo_mk_rec(__lk_rt, rv.steal())));
    brec_val brv = ci_r.ref().to_rec_val();
    if (!brv.is_k() || brv.is_unsafe() || brv.rules().length() != 1ULL || brv.major_idx() != 3ULL) {
      return expected<void, KernelErr>::err(110u);
    }
    /* Defn vs Thm `has_value(allow_opaque)` & `value_or_null(allow_opaque)` */
    TRY(obj cv_d, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_d.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj dv, adopt_obj_oom(lk_defn_val_mk(
      __lk_rt, cv_d.steal(), b0.inc_raw(),
      lk_rh_mk_regular(__lk_rt, 1u), LK_SAFETY_SAFE, lk_list_nil())));
    TRY(constant_info ci_d, adopt_cinfo_oom(lk_cinfo_mk_defn(__lk_rt, dv.steal())));
    TRY(obj cv_t, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_t.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj tv, adopt_obj_oom(lk_thm_val_mk(
      __lk_rt, cv_t.steal(), b1.inc_raw(), lk_list_nil())));
    TRY(constant_info ci_t, adopt_cinfo_oom(lk_cinfo_mk_thm(__lk_rt, tv.steal())));
    if (!ci_d.has_value(false) || ci_d.ref().value_or_null(false).is_null()) {
      return expected<void, KernelErr>::err(111u);
    }
    if (ci_t.has_value(false) || !ci_t.has_value(true) ||
        !ci_t.ref().value_or_null(false).is_null() || ci_t.ref().value_or_null(true).is_null()) {
      return expected<void, KernelErr>::err(112u);
    }
    /* InductiveType (4.38 flags 0b10110 = 0x16: impred=0, k=1, projs=1, eta=0, large_elim=1)
       and Declaration */
    TRY(obj it, adopt_obj_oom(lk_indtype_mk_flags(
      __lk_rt, nm_ind.inc_raw(), s0.inc_raw(), lk_list_nil(), 0x16u)));
    bind_type bit(it.raw());
    if (bit.is_impredicative() || !bit.is_k() || !bit.has_projections() ||
        bit.has_eta() || !bit.has_large_elim()) {
      return expected<void, KernelErr>::err(113u);
    }
    TRY(obj_list its, adopt_list_oom(lk_list_cons(__lk_rt, it.steal(), lk_list_nil())));
    TRY(obj dc_raw, adopt_obj_oom(lk_decl_mk_induct(
      __lk_rt, lk_list_nil(), lk_box(1ULL), its.steal(), 1u)));
    declaration dc = declaration::adopt(dc_raw.steal());
    bdecl bdc = dc.ref();
    if (bdc.kind() != LK_DECL_INDUCT || !bdc.is_unsafe_induct() ||
        bdc.induct_types().length() != 1ULL) {
      return expected<void, KernelErr>::err(114u);
    }
    /* Zero-redundant-inc move-out check: `std::move(res).value()` keeps exclusive RC == 1! */
    expected<expr, KernelErr> moved_res = mk_bvar_e(77ULL);
    if (!moved_res.has_value()) {
      return expected<void, KernelErr>::err(115u);
    }
    expr exclusive_e = std::move(moved_res).value();
    if (!exclusive_e.is_exclusive()) {
      return expected<void, KernelErr>::err(116u);
    }
    /* Copy/move assign & TRY error unwinding */
    expr c1 = exclusive_e;
    if (!c1.is_shared() || !is_eqp(c1, exclusive_e)) {
      return expected<void, KernelErr>::err(117u);
    }
    TRY(u32 lb1, try_void_and_lbool_test(b0.ref(), 1u));
    TRY(u32 lb2, try_void_and_lbool_test(s0.ref(), 1u));
    if (lb1 != LK_LBOOL_TRUE || lb2 != LK_LBOOL_UNDEF) {
      return expected<void, KernelErr>::err(118u);
    }
    expected<u32, KernelErr> err_res = try_void_and_lbool_test(b0.ref(), 2u);
    if (err_res.has_value() || err_res.error() != LK_ERR_OTHER) {
      return expected<void, KernelErr>::err(119u);
    }
  }
  if (__lk_rt->live_objs != live0) {
    return expected<void, KernelErr>::err(120u);
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

private meta def lk4a0TestSrc2 : String := "
namespace lean {

/* Helper returning `expected<void, KernelErr>` that intentionally triggers `TRY` unwinding. */
expected<void, KernelErr> helper_try_guard_exit(
    LkTypeChecker *tc, LkEnv *env, LkIndObjVec *ax_names, u32 fail) {
  ScopedAxiomDecls ax_guard(tc->st->pool, env, ax_names);
  ScopedLctxCtx lctx_guard(&tc->lctx);
  ScopedEagerReduce eager_guard(tc, 1u);
  ScopedLparams lp_guard(tc, 999ULL);
  ScopedRecDepth rec_guard(tc);
  TRY_VOID(tc_expect_guard(tc, rec_guard.ok()));
  TRY(expr b0, mk_bvar_e(0ULL));
  TRY(expr b1, mk_bvar_e(1ULL));
  ExprPair ep = ExprPair::borrow(b0.ref(), b1.ref());
  ep.swap_elems();
  if (lk_unbox(ep.first().bvar_idx()) != 1ULL || lk_unbox(ep.second().bvar_idx()) != 0ULL) {
    return expected<void, KernelErr>::err(201u);
  }
  TRY(name n1, mk_ascii_name(120u, 0u, 0u));
  TRY(name n2, mk_ascii_name(121u, 0u, 0u));
  NamePair np = NamePair::borrow(n1.ref(), n2.ref());
  if (!np.first().eq(tc->st->pool, n1.ref())) {
    return expected<void, KernelErr>::err(202u);
  }
  /* Push a local decl into `tc->lctx` (must be restored by `ScopedLctxCtx`!) */
  TRY(expr s0, adopt_expr_oom(lk_expr_mk_sort(__lk_rt, lk_level_zero())));
  u64 fv = lk_lctx_mk_cdecl_fresh(
    __lk_rt, &tc->lctx, &tc->st->ngen, n1.raw(), s0.raw(), LK_BI_DEFAULT);
  TRY(expr own_fv, adopt_tc_expr(tc, fv));
  ScopedObjVec ovec;
  u32 ok_p1 = ovec.push_expr(std::move(own_fv));
  u32 ok_p2 = ovec.push_borrowed(b0.raw());
  if (ok_p1 == 0u || ok_p2 == 0u) {
    return expected<void, KernelErr>::err(tc_fail_oom(tc));
  }
  if (ovec.size() != 2ULL) {
    return expected<void, KernelErr>::err(203u);
  }
  if (fail != 0u) {
    TRY(expr _never, adopt_expr_oom(0ULL));
    (void)_never.raw();
  }
  return expected<void, KernelErr>::ok();
}

/* Helper testing `ScopedEnvRollback` on both rollback (`do_commit = 0`) & commit (`1`). */
expected<void, KernelErr> helper_env_rollback_test(
    BiPool *pool, LkEnv *env, LkIndObjVec *added, u32 do_commit) {
  ScopedEnvRollback rb(pool, env, added);
  if (do_commit == 0u) {
    TRY(expr _boom, adopt_ind_expr(0ULL));
    (void)_boom.raw();
  }
  rb.commit();
  if (!rb.committed()) {
    return expected<void, KernelErr>::err(210u);
  }
  return expected<void, KernelErr>::ok();
}

/* Test 2: `.sroa` guards (`ExprPair`, `NamePair`, `ScopedLctxCtx`, `ScopedObjVec`,
   `ScopedU64Vec`, `ScopedAxiomDecls`, `ScopedEnvRollback`, `ScopedRecDepth/EagerReduce/Lparams`)
   + `tc_has_eta` (P1-7 3-valued) & `tc_has_large_elim`. */
expected<void, KernelErr> test_sroa_and_tc_helpers(LkTypeChecker *tc, BiPool *pool, LkEnv *env) {
  u64 live0 = __lk_rt->live_objs;
  {
    /* Install two inductives: `EtaT` (`has_eta=1, large_elim=1`) & `NoE` (`has_eta=0, le=0`) */
    TRY(expr s0, adopt_expr_oom(lk_expr_mk_sort(__lk_rt, lk_level_zero())));
    TRY(name nm_eta, mk_ascii_name(69u, 116u, 97u));
    TRY(name nm_noe, mk_ascii_name(78u, 111u, 69u));
    TRY(name nm_miss, mk_ascii_name(77u, 105u, 115u));
    TRY(obj cv1, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_eta.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj iv1, adopt_obj_oom(lk_induct_val_mk(
      __lk_rt, cv1.steal(), lk_box(0ULL), lk_box(0ULL), lk_list_nil(), lk_list_nil())));
    TRY(obj iv1f, adopt_obj_oom(lk_induct_val_finish(__lk_rt, iv1.steal(), lk_box(0ULL), 0x60u)));
    TRY(constant_info ci1, adopt_cinfo_oom(lk_cinfo_mk_induct(__lk_rt, iv1f.steal())));
    if (lk_env_add_const(__lk_rt, pool, env, ci1.raw()) != LK_ENV_OK) {
      return expected<void, KernelErr>::err(220u);
    }
    TRY(obj cv2, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_noe.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj iv2, adopt_obj_oom(lk_induct_val_mk(
      __lk_rt, cv2.steal(), lk_box(0ULL), lk_box(0ULL), lk_list_nil(), lk_list_nil())));
    TRY(obj iv2f, adopt_obj_oom(lk_induct_val_finish(__lk_rt, iv2.steal(), lk_box(0ULL), 0x00u)));
    TRY(constant_info ci2, adopt_cinfo_oom(lk_cinfo_mk_induct(__lk_rt, iv2f.steal())));
    if (lk_env_add_const(__lk_rt, pool, env, ci2.raw()) != LK_ENV_OK) {
      return expected<void, KernelErr>::err(221u);
    }
    /* P1-7: 3-valued `tc_has_eta` & `tc_has_large_elim` */
    TRY(bool eta1, tc_has_eta(tc, nm_eta.ref()));
    TRY(bool eta2, tc_has_eta(tc, nm_noe.ref()));
    TRY(bool le1, tc_has_large_elim(tc, nm_eta.ref()));
    TRY(bool le2, tc_has_large_elim(tc, nm_noe.ref()));
    if (!eta1 || eta2 || !le1 || le2) {
      return expected<void, KernelErr>::err(222u);
    }
    expected<bool, KernelErr> miss_eta = tc_has_eta(tc, nm_miss.ref());
    if (miss_eta.has_value() || miss_eta.error() != LK_ERR_UNKNOWN_CONSTANT ||
        tc->diag.err != LK_ERR_UNKNOWN_CONSTANT) {
      return expected<void, KernelErr>::err(223u);
    }
    lk_tc_clear_err(tc);
    expected<bool, KernelErr> miss_le = tc_has_large_elim(tc, nm_miss.ref());
    if (miss_le.has_value() || miss_le.error() != LK_ERR_UNKNOWN_CONSTANT) {
      return expected<void, KernelErr>::err(224u);
    }
    lk_tc_clear_err(tc);
    /* Temporary axioms for `ScopedAxiomDecls` (#16649) erased on early `TRY` exit */
    TRY(name ax1, mk_ascii_name(65u, 120u, 49u));
    TRY(name ax2, mk_ascii_name(65u, 120u, 50u));
    TRY(obj cva1, adopt_obj_oom(lk_cval_mk(
      __lk_rt, ax1.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(constant_info cia1, adopt_cinfo_oom(lk_cinfo_mk_ax(
      __lk_rt, lk_ax_val_mk(__lk_rt, cva1.steal(), 0u))));
    TRY(obj cva2, adopt_obj_oom(lk_cval_mk(
      __lk_rt, ax2.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(constant_info cia2, adopt_cinfo_oom(lk_cinfo_mk_ax(
      __lk_rt, lk_ax_val_mk(__lk_rt, cva2.steal(), 0u))));
    if (lk_env_add_const(__lk_rt, pool, env, cia1.raw()) != LK_ENV_OK ||
        lk_env_add_const(__lk_rt, pool, env, cia2.raw()) != LK_ENV_OK) {
      return expected<void, KernelErr>::err(225u);
    }
    u64 ax_buf_raw = c0_mheap_malloc(&__lk_rt->mh, 40ULL);
    if (ax_buf_raw == 0ULL) { return expected<void, KernelErr>::err(KERR_OOM); }
    LkIndObjVec *ax_vec = reinterpret_cast<LkIndObjVec *>(ax_buf_raw);
    u64 *ax_arr = reinterpret_cast<u64 *>(ax_buf_raw + 24ULL);
    ax_arr[0ULL] = ax1.raw();
    ax_arr[1ULL] = ax2.raw();
    ax_vec->data = ax_arr;
    ax_vec->size = 2ULL;
    ax_vec->cap = 2ULL;
    u64 saved_lctx_head = tc->lctx.head;
    u64 saved_lctx_num = tc->lctx.num_indices;
    expected<void, KernelErr> g_err = helper_try_guard_exit(tc, env, ax_vec, 1u);
    c0_mheap_free(&__lk_rt->mh, ax_buf_raw);
    if (g_err.has_value() || g_err.error() != KERR_OOM) {
      return expected<void, KernelErr>::err(226u);
    }
    /* Both temp axioms MUST be erased, and lctx/eager/lparams/rec_depth MUST be restored! */
    if (lk_env_contains(pool, env, ax1.raw()) != 0u ||
        lk_env_contains(pool, env, ax2.raw()) != 0u ||
        tc->lctx.head != saved_lctx_head || tc->lctx.num_indices != saved_lctx_num ||
        tc->eager_reduce != 0u || tc->lparams != 0ULL || tc->rec_depth != 0ULL) {
      return expected<void, KernelErr>::err(227u);
    }
    /* `ScopedEnvRollback`: rollback path erases; commit path keeps! */
    u64 rb_buf_raw = c0_mheap_malloc(&__lk_rt->mh, 40ULL);
    if (rb_buf_raw == 0ULL) { return expected<void, KernelErr>::err(KERR_OOM); }
    LkIndObjVec *rb_vec = reinterpret_cast<LkIndObjVec *>(rb_buf_raw);
    u64 *rb_arr = reinterpret_cast<u64 *>(rb_buf_raw + 24ULL);
    rb_arr[0ULL] = ax1.raw();
    rb_arr[1ULL] = ax2.raw();
    rb_vec->data = rb_arr;
    rb_vec->size = 2ULL;
    rb_vec->cap = 2ULL;
    if (lk_env_add_const(__lk_rt, pool, env, cia1.raw()) != LK_ENV_OK ||
        lk_env_add_const(__lk_rt, pool, env, cia2.raw()) != LK_ENV_OK) {
      c0_mheap_free(&__lk_rt->mh, rb_buf_raw);
      return expected<void, KernelErr>::err(228u);
    }
    expected<void, KernelErr> rb1 = helper_env_rollback_test(pool, env, rb_vec, 0u);
    if (rb1.has_value() || rb1.error() != KERR_IND_OOM ||
        lk_env_contains(pool, env, ax1.raw()) != 0u ||
        lk_env_contains(pool, env, ax2.raw()) != 0u) {
      c0_mheap_free(&__lk_rt->mh, rb_buf_raw);
      return expected<void, KernelErr>::err(229u);
    }
    if (lk_env_add_const(__lk_rt, pool, env, cia1.raw()) != LK_ENV_OK ||
        lk_env_add_const(__lk_rt, pool, env, cia2.raw()) != LK_ENV_OK) {
      c0_mheap_free(&__lk_rt->mh, rb_buf_raw);
      return expected<void, KernelErr>::err(230u);
    }
    expected<void, KernelErr> rb2 = helper_env_rollback_test(pool, env, rb_vec, 1u);
    c0_mheap_free(&__lk_rt->mh, rb_buf_raw);
    if (!rb2.has_value() ||
        lk_env_contains(pool, env, ax1.raw()) == 0u ||
        lk_env_contains(pool, env, ax2.raw()) == 0u) {
      return expected<void, KernelErr>::err(231u);
    }
    lk_env_erase(__lk_rt, pool, env, ax1.raw());
    lk_env_erase(__lk_rt, pool, env, ax2.raw());
    lk_env_erase(__lk_rt, pool, env, nm_eta.raw());
    lk_env_erase(__lk_rt, pool, env, nm_noe.raw());
    /* `ScopedU64Vec`: forward & reverse app-spine collection */
    TRY(expr f0, mk_bvar_e(0ULL));
    TRY(expr a1, mk_bvar_e(1ULL));
    TRY(expr a2, mk_bvar_e(2ULL));
    TRY(expr a3, mk_bvar_e(3ULL));
    TRY(expr sp1, mk_app_e(f0.ref().to_owned(), a1.ref().to_owned()));
    TRY(expr sp2, mk_app_e(std::move(sp1), a2.ref().to_owned()));
    TRY(expr sp3, mk_app_e(std::move(sp2), a3.ref().to_owned()));
    ScopedU64Vec uvec;
    u64 hd_fwd = uvec.collect_app_args(sp3.raw());
    if (hd_fwd != f0.raw() || uvec.size() != 3ULL ||
        lk_unbox(uvec.get_expr(0ULL).bvar_idx()) != 1ULL ||
        lk_unbox(uvec.get_expr(2ULL).bvar_idx()) != 3ULL) {
      return expected<void, KernelErr>::err(232u);
    }
    u64 hd_rev = uvec.collect_app_rev_args(sp3.raw());
    if (hd_rev != f0.raw() || uvec.size() != 3ULL ||
        lk_unbox(uvec.get_expr(0ULL).bvar_idx()) != 3ULL ||
        lk_unbox(uvec.get_expr(2ULL).bvar_idx()) != 1ULL) {
      return expected<void, KernelErr>::err(233u);
    }
  }
  if (__lk_rt->live_objs != live0) {
    return expected<void, KernelErr>::err(234u);
  }
  return expected<void, KernelErr>::ok();
}

/* Test 3: `lean::replace_expr` with a `k = 3` capture lambda (`3 + 3 = 6` slots <= 6!). */
expected<void, KernelErr> test_replace_expr_k3(BiPool *pool) {
  u64 live0 = __lk_rt->live_objs;
  {
    TRY(expr s0, adopt_expr_oom(lk_expr_mk_sort(__lk_rt, lk_level_zero())));
    TRY(expr b0, mk_bvar_e(0ULL));
    TRY(expr b1, mk_bvar_e(1ULL));
    TRY(expr repl, mk_bvar_e(42ULL));
    /* Build `App (Lam s0 (App b1 b1)) b0` (shared `b1` under binder: `off = 1` matches `0+1`). */
    TRY(expr inner, mk_app_e(b1.ref().to_owned(), b1.ref().to_owned()));
    TRY(expr lam_e, adopt_expr_oom(lk_expr_mk_lam(
      __lk_rt, lk_name_anon(), s0.inc_raw(), inner.steal(), LK_BI_DEFAULT)));
    TRY(expr top_e, mk_app_e(std::move(lam_e), b0.ref().to_owned()));
    u64 cnt_raw = c0_mheap_malloc(&__lk_rt->mh, 8ULL);
    if (cnt_raw == 0ULL) { return expected<void, KernelErr>::err(KERR_OOM); }
    u64 *hit_cnt = reinterpret_cast<u64 *>(cnt_raw);
    *hit_cnt = 0ULL;
    u64 target_idx = 0ULL;
    u64 repl_raw = repl.raw();
    /* k = 3 captures: `[target_idx, repl_raw, hit_cnt]` -> 3 + 3 = 6 C0 ABI slots! */
    TRY(expr out_cached, replace_expr(top_e.ref(),
      [target_idx, repl_raw, hit_cnt](bexpr cur, u64 off) -> expected<optional<expr>, KernelErr> {
        if (cur.is_bvar() && lk_unbox(cur.bvar_idx()) == target_idx + off) {
          *hit_cnt = *hit_cnt + 1ULL;
          return expected<optional<expr>, KernelErr>::ok(
            optional<expr>(expr::borrow(repl_raw)));
        }
        return expected<optional<expr>, KernelErr>::ok(std::nullopt);
      }, true));
    /* Expect `App (Lam s0 (App b42 b42)) b42`: arg is `b42`, lam body is `App b42 b42` */
    bexpr bo = out_cached.ref();
    if (!bo.is_app() || lk_unbox(bo.app_arg().bvar_idx()) != 42ULL) {
      c0_mheap_free(&__lk_rt->mh, cnt_raw);
      return expected<void, KernelErr>::err(301u);
    }
    bexpr bbody = bo.app_fn().binding_body();
    if (!bbody.is_app() || lk_unbox(bbody.app_fn().bvar_idx()) != 42ULL ||
        lk_unbox(bbody.app_arg().bvar_idx()) != 42ULL) {
      c0_mheap_free(&__lk_rt->mh, cnt_raw);
      return expected<void, KernelErr>::err(302u);
    }
    /* Cached run hits shared `b1` once + `b0` once = 2 hits */
    u64 cached_hits = *hit_cnt;
    *hit_cnt = 0ULL;
    TRY(expr out_uncached, replace_expr(top_e.ref(),
      [target_idx, repl_raw, hit_cnt](bexpr cur, u64 off) -> expected<optional<expr>, KernelErr> {
        if (cur.is_bvar() && lk_unbox(cur.bvar_idx()) == target_idx + off) {
          *hit_cnt = *hit_cnt + 1ULL;
          return expected<optional<expr>, KernelErr>::ok(
            optional<expr>(expr::borrow(repl_raw)));
        }
        return expected<optional<expr>, KernelErr>::ok(std::nullopt);
      }, false));
    u64 uncached_hits = *hit_cnt;
    if (cached_hits != 2ULL || uncached_hits != 3ULL ||
        lk_expr_eqv(__lk_rt, pool, out_cached.raw(), out_uncached.raw()) != 1u) {
      c0_mheap_free(&__lk_rt->mh, cnt_raw);
      return expected<void, KernelErr>::err(303u);
    }
    /* Callback error propagation mid-traversal must unwind worklist + cache cleanly */
    u64 fail_at = 2ULL;
    *hit_cnt = 0ULL;
    expected<expr, KernelErr> err_rep = replace_expr(top_e.ref(),
      [fail_at, repl_raw, hit_cnt](bexpr cur, u64 off) -> expected<optional<expr>, KernelErr> {
        (void)off;
        if (cur.is_bvar()) {
          *hit_cnt = *hit_cnt + 1ULL;
          if (*hit_cnt == fail_at) {
            return expected<optional<expr>, KernelErr>::err(LK_ERR_OTHER);
          }
          return expected<optional<expr>, KernelErr>::ok(
            optional<expr>(expr::borrow(repl_raw)));
        }
        return expected<optional<expr>, KernelErr>::ok(std::nullopt);
      }, true);
    c0_mheap_free(&__lk_rt->mh, cnt_raw);
    if (err_rep.has_value() || err_rep.error() != LK_ERR_OTHER) {
      return expected<void, KernelErr>::err(304u);
    }
    /* Guard: callback returning `err(KERR_OK)` (`0u`) must terminate with `KERR_OOM` (no loop!) */
    expected<expr, KernelErr> err_ok_rep = replace_expr(top_e.ref(),
      [](bexpr cur, u64 off) -> expected<optional<expr>, KernelErr> {
        (void)cur; (void)off;
        return expected<optional<expr>, KernelErr>::err(KERR_OK);
      }, false);
    if (err_ok_rep.has_value() || err_ok_rep.error() != KERR_OOM) {
      return expected<void, KernelErr>::err(306u);
    }
  }
  if (__lk_rt->live_objs != live0) {
    return expected<void, KernelErr>::err(305u);
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

private meta def lk4a0TestSrc3 : String := "
namespace lean {

/* Test 4: Null-handle view guards (P1-3), `lk_env_erase_vec(env == nullptr)` (P1-1),
   and every previously pruned inline prelude / `lk_tc_c0pp1.hpp` method (P1-4). */
expected<void, KernelErr> test_pruned_methods_and_null_guards(
    LkTypeChecker *tc, BiPool *pool, LkEnv *env) {
  u64 live0 = __lk_rt->live_objs;
  {
    /* P1-3: `blist(0ULL)` and `bname(0ULL)` must never deref null or invert predicates! */
    blist bl0(0ULL);
    if (!bl0.is_null() || bl0.is_cons() || bl0.is_nil()) {
      return expected<void, KernelErr>::err(501u);
    }
    bname bn0(0ULL);
    if (!bn0.is_null() || bn0.is_string() || bn0.is_numeral() || bn0.prefix().raw() != 0ULL) {
      return expected<void, KernelErr>::err(502u);
    }
    /* P1-1: `lk_env_erase_vec` with `env == nullptr` or `names == nullptr` is a safe no-op */
    u64 dummy_raw = c0_mheap_malloc(&__lk_rt->mh, 32ULL);
    if (dummy_raw == 0ULL) { return expected<void, KernelErr>::err(KERR_OOM); }
    LkIndObjVec *dummy_v = reinterpret_cast<LkIndObjVec *>(dummy_raw);
    u64 *dummy_arr = reinterpret_cast<u64 *>(dummy_raw + 24ULL);
    dummy_arr[0ULL] = lk_name_anon();
    dummy_v->data = dummy_arr;
    dummy_v->size = 1ULL;
    dummy_v->cap = 1ULL;
    lk_env_erase_vec(__lk_rt, pool, nullptr, dummy_v);
    lk_env_erase_vec(__lk_rt, pool, env, nullptr);
    c0_mheap_free(&__lk_rt->mh, dummy_raw);

    /* P1-4a: `owned_obj` / `expr` copy-assign, self-copy-assign, move-assign, self-move-assign,
       `reset_adopt`, and `reset_borrow` (incl. child-into-parent `e.reset_borrow(e.app_fn)`). */
    TRY(expr a, mk_bvar_e(10ULL));
    TRY(expr b, mk_bvar_e(20ULL));
    a = b;
    if (!is_eqp(a, b) || lk_unbox(a.ref().bvar_idx()) != 20ULL) {
      return expected<void, KernelErr>::err(503u);
    }
    a = a;
    if (lk_unbox(a.ref().bvar_idx()) != 20ULL) {
      return expected<void, KernelErr>::err(504u);
    }
    TRY(expr c, mk_bvar_e(30ULL));
    a = std::move(c);
    if (lk_unbox(a.ref().bvar_idx()) != 30ULL || !c.is_scalar()) {
      return expected<void, KernelErr>::err(505u);
    }
    a = std::move(a);
    if (lk_unbox(a.ref().bvar_idx()) != 30ULL) {
      return expected<void, KernelErr>::err(506u);
    }
    TRY(expr d, mk_bvar_e(40ULL));
    a.reset_adopt(d.steal());
    if (lk_unbox(a.ref().bvar_idx()) != 40ULL) {
      return expected<void, KernelErr>::err(507u);
    }
    /* Child-into-parent `reset_borrow` must `lk_inc(child)` BEFORE `lk_dec(parent)`! */
    TRY(expr ch0, mk_bvar_e(55ULL));
    TRY(expr ch1, mk_bvar_e(56ULL));
    TRY(expr parent, mk_app_e(std::move(ch0), std::move(ch1)));
    parent.reset_borrow(parent.app_fn().raw());
    if (!parent.is_bvar() || lk_unbox(parent.ref().bvar_idx()) != 55ULL) {
      return expected<void, KernelErr>::err(508u);
    }

    /* P1-4b: `ExprPair` & `NamePair` move ctor, move assign, self-move-assign, setters, takes */
    TRY(expr e1, mk_bvar_e(1ULL));
    TRY(expr e2, mk_bvar_e(2ULL));
    TRY(expr e3, mk_bvar_e(3ULL));
    TRY(expr e4, mk_bvar_e(4ULL));
    ExprPair ep1 = ExprPair::adopt_raw(e1.steal(), e2.steal());
    ExprPair ep2(std::move(ep1));
    ep2.set_first(std::move(e3));
    ep2.set_second(std::move(e4));
    TRY(expr e5, mk_bvar_e(5ULL));
    TRY(expr e6, mk_bvar_e(6ULL));
    ep2.set_both(std::move(e5), std::move(e6));
    TRY(expr e7, mk_bvar_e(7ULL));
    TRY(expr e8, mk_bvar_e(8ULL));
    ep2.set_first_adopt(e7.steal());
    ep2.set_second_adopt(e8.steal());
    ep1 = std::move(ep2);
    ep1 = std::move(ep1);
    expr tf = ep1.take_first();
    expr ts = ep1.take_second();
    if (lk_unbox(tf.ref().bvar_idx()) != 7ULL || lk_unbox(ts.ref().bvar_idx()) != 8ULL) {
      return expected<void, KernelErr>::err(509u);
    }

    TRY(name n1, mk_ascii_name(110u, 49u, 0u));
    TRY(name n2, mk_ascii_name(110u, 50u, 0u));
    TRY(name n3, mk_ascii_name(110u, 51u, 0u));
    TRY(name n4, mk_ascii_name(110u, 52u, 0u));
    NamePair np1 = NamePair::adopt_raw(n1.steal(), n2.steal());
    NamePair np2(std::move(np1));
    np2.set_first(std::move(n3));
    np2.set_second(std::move(n4));
    np1 = std::move(np2);
    np1 = std::move(np1);
    name nf = np1.take_first();
    name ns = np1.take_second();
    if (nf.is_anonymous() || ns.is_anonymous()) {
      return expected<void, KernelErr>::err(510u);
    }

    /* P1-4c: `lk_tc_c0pp1.hpp` helpers (`tc_ensure_err`, `tc_fail_code`, `adopt_tc_level`,
       `adopt_tc_res`, `adopt_tc_opt_res`, `tc_unfold_whnf_core`, `tc_try_unfold_whnf_core`). */
    tc_ensure_err(tc, LK_ERR_FUN_EXPECTED);
    if (tc->diag.err != LK_ERR_FUN_EXPECTED) {
      return expected<void, KernelErr>::err(511u);
    }
    /* `adopt_tc_res` & `adopt_tc_opt_res` must release non-null `raw` when `diag.err != 0`! */
    TRY(expr drop1, mk_bvar_e(91ULL));
    expected<expr, KernelErr> ar_err = adopt_tc_res(tc, drop1.steal());
    if (ar_err.has_value() || ar_err.error() != LK_ERR_FUN_EXPECTED) {
      return expected<void, KernelErr>::err(512u);
    }
    TRY(expr drop2, mk_bvar_e(92ULL));
    expected<optional<expr>, KernelErr> aor_err = adopt_tc_opt_res(tc, drop2.steal());
    if (aor_err.has_value() || aor_err.error() != LK_ERR_FUN_EXPECTED) {
      return expected<void, KernelErr>::err(513u);
    }
    lk_tc_clear_err(tc);
    KernelErr fc = tc_fail_code(tc, LK_ERR_TYPE_EXPECTED);
    if (fc != LK_ERR_TYPE_EXPECTED || tc->diag.err != LK_ERR_TYPE_EXPECTED) {
      return expected<void, KernelErr>::err(514u);
    }
    lk_tc_clear_err(tc);
    expected<level, KernelErr> lv_ok = adopt_tc_level(tc, lk_level_zero());
    expected<level, KernelErr> lv_oom = adopt_tc_level(tc, 0ULL);
    if (!lv_ok.has_value() || lv_oom.has_value() || lv_oom.error() != LK_ERR_OOM) {
      return expected<void, KernelErr>::err(515u);
    }
    lk_tc_clear_err(tc);
    expected<optional<expr>, KernelErr> aor_none = adopt_tc_opt_res(tc, 0ULL);
    if (!aor_none.has_value()) {
      return expected<void, KernelErr>::err(516u);
    }
    optional<expr> aor_none_v = std::move(aor_none).value();
    if (aor_none_v.has_value()) {
      return expected<void, KernelErr>::err(516u);
    }
    /* Real delta `defn` in `env` for `tc_unfold_whnf_core` & `tc_try_unfold_whnf_core` */
    TRY(expr s0, adopt_expr_oom(lk_expr_mk_sort(__lk_rt, lk_level_zero())));
    TRY(name nm_df, mk_ascii_name(100u, 101u, 102u));
    TRY(obj cv_df, adopt_obj_oom(lk_cval_mk(
      __lk_rt, nm_df.inc_raw(), lk_list_nil(), s0.inc_raw())));
    TRY(obj dv_df, adopt_obj_oom(lk_defn_val_mk(
      __lk_rt, cv_df.steal(), s0.inc_raw(),
      lk_rh_mk_regular(__lk_rt, 1u), LK_SAFETY_SAFE, lk_list_nil())));
    TRY(constant_info ci_df, adopt_cinfo_oom(lk_cinfo_mk_defn(__lk_rt, dv_df.steal())));
    if (lk_env_add_const(__lk_rt, pool, env, ci_df.raw()) != LK_ENV_OK) {
      return expected<void, KernelErr>::err(517u);
    }
    TRY(expr c_df, adopt_expr_oom(lk_expr_mk_const(__lk_rt, nm_df.inc_raw(), lk_list_nil())));
    TRY(expr u1, tc_unfold_whnf_core(tc, c_df.ref()));
    if (!u1.is_sort()) {
      return expected<void, KernelErr>::err(518u);
    }
    TRY(optional<expr> u2_opt, tc_try_unfold_whnf_core(tc, c_df.ref()));
    if (!u2_opt.has_value()) {
      return expected<void, KernelErr>::err(519u);
    }
    expr u2_e = std::move(u2_opt).value();
    if (!u2_e.is_sort()) {
      return expected<void, KernelErr>::err(519u);
    }
    TRY(optional<expr> u3_opt, tc_try_unfold_whnf_core(tc, s0.ref()));
    if (u3_opt.has_value()) {
      return expected<void, KernelErr>::err(520u);
    }
    lk_env_erase(__lk_rt, pool, env, nm_df.raw());
  }
  if (__lk_rt->live_objs != live0) {
    return expected<void, KernelErr>::err(521u);
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean

extern \"C\" u64 lk4a0_full_self_test(u64 arena, u64 arena_len) {
  LkRuntime *__lk_rt = reinterpret_cast<LkRuntime *>(arena);
  BiPool *pool = nullptr;
  LkEnv *env = reinterpret_cast<LkEnv *>(arena + 2048ULL);
  LkTcState *st = reinterpret_cast<LkTcState *>(arena + 2176ULL);
  LkTypeChecker *tc = reinterpret_cast<LkTypeChecker *>(arena + 2432ULL);
  lk_rt_init(__lk_rt);
  if (lk_rt_add_region(__lk_rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) { return 1ULL; }
  lk_env_init(env, 0u);
  if (lk_tc_state_init(st, __lk_rt, pool, env) == 0u) { return 2ULL; }
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 128ULL, 100000ULL, nullptr);

  expected<void, lean::KernelErr> r1 = lean::test_views_and_owned(pool);
  if (!r1.has_value()) { return static_cast<u64>(r1.error()); }
  expected<void, lean::KernelErr> r2 = lean::test_sroa_and_tc_helpers(tc, pool, env);
  if (!r2.has_value()) { return static_cast<u64>(r2.error()); }
  expected<void, lean::KernelErr> r3 = lean::test_replace_expr_k3(pool);
  if (!r3.has_value()) { return static_cast<u64>(r3.error()); }
  expected<void, lean::KernelErr> r4 = lean::test_pruned_methods_and_null_guards(tc, pool, env);
  if (!r4.has_value()) { return static_cast<u64>(r4.error()); }

  /* Exercise mutually recursive `lk_c0pp1_cyclic!` entrypoint (both ok & error paths!) */
  u64 live_cyc0 = __lk_rt->live_objs;
  {
    expected<lean::expr, lean::KernelErr> b0r = lean::mk_bvar_e(5ULL);
    expected<lean::expr, lean::KernelErr> b1r = lean::mk_bvar_e(6ULL);
    if (!b0r.has_value() || !b1r.has_value()) { return 400ULL; }
    lean::expr b0 = std::move(b0r).value();
    lean::expr b1 = std::move(b1r).value();
    expected<lean::expr, lean::KernelErr> a1r =
      lean::mk_app_e(b0.ref().to_owned(), b1.ref().to_owned());
    if (!a1r.has_value()) { return 401ULL; }
    lean::expr a1 = std::move(a1r).value();
    expected<lean::expr, lean::KernelErr> a2r =
      lean::mk_app_e(std::move(a1), b1.ref().to_owned());
    if (!a2r.has_value()) { return 402ULL; }
    lean::expr a2 = std::move(a2r).value();
    u64 peeled = lk4a0_cyclic_peel(__lk_rt, a2.raw(), 0u);
    if (peeled == 0ULL || lk_unbox(lean::bexpr(peeled).bvar_idx()) != 5ULL) { return 403ULL; }
    lk_dec(__lk_rt, peeled);
    u64 peeled_err = lk4a0_cyclic_peel(__lk_rt, a2.raw(), 1u);
    if (peeled_err != 0ULL) { return 404ULL; }
  }
  if (__lk_rt->live_objs != live_cyc0) { return 405ULL; }

  lk_tc_destroy(tc);
  lk_tc_state_destroy(st);
  lk_env_destroy(__lk_rt, env);
  u64 leaked = __lk_rt->live_objs;
  lk_rt_destroy(__lk_rt);
  return (leaked == 0ULL) ? 0ULL : (9000ULL + leaked);
}
"

run_cmd elabLkC0pp1 `lk4a0Mod (lk4a0TestSrc1 ++ lk4a0TestSrc2 ++ lk4a0TestSrc3)

/-! ## 2. Mutually Recursive `lk_c0pp1_cyclic!` Verification -/

lk_c0pp1_cyclic! lk4a0CyclicMod "
#include \"lk_c0pp1_prelude.hpp\"

namespace lean {

expected<expr, KernelErr> cyclic_step(bexpr e, u32 fail);

expected<expr, KernelErr> cyclic_peel_app(bexpr e, u32 fail) {
  expr hold = e.to_owned();
  if (e.is_app()) {
    TRY(expr sub, cyclic_step(e.app_fn(), fail));
    return expected<expr, KernelErr>::ok(std::move(sub));
  }
  if (fail != 0u) {
    return expected<expr, KernelErr>::err(KERR_OOM);
  }
  return expected<expr, KernelErr>::ok(std::move(hold));
}

expected<expr, KernelErr> cyclic_step(bexpr e, u32 fail) {
  return cyclic_peel_app(e, fail);
}

} // namespace lean

extern \"C\" u64 lk4a0_cyclic_peel(LkRuntime *__lk_rt, u64 e, u32 fail) {
  expected<lean::expr, lean::KernelErr> res = lean::cyclic_peel_app(lean::bexpr(e), fail);
  if (!res.has_value()) {
    return 0ULL;
  }
  lean::expr out = std::move(res).value();
  return out.steal();
}
"

/-! ## 3. Structural Guards (`noStackAlloc` & `<= 6` Params) & 3-Engine Live Execution -/

#guard lk4a0Mod_fns.all Fn.noStackAlloc
#guard lk4a0Mod_fns.all (fun f => f.as.length <= 6)
#guard lk4a0CyclicMod_fns.all Fn.noStackAlloc
#guard lk4a0CyclicMod_fns.all (fun f => f.as.length <= 6)

private def lk4a0ClosedMod : LeanQbe.T.Module :=
  { fns := lkTcEnginePureClosedMod.fns ++ lkC0pp1Util_fns ++ lk4a0CyclicMod_fns ++ lk4a0Mod_fns
    externs := []
    exits := [] }

-- P1-2 regression guard: `lk_c0pp1_prelude.hpp` + `lk_inductive.hpp` MUST compile cleanly in
-- BOTH include orders under `contextParam` with `noStackAlloc = true` and `<= 6` param slots!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let hdrs := LeanQbe.T.Frontend.C0.c0HeaderExt.getState (← Lean.getEnv)
  let mkProbe (inc1 inc2 : String) : String := s!"
#include \"{inc1}\"
#include \"{inc2}\"
namespace lean \{
expected<expr, KernelErr> ind_hdr_probe(bexpr e) \{
  return expected<expr, KernelErr>::ok(e.to_owned());
}
}
extern \"C\" u64 ind_hdr_probe_entry(LkRuntime *__lk_rt, u64 raw) \{
  expected<lean::expr, lean::KernelErr> r = lean::ind_hdr_probe(lean::bexpr(raw));
  if (!r.has_value()) \{ return 0ULL; }
  lean::expr out = std::move(r).value();
  return out.steal();
}
"
  for (inc1, inc2) in [("lk_c0pp1_prelude.hpp", "lk_inductive.hpp"),
                        ("lk_inductive.hpp", "lk_c0pp1_prelude.hpp")] do
    match compileCpp0ToFns (mkProbe inc1 inc2) hdrs (pruneInline := true)
        (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }) with
    | .error err => throwError "P1-2 include order ({inc1}, {inc2}) failed: {err}"
    | .ok fns =>
      for f in fns do
        if !f.noStackAlloc then
          throwError "P1-2 ({inc1}, {inc2}): {f.name} emitted stackalloc"
        if f.as.length > 6 then
          throwError "P1-2 ({inc1}, {inc2}): {f.name} has {f.as.length} > 6 params"

#guard (lk4a0ClosedMod.fns.map Fn.name).eraseDups.length == lk4a0ClosedMod.fns.length
#guard lk4a0ClosedMod.fns.all Fn.noStackAlloc
#guard (PrintC.ppTModule lk4a0ClosedMod).isOk
#guard (PrintC.ppTHeader lk4a0ClosedMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

private def lk4a0AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk4a0_self.h\"\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t r = lk4a0_full_self_test((uint64_t)(uintptr_t)arena_words,\n" ++
  "                                    (uint64_t)sizeof(arena_words));\n" ++
  "  if (r != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL lk4a0_full_self_test -> %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  printf(\"LK4A0_C0PP1_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

-- 3.1 Live `PrintC` C99 ASan/UBSan execution
#eval show IO Unit from do
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk4a0ClosedMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk4a0ClosedMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4a0_c0pp1_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk4a0_self.h") hSrc
    IO.FS.writeFile (dir / "lk4a0_self.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk4a0AsanDriver
    let bin := dir / "lk4a0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk4a0_self.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK4A0_C0PP1_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- 3.2 Live `FastInterp.RB64` (unfused & fused) execution
private def runLk4a0Rb64 (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk4a0ClosedMod fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
  let m0 := zeroMemRegion 4096#64 262144
  match FastInterp.AVM.run prog 16000000
      (FastInterp.AVM.init prog "lk4a0_full_self_test" [4096, 262144] m0) with
  | .done [0] _ => pure ()
  | .done rs _ =>
    throw (IO.userError s!"RB64(fused={fused}) lk4a0_full_self_test failed: {repr rs}")
  | .outOfFuel => throw (IO.userError s!"RB64(fused={fused}) outOfFuel")
  | .trap => throw (IO.userError s!"RB64(fused={fused}) trap")

#eval do
  runLk4a0Rb64 false
  runLk4a0Rb64 true

-- 3.3 Live `FlatInterp` execution
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 262144
  match interpModuleStack lk4a0ClosedMod 16000000 "lk4a0_full_self_test"
      [.bits 64, .bits 64] [.bits 64] (4096#64, 262144#64, ()) m0 with
  | .ok (0#64, ()) _ => pure ()
  | .ok (r, ()) _ => throw (IO.userError s!"FlatInterp lk4a0_full_self_test failed: {r}")
  | .ub => throw (IO.userError "FlatInterp lk4a0_full_self_test: ub")
  | .outOfFuel => throw (IO.userError "FlatInterp lk4a0_full_self_test: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp lk4a0_full_self_test: exit {f}")

/-! ## 4. FrameCalc V2.9 WP Proof on `lk_c0pp1!` (`forceExpose := true`, `<= std3`, `C191`-clean) -/

lk_c0pp1! lk4a0WpMod "
#include \"lk_c0pp1_prelude.hpp\"

extern \"C\" {
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
}

namespace lean {

expected<expr, KernelErr> wp_mk_bvar_step(u64 idx, u32 fail) {
  if (fail != 0u) {
    return expected<expr, KernelErr>::err(KERR_OOM);
  }
  return adopt_expr_oom(lk_expr_mk_bvar(__lk_rt, idx));
}

expected<expr, KernelErr> wp_try_app(bexpr f, u64 idx, u32 fail) {
  expr own_f = f.to_owned();
  TRY(expr a, wp_mk_bvar_step(idx, fail));
  u64 raw = lk_expr_mk_app(__lk_rt, own_f.steal(), a.steal());
  return adopt_expr_oom(raw);
}

} // namespace lean

extern \"C\" u64 lk4a0_wp_entry(LkRuntime *__lk_rt, u64 f_raw, u64 idx, u32 fail) {
  expected<lean::expr, lean::KernelErr> res =
      lean::wp_try_app(lean::bexpr(f_raw), idx, fail);
  if (!res.has_value()) {
    return 0ULL;
  }
  lean::expr out = std::move(res).value();
  return out.steal();
}
"

#guard lk4a0WpMod_fns.all Fn.noStackAlloc
#guard lk4a0WpMod_fns.all (fun f => f.as.length <= 6)

-- Abstract separation-logic RC-accounting specs (slot 0 of `rt` = `live_objs` counter):
-- `1#64` (`lk_box(0)`) is a tagged scalar no-op on `lk_dec`; heap pointers (`!= 1#64`) decrement.
private def wpIncSpec : Spec [i64] [] := fun xs m Q _ =>
  let (o, ()) := xs
  ∃ rt live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    ∀ m', (cell64 rt (if o = 1#64 then live0 else live0 + 1#64) ⋆ R) m' → Q () m'

private def wpDecSpec : Spec [i64, i64] [i32] := fun xs m Q _ =>
  let (rt, o, ()) := xs
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    ∀ m',
      (cell64 rt (if o = 1#64 then live0 else live0 - 1#64) ⋆ R) m' →
      Q (if o = 1#64 then 0#32 else 1#32, ()) m'

private def wpMkBvarSpec (bvarPtr : BitVec 64) : Spec [i64, i64] [i64] := fun xs m Q _ =>
  let (rt, _idx, ()) := xs
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    ∀ m', (cell64 rt (live0 + 1#64) ⋆ R) m' → Q (bvarPtr, ()) m'

private def wpMkAppSpec (appPtr : BitVec 64) : Spec [i64, i64, i64] [i64] := fun xs m Q _ =>
  let (rt, _f, _a, ()) := xs
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    ∀ m', (cell64 rt (live0 - 1#64) ⋆ R) m' → Q (appPtr, ()) m'

private def wpMkBvarStepSpec (bvarPtr : BitVec 64) :
    Spec [i64, i64, i32] [.bool, i64, i32] := fun xs m Q _ =>
  let (rt, _idx, fail, ()) := xs
  bvarPtr ≠ 0#64 ∧
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    if fail = 0#32 then
      ∀ m', (cell64 rt (live0 + 1#64) ⋆ R) m' → Q (true, bvarPtr, 0#32, ()) m'
    else
      ∀ m', (cell64 rt live0 ⋆ R) m' → Q (false, 0#64, 15#32, ()) m'

private def wpTryAppSpec (appPtr : BitVec 64) :
    Spec [i64, i64, i64, i32] [.bool, i64, i32] := fun xs m Q _ =>
  let (rt, f, _idx, fail, ()) := xs
  f ≠ 1#64 ∧ appPtr ≠ 0#64 ∧
  ∃ live0 R,
    (cell64 rt live0 ⋆ R) m ∧
    if fail = 0#32 then
      ∀ m', (cell64 rt (live0 + 1#64) ⋆ R) m' → Q (true, appPtr, 0#32, ()) m'
    else
      ∀ m', (cell64 rt live0 ⋆ R) m' → Q (false, 0#64, 15#32, ()) m'

theorem lean__wp_mk_bvar_step_wp (Γ : Env) (bvarPtr : BitVec 64)
    (hBvar : Γ.Has "lk_expr_mk_bvar" (wpMkBvarSpec bvarPtr)) :
    ∀ xs m Q X, wpMkBvarStepSpec bvarPtr xs m Q X →
      Func.wp Γ lean__wp_mk_bvar_step.body xs m Q X := by
  dsimp [lean__wp_mk_bvar_step]
  rintro ⟨rt, idx, fail, ⟨⟩⟩ m Q X ⟨hbv0, live0, R, hm, hQ⟩
  unfold Func.wp lean__wp_mk_bvar_step_body
  by_cases hf : fail = 0#32
  · subst hf; simp only [ite_true] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val]
        refine ⟨live0, R, hm, fun m1 hm1 => ?_⟩
        sym =>
          fsteps
          tactic => fperm
  · simp only [hf, ite_false] at hQ
    sym => fsteps; tactic => fperm

theorem lean__wp_try_app_wp (Γ : Env) (bvarPtr appPtr : BitVec 64)
    (hbv0 : bvarPtr ≠ 0#64)
    (hInc : Γ.Has "lk_inc" wpIncSpec)
    (hDec : Γ.Has "lk_dec" wpDecSpec)
    (hStep : Γ.Has "lean__wp_mk_bvar_step" (wpMkBvarStepSpec bvarPtr))
    (hApp : Γ.Has "lk_expr_mk_app" (wpMkAppSpec appPtr)) :
    ∀ xs m Q X, wpTryAppSpec appPtr xs m Q X →
      Func.wp Γ lean__wp_try_app.body xs m Q X := by
  dsimp [lean__wp_try_app]
  rintro ⟨rt, f, idx, fail, ⟨⟩⟩ m Q X ⟨hf1, happ0, live0, R, hm, hQ⟩
  unfold Func.wp lean__wp_try_app_body
  have h1 : (1 : BitVec 64) = 1#64 := rfl
  have hL2 : live0 + 1#64 + 1#64 - 1#64 = live0 + 1#64 := by bv_omega
  have hL0 : live0 + 1#64 - 1#64 = live0 := by bv_omega
  by_cases hf : fail = 0#32
  · subst hf; simp only [ite_true] at hQ
    sym =>
      fsteps
      ftactic =>
        -- 1. `f.to_owned()`: `lk_inc(f)`
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine ⟨rt, live0, R, hm, fun m1 hm1 => ?_⟩
        simp only [hf1, ite_false] at hm1
        -- 2. `TRY(expr a, wp_mk_bvar_step(idx, 0))`
        apply wp_call_of_spec; apply hStep; dsimp only [vals, Arg.val]
        refine ⟨hbv0, live0 + 1#64, R, hm1, ?_⟩
        rw [ite_eq_left rfl]; intro m2 hm2
        sym =>
          fsteps
          ftactic =>
            -- 3. `lk_expr_mk_app(__lk_rt, own_f.steal(), a.steal())`
            apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val]
            refine ⟨live0 + 1#64 + 1#64, R, hm2, fun m3 hm3 => ?_⟩
            rw [hL2] at hm3
            sym =>
              fsteps
              ftactic =>
                -- 4. `~a()` on stolen scalar `1#64` (no-op)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 1#64, R, hm3, fun m4 hm4 => ?_⟩
                rw [ite_eq_left h1] at hm4
                -- 5. `~own_f()` on stolen scalar `1#64` (no-op)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine ⟨live0 + 1#64, R, hm4, fun m5 hm5 => ?_⟩
                rw [ite_eq_left h1] at hm5
                sym => fsteps; tactic => fperm
  · simp only [hf, ite_false] at hQ
    sym =>
      fsteps
      ftactic =>
        -- 1. `f.to_owned()`: `lk_inc(f)`
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine ⟨rt, live0, R, hm, fun m1 hm1 => ?_⟩
        simp only [hf1, ite_false] at hm1
        -- 2. `TRY` calls `wp_mk_bvar_step` -> error arm
        apply wp_call_of_spec; apply hStep; dsimp only [vals, Arg.val]
        refine ⟨hbv0, live0 + 1#64, R, hm1, ?_⟩
        rw [ite_eq_right hf]; intro m2 hm2
        sym =>
          fsteps
          ftactic =>
            -- 3. Branchless `~own_f()` unwinds `lk_dec(__lk_rt, f)` restoring `live0`!
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine ⟨live0 + 1#64, R, hm2, fun m3 hm3 => ?_⟩
            simp only [hf1, ite_false] at hm3
            rw [hL0] at hm3
            sym => fsteps; tactic => fperm

/-- Thin `extern "C"` boundary wrapper WP proof (`<= 15` lines): `std::move(res).value()` +
`out.steal()` transfers ownership with **ZERO** `lk_inc` calls! -/
theorem lk4a0_wp_entry_wp (Γ : Env) (appPtr : BitVec 64)
    (hDec : Γ.Has "lk_dec" wpDecSpec)
    (hTry : Γ.Has "lean__wp_try_app" (wpTryAppSpec appPtr))
    (rt f idx live0 : BitVec 64) (fail : BitVec 32)
    (hf1 : f ≠ 1#64) (happ0 : appPtr ≠ 0#64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Val (.bits 64) → Mem 64 → Prop) (X : XPost)
    (hm : (cell64 rt live0 ⋆ R) m)
    (hQ : ∀ m',
      (cell64 rt (if fail = 0#32 then live0 + 1#64 else live0) ⋆ R) m' →
      Q (if fail = 0#32 then appPtr else 0#64) m') :
    Func.wp Γ lk4a0_wp_entry.body (rt, f, idx, fail, ()) m (fun v m' => Q v.1 m') X := by
  dsimp [lk4a0_wp_entry]; unfold Func.wp lk4a0_wp_entry_body
  have h1 : (1 : BitVec 64) = 1#64 := rfl
  by_cases hf : fail = 0#32
  · subst hf; simp only [ite_true] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hTry; dsimp only [vals, Arg.val]
        refine ⟨hf1, happ0, live0, R, hm, ?_⟩
        rw [ite_eq_left rfl]; intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            -- `~out()` on stolen scalar `1#64` (0 `lk_inc` — true move-out!)
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine ⟨live0 + 1#64, R, hm1, fun m2 hm2 => ?_⟩
            rw [ite_eq_left h1] at hm2
            sym => fsteps; tactic => exact hQ _ hm2
  · simp only [hf, ite_false] at hQ
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hTry; dsimp only [vals, Arg.val]
        refine ⟨hf1, happ0, live0, R, hm, ?_⟩
        rw [ite_eq_right hf]; intro m1 hm1
        sym => fsteps; tactic => exact hQ _ hm1

/-! ## 5. `<= std3` Axiom Audit Gate -/

theorem lk4a0_c0pp1_std3 :
    (∀ f ∈ lk4a0Mod_fns, f.Wf) ∧
    (∀ f ∈ lk4a0CyclicMod_fns, f.Wf) ∧
    (∀ f ∈ lk4a0WpMod_fns, f.Wf) :=
  ⟨lk4a0Mod_fns_wf, lk4a0CyclicMod_fns_wf, lk4a0WpMod_fns_wf⟩

#assert_std3 lk4a0_c0pp1_std3
#assert_std3 lean__wp_mk_bvar_step_wp
#assert_std3 lean__wp_try_app_wp
#assert_std3 lk4a0_wp_entry_wp

end LeanQbeTest.T.Lk4a0C0pp1PreludeTest
