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
# Cyclic `c0++1` `whnf_core`, `whnf` (+ Mode-V `AccelHook`), `reduce_proj`, & `reduce_nat` (`Whnf`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`) 1:1 `c0++1` port of
Lean `4.38.0` (`6cb9bf8b09`) `type_checker::{ensure_sort_core, ensure_pi_core, ensure_sort,
ensure_type, is_prop, whnf_fvar, reduce_proj_core, reduce_proj, whnf_core, whnf_core_cached,
reduce_bin_nat_op, reduce_pow, reduce_shiftLeft, reduce_bin_nat_pred, reduce_nat, whnf}` plus
local ABI convenience alias `ensure_pi` (`src/kernel/type_checker.h:67, 160` &
`src/kernel/type_checker.cpp:62-83, 364-375, 399-550, 606-742`):
- **`tc_whnf_core_cached` / `tc_whnf_core`** (P1-3, P1-4): unified 1:1 `whnf_core_cached` merging
  `app` and multi-lambda $\beta$-reduction, running `lk_tc_sync_env(tc)` before `whnf_core_cache`
  lookup, passing `cache = false` on the 5 upstream tail-reduction calls, and caching in
  `st->whnf_core_cache` iff `cache && !cheap_rec && !cheap_proj`.
- **`tc_reduce_{bin_nat_op, pow, shiftLeft, bin_nat_pred, nat}`**: exact 5-helper upstream split
  covering all `15` kernel `Nat.*` reductions with `whnf` on arguments and `UINT_MAX` +
  `nat_max_size` (128 MB) bounds.
- **`tc_whnf`**: easy-case bypass, `lk_tc_sync_env`, `st->whnf_cache` lookup, optional Mode-V
  `AccelHook` dispatch (`extern "C"` `lk_tc_accel_dispatch`, NEVER in `whnf_core`!), and
  `whnf_core` → `reduce_nat` → `extern "C"` `lk_tc_unfold_definition` loop.
- **`tc_is_prop`**: tests `lk_level_normalizes_to_zero` (catching `imax 1 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf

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
    throwError "TypeChecker.Whnf leaked forbidden imports: {bad.toList}"

private meta def lkTcWhnfCppSrc1 : String := "
#include \"lk_tc_c0pp1.hpp\"

namespace lean {

static inline expected<obj, KernelErr> tc_adopt_obj(LkTypeChecker *tc, u64 raw) {
  if (raw == 0ULL) {
    return expected<obj, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<obj, KernelErr>::ok(obj::adopt(raw));
}

static inline expected<expr, KernelErr> tc_infer_ext(LkTypeChecker *tc, bexpr e) {
  return adopt_tc_res(tc, lk_tc_infer(tc, e.raw()));
}

static inline expected<optional<expr>, KernelErr> tc_reduce_recursor_ext(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  u64 raw = lk_tc_reduce_recursor(
    tc, e.raw(), cheap_rec ? 1u : 0u, cheap_proj ? 1u : 0u);
  return adopt_tc_opt_res(tc, raw);
}

/* Preserve Layer 2 <-> Layer 3 `extern \"C\"` hook boundary for `unfold_definition` & `accel`. */
static inline expected<optional<expr>, KernelErr> tc_unfold_definition_ext(
    LkTypeChecker *tc, bexpr e) {
  return adopt_tc_opt_res(tc, lk_tc_unfold_definition(tc, e.raw()));
}

static inline expected<optional<expr>, KernelErr> tc_accel_dispatch_ext(
    LkTypeChecker *tc, bexpr e) {
  return adopt_tc_opt_res(tc, lk_tc_accel_dispatch(tc, e.raw()));
}

expected<expr, KernelErr> tc_whnf_core(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj);
expected<expr, KernelErr> tc_whnf(LkTypeChecker *tc, bexpr e);

/* Upstream: src/kernel/type_checker.cpp:410-431 @ 6cb9bf8b09 (type_checker::reduce_proj_core)
   [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_reduce_proj_core(
    LkTypeChecker *tc, bexpr c, bname sname, u64 idx) {
  expr own_c;
  bexpr cur = c;
  if (cur.is_lit() && cur.lit_val().tag() == LK_LIT_STR) {
    TRY(expr sc, adopt_tc_expr(tc, lk_str_lit_to_ctor(__lk_rt, cur.raw())));
    TRY(expr wc, tc_whnf(tc, sc.ref()));
    own_c.reset_adopt(wc.steal());
    cur = own_c.ref();
  }
  ScopedU64Vec args;
  u64 mk_raw = args.collect_app_args(cur.raw());
  if (mk_raw == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_oom(tc));
  }
  bexpr mk(mk_raw);
  if (!mk.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(bcinfo mk_info, tc_get_cinfo(tc, mk.const_name()));
  if (!mk_info.is_ctor()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bctor_val mk_val = mk_info.to_ctor_val();
  if (!mk_val.induct().eq(tc->st->pool, sname)) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  u64 nparams = mk_val.nparams_u64();
  if (idx < args.size() && nparams < args.size() - idx) {
    return expected<optional<expr>, KernelErr>::ok(
      optional<expr>(args.get_expr(nparams + idx).to_owned()));
  }
  return expected<optional<expr>, KernelErr>::ok(std::nullopt);
}

/* Upstream: src/kernel/type_checker.cpp:434-444 @ 6cb9bf8b09 (type_checker::reduce_proj)
   [DIV-EXN] */
expected<optional<expr>, KernelErr> tc_reduce_proj(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  u64 idx = lk_tc_to_proj_idx(e.proj_idx_raw());
  if (idx == 0xFFFFFFFFFFFFFFFFULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bexpr inner = e.proj_expr();
  expr c;
  if (cheap_proj) {
    TRY(expr wc, tc_whnf_core(tc, inner, cheap_rec, cheap_proj));
    c.reset_adopt(wc.steal());
  } else {
    TRY(expr w, tc_whnf(tc, inner));
    c.reset_adopt(w.steal());
  }
  return tc_reduce_proj_core(tc, c.ref(), e.proj_sname(), idx);
}

/* Upstream: src/kernel/type_checker.cpp:399-407 @ 6cb9bf8b09 (type_checker::whnf_fvar)
   [DIV-EXN] */
expected<expr, KernelErr> tc_whnf_fvar(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  u64 v = lk_lctx_whnf_fvar(&tc->lctx, e.raw());
  if (v != 0ULL) {
    expr own_v = expr::adopt(v);
    return tc_whnf_core(tc, own_v.ref(), cheap_rec, cheap_proj);
  }
  return expected<expr, KernelErr>::ok(e.to_owned());
}

/* Upstream: src/kernel/type_checker.cpp:466-550 @ 6cb9bf8b09 (type_checker::whnf_core_cached)
   [DIV-EXN, DIV-FUEL, DIV-NOTRACE] */
expected<expr, KernelErr> tc_whnf_core_cached(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj, bool cache) {
  ScopedRecDepth guard(tc);
  TRY_VOID(tc_expect_guard(tc, guard.ok()));

  u32 tag = e.kind();
  if (tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT || tag == LK_EXPR_MVAR ||
      tag == LK_EXPR_FORALLE || tag == LK_EXPR_CONST || tag == LK_EXPR_LAM ||
      tag == LK_EXPR_LIT) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  if (tag == LK_EXPR_MDATA) {
    return tc_whnf_core_cached(tc, e.mdata_expr(), cheap_rec, cheap_proj, cache);
  }
  if (tag == LK_EXPR_FVAR) {
    if (lk_lctx_is_let_fvar(&tc->lctx, e.raw()) == 0u) {
      return expected<expr, KernelErr>::ok(e.to_owned());
    }
  }

  LkTcState *st = tc->st;
  BiPool *pool = st->pool;
  if (cache) {
    lk_tc_sync_env(tc);
    u64 hit = lk_expr_map_find(__lk_rt, pool, &st->whnf_core_cache, e.raw());
    if (hit == LK_EMAP_OOM) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    if (hit != 0ULL) {
      return expected<expr, KernelErr>::ok(expr::borrow(hit));
    }
  }

  if (tag == LK_EXPR_FVAR) {
    return tc_whnf_fvar(tc, e, cheap_rec, cheap_proj);
  }

  expr r;
  if (tag == LK_EXPR_PROJ) {
    TRY(optional<expr> m_opt, tc_reduce_proj(tc, e, cheap_rec, cheap_proj));
    if (m_opt.has_value()) {
      expr m = std::move(m_opt).value_unchecked();
      TRY(expr r_proj, tc_whnf_core_cached(tc, m.ref(), cheap_rec, cheap_proj, false));
      r.reset_adopt(r_proj.steal());
    } else {
      r.reset_borrow(e.raw());
    }
  } else if (tag == LK_EXPR_APP) {
    ScopedU64Vec args;
    u64 f0_raw = args.collect_app_rev_args(e.raw());
    if (f0_raw == 0ULL) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
    bexpr f0(f0_raw);
    TRY(expr f, tc_whnf_core(tc, f0, cheap_rec, cheap_proj));
    if (f.is_lambda()) {
      bexpr cur_f = f.ref();
      u64 m = 1ULL;
      u64 num_args = args.size();
      while (cur_f.binding_body().is_lambda() && m < num_args) {
        cur_f = cur_f.binding_body();
        m = m + 1ULL;
      }
      TRY(expr inst, adopt_tc_expr(tc, lk_expr_instantiate(
        __lk_rt, cur_f.binding_body().raw(), m, args.data() + (num_args - m))));
      TRY(expr app_e, adopt_tc_expr(tc, lk_apply_rev_args(
        __lk_rt, inst.steal(), args.data(), num_args - m)));
      TRY(expr r_beta, tc_whnf_core_cached(tc, app_e.ref(), cheap_rec, cheap_proj, false));
      r.reset_adopt(r_beta.steal());
    } else {
      u32 same = f.ref().is_eqp(f0) ? 1u : lk_expr_eqv(__lk_rt, pool, f.raw(), f0.raw());
      if (same == LK_RES_OOM) {
        return expected<expr, KernelErr>::err(tc_fail_oom(tc));
      }
      if (same != 0u) {
        TRY(optional<expr> rr_opt, tc_reduce_recursor_ext(tc, e, cheap_rec, cheap_proj));
        if (rr_opt.has_value()) {
          expr rr = std::move(rr_opt).value_unchecked();
          return tc_whnf_core_cached(tc, rr.ref(), cheap_rec, cheap_proj, false);
        }
        return expected<expr, KernelErr>::ok(e.to_owned());
      }
      TRY(expr app_e, adopt_tc_expr(tc, lk_apply_rev_args(
        __lk_rt, f.steal(), args.data(), args.size())));
      TRY(expr r_app, tc_whnf_core_cached(tc, app_e.ref(), cheap_rec, cheap_proj, false));
      r.reset_adopt(r_app.steal());
    }
  } else {
    /* LK_EXPR_LETE */
    TRY(expr inst, adopt_tc_expr(
      tc, lk_expr_instantiate1(__lk_rt, e.let_body().raw(), e.let_value().raw())));
    TRY(expr r_let, tc_whnf_core_cached(tc, inst.ref(), cheap_rec, cheap_proj, false));
    r.reset_adopt(r_let.steal());
  }

  if (cache && !cheap_rec && !cheap_proj) {
    u32 ins = lk_expr_map_insert(__lk_rt, pool, &st->whnf_core_cache, e.raw(), r.raw());
    if (ins == 2u) {
      return expected<expr, KernelErr>::err(tc_fail_oom(tc));
    }
  }
  return expected<expr, KernelErr>::ok(std::move(r));
}

/* Upstream: src/kernel/type_checker.cpp:458-460 @ 6cb9bf8b09 (type_checker::whnf_core)
   [DIV-EXN] */
expected<expr, KernelErr> tc_whnf_core(
    LkTypeChecker *tc, bexpr e, bool cheap_rec, bool cheap_proj) {
  return tc_whnf_core_cached(tc, e, cheap_rec, cheap_proj, true);
}
"

private meta def lkTcWhnfCppSrc2 : String := "
/* Upstream: src/kernel/type_checker.cpp:613-627 @ 6cb9bf8b09 (type_checker::reduce_bin_nat_op)
   [DIV-EXN, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_reduce_bin_nat_op(
    LkTypeChecker *tc, u32 op, bexpr e, bool check_size) {
  TRY(expr arg1, tc_whnf(tc, e.app_fn().app_arg()));
  u64 v1 = lk_expr_to_nat_val(arg1.raw());
  if (v1 == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr arg2, tc_whnf(tc, e.app_arg()));
  u64 v2 = lk_expr_to_nat_val(arg2.raw());
  if (v2 == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr res, adopt_tc_expr(
    tc, lk_reduce_nat_binop(__lk_rt, tc->st->pool, op, v1, v2)));
  if (check_size) {
    u64 rnat = res.ref().lit_val().ctor_get(0u).raw();
    if (lk_tc_check_nat_size(tc, lk_nat_size_in_bytes(rnat)) == 0u) {
      return expected<optional<expr>, KernelErr>::err(tc->diag.err);
    }
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(res)));
}

/* Upstream: src/kernel/type_checker.cpp:629-644 @ 6cb9bf8b09 (type_checker::reduce_pow)
   [DIV-EXN, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_reduce_pow(LkTypeChecker *tc, bexpr e) {
  TRY(expr arg1, tc_whnf(tc, e.app_fn().app_arg()));
  u64 base = lk_expr_to_nat_val(arg1.raw());
  if (base == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr arg2, tc_whnf(tc, e.app_arg()));
  u64 exp = lk_expr_to_nat_val(arg2.raw());
  if (exp == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  u64 k = lk_tc_get_count_arg(tc, exp);
  if (k == 0xFFFFFFFFFFFFFFFFULL) {
    return expected<optional<expr>, KernelErr>::err(tc->diag.err);
  }
  if (base != 1ULL && base != 3ULL && k != 0ULL &&
      lk_nat_size_in_bytes(base) > tc->nat_max_size / k) {
    return expected<optional<expr>, KernelErr>::err(tc_fail_code(tc, LK_ERR_NAT_TOO_BIG));
  }
  TRY(expr res, adopt_tc_expr(
    tc, lk_reduce_nat_binop(__lk_rt, tc->st->pool, LK_NAT_OP_POW, base, exp)));
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(res)));
}

/* Upstream: src/kernel/type_checker.cpp:646-659 @ 6cb9bf8b09 (type_checker::reduce_shiftLeft)
   [DIV-EXN, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_reduce_shiftLeft(LkTypeChecker *tc, bexpr e) {
  TRY(expr arg1, tc_whnf(tc, e.app_fn().app_arg()));
  u64 v = lk_expr_to_nat_val(arg1.raw());
  if (v == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr arg2, tc_whnf(tc, e.app_arg()));
  u64 shift = lk_expr_to_nat_val(arg2.raw());
  if (shift == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  if (v != 1ULL) {
    u64 k = lk_tc_get_count_arg(tc, shift);
    if (k == 0xFFFFFFFFFFFFFFFFULL) {
      return expected<optional<expr>, KernelErr>::err(tc->diag.err);
    }
    u64 bsz = lk_nat_size_in_bytes(v);
    u64 extra = (k >> 3ULL) + 1ULL;
    if (bsz > tc->nat_max_size || extra > tc->nat_max_size - bsz) {
      return expected<optional<expr>, KernelErr>::err(tc_fail_code(tc, LK_ERR_NAT_TOO_BIG));
    }
  }
  TRY(expr res, adopt_tc_expr(
    tc, lk_reduce_nat_binop(__lk_rt, tc->st->pool, LK_NAT_OP_SHL, v, shift)));
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(res)));
}

/* Upstream: src/kernel/type_checker.cpp:661-669 @ 6cb9bf8b09 (type_checker::reduce_bin_nat_pred)
   [DIV-EXN, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_reduce_bin_nat_pred(
    LkTypeChecker *tc, u32 op, bexpr e) {
  TRY(expr arg1, tc_whnf(tc, e.app_fn().app_arg()));
  u64 v1 = lk_expr_to_nat_val(arg1.raw());
  if (v1 == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr arg2, tc_whnf(tc, e.app_arg()));
  u64 v2 = lk_expr_to_nat_val(arg2.raw());
  if (v2 == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  TRY(expr res, adopt_tc_expr(
    tc, lk_reduce_nat_binop(__lk_rt, tc->st->pool, op, v1, v2)));
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(res)));
}

/* Stack-safety guard for recursive `tc_reduce_nat -> tc_whnf -> tc_reduce_nat` chains (`D1`).
   Tracked separately from `tc->rec_depth` in bit-packed `tc->diag.pad` (offset 76):
   - low 20 bits (`pad & 0xFFFFFu`): current recursion depth (`0 .. 1,048,575`);
   - bits 20..29 (`(pad >> 20u) & 0x3FFu`): thread-stack-derived cap in 1024-frame units
     (`0` -> default `LK_TC_MAX_NAT_REC_DEPTH = 24576u`, preserving exact `pad == 0` default;
     `1..1023` -> `1024..1,047,552 < 0xFFFFFu`, so `pad + 1u` never carries into bit 20).
   Keeps `tc->rec_depth` matching upstream Lean 4.38.0's exact 3 `scope_rec_depth` sites while
   mirroring upstream's thread-stack-sized `check_system()` probe. */
#define LK_TC_MAX_NAT_REC_DEPTH 24576u
#define LK_TC_NAT_CUR_MASK      0xFFFFFu
#define LK_TC_NAT_CAP_SHIFT     20u
#define LK_TC_NAT_CAP_MASK      0x3FFu

class ScopedNatDepth {
private:
  LkTypeChecker *m_tc;
  u32            m_ok;
  u32            m_pad;
public:
  inline ScopedNatDepth(LkTypeChecker *tc) : m_tc(tc), m_ok(0u), m_pad(0u) {
    if (tc->diag.err != LK_ERR_OK) {
      return;
    }
    u32 pad = tc->diag.pad;
    u32 cur = pad & LK_TC_NAT_CUR_MASK;
    u32 cap_k10 = (pad >> LK_TC_NAT_CAP_SHIFT) & LK_TC_NAT_CAP_MASK;
    u32 lim = (cap_k10 != 0u) ? (cap_k10 << 10u) : LK_TC_MAX_NAT_REC_DEPTH;
    if (cur >= lim) {
      lk_tc_set_err(tc, LK_ERR_DEEP_RECURSION, 0ULL, 0ULL, 0ULL);
      return;
    }
    tc->diag.pad = pad + 1u;
    m_ok = 1u;
  }
  ScopedNatDepth(const ScopedNatDepth &) = delete;
  ScopedNatDepth & operator=(const ScopedNatDepth &) = delete;
  inline ~ScopedNatDepth() {
    if (m_ok != 0u) {
      m_tc->diag.pad = m_tc->diag.pad - 1u;
    }
  }
  inline u32 ok(void) const { return m_ok; }
};

/* Upstream: src/kernel/type_checker.cpp:671-702 @ 6cb9bf8b09 (type_checker::reduce_nat)
   [DIV-EXN, DIV-FUEL, DIV-NOGLOB] */
expected<optional<expr>, KernelErr> tc_reduce_nat(LkTypeChecker *tc, bexpr e) {
  u64 nargs = e.get_app_num_args();
  if (nargs == 1ULL) {
    bexpr f = e.app_fn();
    if (!f.is_const() || !f.const_levels().is_nil()) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    if (lk_name_is_nat_op(f.const_name().raw()) != LK_NAT_OP_SUCC) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    ScopedNatDepth guard(tc);
    TRY_VOID(tc_expect_guard(tc, guard.ok()));
    TRY(expr arg, tc_whnf(tc, e.app_arg()));
    u64 v0 = lk_expr_to_nat_val(arg.raw());
    if (v0 == 0ULL) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    TRY(obj v1, tc_adopt_obj(tc, lk_nat_succ(__lk_rt, tc->st->pool, v0)));
    if (lk_tc_check_nat_size(tc, lk_nat_size_in_bytes(v1.raw())) == 0u) {
      return expected<optional<expr>, KernelErr>::err(tc->diag.err);
    }
    TRY(obj lit, tc_adopt_obj(tc, lk_lit_mk_nat(__lk_rt, v1.steal())));
    TRY(expr re, adopt_tc_expr(tc, lk_expr_mk_lit(__lk_rt, lit.steal())));
    return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(re)));
  } else if (nargs == 2ULL) {
    bexpr f = e.app_fn().app_fn();
    if (!f.is_const() || !f.const_levels().is_nil()) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    u32 op = lk_name_is_nat_op(f.const_name().raw());
    if (op == 0u || op == LK_NAT_OP_SUCC) {
      return expected<optional<expr>, KernelErr>::ok(std::nullopt);
    }
    ScopedNatDepth guard(tc);
    TRY_VOID(tc_expect_guard(tc, guard.ok()));
    if (op == LK_NAT_OP_ADD || op == LK_NAT_OP_SUB || op == LK_NAT_OP_MUL) {
      return tc_reduce_bin_nat_op(tc, op, e, true);
    }
    if (op == LK_NAT_OP_POW) {
      return tc_reduce_pow(tc, e);
    }
    if (op == LK_NAT_OP_GCD || op == LK_NAT_OP_MOD || op == LK_NAT_OP_DIV ||
        op == LK_NAT_OP_LAND || op == LK_NAT_OP_LOR || op == LK_NAT_OP_XOR ||
        op == LK_NAT_OP_SHR) {
      return tc_reduce_bin_nat_op(tc, op, e, false);
    }
    if (op == LK_NAT_OP_BEQ || op == LK_NAT_OP_BLE) {
      return tc_reduce_bin_nat_pred(tc, op, e);
    }
    if (op == LK_NAT_OP_SHL) {
      return tc_reduce_shiftLeft(tc, e);
    }
  }
  return expected<optional<expr>, KernelErr>::ok(std::nullopt);
}

/* Upstream: src/kernel/type_checker.cpp:705-742 @ 6cb9bf8b09 (type_checker::whnf)
   [DIV-EXN, DIV-FUEL, DIV-ACCEL] */
expected<expr, KernelErr> tc_whnf(LkTypeChecker *tc, bexpr e) {
  if (tc->diag.err != LK_ERR_OK) {
    return expected<expr, KernelErr>::err(tc->diag.err);
  }
  u32 tag = e.kind();
  if (tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT || tag == LK_EXPR_MVAR ||
      tag == LK_EXPR_FORALLE || tag == LK_EXPR_LIT) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  if (tag == LK_EXPR_MDATA) {
    return tc_whnf(tc, e.mdata_expr());
  }
  if (tag == LK_EXPR_FVAR) {
    if (lk_lctx_is_let_fvar(&tc->lctx, e.raw()) == 0u) {
      return expected<expr, KernelErr>::ok(e.to_owned());
    }
  }
  lk_tc_sync_env(tc);
  LkTcState *st = tc->st;
  BiPool *pool = st->pool;
  u64 hit = lk_expr_map_find(__lk_rt, pool, &st->whnf_cache, e.raw());
  if (hit == LK_EMAP_OOM) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  if (hit != 0ULL) {
    return expected<expr, KernelErr>::ok(expr::borrow(hit));
  }
  /* Mode-V native acceleration hook at `whnf` entry (NEVER in `whnf_core`!). */
  if (tc->hooks != nullptr && tag == LK_EXPR_APP) {
    TRY(optional<expr> ar_opt, tc_accel_dispatch_ext(tc, e));
    if (ar_opt.has_value()) {
      expr ar = std::move(ar_opt).value_unchecked();
      u32 ins = lk_expr_map_insert(__lk_rt, pool, &st->whnf_cache, e.raw(), ar.raw());
      if (ins == 2u) {
        return expected<expr, KernelErr>::err(tc_fail_oom(tc));
      }
      return expected<expr, KernelErr>::ok(std::move(ar));
    }
  }
  expr t = e.to_owned();
  while (true) {
    TRY(expr t1, tc_whnf_core(tc, t.ref(), false, false));
    TRY(optional<expr> v_opt, tc_reduce_nat(tc, t1.ref()));
    if (v_opt.has_value()) {
      expr v = std::move(v_opt).value_unchecked();
      u32 ins = lk_expr_map_insert(__lk_rt, pool, &st->whnf_cache, e.raw(), v.raw());
      if (ins == 2u) {
        return expected<expr, KernelErr>::err(tc_fail_oom(tc));
      }
      return expected<expr, KernelErr>::ok(std::move(v));
    }
    TRY(optional<expr> next_opt, tc_unfold_definition_ext(tc, t1.ref()));
    if (next_opt.has_value()) {
      if (tc->fuel == 0ULL) {
        return expected<expr, KernelErr>::err(tc_fail_code(tc, LK_ERR_FUEL));
      }
      tc->fuel = tc->fuel - 1ULL;
      expr next_t = std::move(next_opt).value_unchecked();
      t.reset_adopt(next_t.steal());
    } else {
      u32 ins = lk_expr_map_insert(__lk_rt, pool, &st->whnf_cache, e.raw(), t1.raw());
      if (ins == 2u) {
        return expected<expr, KernelErr>::err(tc_fail_oom(tc));
      }
      return expected<expr, KernelErr>::ok(std::move(t1));
    }
  }
  return expected<expr, KernelErr>::err(tc_fail_code(tc, LK_ERR_OTHER));
}

/* Upstream: src/kernel/type_checker.cpp:62-71 @ 6cb9bf8b09 (type_checker::ensure_sort_core)
   [DIV-EXN] */
expected<expr, KernelErr> tc_ensure_sort_core(LkTypeChecker *tc, bexpr e, bexpr s) {
  if (e.is_sort()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  TRY(expr new_e, tc_whnf(tc, e));
  if (new_e.is_sort()) {
    return expected<expr, KernelErr>::ok(std::move(new_e));
  }
  return expected<expr, KernelErr>::err(
    tc_fail(tc, LK_ERR_TYPE_EXPECTED, s.raw(), 0ULL, 0ULL));
}

/* Upstream: src/kernel/type_checker.cpp:74-83 @ 6cb9bf8b09 (type_checker::ensure_pi_core)
   [DIV-EXN] */
expected<expr, KernelErr> tc_ensure_pi_core(LkTypeChecker *tc, bexpr e, bexpr s) {
  if (e.is_pi()) {
    return expected<expr, KernelErr>::ok(e.to_owned());
  }
  TRY(expr new_e, tc_whnf(tc, e));
  if (new_e.is_pi()) {
    return expected<expr, KernelErr>::ok(std::move(new_e));
  }
  return expected<expr, KernelErr>::err(
    tc_fail(tc, LK_ERR_FUN_EXPECTED, s.raw(), 0ULL, 0ULL));
}

/* Upstream: src/kernel/type_checker.cpp:364-366 @ 6cb9bf8b09 (type_checker::ensure_sort)
   [DIV-EXN] */
expected<expr, KernelErr> tc_ensure_sort(LkTypeChecker *tc, bexpr e, bexpr s) {
  return tc_ensure_sort_core(tc, e, s);
}

/* Local ABI convenience alias mirroring `ensure_sort` (calls `ensure_pi_core` at
   `src/kernel/type_checker.h:67` / `src/kernel/type_checker.cpp:74-83` @ 6cb9bf8b09) [DIV-EXN] */
expected<expr, KernelErr> tc_ensure_pi(LkTypeChecker *tc, bexpr e, bexpr s) {
  return tc_ensure_pi_core(tc, e, s);
}

/* Upstream: src/kernel/type_checker.h:160 @ 6cb9bf8b09 (type_checker::ensure_type) [DIV-EXN] */
expected<expr, KernelErr> tc_ensure_type(LkTypeChecker *tc, bexpr e) {
  TRY(expr ty, tc_infer_ext(tc, e));
  return tc_ensure_sort_core(tc, ty.ref(), e);
}

/* Upstream: src/kernel/type_checker.cpp:369-375 @ 6cb9bf8b09 (type_checker::is_prop) [DIV-EXN] */
expected<bool, KernelErr> tc_is_prop(LkTypeChecker *tc, bexpr e) {
  TRY(expr ty, tc_infer_ext(tc, e));
  TRY(expr s, tc_ensure_sort(tc, ty.ref(), ty.ref()));
  u32 z = lk_level_normalizes_to_zero(__lk_rt, s.sort_level().raw());
  if (z == LK_RES_OOM) {
    return expected<bool, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<bool, KernelErr>::ok(z != 0u);
}

} // namespace lean
"

private meta def lkTcWhnfCppSrc3 : String := "
/* ---- Pinned `extern \"C\"` C ABI Entrypoints (<= 15 lines each) ---- */

extern \"C\" u64 lk_tc_reduce_proj_core(LkTypeChecker *tc, u64 c, u64 sname, u64 idx) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_reduce_proj_core(tc, lean::bexpr(c), lean::bname(sname), idx);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_reduce_proj(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_reduce_proj(tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_whnf_fvar(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_whnf_fvar(tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_whnf_core_cached(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj, u32 cache) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_whnf_core_cached(
    tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u, cache != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_whnf_core(
    LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_whnf_core(tc, lean::bexpr(e), cheap_rec != 0u, cheap_proj != 0u);
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_reduce_nat(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<optional<lean::expr>, lean::KernelErr> res =
    lean::tc_reduce_nat(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  optional<lean::expr> opt = std::move(res).value_unchecked();
  if (!opt.has_value()) { return 0ULL; }
  lean::expr out = std::move(opt).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_whnf(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_whnf(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_ensure_sort_core(LkTypeChecker *tc, u64 e, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_ensure_sort_core(tc, lean::bexpr(e), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_ensure_pi_core(LkTypeChecker *tc, u64 e, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_ensure_pi_core(tc, lean::bexpr(e), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_ensure_sort(LkTypeChecker *tc, u64 e, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_ensure_sort(tc, lean::bexpr(e), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_ensure_pi(LkTypeChecker *tc, u64 e, u64 s) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res =
    lean::tc_ensure_pi(tc, lean::bexpr(e), lean::bexpr(s));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u64 lk_tc_ensure_type(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<lean::expr, lean::KernelErr> res = lean::tc_ensure_type(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return 0ULL;
  }
  lean::expr out = std::move(res).value_unchecked();
  return out.steal();
}

extern \"C\" u32 lk_tc_is_prop(LkTypeChecker *tc, u64 e) {
  LkRuntime *__lk_rt = tc->st->rt;
  expected<bool, lean::KernelErr> res = lean::tc_is_prop(tc, lean::bexpr(e));
  if (!res.has_value()) {
    lean::tc_ensure_err(tc, res.error_unchecked());
    return LK_TC_ERR;
  }
  return res.value_unchecked() ? LK_TC_TRUE : LK_TC_FALSE;
}
"

public section

run_cmd elabLkC0pp1 `lkTcWhnfSrc (lkTcWhnfCppSrc1 ++ lkTcWhnfCppSrc2 ++ lkTcWhnfCppSrc3)
  (cyclic := true)

/-- All `30` `c0++1` WHNF / Nat / projection / sort-ensure functions (`17` `namespace lean` +
`13` `extern "C"`). -/
@[expose] def lkTcWhnf_fns : List Fn :=
  lkTcWhnfSrc_fns

end

#guard lkTcWhnf_fns.length == 30
#guard lkTcWhnf_fns.all Fn.noStackAlloc
#guard lkTcWhnf_fns.all (fun f => f.as.length <= 6)
#guard lkTcWhnf_fns.all (fun f => f.checkCallsOk f.callees [])

public section

theorem lkTcWhnf_fns_wf : ∀ f ∈ lkTcWhnf_fns, f.Wf :=
  lkTcWhnfSrc_fns_wf

end

private theorem lkTcWhnf_std3_bundle : True := by
  let _ := @lkTcWhnf_fns_wf
  trivial

#assert_std3 lkTcWhnf_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
