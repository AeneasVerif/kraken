/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

/-!
# Upstreamable C++0 TypeChecker Native-Acceleration Hook (`LeanKernel/TypeChecker/AccelHook`)

Crisp, self-contained, zero-overhead C++0 integration layer (`0` ISA imports, `0` edits to
`LeanKernel/{Runtime,Core,Env}/`, `realFnPtr := true`) registering `cpp0_header! "lk_tc_accel.hpp"`
and compiling:
1. **`lean::AccelHooks` (`sizeof == 48`)**: small POD descriptor holding an optional real 8-byte
   Mode-V native-acceleration callback `AccelReduceCb`, opaque context `cb_ctx`, re-entrancy
   guard `in_accel_hook`, `wp_mode_enabled` toggle, and stats counters (`hits`, `misses`,
   `rejected`). When `hooks == nullptr` or `accel_cb == nullptr`, zero-overhead O(1) pass-through!
2. **`lean::ScopedAccelGuard` (`sizeof == 16`, `.sroa`)**: lexical C++0 RAII guard setting
   `hooks->in_accel_hook = 1u` on entry and restoring the saved value on EVERY exit path
   (preventing infinite re-entrancy if the proof gate calls `infer_type`/`is_def_eq`).
3. **`lk_cpp0_accel_hooks_init` & `lk_cpp0_whnf_ctx_is_synced`**: POD initializer for
   `lean::AccelHooks` and O(1) `LkWhnfCtx` environment/version sync check (`cached_env == env &&
   cached_ver == (env ? env->version : 0)`).
4. **`lk_cpp0_try_reduce_accel` & `lk_cpp0_try_reduce_accel_gated`**: O(1) fail-closed guards
   (`nullptr`, disabled, re-entrant, `unfold_delta` / `cheap_rec` / `cheap_proj` gate keeping
   `whnf_core` δ-free, null, scalar, non-`Expr.app`, `LK_NON_GROUND_MASK != 0`) ->
   `ScopedAccelGuard` -> real 8-byte function-pointer `callInd` to `hooks->accel_cb` ->
   `ctx->last_err` OOM separation (OOM is not counted as a miss!) -> `lean::scoped_obj_ref` RAII
   ownership + defensive groundness guard (`lk_expr_is_ground(r) != 0u`, zero-leak `lk_dec`).
5. **`lk_cpp0_whnf_cache_put_ground` & `lk_cpp0_whnf_cache_put_ground_alloc`**: ground-only
   linear-probe insert into `LkWhnfCache` (plus cold-cache 16-slot initial allocation via
   `c0_mheap_malloc` when `cap == 0 && entries == nullptr`), preserving `Env.Spec.WhnfCacheInv`.
6. **`lk_cpp0_whnf_core_accel` & `lk_cpp0_whnf_accel`**: env/version-synced `whnf_core`
   (backward-compatible 6-arg signature) and `type_checker::whnf` entry wrappers composing
   env/version sync guard, ground `lk_whnf_cache_lookup`, Mode-V acceleration, cold-capable
   ground cache recording, `ctx->last_err` OOM abort, and fallback delegation.
7. **`lk_cpp0_mk_nat_lit_expr`, `lk_cpp0_mk_prod_nat_nat_expr`, & `lk_cpp0_mk_res_ok_pair_expr`**:
   verified C++0 RAII `lean::scoped_obj_ref` Mode-V result builders constructing `Prod.mk rc out`
   (for `evalWpLqb0`) and `Res.ok (Prod.mk rc out)` (for `runSafeLqb0Wp`) with automatic
   zero-leak OOM cleanup across every allocation point.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

public section

cpp0_header! "lk_tc_accel.hpp" "
#ifndef LK_TC_ACCEL_HPP
#define LK_TC_ACCEL_HPP

#include \"lk_object_ref.hpp\"
#include \"lk_expr.h\"
#include \"lk_whnf.h\"

#define LK_WHNF_FLAG_DELTA       1u
#define LK_WHNF_FLAG_CHEAP_REC   2u
#define LK_WHNF_FLAG_CHEAP_PROJ  4u

extern \"C\" {
  u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
  u64 lk_hash_u64(u64 x);
  u32 lk_expr_is_ground(u64 e);
  u64 lk_whnf_cache_lookup(LkWhnfCache *c, u64 key);
  u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
  u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
}

namespace lean {

/* Real 8-byte function pointer for verified Mode-V Wp-driven native execution callbacks. */
using AccelReduceCb = u64 (*)(LkRuntime *, LkWhnfCtx *, u64, void *);

/* Real 8-byte function pointer for delegating to vanilla `whnf_core` on miss/fallback. */
using FallbackWhnfCb = u64 (*)(LkRuntime *, LkWhnfCtx *, u64, void *);

/* Crisp POD descriptor for optional verified native acceleration inside `type_checker`. */
struct AccelHooks {
  AccelReduceCb accel_cb;
  void         *cb_ctx;
  u32           in_accel_hook;
  u32           wp_mode_enabled;
  u64           hits;
  u64           misses;
  u64           rejected;
};

static_assert(sizeof(AccelHooks) == 48ULL, \"AccelHooks size must be 48 bytes\");
static_assert(offsetof(AccelHooks, accel_cb) == 0ULL, \"AccelHooks.accel_cb offset\");
static_assert(offsetof(AccelHooks, cb_ctx) == 8ULL, \"AccelHooks.cb_ctx offset\");
static_assert(offsetof(AccelHooks, in_accel_hook) == 16ULL, \"AccelHooks.in_accel_hook offset\");
static_assert(offsetof(AccelHooks, wp_mode_enabled) == 20ULL,
              \"AccelHooks.wp_mode_enabled offset\");
static_assert(offsetof(AccelHooks, hits) == 24ULL, \"AccelHooks.hits offset\");
static_assert(offsetof(AccelHooks, misses) == 32ULL, \"AccelHooks.misses offset\");
static_assert(offsetof(AccelHooks, rejected) == 40ULL, \"AccelHooks.rejected offset\");

/* Lexical C++0 RAII re-entrancy guard (.sroa): sets `in_accel_hook = 1u` on construction and
   restores the prior value on EVERY exit path (early return, OOM, gate reject, or hit). */
class ScopedAccelGuard {
private:
  AccelHooks *m_hooks;
  u32         m_prev;
public:
  inline ScopedAccelGuard(AccelHooks *hooks)
    : m_hooks(hooks), m_prev(hooks->in_accel_hook) {
    m_hooks->in_accel_hook = 1u;
  }
  ScopedAccelGuard(const ScopedAccelGuard &) = delete;
  ScopedAccelGuard & operator=(const ScopedAccelGuard &) = delete;
  inline ~ScopedAccelGuard() {
    m_hooks->in_accel_hook = m_prev;
  }
  inline u32 prev(void) const { return m_prev; }
};

static_assert(sizeof(ScopedAccelGuard) == 16ULL, \"ScopedAccelGuard is 16 bytes\");

} // namespace lean

#endif
"

lk_cpp0! lkTcAccelHooksSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_tc_accel.hpp\"

extern \"C\" void lk_cpp0_accel_hooks_init(
    lean::AccelHooks *hooks, lean::AccelReduceCb cb, void *cb_ctx, u32 wp_mode) {
  hooks->accel_cb = cb;
  hooks->cb_ctx = cb_ctx;
  hooks->in_accel_hook = 0u;
  hooks->wp_mode_enabled = wp_mode;
  hooks->hits = 0ULL;
  hooks->misses = 0ULL;
  hooks->rejected = 0ULL;
}

extern \"C\" u32 lk_cpp0_whnf_ctx_is_synced(LkWhnfCtx *ctx) {
  if ((u64)ctx == 0ULL) {
    return 0u;
  }
  LkEnv *env = ctx->env;
  if (ctx->cached_env != env) {
    return 0u;
  }
  u64 ver = ((u64)env == 0ULL) ? 0ULL : env->version;
  return (ctx->cached_ver == ver) ? 1u : 0u;
}

extern \"C\" u64 lk_cpp0_whnf_cache_put_ground(LkWhnfCache *c, u64 key, u64 val) {
  if ((u64)c == 0ULL || key == 0ULL || val == 0ULL) {
    return 0ULL;
  }
  if (lk_is_scalar(key) != 0u || lk_is_scalar(val) != 0u) {
    return 0ULL;
  }
  if (lk_expr_is_ground(key) == 0u || lk_expr_is_ground(val) == 0u) {
    return 0ULL;
  }
  u64 cap = c->cap;
  LkWhnfCacheEntry *es = c->entries;
  if (cap == 0ULL || (u64)es == 0ULL || c->len >= cap) {
    return 0ULL;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      lk_inc(key);
      lk_inc(val);
      es[idx].key = key;
      es[idx].val = val;
      es[idx].state = LK_SLOT_USED;
      c->len = c->len + 1ULL;
      return 1ULL;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      return 0ULL;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

extern \"C\" u64 lk_cpp0_whnf_cache_put_ground_alloc(
    LkRuntime *rt, LkWhnfCache *c, u64 key, u64 val) {
  if ((u64)c == 0ULL || key == 0ULL || val == 0ULL) {
    return 0ULL;
  }
  if (lk_is_scalar(key) != 0u || lk_is_scalar(val) != 0u) {
    return 0ULL;
  }
  if (lk_expr_is_ground(key) == 0u || lk_expr_is_ground(val) == 0u) {
    return 0ULL;
  }
  if (c->cap == 0ULL && (u64)c->entries == 0ULL) {
    if ((u64)rt == 0ULL) {
      return 0ULL;
    }
    u64 raw = c0_mheap_malloc(&rt->mh, 384ULL);
    if (raw == 0ULL) {
      return 0ULL;
    }
    LkWhnfCacheEntry *es = (LkWhnfCacheEntry *)raw;
    u64 i = 0ULL;
    while (i < 16ULL) {
      es[i].key = 0ULL;
      es[i].val = 0ULL;
      es[i].state = LK_SLOT_EMPTY;
      i = i + 1ULL;
    }
    c->entries = es;
    c->cap = 16ULL;
    c->len = 0ULL;
  }
  return lk_cpp0_whnf_cache_put_ground(c, key, val);
}

extern \"C\" u64 lk_cpp0_try_reduce_accel(
    LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e) {
  if ((u64)hooks == 0ULL) {
    return 0ULL;
  }
  lean::AccelReduceCb cb = hooks->accel_cb;
  if (cb == nullptr || hooks->wp_mode_enabled == 0u || hooks->in_accel_hook != 0u) {
    return 0ULL;
  }
  if (e == 0ULL || lk_is_scalar(e) != 0u) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  if (lk_obj_tag(e) != LK_EXPR_APP) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  if (lk_expr_is_ground(e) == 0u) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  /* Defense-in-depth: also verify the final application argument (proof term `h` for
     `runSafeLqb0Wp`/`evalWpLqb0`) is itself a non-null, non-scalar ground `Expr`,
     blocking any `fvar` from a contradictory local context even if cached data were stale. */
  u64 last_arg = lk_ctor_get(e, 1u);
  if (last_arg == 0ULL || lk_is_scalar(last_arg) != 0u || lk_expr_is_ground(last_arg) == 0u) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  lean::ScopedAccelGuard guard(hooks);
  u64 raw_r = cb(rt, ctx, e, hooks->cb_ctx);
  if (raw_r == 0ULL) {
    if ((u64)ctx == 0ULL || ctx->last_err == LK_WHNF_ERR_OK) {
      hooks->misses = hooks->misses + 1ULL;
    }
    return 0ULL;
  }
  lean::scoped_obj_ref owned_r(rt, raw_r);
  if (lk_is_scalar(owned_r.raw()) != 0u || lk_expr_is_ground(owned_r.raw()) == 0u) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  hooks->hits = hooks->hits + 1ULL;
  return owned_r.steal();
}

extern \"C\" u64 lk_cpp0_try_reduce_accel_gated(
    LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e, u32 flags) {
  if ((flags & LK_WHNF_FLAG_DELTA) == 0u ||
      (flags & (LK_WHNF_FLAG_CHEAP_REC | LK_WHNF_FLAG_CHEAP_PROJ)) != 0u) {
    return 0ULL;
  }
  return lk_cpp0_try_reduce_accel(rt, ctx, hooks, e);
}

extern \"C\" u64 lk_cpp0_whnf_core_accel(
    LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e,
    lean::FallbackWhnfCb fallback_cb, void *fallback_ctx) {
  if (e == 0ULL) {
    return 0ULL;
  }
  if ((u64)ctx != 0ULL && ctx->use_cache != 0u) {
    LkEnv *env = ctx->env;
    u32 synced = 0u;
    if (ctx->cached_env == env) {
      u64 ver = ((u64)env == 0ULL) ? 0ULL : env->version;
      if (ctx->cached_ver == ver) {
        synced = 1u;
      }
    }
    if (synced == 0u) {
      if (fallback_cb == nullptr) {
        return 0ULL;
      }
      return fallback_cb(rt, ctx, e, fallback_ctx);
    }
    u64 hit = lk_whnf_cache_lookup(&ctx->whnf_cache, e);
    if (hit != 0ULL) {
      lk_inc(hit);
      return hit;
    }
  }
  u64 accel_r = lk_cpp0_try_reduce_accel(rt, ctx, hooks, e);
  if ((u64)ctx != 0ULL && ctx->last_err != LK_WHNF_ERR_OK) {
    if (accel_r != 0ULL) {
      lk_dec(rt, accel_r);
    }
    return 0ULL;
  }
  if (accel_r != 0ULL) {
    if ((u64)ctx != 0ULL && ctx->use_cache != 0u) {
      u64 cached_ok = lk_cpp0_whnf_cache_put_ground(&ctx->whnf_cache, e, accel_r);
      if (cached_ok != 0ULL) {
        return accel_r;
      }
    }
    return accel_r;
  }
  if (fallback_cb == nullptr) {
    return 0ULL;
  }
  return fallback_cb(rt, ctx, e, fallback_ctx);
}

extern \"C\" u64 lk_cpp0_whnf_accel(
    LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e,
    lean::FallbackWhnfCb fallback_cb, void *fallback_ctx) {
  if (e == 0ULL) {
    return 0ULL;
  }
  if ((u64)ctx != 0ULL && ctx->use_cache != 0u) {
    if (lk_cpp0_whnf_ctx_is_synced(ctx) == 0u) {
      if (fallback_cb == nullptr) {
        return 0ULL;
      }
      return fallback_cb(rt, ctx, e, fallback_ctx);
    }
    u64 hit = lk_whnf_cache_lookup(&ctx->whnf_cache, e);
    if (hit != 0ULL) {
      lk_inc(hit);
      return hit;
    }
  }
  u64 accel_r = lk_cpp0_try_reduce_accel_gated(rt, ctx, hooks, e, LK_WHNF_FLAG_DELTA);
  if ((u64)ctx != 0ULL && ctx->last_err != LK_WHNF_ERR_OK) {
    if (accel_r != 0ULL) {
      lk_dec(rt, accel_r);
    }
    return 0ULL;
  }
  if (accel_r != 0ULL) {
    if ((u64)ctx != 0ULL && ctx->use_cache != 0u) {
      u64 cached_ok = lk_cpp0_whnf_cache_put_ground_alloc(rt, &ctx->whnf_cache, e, accel_r);
      if (cached_ok != 0ULL) {
        return accel_r;
      }
    }
    return accel_r;
  }
  if (fallback_cb == nullptr) {
    return 0ULL;
  }
  return fallback_cb(rt, ctx, e, fallback_ctx);
}

extern \"C\" u64 lk_cpp0_mk_nat_lit_expr(LkRuntime *rt, u64 nat_obj) {
  u64 lit = lk_lit_mk_nat(rt, nat_obj);
  if (lit == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_lit(rt, lit);
}

extern \"C\" u64 lk_cpp0_mk_prod_nat_nat_expr(
    LkRuntime *rt, u64 prod_mk_head, u64 rc_nat, u64 out_nat) {
  lean::scoped_obj_ref own_rc(rt, rc_nat);
  lean::scoped_obj_ref own_out(rt, out_nat);
  u64 rc_e = lk_cpp0_mk_nat_lit_expr(rt, own_rc.steal());
  if (rc_e == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_rc_e(rt, rc_e);
  u64 out_e = lk_cpp0_mk_nat_lit_expr(rt, own_out.steal());
  if (out_e == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_out_e(rt, out_e);
  lk_inc(prod_mk_head);
  u64 p1 = lk_expr_mk_app(rt, prod_mk_head, own_rc_e.steal());
  if (p1 == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_app(rt, p1, own_out_e.steal());
}

extern \"C\" u64 lk_cpp0_mk_res_ok_pair_expr(
    LkRuntime *rt, u64 res_ok_head, u64 prod_mk_head, u64 rc_nat, u64 out_nat) {
  u64 pair_e = lk_cpp0_mk_prod_nat_nat_expr(rt, prod_mk_head, rc_nat, out_nat);
  if (pair_e == 0ULL) {
    return 0ULL;
  }
  lk_inc(res_ok_head);
  return lk_expr_mk_app(rt, res_ok_head, pair_e);
}
"

/-- All 11 C++0 TypeChecker acceleration functions compiled from `lk_tc_accel.hpp`. -/
@[expose] def lkTcAccel_fns : List Fn :=
  lkTcAccelHooksSrc_fns

/-- Pure non-`callInd` helper subset (`init`, `whnf_ctx_is_synced`, `whnf_cache_put_ground`,
`whnf_cache_put_ground_alloc`, `mk_nat_lit_expr`, `mk_prod_nat_nat_expr`,
`mk_res_ok_pair_expr`). -/
@[expose] def lkTcAccelHelpers_fns : List Fn :=
  [ lk_cpp0_accel_hooks_init, lk_cpp0_whnf_ctx_is_synced
  , lk_cpp0_whnf_cache_put_ground, lk_cpp0_whnf_cache_put_ground_alloc
  , lk_cpp0_mk_nat_lit_expr, lk_cpp0_mk_prod_nat_nat_expr, lk_cpp0_mk_res_ok_pair_expr ]

end

#guard lkTcAccel_fns.length == 11
#guard lkTcAccel_fns.all (fun f => f.as.length <= 6)

public section

theorem lkTcAccel_fns_wf : ∀ f ∈ lkTcAccel_fns, f.Wf :=
  lkTcAccelHooksSrc_fns_wf

end

end LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
