/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment

/-!
# Pure βδιζ `whnf_core`, `unfold_definition`, & `is_def_eq_core` (`LeanKernel/Env/WhnfCore`)

100% acyclic, iterative, fuel-bounded C0 implementation of Lean `4.37.0-nightly-2026-11-08`
`whnf_core`, `unfold_definition`, and `is_def_eq_core` (`src/kernel/type_checker.{h,cpp}`):
- **Groundness & `NON_GROUND_MASK == 0` Cache Discipline**:
  - `LK_NON_GROUND_MASK = 0xFFFFFF0000000000ULL` (`hasFVar | hasExprMVar | hasLevelMVar |
    hasLevelParam | looseBVarRange`).
  - `LkWhnfCache` and ref-counted `LkPtrPairSet` (`defeq_cache`) strictly cache ONLY ground
    expressions (`(lk_expr_data(e) & LK_NON_GROUND_MASK) == 0ULL`), preserving two-zone
    `H_heap ∪ H_persist` ownership with zero ABA pointer reuse and zero leaks.
- **Pure βδιζ `whnf_core` (`lk_whnf_core`, `lk_whnf`, `lk_whnf_cheap`)**:
  - β-reduction (multi-arg spine via `lk_expr_instantiate`), ζ-reduction of `letE`, δ-unfolding
    of `defnInfo` via `lk_expr_instantiate_lparams`, `proj` reduction on `ctorInfo` applications,
    `mdata` stripping, all `15` upstream kernel `Nat.*` literal reductions (arbitrary-precision
    `LkMpz` via `MpzBridge`), `lk_nat_lit_to_ctor`, and Lean `4.37.0` UTF-8 `lk_str_lit_to_ctor`
    (`String.ofList [Char.ofNat cp, ...]`).
- **`is_def_eq_core` (`lk_is_def_eq_core`)**:
  - Structural fast path (`a == b`, `lk_expr_eqv`, ground `defeq_cache`), `whnf_core`,
    `Sort`/`Const`/`App`/`Lam`/`ForallE` congruence, `Nat`/`String` literal-vs-ctor conversion,
    `ReducibilityHints`-guided lazy delta unfolding with speculative same-head arg comparison,
    and `thmInfo` proof-irrelevance hook.
- `0` externs, `0` exits, `0` stackalloc, acyclic, `<= 5` args, UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment

public section

c0_header! "lk_whnf.h" "
#ifndef LK_WHNF_H
#define LK_WHNF_H

#include \"lk_env.h\"

#define LK_NON_GROUND_MASK      0xFFFFFF0000000000ULL
#define LK_WHNF_DEFAULT_FUEL    100000ULL

#define LK_WHNF_ERR_OK          0u
#define LK_WHNF_ERR_OOM         1u
#define LK_WHNF_ERR_FUEL        2u

#define LK_DEFEQ_FALSE          0u
#define LK_DEFEQ_TRUE           1u
#define LK_DEFEQ_OOM            2u
#define LK_DEFEQ_FUEL           3u

#define LK_NAT_OP_NONE          0u
#define LK_NAT_OP_SUCC          1u
#define LK_NAT_OP_ADD           2u
#define LK_NAT_OP_SUB           3u
#define LK_NAT_OP_MUL           4u
#define LK_NAT_OP_DIV           5u
#define LK_NAT_OP_MOD           6u
#define LK_NAT_OP_GCD           7u
#define LK_NAT_OP_POW           8u
#define LK_NAT_OP_BEQ           9u
#define LK_NAT_OP_BLE           10u
#define LK_NAT_OP_LAND          11u
#define LK_NAT_OP_LOR           12u
#define LK_NAT_OP_XOR           13u
#define LK_NAT_OP_SHL           14u
#define LK_NAT_OP_SHR           15u
#define LK_NAT_OP_ZERO          16u

typedef struct {
  u64 key;
  u64 val;
  u64 state;
} LkWhnfCacheEntry;

typedef struct {
  LkWhnfCacheEntry *entries;
  u64               cap;
  u64               len;
} LkWhnfCache;

typedef struct {
  LkEnv       *env;
  LkWhnfCache  whnf_cache;
  LkPtrPairSet defeq_cache;
  u64          fuel;
  u32          last_err;
  u32          use_cache;
  u32          proof_irrel_ok;
  u32          cached_pi;
  LkEnv       *cached_env;
  u64          cached_ver;
} LkWhnfCtx;

_Static_assert(sizeof(LkWhnfCacheEntry) == 24, \"LkWhnfCacheEntry size\");
_Static_assert(offsetof(LkWhnfCacheEntry, key) == 0, \"LkWhnfCacheEntry.key\");
_Static_assert(offsetof(LkWhnfCacheEntry, val) == 8, \"LkWhnfCacheEntry.val\");
_Static_assert(offsetof(LkWhnfCacheEntry, state) == 16, \"LkWhnfCacheEntry.state\");

_Static_assert(sizeof(LkWhnfCache) == 24, \"LkWhnfCache size\");
_Static_assert(offsetof(LkWhnfCache, entries) == 0, \"LkWhnfCache.entries\");
_Static_assert(offsetof(LkWhnfCache, cap) == 8, \"LkWhnfCache.cap\");
_Static_assert(offsetof(LkWhnfCache, len) == 16, \"LkWhnfCache.len\");

_Static_assert(sizeof(LkWhnfCtx) == 96, \"LkWhnfCtx size\");
_Static_assert(offsetof(LkWhnfCtx, env) == 0, \"LkWhnfCtx.env\");
_Static_assert(offsetof(LkWhnfCtx, whnf_cache) == 8, \"LkWhnfCtx.whnf_cache\");
_Static_assert(offsetof(LkWhnfCtx, defeq_cache) == 32, \"LkWhnfCtx.defeq_cache\");
_Static_assert(offsetof(LkWhnfCtx, fuel) == 56, \"LkWhnfCtx.fuel\");
_Static_assert(offsetof(LkWhnfCtx, last_err) == 64, \"LkWhnfCtx.last_err\");
_Static_assert(offsetof(LkWhnfCtx, use_cache) == 68, \"LkWhnfCtx.use_cache\");
_Static_assert(offsetof(LkWhnfCtx, proof_irrel_ok) == 72, \"LkWhnfCtx.proof_irrel_ok\");
_Static_assert(offsetof(LkWhnfCtx, cached_pi) == 76, \"LkWhnfCtx.cached_pi\");
_Static_assert(offsetof(LkWhnfCtx, cached_env) == 80, \"LkWhnfCtx.cached_env\");
_Static_assert(offsetof(LkWhnfCtx, cached_ver) == 88, \"LkWhnfCtx.cached_ver\");

#endif
"

lk_c0! lkWhnfCacheCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_whnf.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_expr_data(u64 o);
extern u64 lk_hash_u64(u64 x);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_list_length(u64 xs);
extern u64 lk_cinfo_num_lparams(u64 ci);

u32 lk_expr_is_ground(u64 e) {
  return ((lk_expr_data(e) & LK_NON_GROUND_MASK) == 0ULL) ? 1u : 0u;
}

u32 lk_is_prop_sort(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_obj_tag(e) != LK_EXPR_SORT) {
    return 0u;
  }
  u64 u = lk_ctor_get(e, 0u);
  return ((u & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
}

u32 lk_cinfo_can_unfold(u64 ci, u64 us) {
  if (ci == 0ULL || (ci & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_cinfo_kind(ci) != LK_CINFO_DEFN) {
    return 0u;
  }
  return (lk_cinfo_num_lparams(ci) == lk_list_length(us)) ? 1u : 0u;
}

void lk_whnf_cache_init(LkWhnfCache *c) {
  c->entries = (LkWhnfCacheEntry *)0ULL;
  c->cap = 0ULL;
  c->len = 0ULL;
}

void lk_whnf_cache_destroy(LkRuntime *rt, LkWhnfCache *c) {
  LkWhnfCacheEntry *es = c->entries;
  u64 cap = c->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].state == LK_SLOT_USED) {
        (void)lk_dec(rt, es[i].key);
        (void)lk_dec(rt, es[i].val);
      }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)es);
  }
  c->entries = (LkWhnfCacheEntry *)0ULL;
  c->cap = 0ULL;
  c->len = 0ULL;
}

u64 lk_whnf_cache_rehash(C0MultiHeap *mh, LkWhnfCache *c, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x04000000ULL || new_cap <= c->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkWhnfCacheEntry *ne = (LkWhnfCacheEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].key = 0ULL;
    ne[i].val = 0ULL;
    ne[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkWhnfCacheEntry *oe = c->entries;
  u64 old_cap = c->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == LK_SLOT_USED) {
        u64 k = oe[i].key;
        u64 idx = lk_hash_u64(k) & mask;
        while (ne[idx].state == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].key = k;
        ne[idx].val = oe[i].val;
        ne[idx].state = LK_SLOT_USED;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(mh, (u64)oe);
  }
  c->entries = ne;
  c->cap = new_cap;
  return 1ULL;
}

u64 lk_whnf_cache_lookup(LkWhnfCache *c, u64 key) {
  if (key == 0ULL || (key & LK_SCALAR_MASK) != 0ULL) {
    return 0ULL;
  }
  if (lk_expr_is_ground(key) == 0u) {
    return 0ULL;
  }
  u64 cap = c->cap;
  LkWhnfCacheEntry *es = c->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0ULL;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0ULL;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      return es[idx].val;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

u64 lk_whnf_cache_insert(LkRuntime *rt, LkWhnfCache *c, u64 key, u64 val) {
  if (key == 0ULL || val == 0ULL || (key & LK_SCALAR_MASK) != 0ULL) {
    return 0ULL;
  }
  if (lk_expr_is_ground(key) == 0u) {
    return 0ULL;
  }
  u64 cap = c->cap;
  if (cap == 0ULL) {
    if (lk_whnf_cache_rehash(&rt->mh, c, 16ULL) == 0ULL) {
      return 0ULL;
    }
    cap = c->cap;
  } else if ((c->len + 1ULL) * 4ULL > cap * 3ULL) {
    if (lk_whnf_cache_rehash(&rt->mh, c, cap << 1ULL) == 0ULL) {
      return 0ULL;
    }
    cap = c->cap;
  }
  u64 mask = cap - 1ULL;
  LkWhnfCacheEntry *es = c->entries;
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
      lk_inc(val);
      u64 old_v = es[idx].val;
      es[idx].val = val;
      (void)lk_dec(rt, old_v);
      return 1ULL;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

void lk_whnf_ctx_init(LkWhnfCtx *ctx, LkEnv *env, u64 fuel) {
  ctx->env = env;
  lk_whnf_cache_init(&ctx->whnf_cache);
  lk_pset_init(&ctx->defeq_cache);
  ctx->fuel = fuel;
  ctx->last_err = LK_WHNF_ERR_OK;
  ctx->use_cache = 1u;
  ctx->proof_irrel_ok = 1u;
  ctx->cached_pi = 0xFFFFFFFFu;
  ctx->cached_env = (LkEnv *)0ULL;
  ctx->cached_ver = 0ULL;
}

void lk_whnf_ctx_destroy(LkRuntime *rt, LkWhnfCtx *ctx) {
  lk_whnf_cache_destroy(rt, &ctx->whnf_cache);
  LkPtrPairEntry *pes = ctx->defeq_cache.entries;
  u64 pcap = ctx->defeq_cache.cap;
  if ((u64)pes != 0ULL) {
    u64 i = 0ULL;
    while (i < pcap) {
      if (pes[i].state == LK_SLOT_USED) {
        (void)lk_dec(rt, pes[i].a);
        (void)lk_dec(rt, pes[i].b);
      }
      i = i + 1ULL;
    }
  }
  lk_pset_destroy(&rt->mh, &ctx->defeq_cache);
  ctx->env = (LkEnv *)0ULL;
  ctx->fuel = 0ULL;
  ctx->last_err = LK_WHNF_ERR_OK;
}

void lk_whnf_ctx_set_fuel(LkWhnfCtx *ctx, u64 fuel) {
  ctx->fuel = fuel;
  ctx->last_err = LK_WHNF_ERR_OK;
}

u32 lk_whnf_ctx_last_err(LkWhnfCtx *ctx) {
  return ctx->last_err;
}

void lk_whnf_ctx_sync(LkRuntime *rt, LkWhnfCtx *ctx, u32 force) {
  u32 pi = (ctx->proof_irrel_ok != 0u) ? 1u : 0u;
  LkEnv *env = ctx->env;
  u64 ver = ((u64)env == 0ULL) ? 0ULL : env->version;
  if (force == 0u && ctx->cached_pi == pi && ctx->cached_env == env && ctx->cached_ver == ver) {
    return;
  }
  if (ctx->whnf_cache.len != 0ULL || (u64)ctx->whnf_cache.entries != 0ULL) {
    lk_whnf_cache_destroy(rt, &ctx->whnf_cache);
    lk_whnf_cache_init(&ctx->whnf_cache);
  }
  LkPtrPairEntry *pes = ctx->defeq_cache.entries;
  if ((u64)pes != 0ULL) {
    u64 pcap = ctx->defeq_cache.cap;
    u64 i = 0ULL;
    while (i < pcap) {
      if (pes[i].state == LK_SLOT_USED) {
        (void)lk_dec(rt, pes[i].a);
        (void)lk_dec(rt, pes[i].b);
      }
      i = i + 1ULL;
    }
    lk_pset_destroy(&rt->mh, &ctx->defeq_cache);
    lk_pset_init(&ctx->defeq_cache);
  }
  ctx->cached_pi = pi;
  ctx->cached_env = env;
  ctx->cached_ver = ver;
}
"

lk_c0! lkWhnfLitUnfold "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_whnf.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_string_size(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_ble(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_sub(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mul(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_div(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mod(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_gcd(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_pow(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_land(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lxor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shr(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_val(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_cinfo_type(u64 ci);
extern u64 lk_defn_val_value(u64 v);
extern u64 lk_list_length(u64 xs);
extern u64 lk_cinfo_num_lparams(u64 ci);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_cinfo_can_unfold(u64 ci, u64 us);

u32 lk_str_eq_u64_le(u64 s, u64 len, u64 w0, u64 w1) {
  if (lk_string_size(s) != len + 1ULL) {
    return 0u;
  }
  u64 i = 0ULL;
  while (i < len) {
    u32 want = (i < 8ULL)
      ? (u32)((w0 >> (i << 3ULL)) & 255ULL)
      : (u32)((w1 >> ((i - 8ULL) << 3ULL)) & 255ULL);
    if (lk_string_byte_at(s, i) != want) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_name_is_str1(u64 nm, u64 len, u64 w0) {
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if ((lk_ctor_get(nm, 0u) & LK_SCALAR_MASK) == 0ULL) {
    return 0u;
  }
  return lk_str_eq_u64_le(lk_ctor_get(nm, 1u), len, w0, 0ULL);
}

u32 lk_name_is_nat_op(u64 nm) {
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return LK_NAT_OP_NONE;
  }
  if (lk_name_is_str1(lk_ctor_get(nm, 0u), 3ULL, 0x000000000074614EULL) == 0u) {
    return LK_NAT_OP_NONE;
  }
  u64 s = lk_ctor_get(nm, 1u);
  if (lk_str_eq_u64_le(s, 4ULL, 0x0000000063637573ULL, 0ULL) != 0u) { return LK_NAT_OP_SUCC; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646461ULL, 0ULL) != 0u) { return LK_NAT_OP_ADD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000627573ULL, 0ULL) != 0u) { return LK_NAT_OP_SUB; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x00000000006C756DULL, 0ULL) != 0u) { return LK_NAT_OP_MUL; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000766964ULL, 0ULL) != 0u) { return LK_NAT_OP_DIV; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646F6DULL, 0ULL) != 0u) { return LK_NAT_OP_MOD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646367ULL, 0ULL) != 0u) { return LK_NAT_OP_GCD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000776F70ULL, 0ULL) != 0u) { return LK_NAT_OP_POW; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000716562ULL, 0ULL) != 0u) { return LK_NAT_OP_BEQ; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000656C62ULL, 0ULL) != 0u) { return LK_NAT_OP_BLE; }
  if (lk_str_eq_u64_le(s, 4ULL, 0x00000000646E616CULL, 0ULL) != 0u) { return LK_NAT_OP_LAND; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000726F6CULL, 0ULL) != 0u) { return LK_NAT_OP_LOR; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000726F78ULL, 0ULL) != 0u) { return LK_NAT_OP_XOR; }
  if (lk_str_eq_u64_le(s, 9ULL, 0x66654C7466696873ULL, 0x74ULL) != 0u) { return LK_NAT_OP_SHL; }
  if (lk_str_eq_u64_le(s, 10ULL, 0x6769527466696873ULL, 0x7468ULL) != 0u) {
    return LK_NAT_OP_SHR;
  }
  if (lk_str_eq_u64_le(s, 4ULL, 0x000000006F72657AULL, 0ULL) != 0u) { return LK_NAT_OP_ZERO; }
  return LK_NAT_OP_NONE;
}

u64 lk_mk_ascii_str_u64(LkRuntime *rt, u64 len, u64 w) {
  u64 p = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  if (p == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(p + 32ULL);
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = (u8)((w >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[len] = (u8)0u;
  return p;
}

u64 lk_mk_const_str1(LkRuntime *rt, u64 len, u64 w, u64 us) {
  u64 s = lk_mk_ascii_str_u64(rt, len, w);
  if (s == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 nm = lk_name_mk_str(rt, lk_name_anon(), s);
  if (nm == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  return lk_expr_mk_const(rt, nm, us);
}

u64 lk_mk_const_str2(LkRuntime *rt, u64 l1, u64 w1, u64 l2, u64 w2, u64 us) {
  u64 s1 = lk_mk_ascii_str_u64(rt, l1, w1);
  if (s1 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 n1 = lk_name_mk_str(rt, lk_name_anon(), s1);
  if (n1 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 s2 = lk_mk_ascii_str_u64(rt, l2, w2);
  if (s2 == 0ULL) {
    (void)lk_dec(rt, n1);
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 n2 = lk_name_mk_str(rt, n1, s2);
  if (n2 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  return lk_expr_mk_const(rt, n2, us);
}

u64 lk_expr_to_nat_val(u64 e) {
  u32 t = lk_obj_tag(e);
  if (t == LK_EXPR_LIT) {
    u64 lit = lk_ctor_get(e, 0u);
    if (lk_obj_tag(lit) == LK_LIT_NAT) {
      return lk_ctor_get(lit, 0u);
    }
    return 0ULL;
  }
  if (t == LK_EXPR_CONST) {
    if (lk_name_is_nat_op(lk_ctor_get(e, 0u)) == LK_NAT_OP_ZERO &&
        (lk_ctor_get(e, 1u) & LK_SCALAR_MASK) != 0ULL) {
      return 1ULL;
    }
  }
  return 0ULL;
}

u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr) {
  u64 n = lk_expr_to_nat_val(lit_expr);
  if (n == 0ULL) {
    return 0ULL;
  }
  if (n == 1ULL) {
    return lk_mk_const_str2(rt, 3ULL, 0x000000000074614EULL,
      4ULL, 0x000000006F72657AULL, lk_list_nil());
  }
  u64 pred = lk_nat_sub(rt, pool, n, 3ULL);
  if (pred == 0ULL) {
    return 0ULL;
  }
  u64 plit = lk_lit_mk_nat(rt, pred);
  if (plit == 0ULL) {
    return 0ULL;
  }
  u64 pexpr = lk_expr_mk_lit(rt, plit);
  if (pexpr == 0ULL) {
    return 0ULL;
  }
  u64 succ_c = lk_mk_const_str2(rt, 3ULL, 0x000000000074614EULL,
    4ULL, 0x0000000063637573ULL, lk_list_nil());
  if (succ_c == 0ULL) {
    (void)lk_dec(rt, pexpr);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, succ_c, pexpr);
}

u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr) {
  if (lk_obj_tag(lit_expr) != LK_EXPR_LIT) {
    return 0ULL;
  }
  u64 lit = lk_ctor_get(lit_expr, 0u);
  if (lk_obj_tag(lit) != LK_LIT_STR) {
    return 0ULL;
  }
  u64 s = lk_ctor_get(lit, 0u);
  u64 sz = lk_string_size(s);
  u64 blen = (sz > 0ULL) ? (sz - 1ULL) : 0ULL;
  u64 *cps = (u64 *)0ULL;
  u64 ncp = 0ULL;
  if (blen > 0ULL) {
    if (blen > 0x01000000ULL) {
      return 0ULL;
    }
    u64 raw = c0_mheap_malloc(&rt->mh, blen << 3ULL);
    if (raw == 0ULL) {
      return 0ULL;
    }
    cps = (u64 *)raw;
    u64 i = 0ULL;
    while (i < blen) {
      u32 b0 = lk_string_byte_at(s, i);
      u64 cp = 0ULL;
      if ((b0 & 0x80u) == 0u) {
        cp = (u64)b0;
        i = i + 1ULL;
      } else if ((b0 & 0xE0u) == 0xC0u && i + 1ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        cp = (((u64)(b0 & 0x1Fu)) << 6ULL) | ((u64)(b1 & 0x3Fu));
        i = i + 2ULL;
      } else if ((b0 & 0xF0u) == 0xE0u && i + 2ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        u32 b2 = lk_string_byte_at(s, i + 2ULL);
        cp = (((u64)(b0 & 0x0Fu)) << 12ULL) | (((u64)(b1 & 0x3Fu)) << 6ULL) |
             ((u64)(b2 & 0x3Fu));
        i = i + 3ULL;
      } else if ((b0 & 0xF8u) == 0xF0u && i + 3ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        u32 b2 = lk_string_byte_at(s, i + 2ULL);
        u32 b3 = lk_string_byte_at(s, i + 3ULL);
        cp = (((u64)(b0 & 0x07u)) << 18ULL) | (((u64)(b1 & 0x3Fu)) << 12ULL) |
             (((u64)(b2 & 0x3Fu)) << 6ULL) | ((u64)(b3 & 0x3Fu));
        i = i + 4ULL;
      } else {
        cp = (u64)b0;
        i = i + 1ULL;
      }
      cps[ncp] = cp;
      ncp = ncp + 1ULL;
    }
  }
  u64 l0s = lk_list_cons(rt, lk_level_zero(), lk_list_nil());
  if (l0s == 0ULL) {
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  u64 char_c = lk_mk_const_str1(rt, 4ULL, 0x0000000072616843ULL, lk_list_nil());
  if (char_c == 0ULL) {
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  lk_inc(l0s);
  u64 nil_c = lk_mk_const_str2(rt, 4ULL, 0x000000007473694CULL,
    3ULL, 0x00000000006C696EULL, l0s);
  if (nil_c == 0ULL) {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  lk_inc(char_c);
  u64 acc = lk_expr_mk_app(rt, nil_c, char_c);
  if (acc == 0ULL) {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  if (ncp > 0ULL) {
    u64 cons_c = lk_mk_const_str2(rt, 4ULL, 0x000000007473694CULL,
      4ULL, 0x00000000736E6F63ULL, l0s);
    if (cons_c == 0ULL) {
      (void)lk_dec(rt, acc);
      (void)lk_dec(rt, char_c);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 cons_char = lk_expr_mk_app(rt, cons_c, char_c);
    if (cons_char == 0ULL) {
      (void)lk_dec(rt, acc);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 ofnat_c = lk_mk_const_str2(rt, 4ULL, 0x0000000072616843ULL,
      5ULL, 0x00000074614E666FULL, lk_list_nil());
    if (ofnat_c == 0ULL) {
      (void)lk_dec(rt, cons_char);
      (void)lk_dec(rt, acc);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 k = ncp;
    u32 oom = 0u;
    while (k > 0ULL && oom == 0u) {
      k = k - 1ULL;
      u64 nlit = lk_lit_mk_nat(rt, lk_box(cps[k]));
      u64 ne = (nlit != 0ULL) ? lk_expr_mk_lit(rt, nlit) : 0ULL;
      if (ne == 0ULL) {
        oom = 1u;
      } else {
        lk_inc(ofnat_c);
        u64 ch = lk_expr_mk_app(rt, ofnat_c, ne);
        if (ch == 0ULL) {
          oom = 1u;
        } else {
          lk_inc(cons_char);
          u64 cc = lk_expr_mk_app(rt, cons_char, ch);
          if (cc == 0ULL) {
            oom = 1u;
          } else {
            acc = lk_expr_mk_app(rt, cc, acc);
            if (acc == 0ULL) {
              oom = 1u;
            }
          }
        }
      }
    }
    (void)lk_dec(rt, ofnat_c);
    (void)lk_dec(rt, cons_char);
    c0_mheap_free(&rt->mh, (u64)cps);
    if (oom != 0u) {
      if (acc != 0ULL) { (void)lk_dec(rt, acc); }
      return 0ULL;
    }
  } else {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
  }
  u64 oflist = lk_mk_const_str2(rt, 6ULL, 0x0000676E69727453ULL,
    6ULL, 0x00007473694C666FULL, lk_list_nil());
  if (oflist == 0ULL) {
    (void)lk_dec(rt, acc);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, oflist, acc);
}

u64 lk_reduce_nat_binop(LkRuntime *rt, BiPool *pool, u32 op, u64 na, u64 nb) {
  if (op == LK_NAT_OP_BEQ || op == LK_NAT_OP_BLE) {
    u64 b = (op == LK_NAT_OP_BEQ) ? lk_nat_beq(pool, na, nb) : lk_nat_ble(pool, na, nb);
    if (b != 0ULL) {
      return lk_mk_const_str2(rt, 4ULL, 0x000000006C6F6F42ULL,
        4ULL, 0x0000000065757274ULL, lk_list_nil());
    }
    return lk_mk_const_str2(rt, 4ULL, 0x000000006C6F6F42ULL,
      5ULL, 0x00000065736C6166ULL, lk_list_nil());
  }
  u64 r = 0ULL;
  if (op == LK_NAT_OP_ADD) { r = lk_nat_add(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SUB) { r = lk_nat_sub(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_MUL) { r = lk_nat_mul(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_DIV) { r = lk_nat_div(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_MOD) { r = lk_nat_mod(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_GCD) { r = lk_nat_gcd(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_POW) { r = lk_nat_pow(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_LAND) { r = lk_nat_land(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_LOR) { r = lk_nat_lor(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_XOR) { r = lk_nat_lxor(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SHL) { r = lk_nat_shl(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SHR) { r = lk_nat_shr(rt, pool, na, nb); }
  else { return 0ULL; }
  if (r == 0ULL) {
    return 0ULL;
  }
  u64 lit = lk_lit_mk_nat(rt, r);
  if (lit == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_lit(rt, lit);
}

u64 lk_apply_rev_args(LkRuntime *rt, u64 fn_owned, u64 *rev_args, u64 k) {
  u64 cur = fn_owned;
  u64 i = k;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 arg = rev_args[i];
    lk_inc(arg);
    cur = lk_expr_mk_app(rt, cur, arg);
    if (cur == 0ULL) {
      return 0ULL;
    }
  }
  return cur;
}

u64 lk_unfold_definition(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  if ((u64)ctx->env == 0ULL) {
    return 0ULL;
  }
  u64 head = e;
  u64 k = 0ULL;
  while (lk_obj_tag(head) == LK_EXPR_APP) {
    k = k + 1ULL;
    head = lk_ctor_get(head, 0u);
  }
  if (lk_obj_tag(head) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 ci = lk_env_find(pool, ctx->env, lk_ctor_get(head, 0u));
  u64 us = lk_ctor_get(head, 1u);
  if (lk_cinfo_can_unfold(ci, us) == 0u) {
    return 0ULL;
  }
  u64 body = lk_defn_val_value(lk_cinfo_val(ci));
  u64 lps = lk_cinfo_lparams(ci);
  u64 inst = lk_expr_instantiate_lparams(rt, pool, body, lps, us);
  if (inst == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  if (k == 0ULL) {
    return inst;
  }
  if (k > 0x01000000ULL) {
    (void)lk_dec(rt, inst);
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, k << 3ULL);
  if (raw == 0ULL) {
    (void)lk_dec(rt, inst);
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 *rev_args = (u64 *)raw;
  u64 cur = e;
  u64 i = 0ULL;
  while (i < k) {
    rev_args[i] = lk_ctor_get(cur, 1u);
    cur = lk_ctor_get(cur, 0u);
    i = i + 1ULL;
  }
  u64 out = lk_apply_rev_args(rt, inst, rev_args, k);
  c0_mheap_free(&rt->mh, raw);
  if (out == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
  }
  return out;
}

u64 lk_known_proof_type(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  if ((u64)ctx->env == 0ULL || lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 ci = lk_env_find(pool, ctx->env, lk_ctor_get(e, 0u));
  if (ci == 0ULL || lk_cinfo_kind(ci) != LK_CINFO_THM) {
    return 0ULL;
  }
  u64 us = lk_ctor_get(e, 1u);
  if (lk_cinfo_num_lparams(ci) != lk_list_length(us)) {
    return 0ULL;
  }
  u64 ty = lk_expr_instantiate_lparams(rt, pool, lk_cinfo_type(ci), lk_cinfo_lparams(ci), us);
  if (ty == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  return ty;
}
"

lk_c0! lkWhnfCoreEngine "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_whnf.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_nat_to_u64_sat(u64 o);
extern u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_update_proj(LkRuntime *rt, u64 orig, u64 ne);
extern u64 lk_expr_instantiate(LkRuntime *rt, u64 e, u64 n, u64 *subst);
extern u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v);
extern u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u64 lk_ctor_val_induct(u64 v);
extern u64 lk_ctor_val_nparams(u64 v);
extern u64 lk_ctor_val_nfields(u64 v);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_cinfo_val(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_defn_val_value(u64 v);
extern u64 lk_env_find_defn(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_ctor(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_expr_is_ground(u64 e);
extern u32 lk_cinfo_can_unfold(u64 ci, u64 us);
extern u64 lk_whnf_cache_lookup(LkWhnfCache *c, u64 key);
extern u64 lk_whnf_cache_insert(LkRuntime *rt, LkWhnfCache *c, u64 key, u64 val);
extern u32 lk_name_is_nat_op(u64 nm);
extern u64 lk_expr_to_nat_val(u64 e);
extern u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr);
extern u64 lk_reduce_nat_binop(LkRuntime *rt, BiPool *pool, u32 op, u64 na, u64 nb);
extern u64 lk_apply_rev_args(LkRuntime *rt, u64 fn_owned, u64 *rev_args, u64 k);
extern u64 lk_unfold_definition(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern void lk_whnf_ctx_sync(LkRuntime *rt, LkWhnfCtx *ctx, u32 force);

u64 lk_whnf_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e, u32 unfold_delta) {
  ctx->last_err = LK_WHNF_ERR_OK;
  if (e == 0ULL) {
    return 0ULL;
  }
  lk_whnf_ctx_sync(rt, ctx, 0u);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap * 48ULL);
  if (sraw == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 *stk = (u64 *)sraw;
  u64 top = 0ULL;

  lk_inc(e);
  u64 cur = e;
  u32 cur_delta = unfold_delta;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 err = LK_WHNF_ERR_OK;

  while (err == LK_WHNF_ERR_OK) {
    if (has_res != 0u && top == 0ULL) {
      break;
    }
    if (ctx->fuel == 0ULL) {
      err = LK_WHNF_ERR_FUEL;
      break;
    }
    ctx->fuel = ctx->fuel - 1ULL;
    if (has_res == 0u) {
      if (cur_delta != 0u && ctx->use_cache != 0u && lk_expr_is_ground(cur) != 0u) {
        u64 hit = lk_whnf_cache_lookup(&ctx->whnf_cache, cur);
        if (hit != 0ULL) {
          lk_inc(hit);
          (void)lk_dec(rt, cur);
          cur = 0ULL;
          res = hit;
          has_res = 1u;
          continue;
        }
      }
      u32 tag = lk_obj_tag(cur);
      if (tag == LK_EXPR_MDATA) {
        u64 inner = lk_ctor_get(cur, 1u);
        lk_inc(inner);
        (void)lk_dec(rt, cur);
        cur = inner;
        continue;
      }
      if (tag == LK_EXPR_LETE) {
        u64 val = lk_ctor_get(cur, 2u);
        u64 body = lk_ctor_get(cur, 3u);
        u64 next = lk_expr_instantiate1(rt, body, val);
        (void)lk_dec(rt, cur);
        cur = 0ULL;
        if (next == 0ULL) {
          err = LK_WHNF_ERR_OOM;
        } else {
          cur = next;
        }
        continue;
      }
      if (tag == LK_EXPR_CONST) {
        if (cur_delta != 0u && (u64)ctx->env != 0ULL) {
          u64 unf = lk_unfold_definition(rt, pool, ctx, cur);
          if (ctx->last_err != LK_WHNF_ERR_OK) {
            err = ctx->last_err;
            continue;
          }
          if (unf != 0ULL) {
            if (ctx->use_cache != 0u && lk_expr_is_ground(cur) != 0u) {
              if (top == cap) {
                u64 ncap = cap << 1ULL;
                u64 np = (ncap > cap && ncap <= 0x01000000ULL)
                  ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 48ULL) : 0ULL;
                if (np == 0ULL) {
                  (void)lk_dec(rt, unf);
                  err = LK_WHNF_ERR_OOM;
                  continue;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              u64 f = top * 6ULL;
              stk[f] = 0ULL;
              stk[f + 1ULL] = cur;
              stk[f + 2ULL] = 0ULL;
              stk[f + 3ULL] = 0ULL;
              stk[f + 4ULL] = 0ULL;
              stk[f + 5ULL] = 0ULL;
              top = top + 1ULL;
            } else {
              (void)lk_dec(rt, cur);
            }
            cur = unf;
            continue;
          }
        }
        res = cur;
        cur = 0ULL;
        has_res = 1u;
        continue;
      }
      if (tag == LK_EXPR_PROJ) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          u64 np = (ncap > cap && ncap <= 0x01000000ULL)
            ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 48ULL) : 0ULL;
          if (np == 0ULL) {
            err = LK_WHNF_ERR_OOM;
            continue;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        u64 f = top * 6ULL;
        stk[f] = 1ULL;
        stk[f + 1ULL] = cur;
        stk[f + 2ULL] = (u64)cur_delta;
        stk[f + 3ULL] = 0ULL;
        stk[f + 4ULL] = 0ULL;
        stk[f + 5ULL] = 0ULL;
        top = top + 1ULL;
        u64 se = lk_ctor_get(cur, 2u);
        lk_inc(se);
        cur = se;
        cur_delta = 1u;
        continue;
      }
      if (tag == LK_EXPR_APP) {
        u64 head = cur;
        u64 nargs = 0ULL;
        while (lk_obj_tag(head) == LK_EXPR_APP) {
          nargs = nargs + 1ULL;
          head = lk_ctor_get(head, 0u);
        }
        if (nargs > 0x01000000ULL) {
          err = LK_WHNF_ERR_OOM;
          continue;
        }
        u64 araw = c0_mheap_malloc(&rt->mh, nargs << 3ULL);
        if (araw == 0ULL) {
          err = LK_WHNF_ERR_OOM;
          continue;
        }
        u64 *rev_args = (u64 *)araw;
        u64 walk = cur;
        u64 ai = 0ULL;
        while (ai < nargs) {
          rev_args[ai] = lk_ctor_get(walk, 1u);
          walk = lk_ctor_get(walk, 0u);
          ai = ai + 1ULL;
        }
        if (top + 2ULL > cap) {
          u64 ncap = (cap << 1ULL) + 2ULL;
          u64 np = (ncap > cap && ncap <= 0x01000000ULL)
            ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 48ULL) : 0ULL;
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, araw);
            err = LK_WHNF_ERR_OOM;
            continue;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        if (cur_delta != 0u && ctx->use_cache != 0u && lk_expr_is_ground(cur) != 0u) {
          u64 fc = top * 6ULL;
          lk_inc(cur);
          stk[fc] = 0ULL;
          stk[fc + 1ULL] = cur;
          stk[fc + 2ULL] = 0ULL;
          stk[fc + 3ULL] = 0ULL;
          stk[fc + 4ULL] = 0ULL;
          stk[fc + 5ULL] = 0ULL;
          top = top + 1ULL;
        }
        u64 f = top * 6ULL;
        stk[f] = 2ULL;
        stk[f + 1ULL] = cur;
        stk[f + 2ULL] = (u64)cur_delta;
        stk[f + 3ULL] = araw;
        stk[f + 4ULL] = nargs;
        stk[f + 5ULL] = head;
        top = top + 1ULL;
        lk_inc(head);
        cur = head;
        cur_delta = 0u;
        continue;
      }
      res = cur;
      cur = 0ULL;
      has_res = 1u;
    } else {
      u64 f = (top - 1ULL) * 6ULL;
      u64 kind = stk[f];
      if (kind == 0ULL) {
        u64 orig = stk[f + 1ULL];
        top = top - 1ULL;
        if (ctx->use_cache != 0u && lk_expr_is_ground(orig) != 0u) {
          (void)lk_whnf_cache_insert(rt, &ctx->whnf_cache, orig, res);
        }
        (void)lk_dec(rt, orig);
      } else if (kind == 1ULL) {
        u64 orig_proj = stk[f + 1ULL];
        u32 pdelta = (u32)stk[f + 2ULL];
        top = top - 1ULL;
        if (lk_obj_tag(res) == LK_EXPR_LIT &&
            lk_obj_tag(lk_ctor_get(res, 0u)) == LK_LIT_STR) {
          u64 sctor = lk_str_lit_to_ctor(rt, res);
          (void)lk_dec(rt, res);
          res = 0ULL;
          if (sctor == 0ULL) {
            (void)lk_dec(rt, orig_proj);
            err = LK_WHNF_ERR_OOM;
            continue;
          }
          u64 f2 = top * 6ULL;
          stk[f2] = 1ULL;
          stk[f2 + 1ULL] = orig_proj;
          stk[f2 + 2ULL] = (u64)pdelta;
          stk[f2 + 3ULL] = 0ULL;
          stk[f2 + 4ULL] = 0ULL;
          stk[f2 + 5ULL] = 0ULL;
          top = top + 1ULL;
          cur = sctor;
          cur_delta = 1u;
          has_res = 0u;
          continue;
        }
        u64 sh = res;
        u64 sk = 0ULL;
        while (lk_obj_tag(sh) == LK_EXPR_APP) {
          sk = sk + 1ULL;
          sh = lk_ctor_get(sh, 0u);
        }
        u32 reduced = 0u;
        if (lk_obj_tag(sh) == LK_EXPR_CONST && (u64)ctx->env != 0ULL) {
          u64 ci = lk_env_find_ctor(pool, ctx->env, lk_ctor_get(sh, 0u));
          if (ci != 0ULL) {
            u64 cv = lk_cinfo_val(ci);
            u64 np = lk_nat_to_u64_sat(lk_ctor_val_nparams(cv));
            u64 nf = lk_nat_to_u64_sat(lk_ctor_val_nfields(cv));
            u64 pidx = lk_nat_to_u64_sat(lk_ctor_get(orig_proj, 1u));
            if (lk_name_eq(pool, lk_ctor_val_induct(cv), lk_ctor_get(orig_proj, 0u)) != 0u &&
                pidx < nf && sk == np + nf) {
              u64 want_pos = np + pidx;
              u64 steps_from_end = sk - 1ULL - want_pos;
              u64 w = res;
              u64 si = 0ULL;
              while (si < steps_from_end) {
                w = lk_ctor_get(w, 0u);
                si = si + 1ULL;
              }
              u64 fld = lk_ctor_get(w, 1u);
              lk_inc(fld);
              (void)lk_dec(rt, res);
              (void)lk_dec(rt, orig_proj);
              res = 0ULL;
              cur = fld;
              cur_delta = pdelta;
              has_res = 0u;
              reduced = 1u;
            }
          }
        }
        if (reduced == 0u) {
          u64 out = lk_expr_update_proj(rt, orig_proj, res);
          (void)lk_dec(rt, orig_proj);
          if (out == 0ULL) {
            res = 0ULL;
            err = LK_WHNF_ERR_OOM;
          } else {
            res = out;
          }
        }
      } else if (kind == 2ULL) {
        u64 orig_app = stk[f + 1ULL];
        u32 adelta = (u32)stk[f + 2ULL];
        u64 *rev_args = (u64 *)stk[f + 3ULL];
        u64 nargs = stk[f + 4ULL];
        u64 orig_head = stk[f + 5ULL];
        top = top - 1ULL;
        u32 htag = lk_obj_tag(res);
        if (htag == LK_EXPR_LAM) {
          u64 body = res;
          u64 m = 0ULL;
          while (m < nargs && lk_obj_tag(body) == LK_EXPR_LAM) {
            body = lk_ctor_get(body, 2u);
            m = m + 1ULL;
          }
          u64 inst = lk_expr_instantiate(rt, body, m, rev_args + (nargs - m));
          u64 rem = nargs - m;
          u64 next = (inst != 0ULL) ? lk_apply_rev_args(rt, inst, rev_args, rem) : 0ULL;
          c0_mheap_free(&rt->mh, (u64)rev_args);
          (void)lk_dec(rt, res);
          (void)lk_dec(rt, orig_app);
          res = 0ULL;
          if (next == 0ULL) {
            err = LK_WHNF_ERR_OOM;
          } else {
            cur = next;
            cur_delta = adelta;
            has_res = 0u;
          }
        } else if (htag == LK_EXPR_CONST) {
          u32 nop = ((lk_ctor_get(res, 1u) & LK_SCALAR_MASK) != 0ULL)
            ? lk_name_is_nat_op(lk_ctor_get(res, 0u)) : LK_NAT_OP_NONE;
          if (nop == LK_NAT_OP_SUCC && nargs == 1ULL) {
            u64 arg0 = rev_args[0ULL];
            lk_inc(arg0);
            c0_mheap_free(&rt->mh, (u64)rev_args);
            u64 f2 = top * 6ULL;
            stk[f2] = 3ULL;
            stk[f2 + 1ULL] = orig_app;
            stk[f2 + 2ULL] = (u64)adelta;
            stk[f2 + 3ULL] = res;
            stk[f2 + 4ULL] = 0ULL;
            stk[f2 + 5ULL] = 0ULL;
            top = top + 1ULL;
            res = 0ULL;
            cur = arg0;
            cur_delta = 1u;
            has_res = 0u;
            continue;
          }
          if (nop >= LK_NAT_OP_ADD && nop <= LK_NAT_OP_SHR && nargs == 2ULL) {
            u64 arg0 = rev_args[1ULL];
            u64 arg1 = rev_args[0ULL];
            lk_inc(arg0);
            lk_inc(arg1);
            c0_mheap_free(&rt->mh, (u64)rev_args);
            u64 f2 = top * 6ULL;
            stk[f2] = 4ULL;
            stk[f2 + 1ULL] = orig_app;
            stk[f2 + 2ULL] = (u64)adelta;
            stk[f2 + 3ULL] = res;
            stk[f2 + 4ULL] = arg1;
            stk[f2 + 5ULL] = (u64)nop;
            top = top + 1ULL;
            res = 0ULL;
            cur = arg0;
            cur_delta = 1u;
            has_res = 0u;
            continue;
          }
          u32 unfolded = 0u;
          if (adelta != 0u && (u64)ctx->env != 0ULL) {
            u64 ci = lk_env_find_defn(pool, ctx->env, lk_ctor_get(res, 0u));
            u64 us = lk_ctor_get(res, 1u);
            if (lk_cinfo_can_unfold(ci, us) != 0u) {
              u64 val = lk_defn_val_value(lk_cinfo_val(ci));
              u64 inst = lk_expr_instantiate_lparams(rt, pool, val, lk_cinfo_lparams(ci), us);
              u64 next = (inst != 0ULL) ? lk_apply_rev_args(rt, inst, rev_args, nargs) : 0ULL;
              c0_mheap_free(&rt->mh, (u64)rev_args);
              (void)lk_dec(rt, res);
              (void)lk_dec(rt, orig_app);
              res = 0ULL;
              if (next == 0ULL) {
                err = LK_WHNF_ERR_OOM;
              } else {
                cur = next;
                cur_delta = adelta;
                has_res = 0u;
              }
              unfolded = 1u;
            }
          }
          if (unfolded == 0u) {
            if (res == orig_head) {
              c0_mheap_free(&rt->mh, (u64)rev_args);
              (void)lk_dec(rt, res);
              res = orig_app;
            } else {
              u64 out = lk_apply_rev_args(rt, res, rev_args, nargs);
              c0_mheap_free(&rt->mh, (u64)rev_args);
              (void)lk_dec(rt, orig_app);
              if (out == 0ULL) {
                res = 0ULL;
                err = LK_WHNF_ERR_OOM;
              } else {
                res = out;
              }
            }
          }
        } else {
          if (res == orig_head) {
            c0_mheap_free(&rt->mh, (u64)rev_args);
            (void)lk_dec(rt, res);
            res = orig_app;
          } else {
            u64 out = lk_apply_rev_args(rt, res, rev_args, nargs);
            c0_mheap_free(&rt->mh, (u64)rev_args);
            (void)lk_dec(rt, orig_app);
            if (out == 0ULL) {
              res = 0ULL;
              err = LK_WHNF_ERR_OOM;
            } else {
              res = out;
            }
          }
        }
      } else if (kind == 3ULL) {
        u64 orig_app = stk[f + 1ULL];
        u64 head_c = stk[f + 3ULL];
        top = top - 1ULL;
        u64 nv = lk_expr_to_nat_val(res);
        if (nv != 0ULL) {
          u64 ns = lk_nat_succ(rt, pool, nv);
          u64 lit = (ns != 0ULL) ? lk_lit_mk_nat(rt, ns) : 0ULL;
          u64 out = (lit != 0ULL) ? lk_expr_mk_lit(rt, lit) : 0ULL;
          (void)lk_dec(rt, res);
          (void)lk_dec(rt, head_c);
          (void)lk_dec(rt, orig_app);
          if (out == 0ULL) {
            res = 0ULL;
            err = LK_WHNF_ERR_OOM;
          } else {
            res = out;
          }
        } else {
          u64 out = lk_expr_mk_app(rt, head_c, res);
          (void)lk_dec(rt, orig_app);
          if (out == 0ULL) {
            res = 0ULL;
            err = LK_WHNF_ERR_OOM;
          } else {
            res = out;
          }
        }
      } else if (kind == 4ULL) {
        u64 orig_app = stk[f + 1ULL];
        u64 adelta = stk[f + 2ULL];
        u64 head_c = stk[f + 3ULL];
        u64 arg1 = stk[f + 4ULL];
        u64 nop = stk[f + 5ULL];
        stk[f] = 5ULL;
        stk[f + 1ULL] = orig_app;
        stk[f + 2ULL] = adelta;
        stk[f + 3ULL] = head_c;
        stk[f + 4ULL] = res;
        stk[f + 5ULL] = nop;
        res = 0ULL;
        cur = arg1;
        cur_delta = 1u;
        has_res = 0u;
      } else {
        u64 orig_app = stk[f + 1ULL];
        u32 adelta = (u32)stk[f + 2ULL];
        u64 head_c = stk[f + 3ULL];
        u64 ra = stk[f + 4ULL];
        u32 nop = (u32)stk[f + 5ULL];
        top = top - 1ULL;
        u64 na = lk_expr_to_nat_val(ra);
        u64 nb = lk_expr_to_nat_val(res);
        u32 exp_ok = 1u;
        if (nb != 0ULL && (nop == LK_NAT_OP_POW || nop == LK_NAT_OP_SHL) &&
            lk_nat_to_u64_sat(nb) > 16777216ULL) {
          exp_ok = 0u;
        }
        if (na != 0ULL && nb != 0ULL && exp_ok != 0u) {
          u64 out = lk_reduce_nat_binop(rt, pool, nop, na, nb);
          (void)lk_dec(rt, res);
          (void)lk_dec(rt, ra);
          (void)lk_dec(rt, head_c);
          (void)lk_dec(rt, orig_app);
          if (out == 0ULL) {
            res = 0ULL;
            err = LK_WHNF_ERR_OOM;
          } else {
            res = out;
          }
        } else {
          u64 app1 = lk_expr_mk_app(rt, head_c, ra);
          u64 app2 = (app1 != 0ULL) ? lk_expr_mk_app(rt, app1, res) : 0ULL;
          if (app1 == 0ULL) {
            (void)lk_dec(rt, res);
          }
          (void)lk_dec(rt, orig_app);
          if (app2 == 0ULL) {
            res = 0ULL;
            err = LK_WHNF_ERR_OOM;
          } else if (adelta != 0u && (u64)ctx->env != 0ULL) {
            u64 unf = lk_unfold_definition(rt, pool, ctx, app2);
            if (ctx->last_err != LK_WHNF_ERR_OK) {
              (void)lk_dec(rt, app2);
              res = 0ULL;
              err = ctx->last_err;
            } else if (unf != 0ULL) {
              (void)lk_dec(rt, app2);
              res = 0ULL;
              cur = unf;
              cur_delta = adelta;
              has_res = 0u;
            } else {
              res = app2;
            }
          } else {
            res = app2;
          }
        }
      }
    }
  }
  if (err != LK_WHNF_ERR_OK) {
    ctx->last_err = err;
    if (cur != 0ULL) { (void)lk_dec(rt, cur); }
    if (res != 0ULL) { (void)lk_dec(rt, res); }
    while (top > 0ULL) {
      top = top - 1ULL;
      u64 f = top * 6ULL;
      u64 kind = stk[f];
      (void)lk_dec(rt, stk[f + 1ULL]);
      if (kind == 2ULL) {
        c0_mheap_free(&rt->mh, stk[f + 3ULL]);
      } else if (kind == 3ULL) {
        (void)lk_dec(rt, stk[f + 3ULL]);
      } else if (kind == 4ULL || kind == 5ULL) {
        (void)lk_dec(rt, stk[f + 3ULL]);
        (void)lk_dec(rt, stk[f + 4ULL]);
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return res;
}

u64 lk_whnf(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  return lk_whnf_core(rt, pool, ctx, e, 1u);
}

u64 lk_whnf_cheap(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  return lk_whnf_core(rt, pool, ctx, e, 0u);
}
"

lk_c0! lkIsDefEqEngine "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_whnf.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u32 lk_lit_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_rh_compare(u64 h1, u64 h2);
extern u64 lk_cinfo_hints(u64 ci);
extern u64 lk_env_find_defn(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_expr_is_ground(u64 e);
extern u32 lk_cinfo_can_unfold(u64 ci, u64 us);
extern u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr);
extern u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr);
extern u64 lk_unfold_definition(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u64 lk_known_proof_type(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern u64 lk_whnf_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e, u32 unfold_delta);
extern u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v);
extern u32 lk_is_prop_sort(u64 e);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_cinfo_num_lparams(u64 ci);
extern u64 lk_list_length(u64 xs);
extern u64 lk_cinfo_type(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u64 lk_whnf_cheap(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e);
extern void lk_whnf_ctx_sync(LkRuntime *rt, LkWhnfCtx *ctx, u32 force);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_expr_loose_bvar_range(u64 e);
extern u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx);
extern u64 lk_expr_lower_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);
extern u64 lk_nat_to_u64_sat(u64 o);

u32 lk_level_list_is_equiv(LkRuntime *rt, BiPool *pool, u64 us, u64 vs) {
  while (1) {
    if (us == vs) {
      return 1u;
    }
    u32 su = ((us & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sv = ((vs & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (su != 0u && sv != 0u) {
      return 1u;
    }
    if (su != sv) {
      return 0u;
    }
    u32 r = lk_level_is_equivalent(rt, pool, lk_ctor_get(us, 0u), lk_ctor_get(vs, 0u));
    if (r != 1u) {
      return r;
    }
    us = lk_ctor_get(us, 1u);
    vs = lk_ctor_get(vs, 1u);
  }
  return 0u;
}

/* Upstream `is_prop(ty)`: `whnf(infer_type(ty)) == Sort 0` for const-headed / ∀ `ty`. */
u32 lk_type_is_prop(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 ty) {
  if ((u64)ctx->env == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OK;
    return 0u;
  }
  u64 base_ty = ty;
  while (lk_obj_tag(base_ty) == LK_EXPR_FORALLE) {
    base_ty = lk_ctor_get(base_ty, 2u);
  }
  u64 hd = base_ty;
  u64 k = 0ULL;
  while (lk_obj_tag(hd) == LK_EXPR_APP) {
    k = k + 1ULL;
    hd = lk_ctor_get(hd, 0u);
  }
  u32 is_prop = 0u;
  u32 err = LK_WHNF_ERR_OK;
  if (lk_obj_tag(hd) == LK_EXPR_CONST) {
    u64 hci = lk_env_find(pool, ctx->env, lk_ctor_get(hd, 0u));
    u64 hus = lk_ctor_get(hd, 1u);
    if (hci != 0ULL && lk_cinfo_num_lparams(hci) == lk_list_length(hus)) {
      u64 cur = lk_expr_instantiate_lparams(rt, pool, lk_cinfo_type(hci), lk_cinfo_lparams(hci),
                                            hus);
      if (cur == 0ULL) {
        err = LK_WHNF_ERR_OOM;
      }
      u64 i = 0ULL;
      while (cur != 0ULL && i < k) {
        u64 w = lk_whnf_core(rt, pool, ctx, cur, 1u);
        (void)lk_dec(rt, cur);
        cur = 0ULL;
        if (w == 0ULL) {
          err = (ctx->last_err != LK_WHNF_ERR_OK) ? ctx->last_err : LK_WHNF_ERR_OOM;
        } else if (lk_obj_tag(w) != LK_EXPR_FORALLE) {
          (void)lk_dec(rt, w);
        } else {
          u64 a = base_ty;
          u64 j = 0ULL;
          while (j + 1ULL + i < k) {
            a = lk_ctor_get(a, 0u);
            j = j + 1ULL;
          }
          cur = lk_expr_instantiate1(rt, lk_ctor_get(w, 2u), lk_ctor_get(a, 1u));
          (void)lk_dec(rt, w);
          if (cur == 0ULL) {
            err = LK_WHNF_ERR_OOM;
          }
          i = i + 1ULL;
        }
      }
      if (cur != 0ULL) {
        u64 w = lk_whnf_core(rt, pool, ctx, cur, 1u);
        (void)lk_dec(rt, cur);
        if (w == 0ULL) {
          err = (ctx->last_err != LK_WHNF_ERR_OK) ? ctx->last_err : LK_WHNF_ERR_OOM;
        } else {
          if (lk_obj_tag(w) == LK_EXPR_SORT) {
            u32 eqz = lk_level_is_equivalent(rt, pool, lk_ctor_get(w, 0u), LK_LEVEL_ZERO);
            if (eqz == LK_RES_OOM) {
              err = LK_WHNF_ERR_OOM;
            } else if (eqz != 0u) {
              is_prop = 1u;
            }
          }
          (void)lk_dec(rt, w);
        }
      }
    }
  }
  ctx->last_err = err;
  return (err == LK_WHNF_ERR_OK) ? is_prop : 0u;
}

u32 lk_is_def_eq_core(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 a, u64 b) {
  ctx->last_err = LK_WHNF_ERR_OK;
  if (a == 0ULL || b == 0ULL) {
    return LK_DEFEQ_FALSE;
  }
  lk_whnf_ctx_sync(rt, ctx, 0u);
  if (a == b) {
    return LK_DEFEQ_TRUE;
  }
  u32 eq0 = lk_expr_eqv(rt, pool, a, b);
  if (eq0 == 1u) {
    return LK_DEFEQ_TRUE;
  }
  if (eq0 == LK_RES_OOM) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return LK_DEFEQ_OOM;
  }
  if (ctx->use_cache != 0u && lk_expr_is_ground(a) != 0u && lk_expr_is_ground(b) != 0u) {
    if (lk_pset_contains(&ctx->defeq_cache, a, b) != 0u) {
      return LK_DEFEQ_TRUE;
    }
  }
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap * 24ULL);
  if (sraw == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return LK_DEFEQ_OOM;
  }
  u64 *stk = (u64 *)sraw;
  u64 top = 0ULL;
  if (ctx->use_cache != 0u && lk_expr_is_ground(a) != 0u && lk_expr_is_ground(b) != 0u) {
    lk_inc(a);
    lk_inc(b);
    stk[0ULL] = a;
    stk[1ULL] = b;
    stk[2ULL] = 1ULL;
    top = 1ULL;
  }
  lk_inc(a);
  lk_inc(b);
  u64 ct = a;
  u64 cs = b;
  u32 res = LK_DEFEQ_TRUE;
  u32 done = 0u;

  while (done == 0u) {
    if (ctx->fuel == 0ULL) {
      ctx->last_err = LK_WHNF_ERR_FUEL;
      res = LK_DEFEQ_FUEL;
      done = 1u;
      break;
    }
    ctx->fuel = ctx->fuel - 1ULL;
    u32 pair_ok = 0u;
    u32 pair_fail = 0u;
    if (ct == cs) {
      pair_ok = 1u;
    } else {
      u32 eqs = lk_expr_eqv(rt, pool, ct, cs);
      if (eqs == LK_RES_OOM) {
        ctx->last_err = LK_WHNF_ERR_OOM;
        res = LK_DEFEQ_OOM;
        done = 1u;
        break;
      }
      if (eqs == 1u) {
        pair_ok = 1u;
      } else if (ctx->use_cache != 0u &&
                 lk_expr_is_ground(ct) != 0u && lk_expr_is_ground(cs) != 0u &&
                 lk_pset_contains(&ctx->defeq_cache, ct, cs) != 0u) {
        pair_ok = 1u;
      }
    }
    if (pair_ok == 0u) {
      u64 wt = lk_whnf_cheap(rt, pool, ctx, ct);
      if (wt == 0ULL) {
        res = (ctx->last_err == LK_WHNF_ERR_FUEL) ? LK_DEFEQ_FUEL : LK_DEFEQ_OOM;
        done = 1u;
        break;
      }
      u64 ws = lk_whnf_cheap(rt, pool, ctx, cs);
      if (ws == 0ULL) {
        (void)lk_dec(rt, wt);
        res = (ctx->last_err == LK_WHNF_ERR_FUEL) ? LK_DEFEQ_FUEL : LK_DEFEQ_OOM;
        done = 1u;
        break;
      }
      (void)lk_dec(rt, ct);
      (void)lk_dec(rt, cs);
      ct = wt;
      cs = ws;
      if (ct == cs) {
        pair_ok = 1u;
      } else {
        u32 tt = lk_obj_tag(ct);
        u32 ts = lk_obj_tag(cs);
        if (tt == LK_EXPR_SORT && ts == LK_EXPR_SORT) {
          u32 leq = lk_level_is_equivalent(rt, pool, lk_ctor_get(ct, 0u), lk_ctor_get(cs, 0u));
          if (leq == LK_RES_OOM) {
            ctx->last_err = LK_WHNF_ERR_OOM;
            res = LK_DEFEQ_OOM;
            done = 1u;
            break;
          }
          if (leq == 1u) { pair_ok = 1u; } else { pair_fail = 1u; }
        } else if (tt == LK_EXPR_LIT && ts == LK_EXPR_LIT) {
          if (lk_lit_eq(pool, lk_ctor_get(ct, 0u), lk_ctor_get(cs, 0u)) != 0u) {
            pair_ok = 1u;
          } else {
            pair_fail = 1u;
          }
        } else if ((tt == LK_EXPR_LAM && ts == LK_EXPR_LAM) ||
                   (tt == LK_EXPR_FORALLE && ts == LK_EXPR_FORALLE)) {
          if (top + 1ULL > cap) {
            u64 ncap = (cap << 1ULL) + 1ULL;
            u64 np = (ncap > cap && ncap <= 0x01000000ULL)
              ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL) : 0ULL;
            if (np == 0ULL) {
              ctx->last_err = LK_WHNF_ERR_OOM;
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            stk = (u64 *)np;
            cap = ncap;
          }
          u64 b1 = lk_ctor_get(ct, 2u);
          u64 b2 = lk_ctor_get(cs, 2u);
          lk_inc(b1);
          lk_inc(b2);
          u64 bi = top * 3ULL;
          stk[bi] = b1;
          stk[bi + 1ULL] = b2;
          stk[bi + 2ULL] = 0ULL;
          top = top + 1ULL;
          u64 d1 = lk_ctor_get(ct, 1u);
          u64 d2 = lk_ctor_get(cs, 1u);
          lk_inc(d1);
          lk_inc(d2);
          (void)lk_dec(rt, ct);
          (void)lk_dec(rt, cs);
          ct = d1;
          cs = d2;
          continue;
        } else {
          u64 ht = ct;
          u64 kt = 0ULL;
          while (lk_obj_tag(ht) == LK_EXPR_APP) {
            kt = kt + 1ULL;
            ht = lk_ctor_get(ht, 0u);
          }
          u64 hs = cs;
          u64 ks = 0ULL;
          while (lk_obj_tag(hs) == LK_EXPR_APP) {
            ks = ks + 1ULL;
            hs = lk_ctor_get(hs, 0u);
          }
          u64 cit = 0ULL;
          u64 cis = 0ULL;
          if ((u64)ctx->env != 0ULL) {
            if (lk_obj_tag(ht) == LK_EXPR_CONST) {
              u64 c1 = lk_env_find_defn(pool, ctx->env, lk_ctor_get(ht, 0u));
              if (lk_cinfo_can_unfold(c1, lk_ctor_get(ht, 1u)) != 0u) {
                cit = c1;
              }
            }
            if (lk_obj_tag(hs) == LK_EXPR_CONST) {
              u64 c2 = lk_env_find_defn(pool, ctx->env, lk_ctor_get(hs, 0u));
              if (lk_cinfo_can_unfold(c2, lk_ctor_get(hs, 1u)) != 0u) {
                cis = c2;
              }
            }
          }
          u32 same_const_head = 0u;
          if (lk_obj_tag(ht) == LK_EXPR_CONST && lk_obj_tag(hs) == LK_EXPR_CONST &&
              kt == ks && lk_name_eq(pool, lk_ctor_get(ht, 0u), lk_ctor_get(hs, 0u)) != 0u) {
            u32 lleq = lk_level_list_is_equiv(rt, pool, lk_ctor_get(ht, 1u), lk_ctor_get(hs, 1u));
            if (lleq == LK_RES_OOM) {
              ctx->last_err = LK_WHNF_ERR_OOM;
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            same_const_head = lleq;
          }
          if (cit != 0ULL && cis != 0ULL) {
            u32 ord = lk_rh_compare(lk_cinfo_hints(cit), lk_cinfo_hints(cis));
            if (ord == LK_ORD_LT) {
              u64 ut = lk_unfold_definition(rt, pool, ctx, ct);
              if (ut == 0ULL) {
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              (void)lk_dec(rt, ct);
              ct = ut;
              continue;
            }
            if (ord == LK_ORD_GT) {
              u64 us2 = lk_unfold_definition(rt, pool, ctx, cs);
              if (us2 == 0ULL) {
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              (void)lk_dec(rt, cs);
              cs = us2;
              continue;
            }
            if (same_const_head != 0u && kt > 0ULL) {
              if (top + kt + 1ULL > cap) {
                u64 ncap = (cap << 1ULL) + kt + 1ULL;
                u64 np = (ncap > cap && ncap <= 0x01000000ULL)
                  ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL) : 0ULL;
                if (np == 0ULL) {
                  ctx->last_err = LK_WHNF_ERR_OOM;
                  res = LK_DEFEQ_OOM;
                  done = 1u;
                  break;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              lk_inc(ct);
              lk_inc(cs);
              u64 br = top * 3ULL;
              stk[br] = ct;
              stk[br + 1ULL] = cs;
              stk[br + 2ULL] = 2ULL;
              top = top + 1ULL;
              u64 wt2 = ct;
              u64 ws2 = cs;
              u64 j = 0ULL;
              while (j < kt) {
                u64 at = lk_ctor_get(wt2, 1u);
                u64 as2 = lk_ctor_get(ws2, 1u);
                lk_inc(at);
                lk_inc(as2);
                u64 bp = top * 3ULL;
                stk[bp] = at;
                stk[bp + 1ULL] = as2;
                stk[bp + 2ULL] = 0ULL;
                top = top + 1ULL;
                wt2 = lk_ctor_get(wt2, 0u);
                ws2 = lk_ctor_get(ws2, 0u);
                j = j + 1ULL;
              }
              pair_ok = 1u;
            } else if (same_const_head != 0u) {
              pair_ok = 1u;
            } else {
              u64 ut = lk_unfold_definition(rt, pool, ctx, ct);
              u64 us2 = (ut != 0ULL) ? lk_unfold_definition(rt, pool, ctx, cs) : 0ULL;
              if (ut == 0ULL || us2 == 0ULL) {
                if (ut != 0ULL) { (void)lk_dec(rt, ut); }
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              (void)lk_dec(rt, ct);
              (void)lk_dec(rt, cs);
              ct = ut;
              cs = us2;
              continue;
            }
          } else if (cit != 0ULL) {
            u64 ut = lk_unfold_definition(rt, pool, ctx, ct);
            if (ut == 0ULL) {
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            (void)lk_dec(rt, ct);
            ct = ut;
            continue;
          } else if (cis != 0ULL) {
            u64 us2 = lk_unfold_definition(rt, pool, ctx, cs);
            if (us2 == 0ULL) {
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            (void)lk_dec(rt, cs);
            cs = us2;
            continue;
          } else if (same_const_head != 0u) {
            if (kt == 0ULL) {
              pair_ok = 1u;
            } else {
              if (top + kt > cap) {
                u64 ncap = (cap << 1ULL) + kt;
                u64 np = (ncap > cap && ncap <= 0x01000000ULL)
                  ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL) : 0ULL;
                if (np == 0ULL) {
                  ctx->last_err = LK_WHNF_ERR_OOM;
                  res = LK_DEFEQ_OOM;
                  done = 1u;
                  break;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              u64 wt2 = ct;
              u64 ws2 = cs;
              u64 j = 0ULL;
              while (j < kt) {
                u64 at = lk_ctor_get(wt2, 1u);
                u64 as2 = lk_ctor_get(ws2, 1u);
                lk_inc(at);
                lk_inc(as2);
                u64 bp = top * 3ULL;
                stk[bp] = at;
                stk[bp + 1ULL] = as2;
                stk[bp + 2ULL] = 0ULL;
                top = top + 1ULL;
                wt2 = lk_ctor_get(wt2, 0u);
                ws2 = lk_ctor_get(ws2, 0u);
                j = j + 1ULL;
              }
              pair_ok = 1u;
            }
          } else if (kt > 0ULL && kt == ks) {
            if (top + kt + 1ULL > cap) {
              u64 ncap = (cap << 1ULL) + kt + 1ULL;
              u64 np = (ncap > cap && ncap <= 0x01000000ULL)
                ? c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL) : 0ULL;
              if (np == 0ULL) {
                ctx->last_err = LK_WHNF_ERR_OOM;
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            u64 wt2 = ct;
            u64 ws2 = cs;
            u64 j = 0ULL;
            while (j < kt) {
              u64 at = lk_ctor_get(wt2, 1u);
              u64 as2 = lk_ctor_get(ws2, 1u);
              lk_inc(at);
              lk_inc(as2);
              u64 bp = top * 3ULL;
              stk[bp] = at;
              stk[bp + 1ULL] = as2;
              stk[bp + 2ULL] = 0ULL;
              top = top + 1ULL;
              wt2 = lk_ctor_get(wt2, 0u);
              ws2 = lk_ctor_get(ws2, 0u);
              j = j + 1ULL;
            }
            lk_inc(ht);
            lk_inc(hs);
            u64 hbp = top * 3ULL;
            stk[hbp] = ht;
            stk[hbp + 1ULL] = hs;
            stk[hbp + 2ULL] = 0ULL;
            top = top + 1ULL;
            pair_ok = 1u;
          } else if (tt == LK_EXPR_LIT && ts != LK_EXPR_LIT) {
            u32 lt = lk_obj_tag(lk_ctor_get(ct, 0u));
            u64 conv = (lt == LK_LIT_NAT)
              ? lk_nat_lit_to_ctor(rt, pool, ct) : lk_str_lit_to_ctor(rt, ct);
            if (conv == 0ULL) {
              ctx->last_err = LK_WHNF_ERR_OOM;
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            if (lt == LK_LIT_NAT && lk_obj_tag(conv) == LK_EXPR_APP) {
              u32 heq2 = (ts == LK_EXPR_APP)
                ? lk_expr_eqv(rt, pool, lk_ctor_get(conv, 0u), lk_ctor_get(cs, 0u)) : 0u;
              if (heq2 == LK_RES_OOM) {
                (void)lk_dec(rt, conv);
                ctx->last_err = LK_WHNF_ERR_OOM;
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              if (heq2 == 1u) {
                u64 np = lk_ctor_get(conv, 1u);
                u64 na = lk_ctor_get(cs, 1u);
                lk_inc(np); lk_inc(na);
                (void)lk_dec(rt, conv); (void)lk_dec(rt, ct); (void)lk_dec(rt, cs);
                ct = np; cs = na;
                continue;
              }
              (void)lk_dec(rt, conv);
              pair_fail = 1u;
            } else {
              (void)lk_dec(rt, ct);
              ct = conv;
              continue;
            }
          } else if (ts == LK_EXPR_LIT && tt != LK_EXPR_LIT) {
            u32 ls = lk_obj_tag(lk_ctor_get(cs, 0u));
            u64 conv = (ls == LK_LIT_NAT)
              ? lk_nat_lit_to_ctor(rt, pool, cs) : lk_str_lit_to_ctor(rt, cs);
            if (conv == 0ULL) {
              ctx->last_err = LK_WHNF_ERR_OOM;
              res = LK_DEFEQ_OOM;
              done = 1u;
              break;
            }
            if (ls == LK_LIT_NAT && lk_obj_tag(conv) == LK_EXPR_APP) {
              u32 heq2 = (tt == LK_EXPR_APP)
                ? lk_expr_eqv(rt, pool, lk_ctor_get(ct, 0u), lk_ctor_get(conv, 0u)) : 0u;
              if (heq2 == LK_RES_OOM) {
                (void)lk_dec(rt, conv);
                ctx->last_err = LK_WHNF_ERR_OOM;
                res = LK_DEFEQ_OOM;
                done = 1u;
                break;
              }
              if (heq2 == 1u) {
                u64 na = lk_ctor_get(ct, 1u);
                u64 np = lk_ctor_get(conv, 1u);
                lk_inc(na); lk_inc(np);
                (void)lk_dec(rt, conv); (void)lk_dec(rt, ct); (void)lk_dec(rt, cs);
                ct = na; cs = np;
                continue;
              }
              (void)lk_dec(rt, conv);
              pair_fail = 1u;
            } else {
              (void)lk_dec(rt, cs);
              cs = conv;
              continue;
            }
          } else if (tt == LK_EXPR_PROJ && ts == LK_EXPR_PROJ) {
            /* Upstream `is_def_eq_core`: struct name, proj idx, and struct expr must match. */
            if (lk_name_eq(pool, lk_ctor_get(ct, 0u), lk_ctor_get(cs, 0u)) != 0u &&
                lk_nat_beq(pool, lk_ctor_get(ct, 1u), lk_ctor_get(cs, 1u)) == 1ULL) {
              u64 st = lk_ctor_get(ct, 2u);
              u64 ss = lk_ctor_get(cs, 2u);
              lk_inc(st);
              lk_inc(ss);
              (void)lk_dec(rt, ct);
              (void)lk_dec(rt, cs);
              ct = st;
              cs = ss;
              continue;
            }
            pair_fail = 1u;
          } else if (tt == LK_EXPR_LAM || ts == LK_EXPR_LAM) {
            /* Lambda-eta under binders: `fun x => f x` == `lower(f, 1, 1)` if `!hasLoose(f, 0)`. */
            u64 lam = (tt == LK_EXPR_LAM) ? ct : cs;
            u64 bd = lk_ctor_get(lam, 2u);
            u32 eta = 0u;
            if (lk_obj_tag(bd) == LK_EXPR_APP) {
              u64 fv = lk_ctor_get(bd, 0u);
              u64 av = lk_ctor_get(bd, 1u);
              if (lk_obj_tag(av) == LK_EXPR_BVAR && lk_ctor_get(av, 0u) == 1ULL) {
                u32 hb = lk_expr_has_loose_bvar(rt, fv, 0ULL);
                if (hb == LK_RES_OOM) {
                  ctx->last_err = LK_WHNF_ERR_OOM;
                  res = LK_DEFEQ_OOM;
                  done = 1u;
                  break;
                }
                if (hb == 0u) {
                  u64 lowered = lk_expr_lower_loose_bvars(rt, fv, 1ULL, 1ULL);
                  if (lowered == 0ULL) {
                    ctx->last_err = LK_WHNF_ERR_OOM;
                    res = LK_DEFEQ_OOM;
                    done = 1u;
                    break;
                  }
                  (void)lk_dec(rt, lam);
                  if (tt == LK_EXPR_LAM) { ct = lowered; } else { cs = lowered; }
                  eta = 1u;
                }
              }
            }
            if (eta != 0u) {
              continue;
            }
            pair_fail = 1u;
          } else {
            pair_fail = 1u;
          }
        }
      }
    }
    if (pair_fail != 0u && ctx->proof_irrel_ok != 0u) {
      u64 pt = lk_known_proof_type(rt, pool, ctx, ct);
      if (pt != 0ULL && lk_type_is_prop(rt, pool, ctx, pt) == 0u) {
        (void)lk_dec(rt, pt);
        pt = 0ULL;
      }
      if (ctx->last_err != LK_WHNF_ERR_OK) {
        if (pt != 0ULL) { (void)lk_dec(rt, pt); }
        res = (ctx->last_err == LK_WHNF_ERR_FUEL) ? LK_DEFEQ_FUEL : LK_DEFEQ_OOM;
        done = 1u;
        break;
      }
      u64 ps2 = (pt != 0ULL) ? lk_known_proof_type(rt, pool, ctx, cs) : 0ULL;
      if (ctx->last_err != LK_WHNF_ERR_OK) {
        if (pt != 0ULL) { (void)lk_dec(rt, pt); }
        res = (ctx->last_err == LK_WHNF_ERR_FUEL) ? LK_DEFEQ_FUEL : LK_DEFEQ_OOM;
        done = 1u;
        break;
      }
      if (pt != 0ULL && ps2 != 0ULL) {
        (void)lk_dec(rt, ct);
        (void)lk_dec(rt, cs);
        ct = pt;
        cs = ps2;
        continue;
      }
      if (pt != 0ULL) { (void)lk_dec(rt, pt); }
    }
    if (pair_fail != 0u) {
      (void)lk_dec(rt, ct);
      (void)lk_dec(rt, cs);
      ct = 0ULL;
      cs = 0ULL;
      u32 found_retry = 0u;
      while (top > 0ULL) {
        top = top - 1ULL;
        u64 b2 = top * 3ULL;
        u64 rt_a = stk[b2];
        u64 rt_b = stk[b2 + 1ULL];
        u64 rk = stk[b2 + 2ULL];
        if (rk == 2ULL) {
          u64 ut = lk_unfold_definition(rt, pool, ctx, rt_a);
          u64 us2 = (ut != 0ULL) ? lk_unfold_definition(rt, pool, ctx, rt_b) : 0ULL;
          (void)lk_dec(rt, rt_a);
          (void)lk_dec(rt, rt_b);
          if (ut == 0ULL || us2 == 0ULL) {
            if (ut != 0ULL) { (void)lk_dec(rt, ut); }
            res = LK_DEFEQ_OOM;
            done = 1u;
          } else {
            ct = ut;
            cs = us2;
            found_retry = 1u;
          }
          break;
        }
        (void)lk_dec(rt, rt_a);
        (void)lk_dec(rt, rt_b);
      }
      if (done != 0u) {
        break;
      }
      if (found_retry != 0u) {
        continue;
      }
      res = LK_DEFEQ_FALSE;
      done = 1u;
      break;
    }
    (void)lk_dec(rt, ct);
    (void)lk_dec(rt, cs);
    ct = 0ULL;
    cs = 0ULL;
    while (1) {
      if (top == 0ULL) {
        res = LK_DEFEQ_TRUE;
        done = 1u;
        break;
      }
      top = top - 1ULL;
      u64 b2 = top * 3ULL;
      u64 na = stk[b2];
      u64 nb = stk[b2 + 1ULL];
      u64 rk = stk[b2 + 2ULL];
      if (rk == 1ULL) {
        if (ctx->use_cache != 0u &&
            lk_expr_is_ground(na) != 0u && lk_expr_is_ground(nb) != 0u) {
          u32 ins = lk_pset_insert(&rt->mh, &ctx->defeq_cache, na, nb);
          if (ins == 1u) {
            lk_inc(na);
            lk_inc(nb);
          }
        }
        (void)lk_dec(rt, na);
        (void)lk_dec(rt, nb);
      } else if (rk == 2ULL) {
        (void)lk_dec(rt, na);
        (void)lk_dec(rt, nb);
      } else {
        ct = na;
        cs = nb;
        break;
      }
    }
  }
  if (ct != 0ULL) { (void)lk_dec(rt, ct); }
  if (cs != 0ULL) { (void)lk_dec(rt, cs); }
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 b2 = top * 3ULL;
    (void)lk_dec(rt, stk[b2]);
    (void)lk_dec(rt, stk[b2 + 1ULL]);
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return res;
}
"

/-- All `WhnfCore` C0 functions (`13 + 13 + 3 + 3 = 32` functions). -/
@[expose] def lkWhnfCore_fns : List Fn :=
  lkWhnfCacheCore_fns ++ lkWhnfLitUnfold_fns ++ lkWhnfCoreEngine_fns ++ lkIsDefEqEngine_fns

/-- Closed acyclic `LeanQbe.T.Module` combining the full `LK-2b` Core + `LK-2c` Env/Decl/Whnf. -/
@[expose] def lkEnvFullMod : LeanQbe.T.Module :=
  { fns := lkCoreFullMod.fns ++ lkDecl_fns ++ lkEnv_fns ++ lkWhnfCore_fns
    externs := []
    exits := [] }

end

#guard lkWhnfCacheCore_fns.length == 13
#guard lkWhnfLitUnfold_fns.length == 13
#guard lkWhnfCoreEngine_fns.length == 3
#guard lkIsDefEqEngine_fns.length == 3
#guard lkWhnfCore_fns.length == 32
#guard (lkEnvFullMod.fns.map Fn.name).eraseDups.length == lkEnvFullMod.fns.length
#guard lkEnvFullMod.checkAcyclicTrie == true
#guard lkWhnfCore_fns.all (fun f => f.as.length <= 6)

public section

theorem lkEnvFullMod_checkAcyclic : lkEnvFullMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkWhnfCacheCore_fns_wf : ∀ f ∈ lkWhnfCacheCore_fns, f.Wf := by
  intro f hf
  simp only [lkWhnfCacheCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_is_ground_wf
  · exact lk_is_prop_sort_wf
  · exact lk_cinfo_can_unfold_wf
  · exact lk_whnf_cache_init_wf
  · exact lk_whnf_cache_destroy_wf
  · exact lk_whnf_cache_rehash_wf
  · exact lk_whnf_cache_lookup_wf
  · exact lk_whnf_cache_insert_wf
  · exact lk_whnf_ctx_init_wf
  · exact lk_whnf_ctx_destroy_wf
  · exact lk_whnf_ctx_set_fuel_wf
  · exact lk_whnf_ctx_last_err_wf
  · exact lk_whnf_ctx_sync_wf

theorem lkWhnfLitUnfold_fns_wf : ∀ f ∈ lkWhnfLitUnfold_fns, f.Wf := by
  intro f hf
  simp only [lkWhnfLitUnfold_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_str_eq_u64_le_wf
  · exact lk_name_is_str1_wf
  · exact lk_name_is_nat_op_wf
  · exact lk_mk_ascii_str_u64_wf
  · exact lk_mk_const_str1_wf
  · exact lk_mk_const_str2_wf
  · exact lk_expr_to_nat_val_wf
  · exact lk_nat_lit_to_ctor_wf
  · exact lk_str_lit_to_ctor_wf
  · exact lk_reduce_nat_binop_wf
  · exact lk_apply_rev_args_wf
  · exact lk_unfold_definition_wf
  · exact lk_known_proof_type_wf

theorem lkWhnfCoreEngine_fns_wf : ∀ f ∈ lkWhnfCoreEngine_fns, f.Wf := by
  intro f hf
  simp only [lkWhnfCoreEngine_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lk_whnf_core_wf
  · exact lk_whnf_wf
  · exact lk_whnf_cheap_wf

theorem lkIsDefEqEngine_fns_wf : ∀ f ∈ lkIsDefEqEngine_fns, f.Wf := by
  intro f hf
  simp only [lkIsDefEqEngine_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lk_level_list_is_equiv_wf
  · exact lk_type_is_prop_wf
  · exact lk_is_def_eq_core_wf

theorem lkWhnfCore_fns_wf : ∀ f ∈ lkWhnfCore_fns, f.Wf := by
  intro f hf
  simp only [lkWhnfCore_fns, List.mem_append] at hf
  rcases hf with ((hc | hl) | hw) | hd
  · exact lkWhnfCacheCore_fns_wf f hc
  · exact lkWhnfLitUnfold_fns_wf f hl
  · exact lkWhnfCoreEngine_fns_wf f hw
  · exact lkIsDefEqEngine_fns_wf f hd

end

end LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
