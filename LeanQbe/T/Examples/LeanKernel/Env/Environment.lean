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
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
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
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv

/-!
# Upstream-Faithful `Environment` & Persistent-Safe `Name -> ConstantInfo` Table

Open-addressed, structural-`Name`-keyed `Environment` map over `C0MultiHeap` / `LkRuntime`
supporting two-zone `H_heap ∪ H_persist` (`m_rc == 0` persistent `.olean` objects + heap objects)
with explicit OOM propagation and zero leaks / double-frees (`0` externs, `0` exits, `0`
stackalloc, acyclic, `<= 5` args, UBSan-clean C99):
- `LkEnvEntry` (`32` B): `{ u64 name; u64 hash; u64 cinfo; u64 state; }` caching `lk_name_hash`
  for `O(1)` probe fast-reject before `lk_name_eq`.
- `LkEnv` (`64` B): `{ LkEnvEntry *entries; u64 cap; u64 len; u64 tombstones; u32 quot_init;
  u32 trust_level; u64 version; u64 upstream_env; u64 upstream_gen; }`. `version` is bumped on
  every successful mutation (`add_const` / `set_const` / `erase` / `rehash` / `attach_upstream` /
  `detach_upstream` / `destroy`) so `LkWhnfCtx` and `LkTcState` can invalidate caches whenever the
  environment changes.
- Core API: `lk_env_init`, `lk_env_destroy`, `lk_env_rehash`, `lk_env_find`, `lk_env_contains`,
  `lk_env_find_kind`, `lk_env_find_defn`, `lk_env_find_ctor`, `lk_env_find_induct`,
  `lk_env_add_const`, `lk_env_set_const`, `lk_env_erase`, `lk_env_mark_quot_init`,
  `lk_env_is_quot_init`, `lk_env_trust_level`, `lk_env_len`.
- Two-zone RC safety: `lk_inc`/`lk_dec` are no-ops on persistent `m_rc == 0` objects and manage
  heap refs cleanly (inc-before-dec on overwrite, rollback-free OOM checks before mutating state).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Environment

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv

public section

c0_header! "lk_env.h" "
#ifndef LK_ENV_H
#define LK_ENV_H

#include \"lk_hash_map.h\"

#define LK_ENV_OK           0u
#define LK_ENV_OOM          1u
#define LK_ENV_DUP          2u
#define LK_ENV_INVALID      3u

/* Structural DAG validator sentinels (`TCB-P0-2`, `lk_level_check_structural`). */
#define LK_LEVEL_STRUCT_OOM  2ULL
#define LK_LEVEL_STRUCT_MVAR 4ULL
#define LK_LEVEL_STRUCT_BAD  6ULL

/* [STD3-CLEAN-CACHE] Zero-overhead cache bits (`sizeof(LkEnv)==64`, `sizeof(LkEnvEntry)==32`):
 * - `LkEnvEntry.state`: low 2 bits = slot state (`0/1/2`), bit 32 = `LK_ENTRY_STD3_CLEAN`,
 *   bit 33 = `LK_ENTRY_UPSTREAM_CACHED` (persistent read-only memoized upstream lookup).
 * - `LkEnv.quot_init`: bit 0 = `quot_init`, bit 8 = `clean_valid`, bit 9 = `pins_verified`,
 *   bits 16..31 = cached `num_pins` (paired with `upstream_gen == (u64)pins` when local). */
#define LK_SLOT_STATE_MASK          3ULL
#define LK_ENTRY_STD3_CLEAN         0x0000000100000000ULL
#define LK_ENTRY_UPSTREAM_CACHED    0x0000000200000000ULL
#define LK_ENV_FLAG_QUOT_INIT       0x00000001u
#define LK_ENV_FLAG_CLEAN_VALID     0x00000100u
#define LK_ENV_FLAG_PINS_VERIFIED   0x00000200u
#define LK_ENV_FLAG_KEEP_CLEAN      0x00000101u
#define LK_ENV_PINS_COUNT_SHIFT     16u

typedef struct {
  u64 name;
  u64 hash;
  u64 cinfo;
  u64 state;
} LkEnvEntry;

typedef struct {
  LkEnvEntry *entries;
  u64         cap;
  u64         len;
  u64         tombstones;
  u32         quot_init;
  u32         trust_level;
  u64         version;
  u64         upstream_env;
  u64         upstream_gen;
} LkEnv;

_Static_assert(sizeof(LkEnvEntry) == 32, \"LkEnvEntry size\");
_Static_assert(offsetof(LkEnvEntry, name) == 0, \"LkEnvEntry.name\");
_Static_assert(offsetof(LkEnvEntry, hash) == 8, \"LkEnvEntry.hash\");
_Static_assert(offsetof(LkEnvEntry, cinfo) == 16, \"LkEnvEntry.cinfo\");
_Static_assert(offsetof(LkEnvEntry, state) == 24, \"LkEnvEntry.state\");

_Static_assert(sizeof(LkEnv) == 64, \"LkEnv size\");
_Static_assert(offsetof(LkEnv, entries) == 0, \"LkEnv.entries\");
_Static_assert(offsetof(LkEnv, cap) == 8, \"LkEnv.cap\");
_Static_assert(offsetof(LkEnv, len) == 16, \"LkEnv.len\");
_Static_assert(offsetof(LkEnv, tombstones) == 24, \"LkEnv.tombstones\");
_Static_assert(offsetof(LkEnv, quot_init) == 32, \"LkEnv.quot_init\");
_Static_assert(offsetof(LkEnv, trust_level) == 36, \"LkEnv.trust_level\");
_Static_assert(offsetof(LkEnv, version) == 40, \"LkEnv.version\");
_Static_assert(offsetof(LkEnv, upstream_env) == 48, \"LkEnv.upstream_env\");
_Static_assert(offsetof(LkEnv, upstream_gen) == 56, \"LkEnv.upstream_gen\");

#endif
"

lk_c0! lkEnvCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_decl.h\"
#include \"lk_upstream_env.h\"
#include \"lk_env.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_up_env_find(LkRuntime *rt, u64 kenv, u64 name);
extern u32 lk_up_env_is_quot_init(u64 kenv);
extern u32 lk_up_env_trust_level(u64 kenv);

void lk_env_init(LkEnv *env, u32 trust_level) {
  env->entries = (LkEnvEntry *)0ULL;
  env->cap = 0ULL;
  env->len = 0ULL;
  env->tombstones = 0ULL;
  env->quot_init = LK_ENV_FLAG_CLEAN_VALID;
  env->trust_level = trust_level;
  env->version = 0ULL;
  env->upstream_env = 0ULL;
  env->upstream_gen = 0ULL;
}

void lk_env_attach_upstream(LkEnv *env, u64 kenv, u64 gen) {
  LkEnvEntry *es = env->entries;
  u64 cap = env->cap;
  if ((u64)es != 0ULL) {
    u64 len = env->len;
    u64 tombs = env->tombstones;
    u64 i = 0ULL;
    while (i < cap) {
      if ((es[i].state & LK_ENTRY_UPSTREAM_CACHED) != 0ULL) {
        es[i].name = 0ULL;
        es[i].hash = 0ULL;
        es[i].cinfo = 0ULL;
        es[i].state = LK_SLOT_TOMB;
        if (len != 0ULL) {
          len = len - 1ULL;
        }
        tombs = tombs + 1ULL;
      }
      i = i + 1ULL;
    }
    env->len = len;
    env->tombstones = tombs;
  }
  env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
  env->upstream_env = kenv;
  env->upstream_gen = gen;
  env->version = env->version + 1ULL;
}

void lk_env_detach_upstream(LkEnv *env) {
  LkEnvEntry *es = env->entries;
  u64 cap = env->cap;
  if ((u64)es != 0ULL) {
    u64 len = env->len;
    u64 tombs = env->tombstones;
    u64 i = 0ULL;
    while (i < cap) {
      if ((es[i].state & LK_ENTRY_UPSTREAM_CACHED) != 0ULL) {
        es[i].name = 0ULL;
        es[i].hash = 0ULL;
        es[i].cinfo = 0ULL;
        es[i].state = LK_SLOT_TOMB;
        if (len != 0ULL) {
          len = len - 1ULL;
        }
        tombs = tombs + 1ULL;
      }
      i = i + 1ULL;
    }
    env->len = len;
    env->tombstones = tombs;
  }
  env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
  env->upstream_env = 0ULL;
  env->upstream_gen = 0ULL;
  env->version = env->version + 1ULL;
}

u64 lk_env_len(LkEnv *env) {
  return env->len;
}

void lk_env_mark_quot_init(LkEnv *env) {
  env->quot_init = env->quot_init | LK_ENV_FLAG_QUOT_INIT;
  env->version = env->version + 1ULL;
}

u32 lk_env_is_quot_init(LkEnv *env) {
  if ((env->quot_init & LK_ENV_FLAG_QUOT_INIT) != 0u) {
    return 1u;
  }
  if (env->upstream_env != 0ULL) {
    return lk_up_env_is_quot_init(env->upstream_env);
  }
  return 0u;
}

u32 lk_env_trust_level(LkEnv *env) {
  if (env->upstream_env != 0ULL) {
    return lk_up_env_trust_level(env->upstream_env);
  }
  return env->trust_level;
}

void lk_env_destroy(LkRuntime *rt, LkEnv *env) {
  LkEnvEntry *es = env->entries;
  u64 cap = env->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if ((es[i].state & LK_SLOT_STATE_MASK) == LK_SLOT_USED) {
        (void)lk_dec(rt, es[i].name);
        (void)lk_dec(rt, es[i].cinfo);
      }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)es);
  }
  env->entries = (LkEnvEntry *)0ULL;
  env->cap = 0ULL;
  env->len = 0ULL;
  env->tombstones = 0ULL;
  env->quot_init = 0u;
  env->upstream_env = 0ULL;
  env->upstream_gen = 0ULL;
  env->version = env->version + 1ULL;
}

u64 lk_env_rehash(C0MultiHeap *mh, LkEnv *env, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x04000000ULL || new_cap <= env->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap << 5ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkEnvEntry *ne = (LkEnvEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].name = 0ULL;
    ne[i].hash = 0ULL;
    ne[i].cinfo = 0ULL;
    ne[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkEnvEntry *oe = env->entries;
  u64 old_cap = env->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if ((oe[i].state & LK_SLOT_STATE_MASK) == LK_SLOT_USED) {
        u64 h = oe[i].hash;
        u64 idx = h & mask;
        while ((ne[idx].state & LK_SLOT_STATE_MASK) == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].name = oe[i].name;
        ne[idx].hash = h;
        ne[idx].cinfo = oe[i].cinfo;
        ne[idx].state = oe[i].state;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(mh, (u64)oe);
  }
  env->entries = ne;
  env->cap = new_cap;
  env->tombstones = 0ULL;
  env->version = env->version + 1ULL;
  return 1ULL;
}

u64 lk_env_find_raw(BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap != 0ULL && (u64)es != 0ULL) {
    u64 h = lk_name_hash(name);
    u64 mask = cap - 1ULL;
    u64 idx = h & mask;
    u64 step = 0ULL;
    while (step < cap) {
      u64 st = es[idx].state & LK_SLOT_STATE_MASK;
      if (st == LK_SLOT_EMPTY) {
        break;
      }
      if (st == LK_SLOT_USED && es[idx].hash == h) {
        u64 kn = es[idx].name;
        if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
          return es[idx].cinfo;
        }
      }
      idx = (idx + 1ULL) & mask;
      step = step + 1ULL;
    }
  }
  if (env->upstream_env != 0ULL) {
    return lk_up_env_find((LkRuntime *)0ULL, env->upstream_env, name);
  }
  return 0ULL;
}

u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name) {
  u64 r = lk_env_find_raw(pool, env, name);
  return (r == LK_UP_FIND_UNFORCED) ? 0ULL : r;
}

/* [DIV-ALLOC][DIV-EXN] (P1-10): C0 cannot force Lean `ImportedTree.lazy` thunks via
 * `lean_thunk_get`, so `lk_env_contains` fails closed (`1u`) on `LK_UP_FIND_UNFORCED` (2ULL)
 * to preserve declaration freshness soundness (whereas `lk_env_find` maps `UNFORCED` to `0ULL`). */
u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name) {
  return (lk_env_find_raw(pool, env, name) != 0ULL) ? 1u : 0u;
}

u64 lk_env_find_kind(BiPool *pool, LkEnv *env, u64 name, u32 expected_tag) {
  u64 ci = lk_env_find(pool, env, name);
  if (ci != 0ULL && lk_cinfo_kind(ci) == expected_tag) {
    return ci;
  }
  return 0ULL;
}

u64 lk_env_find_defn(BiPool *pool, LkEnv *env, u64 name) {
  return lk_env_find_kind(pool, env, name, LK_CINFO_DEFN);
}

u64 lk_env_find_delta(BiPool *pool, LkEnv *env, u64 name) {
  u64 ci = lk_env_find(pool, env, name);
  if (ci != 0ULL) {
    u32 k = lk_cinfo_kind(ci);
    if (k == LK_CINFO_DEFN) {
      return ci;
    }
  }
  return 0ULL;
}

u64 lk_env_find_ctor(BiPool *pool, LkEnv *env, u64 name) {
  return lk_env_find_kind(pool, env, name, LK_CINFO_CTOR);
}

u64 lk_env_find_induct(BiPool *pool, LkEnv *env, u64 name) {
  return lk_env_find_kind(pool, env, name, LK_CINFO_INDUCT);
}

u64 lk_env_find_rec(BiPool *pool, LkEnv *env, u64 name) {
  return lk_env_find_kind(pool, env, name, LK_CINFO_REC);
}

u32 lk_env_insert_slot(LkEnv *env, u64 name, u64 h, u64 cinfo) {
  u64 cap = env->cap;
  u64 mask = cap - 1ULL;
  LkEnvEntry *es = env->entries;
  u64 idx = h & mask;
  u64 first_tomb = cap;
  u64 step = 0ULL;
  u64 dst = cap;
  while (step < cap && dst == cap) {
    u64 st = es[idx].state & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      dst = (first_tomb < cap) ? first_tomb : idx;
    } else {
      if (st == LK_SLOT_TOMB && first_tomb == cap) {
        first_tomb = idx;
      }
      idx = (idx + 1ULL) & mask;
      step = step + 1ULL;
    }
  }
  if (dst == cap) {
    if (first_tomb >= cap) {
      return LK_ENV_OOM;
    }
    dst = first_tomb;
  }
  if (dst == first_tomb) {
    env->tombstones = env->tombstones - 1ULL;
  }
  lk_inc(name);
  lk_inc(cinfo);
  es[dst].name = name;
  es[dst].hash = h;
  es[dst].cinfo = cinfo;
  es[dst].state = LK_SLOT_USED;
  env->len = env->len + 1ULL;
  env->version = env->version + 1ULL;
  return LK_ENV_OK;
}

u32 lk_env_insert_core(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo, u32 allow_overwrite) {
  if (cinfo == 0ULL || (cinfo & LK_SCALAR_MASK) != 0ULL) {
    return LK_ENV_INVALID;
  }
  if (lk_cinfo_kind(cinfo) > LK_CINFO_REC) {
    return LK_ENV_INVALID;
  }
  u64 name = lk_cinfo_name(cinfo);
  if (name == 0ULL) {
    return LK_ENV_INVALID;
  }
  u64 h = lk_name_hash(name);
  u64 cap = env->cap;
  if (cap != 0ULL && (u64)env->entries != 0ULL) {
    u64 mask0 = cap - 1ULL;
    LkEnvEntry *es0 = env->entries;
    u64 idx0 = h & mask0;
    u64 step0 = 0ULL;
    while (step0 < cap) {
      u64 st0 = es0[idx0].state & LK_SLOT_STATE_MASK;
      if (st0 == LK_SLOT_EMPTY) {
        break;
      }
      if (st0 == LK_SLOT_USED && es0[idx0].hash == h) {
        u64 kn0 = es0[idx0].name;
        u32 eq = 1u;
        if (kn0 != name) {
          eq = lk_name_eq(pool, kn0, name);
        }
        if (eq != 0u) {
          if (allow_overwrite == 0u) {
            return LK_ENV_DUP;
          }
          lk_inc(name);
          lk_inc(cinfo);
          u64 old_n = es0[idx0].name;
          u64 old_c = es0[idx0].cinfo;
          es0[idx0].name = name;
          es0[idx0].hash = h;
          es0[idx0].cinfo = cinfo;
          es0[idx0].state = LK_SLOT_USED;
          env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
          env->version = env->version + 1ULL;
          (void)lk_dec(rt, old_n);
          (void)lk_dec(rt, old_c);
          return LK_ENV_OK;
        }
      }
      idx0 = (idx0 + 1ULL) & mask0;
      step0 = step0 + 1ULL;
    }
  }
  if (allow_overwrite == 0u && env->upstream_env != 0ULL) {
    if (lk_up_env_find((LkRuntime *)0ULL, env->upstream_env, name) != 0ULL) {
      return LK_ENV_DUP;
    }
  }
  if (cap == 0ULL) {
    if (lk_env_rehash(&rt->mh, env, 16ULL) == 0ULL) {
      return LK_ENV_OOM;
    }
  } else if ((env->len + env->tombstones + 1ULL) * 4ULL > cap * 3ULL) {
    u64 target = (env->len * 2ULL >= cap) ? (cap << 1ULL) : cap;
    if (lk_env_rehash(&rt->mh, env, target) == 0ULL) {
      return LK_ENV_OOM;
    }
  }
  if (allow_overwrite != 0u) {
    env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
  }
  return lk_env_insert_slot(env, name, h, cinfo);
}

u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo) {
  return lk_env_insert_core(rt, pool, env, cinfo, 0u);
}

u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo) {
  return lk_env_insert_core(rt, pool, env, cinfo, 1u);
}

u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return 0u;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 h = lk_name_hash(name);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 raw_st = es[idx].state;
    u64 st = raw_st & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].hash == h) {
      u64 kn = es[idx].name;
      if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
        u64 old_c = es[idx].cinfo;
        es[idx].name = 0ULL;
        es[idx].hash = 0ULL;
        es[idx].cinfo = 0ULL;
        es[idx].state = LK_SLOT_TOMB;
        env->len = env->len - 1ULL;
        env->tombstones = env->tombstones + 1ULL;
        env->quot_init = ((raw_st & LK_ENTRY_STD3_CLEAN) != 0ULL)
          ? (env->quot_init & LK_ENV_FLAG_QUOT_INIT)
          : (env->quot_init & LK_ENV_FLAG_KEEP_CLEAN);
        env->version = env->version + 1ULL;
        (void)lk_dec(rt, kn);
        (void)lk_dec(rt, old_c);
        return 1u;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}
"

lk_c0! lkEnvRtSrc "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_upstream_env.h\"
#include \"lk_env.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_persistent(u64 o);
extern u32 lk_ctor_num_objs(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_expr_data(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern void lk_hmap_init(LkHashMap *m);
extern void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m);
extern u64 lk_hmap_get_or(LkHashMap *m, u64 key, u64 dflt);
extern u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val);
extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_head(u64 l);
extern u64 lk_list_tail(u64 l);
extern u32 lk_expr_has_mvar(u64 e);
extern u32 lk_expr_has_fvar(u64 e);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o);
extern u64 lk_up_env_find_map2_raw(BiPool *pool, u64 kenv, u64 name);
extern u64 lk_up_env_find_rt(LkRuntime *rt, BiPool *pool, u64 kenv, u64 name);
extern u64 lk_env_rehash(C0MultiHeap *mh, LkEnv *env, u64 new_cap);
extern u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);

/* P1-11 + [UPSTREAM-ENV-CACHE]: `LkRuntime *` + `BiPool *` threaded lookup with O(1)
 * persistent upstream memoization (`LK_ENTRY_UPSTREAM_CACHED`, version-preserving) and
 * on-demand `lk_up_import_obj` + `LkEnv` caching for non-persistent `upstream_env.map₂`. */
u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  u64 h = 0ULL;
  u32 has_h = 0u;
  if (cap != 0ULL && (u64)es != 0ULL) {
    h = lk_name_hash(name);
    has_h = 1u;
    u64 mask = cap - 1ULL;
    u64 idx = h & mask;
    u64 step = 0ULL;
    while (step < cap) {
      u64 st = es[idx].state & LK_SLOT_STATE_MASK;
      if (st == LK_SLOT_EMPTY) {
        break;
      }
      if (st == LK_SLOT_USED && es[idx].hash == h) {
        u64 kn = es[idx].name;
        if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
          return es[idx].cinfo;
        }
      }
      idx = (idx + 1ULL) & mask;
      step = step + 1ULL;
    }
  }
  if (env->upstream_env != 0ULL) {
    u64 r = lk_up_env_find_rt(rt, pool, env->upstream_env, name);
    if (r == LK_UP_FIND_NONPERSISTENT) {
      if ((u64)rt == 0ULL) {
        return 0ULL;
      }
      u64 raw_loc = lk_up_env_find_map2_raw(pool, env->upstream_env, name);
      if (raw_loc == 0ULL) {
        return 0ULL;
      }
      u64 imp = lk_up_import_obj(rt, raw_loc);
      if (imp == 0ULL) {
        return 0ULL;
      }
      u64 saved_ver = env->version;
      u32 saved_qi = env->quot_init;
      u32 rc = lk_env_set_const(rt, pool, env, imp);
      env->version = saved_ver;
      env->quot_init = saved_qi;
      (void)lk_dec(rt, imp);
      if (rc != LK_ENV_OK) {
        return 0ULL;
      }
      return imp;
    }
    if (r == 0ULL || r == LK_UP_FIND_UNFORCED) {
      return 0ULL;
    }
    if ((u64)rt != 0ULL && lk_is_persistent(r) != 0u) {
      u64 cname = (lk_is_persistent(name) != 0u)
        ? name
        : ((lk_cinfo_kind(r) <= LK_CINFO_REC) ? lk_cinfo_name(r) : 0ULL);
      if (cname != 0ULL && lk_is_persistent(cname) != 0u &&
          (cname == name || lk_name_eq(pool, cname, name) != 0u)) {
        u64 saved_ver = env->version;
        u64 cur_cap = env->cap;
        u32 can_ins = 1u;
        if (cur_cap == 0ULL) {
          if (lk_env_rehash(&rt->mh, env, 64ULL) == 0ULL) {
            can_ins = 0u;
          }
        } else if ((env->len + env->tombstones + 1ULL) * 4ULL > cur_cap * 3ULL) {
          u64 target = (env->len * 2ULL >= cur_cap) ? (cur_cap << 1ULL) : cur_cap;
          if (lk_env_rehash(&rt->mh, env, target) == 0ULL) {
            can_ins = 0u;
          }
        }
        env->version = saved_ver;
        if (can_ins != 0u) {
          u64 ncap = env->cap;
          u64 nmask = ncap - 1ULL;
          LkEnvEntry *nes = env->entries;
          u64 nh = (has_h != 0u) ? h : lk_name_hash(cname);
          u64 nidx = nh & nmask;
          u64 first_tomb = ncap;
          u64 nstep = 0ULL;
          u64 dst = ncap;
          while (nstep < ncap && dst == ncap) {
            u64 nst = nes[nidx].state & LK_SLOT_STATE_MASK;
            if (nst == LK_SLOT_EMPTY) {
              dst = (first_tomb < ncap) ? first_tomb : nidx;
            } else {
              if (nst == LK_SLOT_TOMB && first_tomb == ncap) {
                first_tomb = nidx;
              }
              nidx = (nidx + 1ULL) & nmask;
              nstep = nstep + 1ULL;
            }
          }
          if (dst == ncap && first_tomb < ncap) {
            dst = first_tomb;
          }
          if (dst < ncap) {
            if (dst == first_tomb) {
              env->tombstones = env->tombstones - 1ULL;
            }
            lk_inc(cname);
            lk_inc(r);
            nes[dst].name = cname;
            nes[dst].hash = nh;
            nes[dst].cinfo = r;
            nes[dst].state = LK_SLOT_USED | LK_ENTRY_UPSTREAM_CACHED;
            env->len = env->len + 1ULL;
          }
        }
      }
    }
    return r;
  }
  return 0ULL;
}

/* P1-11 / P1-10 [DIV-ALLOC][DIV-EXN]: `LkRuntime *` + `BiPool *` threaded containment check.
 * `LK_UP_FIND_NONPERSISTENT` (4ULL) reflects exact `map₂` presence; only `LK_UP_FIND_UNFORCED`
 * (2ULL) is a fail-closed over-approximation because C0 cannot force `ImportedTree.lazy` thunks. */
u32 lk_env_contains_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return 0u;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap != 0ULL && (u64)es != 0ULL) {
    u64 h = lk_name_hash(name);
    u64 mask = cap - 1ULL;
    u64 idx = h & mask;
    u64 step = 0ULL;
    while (step < cap) {
      u64 st = es[idx].state & LK_SLOT_STATE_MASK;
      if (st == LK_SLOT_EMPTY) {
        break;
      }
      if (st == LK_SLOT_USED && es[idx].hash == h) {
        u64 kn = es[idx].name;
        if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
          return 1u;
        }
      }
      idx = (idx + 1ULL) & mask;
      step = step + 1ULL;
    }
  }
  if (env->upstream_env != 0ULL) {
    return (lk_up_env_find_rt(rt, pool, env->upstream_env, name) != 0ULL) ? 1u : 0u;
  }
  return 0u;
}

/* TCB-P0-2: O(DAG) post-order structural `Level` validator sharing `LkHashMap *vis`.
 * `vis` domain encoding:
 *   - Level GRAY (cycle detection): `0xC000000000000000ULL` (top 2 bits = 3)
 *   - Level BLACK (validated): `0x8000000000000001ULL` (has_param=0) or `..02ULL` (has_param=1)
 *   - Expr entries have bit 63 = 0, preventing cross-domain aliasing on forged `.olean`s.
 * Returns `0ULL` ok, `LK_LEVEL_STRUCT_OOM (2ULL)`, `LK_LEVEL_STRUCT_MVAR (4ULL)`,
 * `LK_LEVEL_STRUCT_BAD (6ULL)`, or borrowed undef `Level.param` `Name` when `lparams != 0ULL`. */
u64 lk_level_check_with_vis(
    LkRuntime *rt, BiPool *pool, LkHashMap *vis, u64 l, u64 lparams) {
  if ((u64)rt == 0ULL || (u64)vis == 0ULL) {
    return LK_LEVEL_STRUCT_OOM;
  }
  if (l == LK_LEVEL_ZERO) {
    return 0ULL;
  }
  if (l == 0ULL || (l & LK_SCALAR_MASK) != 0ULL) {
    return LK_LEVEL_STRUCT_BAD;
  }
  u64 c0 = lk_hmap_get_or(vis, l, 0ULL);
  if (c0 != 0ULL) {
    return ((c0 >> 62ULL) == 2ULL) ? 0ULL : LK_LEVEL_STRUCT_BAD;
  }
  u64 cap = 16ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    return LK_LEVEL_STRUCT_OOM;
  }
  u64 *stk = (u64 *)sraw;
  stk[0ULL] = l;
  stk[1ULL] = 0ULL;
  u64 top = 1ULL;
  u64 res = 0ULL;
  while (top > 0ULL && res == 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 post = stk[(top << 1ULL) + 1ULL];
    if (post == 0ULL) {
      if (cur == LK_LEVEL_ZERO) {
        continue;
      }
      if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL) {
        res = LK_LEVEL_STRUCT_BAD;
        break;
      }
      u64 cv = lk_hmap_get_or(vis, cur, 0ULL);
      if (cv != 0ULL) {
        if ((cv >> 62ULL) != 2ULL) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        continue;
      }
      u64 hdr = *(u64 *)cur;
      u64 cs_sz = (hdr >> 32ULL) & 0xFFFFULL;
      u32 nobjs = (u32)((hdr >> 48ULL) & 255ULL);
      u32 tag = (u32)(hdr >> 56ULL);
      if (tag == LK_LEVEL_TAG_MVAR) {
        res = LK_LEVEL_STRUCT_MVAR;
        break;
      }
      if (tag == LK_LEVEL_TAG_PARAM) {
        if (nobjs != 1u || cs_sz < 24ULL) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        u64 ld = lk_expr_data(cur);
        if (((ld >> 32ULL) & 1ULL) != 0ULL) {
          res = LK_LEVEL_STRUCT_MVAR;
          break;
        }
        if (((ld >> 33ULL) & 1ULL) == 0ULL) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        u64 nm = lk_ctor_get(cur, 0u);
        if (nm == 0ULL || nm == LK_LEVEL_STRUCT_OOM ||
            nm == LK_LEVEL_STRUCT_MVAR || nm == LK_LEVEL_STRUCT_BAD) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        if (lparams != 0ULL) {
          u64 p = lparams;
          u64 slow = lparams;
          u64 step = 0ULL;
          u32 found = 0u;
          while ((p & LK_SCALAR_MASK) == 0ULL) {
            if (p == 0ULL) {
              res = LK_LEVEL_STRUCT_BAD;
              break;
            }
            u64 phdr = *(u64 *)p;
            u64 pcs = (phdr >> 32ULL) & 0xFFFFULL;
            u32 pno = (u32)((phdr >> 48ULL) & 255ULL);
            u32 ptag = (u32)(phdr >> 56ULL);
            if (ptag != LK_LIST_CONS_TAG || pno != 2u || pcs < 24ULL) {
              res = LK_LEVEL_STRUCT_BAD;
              break;
            }
            u64 hp = lk_list_head(p);
            if (hp == 0ULL) {
              res = LK_LEVEL_STRUCT_BAD;
              break;
            }
            if (found == 0u && (hp == nm || lk_name_eq(pool, nm, hp) != 0u)) {
              found = 1u;
            }
            p = lk_list_tail(p);
            step = step + 1ULL;
            if ((step & 1ULL) == 0ULL) {
              slow = lk_list_tail(slow);
            }
            if (p == slow) {
              res = LK_LEVEL_STRUCT_BAD;
              break;
            }
          }
          if (res == 0ULL && p != LK_LIST_NIL) {
            res = LK_LEVEL_STRUCT_BAD;
          }
          if (res != 0ULL) {
            break;
          }
          if (found == 0u) {
            res = nm;
            break;
          }
        }
        if (lk_hmap_insert(&rt->mh, vis, cur, 0x8000000000000002ULL) == 0ULL) {
          res = LK_LEVEL_STRUCT_OOM;
          break;
        }
      } else if (tag == LK_LEVEL_TAG_SUCC || tag == LK_LEVEL_TAG_MAX ||
                 tag == LK_LEVEL_TAG_IMAX) {
        u32 want_o = (tag == LK_LEVEL_TAG_SUCC) ? 1u : 2u;
        u64 min_sz = (tag == LK_LEVEL_TAG_SUCC) ? 24ULL : 32ULL;
        if (nobjs != want_o || cs_sz < min_sz) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        if (lk_hmap_insert(&rt->mh, vis, cur, 0xC000000000000000ULL) == 0ULL) {
          res = LK_LEVEL_STRUCT_OOM;
          break;
        }
        if (top + 3ULL > cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            res = LK_LEVEL_STRUCT_OOM;
            break;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 4ULL);
          if (np == 0ULL) {
            res = LK_LEVEL_STRUCT_OOM;
            break;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top << 1ULL] = cur;
        stk[(top << 1ULL) + 1ULL] = 1ULL;
        top = top + 1ULL;
        if (want_o == 2u) {
          stk[top << 1ULL] = lk_ctor_get(cur, 1u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        }
        stk[top << 1ULL] = lk_ctor_get(cur, 0u);
        stk[(top << 1ULL) + 1ULL] = 0ULL;
        top = top + 1ULL;
      } else {
        res = LK_LEVEL_STRUCT_BAD;
        break;
      }
    } else {
      u32 tag = lk_obj_tag(cur);
      u64 ld = lk_expr_data(cur);
      if (((ld >> 32ULL) & 1ULL) != 0ULL) {
        res = LK_LEVEL_STRUCT_MVAR;
        break;
      }
      u32 exp_hp = 0u;
      u64 ch0 = lk_ctor_get(cur, 0u);
      if (ch0 != LK_LEVEL_ZERO) {
        u64 v0 = lk_hmap_get_or(vis, ch0, 0ULL);
        if ((v0 >> 62ULL) != 2ULL) {
          res = LK_LEVEL_STRUCT_BAD;
          break;
        }
        if ((v0 & 3ULL) == 2ULL) {
          exp_hp = 1u;
        }
      }
      if (tag == LK_LEVEL_TAG_MAX || tag == LK_LEVEL_TAG_IMAX) {
        u64 ch1 = lk_ctor_get(cur, 1u);
        if (ch1 != LK_LEVEL_ZERO) {
          u64 v1 = lk_hmap_get_or(vis, ch1, 0ULL);
          if ((v1 >> 62ULL) != 2ULL) {
            res = LK_LEVEL_STRUCT_BAD;
            break;
          }
          if ((v1 & 3ULL) == 2ULL) {
            exp_hp = 1u;
          }
        }
      }
      if ((u32)((ld >> 33ULL) & 1ULL) != exp_hp) {
        res = LK_LEVEL_STRUCT_BAD;
        break;
      }
      u64 bval = (exp_hp != 0u) ? 0x8000000000000002ULL : 0x8000000000000001ULL;
      if (lk_hmap_insert(&rt->mh, vis, cur, bval) == 0ULL) {
        res = LK_LEVEL_STRUCT_OOM;
        break;
      }
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return res;
}

/* TCB-P0-2: standalone O(DAG) cache-distrusting structural `Level` & `lparams` validator. */
u64 lk_level_check_structural(LkRuntime *rt, BiPool *pool, u64 l, u64 lparams) {
  if (l == LK_LEVEL_ZERO) {
    return 0ULL;
  }
  if ((u64)rt == 0ULL) {
    return LK_LEVEL_STRUCT_OOM;
  }
  if (l == 0ULL || (l & LK_SCALAR_MASK) != 0ULL) {
    return LK_LEVEL_STRUCT_BAD;
  }
  u64 mraw = c0_mheap_malloc(&rt->mh, 32ULL);
  if (mraw == 0ULL) {
    return LK_LEVEL_STRUCT_OOM;
  }
  LkHashMap *vis = (LkHashMap *)mraw;
  lk_hmap_init(vis);
  u64 res = lk_level_check_with_vis(rt, pool, vis, l, lparams);
  lk_hmap_destroy(&rt->mh, vis);
  c0_mheap_free(&rt->mh, mraw);
  return res;
}

/* TCB-P0-2: O(DAG) post-order structural `Expr` + `Level` ingress validator.
 * Distrusts cached `Expr.Data` and `Level.Data`, rejects `FVar`, `ExprMVar`, `LevelMVar`,
 * cycles, invalid tags/sizes, and ANY cached `Expr.Data`/`Level.Data` bitflag or
 * `looseBVarRange` forgery on every reachable node.
 * Returns `0u` ok, `4u` MVAR, `5u` FVAR, `13u` forged/invalid, `15u` OOM. */
u32 lk_expr_check_structural(LkRuntime *rt, u64 e) {
  if ((u64)rt == 0ULL) {
    return 15u;
  }
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return 13u;
  }
  u64 hdr0 = *(u64 *)e;
  u32 tag0 = (u32)(hdr0 >> 56ULL);
  if (tag0 == LK_EXPR_MVAR) {
    return 4u;
  }
  if (tag0 > LK_EXPR_PROJ) {
    return 13u;
  }
  u64 cs0 = (hdr0 >> 32ULL) & 0xFFFFULL;
  u32 no0 = (u32)((hdr0 >> 48ULL) & 255ULL);
  if (cs0 >= 16ULL + (((u64)no0) << 3ULL)) {
    if (lk_expr_has_mvar(e) != 0u) {
      return 4u;
    }
    if (tag0 == LK_EXPR_FVAR || lk_expr_has_fvar(e) != 0u) {
      return 5u;
    }
  } else if (tag0 == LK_EXPR_FVAR) {
    return 5u;
  } else {
    return 13u;
  }
  u64 mraw = c0_mheap_malloc(&rt->mh, 32ULL);
  if (mraw == 0ULL) {
    return 15u;
  }
  LkHashMap *vis = (LkHashMap *)mraw;
  lk_hmap_init(vis);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    c0_mheap_free(&rt->mh, mraw);
    return 15u;
  }
  u64 *stk = (u64 *)sraw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 top = 1ULL;
  u32 err = 0u;
  while (top > 0ULL && err == 0u) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 post = stk[(top << 1ULL) + 1ULL];
    if (post == 0ULL) {
      if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL) {
        err = 13u;
        break;
      }
      u64 cv = lk_hmap_get_or(vis, cur, 0ULL);
      if (cv != 0ULL) {
        if ((cv >> 62ULL) != 0ULL) {
          err = 13u;
          break;
        }
        continue;
      }
      u64 hdr = *(u64 *)cur;
      u64 cs_sz = (hdr >> 32ULL) & 0xFFFFULL;
      u32 nobjs = (u32)((hdr >> 48ULL) & 255ULL);
      u32 tag = (u32)(hdr >> 56ULL);
      if (tag == LK_EXPR_MVAR) {
        err = 4u;
        break;
      }
      if (tag == LK_EXPR_FVAR) {
        err = 5u;
        break;
      }
      if (tag == LK_EXPR_BVAR) {
        if (nobjs != 1u || cs_sz < 24ULL) {
          err = 13u;
          break;
        }
        u64 idx = lk_ctor_get(cur, 0u);
        if ((idx & LK_SCALAR_MASK) == 0ULL) {
          err = 13u;
          break;
        }
        u64 iv = idx >> 1ULL;
        if (iv >= LK_EXPR_MAX_BVR) {
          err = 13u;
          break;
        }
        u64 exp_bvr = iv + 1ULL;
        u64 d = lk_expr_data(cur);
        if (((d >> 40ULL) & 15ULL) != 0ULL || (d >> 44ULL) != exp_bvr) {
          err = 13u;
          break;
        }
        if (lk_hmap_insert(&rt->mh, vis, cur, 1ULL | (exp_bvr << 5ULL)) == 0ULL) {
          err = 15u;
          break;
        }
      } else if (tag == LK_EXPR_LIT) {
        if (nobjs != 1u || cs_sz < 24ULL) { err = 13u; break; }
        u64 lit = lk_ctor_get(cur, 0u);
        if (lit == 0ULL || (lit & LK_SCALAR_MASK) != 0ULL) { err = 13u; break; }
        u64 lhdr = *(u64 *)lit;
        u64 lcs = (lhdr >> 32ULL) & 0xFFFFULL;
        u32 lno = (u32)((lhdr >> 48ULL) & 255ULL);
        u32 ltag = (u32)(lhdr >> 56ULL);
        if (ltag > 1u || lno != 1u || lcs < 16ULL) { err = 13u; break; }
        u64 lval = lk_ctor_get(lit, 0u);
        if (ltag == 0u) {
          if ((lval & LK_SCALAR_MASK) == 0ULL) {
            if (lval == 0ULL) { err = 13u; break; }
            u64 mhdr = *(u64 *)lval;
            if ((u32)(mhdr >> 56ULL) != LK_TAG_MPZ || ((mhdr >> 48ULL) & 255ULL) != 0ULL) {
              err = 13u; break;
            }
            LkMpz *zm = (LkMpz *)lval;
            if (zm->mp_size <= 0 || zm->mp_size > 0x0FFFFFFF ||
                zm->mp_alloc < zm->mp_size || (u64)zm->mp_d == 0ULL ||
                zm->mp_d[(u64)(u32)zm->mp_size - 1ULL] == 0ULL ||
                (zm->mp_size == 1 && zm->mp_d[0ULL] <= LK_MAX_SMALL_NAT)) {
              err = 13u; break;
            }
          }
        } else {
          if (lval == 0ULL || (lval & LK_SCALAR_MASK) != 0ULL) { err = 13u; break; }
          u64 shdr = *(u64 *)lval;
          if ((u32)(shdr >> 56ULL) != LK_TAG_STRING || ((shdr >> 48ULL) & 255ULL) != 0ULL) {
            err = 13u; break;
          }
          LkString *ss = (LkString *)lval;
          if (ss->m_size == 0ULL || ss->m_size > ss->m_capacity ||
              ss->m_capacity > 0x10000000ULL || ss->m_length >= ss->m_size ||
              *(u8 *)(lval + 32ULL + ss->m_size - 1ULL) != (u8)0u) {
            err = 13u; break;
          }
        }
        u64 d = lk_expr_data(cur);
        if (((d >> 40ULL) & 15ULL) != 0ULL || (d >> 44ULL) != 0ULL) { err = 13u; break; }
        if (lk_hmap_insert(&rt->mh, vis, cur, 1ULL) == 0ULL) { err = 15u; break; }
      } else if (tag == LK_EXPR_SORT) {
        if (nobjs != 1u || cs_sz < 24ULL) {
          err = 13u;
          break;
        }
        u64 u = lk_ctor_get(cur, 0u);
        u64 lr = lk_level_check_with_vis(rt, (BiPool *)0ULL, vis, u, 0ULL);
        if (lr != 0ULL) {
          err = (lr == LK_LEVEL_STRUCT_OOM) ? 15u
            : ((lr == LK_LEVEL_STRUCT_MVAR) ? 4u : 13u);
          break;
        }
        u64 exp_fl = 0ULL;
        if (u != LK_LEVEL_ZERO) {
          u64 lv = lk_hmap_get_or(vis, u, 0ULL);
          if ((lv & 3ULL) == 2ULL) {
            exp_fl = (u64)LK_EXPR_FLAG_LEVEL_PARAM;
          }
        }
        u64 d = lk_expr_data(cur);
        if (((d >> 40ULL) & 15ULL) != exp_fl || (d >> 44ULL) != 0ULL) {
          err = 13u;
          break;
        }
        if (lk_hmap_insert(&rt->mh, vis, cur, 1ULL | (exp_fl << 1ULL)) == 0ULL) {
          err = 15u;
          break;
        }
      } else if (tag == LK_EXPR_CONST) {
        if (nobjs != 2u || cs_sz < 32ULL) { err = 13u; break; }
        if (lk_ctor_get(cur, 0u) == 0ULL) { err = 13u; break; }
        u64 us = lk_ctor_get(cur, 1u);
        u64 slow = us;
        u64 step = 0ULL;
        u64 exp_fl = 0ULL;
        while ((us & LK_SCALAR_MASK) == 0ULL) {
          if (us == 0ULL) { err = 13u; break; }
          u64 uhdr = *(u64 *)us;
          u64 ucs = (uhdr >> 32ULL) & 0xFFFFULL;
          u32 uno = (u32)((uhdr >> 48ULL) & 255ULL);
          u32 utag = (u32)(uhdr >> 56ULL);
          if (utag != LK_LIST_CONS_TAG || uno != 2u || ucs < 24ULL) { err = 13u; break; }
          u64 u = lk_ctor_get(us, 0u);
          u64 lr = lk_level_check_with_vis(rt, (BiPool *)0ULL, vis, u, 0ULL);
          if (lr != 0ULL) {
            err = (lr == LK_LEVEL_STRUCT_OOM) ? 15u
              : ((lr == LK_LEVEL_STRUCT_MVAR) ? 4u : 13u);
            break;
          }
          if (u != LK_LEVEL_ZERO) {
            u64 lv = lk_hmap_get_or(vis, u, 0ULL);
            if ((lv & 3ULL) == 2ULL) {
              exp_fl = (u64)LK_EXPR_FLAG_LEVEL_PARAM;
            }
          }
          us = lk_ctor_get(us, 1u);
          step = step + 1ULL;
          if ((step & 1ULL) == 0ULL) { slow = lk_ctor_get(slow, 1u); }
          if (us == slow) { err = 13u; break; }
        }
        if (err != 0u) { break; }
        if (us != LK_LIST_NIL) { err = 13u; break; }
        u64 d = lk_expr_data(cur);
        if (((d >> 40ULL) & 15ULL) != exp_fl || (d >> 44ULL) != 0ULL) { err = 13u; break; }
        if (lk_hmap_insert(&rt->mh, vis, cur, 1ULL | (exp_fl << 1ULL)) == 0ULL) {
          err = 15u; break;
        }
      } else if (tag == LK_EXPR_APP || tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE ||
                 tag == LK_EXPR_LETE || tag == LK_EXPR_MDATA || tag == LK_EXPR_PROJ) {
        u32 want_o = 2u;
        u64 min_sz = 32ULL;
        if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
          want_o = 3u;
          min_sz = 41ULL;
        } else if (tag == LK_EXPR_PROJ) {
          want_o = 3u;
          min_sz = 40ULL;
        } else if (tag == LK_EXPR_LETE) {
          want_o = 4u;
          min_sz = 49ULL;
        }
        if (nobjs != want_o || cs_sz < min_sz) { err = 13u; break; }
        if ((tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE || tag == LK_EXPR_LETE) &&
            lk_ctor_get(cur, 0u) == 0ULL) { err = 13u; break; }
        if (tag == LK_EXPR_PROJ) {
          if (lk_ctor_get(cur, 0u) == 0ULL) { err = 13u; break; }
          u64 pidx = lk_ctor_get(cur, 1u);
          if ((pidx & LK_SCALAR_MASK) == 0ULL) {
            if (pidx == 0ULL) { err = 13u; break; }
            u64 phdr = *(u64 *)pidx;
            if ((u32)(phdr >> 56ULL) != LK_TAG_MPZ || ((phdr >> 48ULL) & 255ULL) != 0ULL) {
              err = 13u; break;
            }
            LkMpz *zp = (LkMpz *)pidx;
            if (zp->mp_size <= 0 || zp->mp_size > 0x0FFFFFFF ||
                zp->mp_alloc < zp->mp_size || (u64)zp->mp_d == 0ULL ||
                zp->mp_d[(u64)(u32)zp->mp_size - 1ULL] == 0ULL ||
                (zp->mp_size == 1 && zp->mp_d[0ULL] <= LK_MAX_SMALL_NAT)) {
              err = 13u; break;
            }
          }
        }
        if (lk_hmap_insert(&rt->mh, vis, cur, 0x4000000000000000ULL) == 0ULL) {
          err = 15u;
          break;
        }
        if (top + 4ULL > cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            err = 15u;
            break;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 4ULL);
          if (np == 0ULL) {
            err = 15u;
            break;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top << 1ULL] = cur;
        stk[(top << 1ULL) + 1ULL] = 1ULL;
        top = top + 1ULL;
        if (tag == LK_EXPR_APP) {
          stk[top << 1ULL] = lk_ctor_get(cur, 1u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
          stk[top << 1ULL] = lk_ctor_get(cur, 0u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
          stk[top << 1ULL] = lk_ctor_get(cur, 2u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
          stk[top << 1ULL] = lk_ctor_get(cur, 1u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        } else if (tag == LK_EXPR_LETE) {
          stk[top << 1ULL] = lk_ctor_get(cur, 3u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
          stk[top << 1ULL] = lk_ctor_get(cur, 2u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
          stk[top << 1ULL] = lk_ctor_get(cur, 1u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        } else if (tag == LK_EXPR_MDATA) {
          stk[top << 1ULL] = lk_ctor_get(cur, 1u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        } else {
          stk[top << 1ULL] = lk_ctor_get(cur, 2u);
          stk[(top << 1ULL) + 1ULL] = 0ULL;
          top = top + 1ULL;
        }
      } else {
        err = 13u;
        break;
      }
    } else {
      u32 tag = lk_obj_tag(cur);
      u64 exp_fl = 0ULL;
      u64 exp_bvr = 0ULL;
      if (tag == LK_EXPR_APP) {
        u64 v0 = lk_hmap_get_or(vis, lk_ctor_get(cur, 0u), 0ULL);
        u64 v1 = lk_hmap_get_or(vis, lk_ctor_get(cur, 1u), 0ULL);
        if (v0 == 0ULL || v1 == 0ULL || (v0 >> 62ULL) != 0ULL || (v1 >> 62ULL) != 0ULL) {
          err = 13u;
          break;
        }
        exp_fl = ((v0 | v1) >> 1ULL) & 15ULL;
        u64 b0 = v0 >> 5ULL;
        u64 b1 = v1 >> 5ULL;
        exp_bvr = (b0 > b1) ? b0 : b1;
      } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
        u64 vt = lk_hmap_get_or(vis, lk_ctor_get(cur, 1u), 0ULL);
        u64 vb = lk_hmap_get_or(vis, lk_ctor_get(cur, 2u), 0ULL);
        if (vt == 0ULL || vb == 0ULL || (vt >> 62ULL) != 0ULL || (vb >> 62ULL) != 0ULL) {
          err = 13u;
          break;
        }
        exp_fl = ((vt | vb) >> 1ULL) & 15ULL;
        u64 tb = vt >> 5ULL;
        u64 bb0 = vb >> 5ULL;
        u64 bb = (bb0 > 0ULL) ? (bb0 - 1ULL) : 0ULL;
        exp_bvr = (tb > bb) ? tb : bb;
      } else if (tag == LK_EXPR_LETE) {
        u64 vt = lk_hmap_get_or(vis, lk_ctor_get(cur, 1u), 0ULL);
        u64 vv = lk_hmap_get_or(vis, lk_ctor_get(cur, 2u), 0ULL);
        u64 vb = lk_hmap_get_or(vis, lk_ctor_get(cur, 3u), 0ULL);
        if (vt == 0ULL || vv == 0ULL || vb == 0ULL ||
            (vt >> 62ULL) != 0ULL || (vv >> 62ULL) != 0ULL || (vb >> 62ULL) != 0ULL) {
          err = 13u;
          break;
        }
        exp_fl = ((vt | vv | vb) >> 1ULL) & 15ULL;
        u64 tb = vt >> 5ULL;
        u64 vbv = vv >> 5ULL;
        u64 bb0 = vb >> 5ULL;
        u64 bb = (bb0 > 0ULL) ? (bb0 - 1ULL) : 0ULL;
        u64 m1 = (tb > vbv) ? tb : vbv;
        exp_bvr = (m1 > bb) ? m1 : bb;
      } else {
        u32 idx_c = (tag == LK_EXPR_MDATA) ? 1u : 2u;
        u64 vi = lk_hmap_get_or(vis, lk_ctor_get(cur, idx_c), 0ULL);
        if (vi == 0ULL || (vi >> 62ULL) != 0ULL) {
          err = 13u;
          break;
        }
        exp_fl = (vi >> 1ULL) & 15ULL;
        exp_bvr = vi >> 5ULL;
      }
      u64 d = lk_expr_data(cur);
      if (((d >> 40ULL) & 15ULL) != exp_fl || (d >> 44ULL) != exp_bvr) {
        err = 13u;
        break;
      }
      if (lk_hmap_insert(&rt->mh, vis, cur, 1ULL | (exp_fl << 1ULL) | (exp_bvr << 5ULL)) == 0ULL) {
        err = 15u;
        break;
      }
    }
  }
  lk_hmap_destroy(&rt->mh, vis);
  c0_mheap_free(&rt->mh, mraw);
  c0_mheap_free(&rt->mh, (u64)stk);
  return err;
}
"

/-- Core certified `Environment` C0 functions (`23` functions, pinned by `Env/Cert` &
`TypeChecker/EngineWpState2`). -/
@[expose] def lkEnv_fns : List Fn :=
  lkEnvCore_fns

/-- Runtime- & pool-threaded `Environment` lookup & `TCB-P0-2` structural ingress validation
helpers (`lk_env_find_rt`, `lk_env_contains_rt`, `lk_level_check_with_vis`,
`lk_level_check_structural`, `lk_expr_check_structural`, `5` functions). -/
@[expose] def lkEnvRt_fns : List Fn :=
  lkEnvRtSrc_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkUpstreamEnvMod` + `lkEnv_fns` +
`lkEnvRt_fns`. -/
@[expose] def lkEnvMod : LeanQbe.T.Module :=
  { fns := lkUpstreamEnvMod.fns ++ lkEnv_fns ++ lkEnvRt_fns, externs := [], exits := [] }

end

#guard lkEnv_fns.length == 23
#guard lkEnvRt_fns.length == 5
#guard (lkEnvMod.fns.map Fn.name).eraseDups.length == lkEnvMod.fns.length
#guard lkEnvMod.checkAcyclicTrie == true
#guard lkEnv_fns.all (fun f => f.as.length <= 5)
#guard lkEnvRt_fns.all (fun f => f.as.length <= 5)

public section

theorem lkEnvMod_checkAcyclic : lkEnvMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkEnvRt_fns_wf : ∀ f ∈ lkEnvRt_fns, f.Wf := by
  intro f hf
  simp only [lkEnvRt_fns, lkEnvRtSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact lk_env_find_rt_wf
  · exact lk_env_contains_rt_wf
  · exact lk_level_check_with_vis_wf
  · exact lk_level_check_structural_wf
  · exact lk_expr_check_structural_wf

theorem lkEnv_fns_wf : ∀ f ∈ lkEnv_fns, f.Wf := by
  intro f hf
  simp only [lkEnv_fns, lkEnvCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_env_init_wf
  · exact lk_env_attach_upstream_wf
  · exact lk_env_detach_upstream_wf
  · exact lk_env_len_wf
  · exact lk_env_mark_quot_init_wf
  · exact lk_env_is_quot_init_wf
  · exact lk_env_trust_level_wf
  · exact lk_env_destroy_wf
  · exact lk_env_rehash_wf
  · exact lk_env_find_raw_wf
  · exact lk_env_find_wf
  · exact lk_env_contains_wf
  · exact lk_env_find_kind_wf
  · exact lk_env_find_defn_wf
  · exact lk_env_find_delta_wf
  · exact lk_env_find_ctor_wf
  · exact lk_env_find_induct_wf
  · exact lk_env_find_rec_wf
  · exact lk_env_insert_slot_wf
  · exact lk_env_insert_core_wf
  · exact lk_env_add_const_wf
  · exact lk_env_set_const_wf
  · exact lk_env_erase_wf

end

end LeanQbe.T.Examples.LeanKernel.Env.Environment
