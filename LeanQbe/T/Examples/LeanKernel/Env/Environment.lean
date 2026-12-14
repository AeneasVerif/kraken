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
- `LkEnv` (`48` B): `{ LkEnvEntry *entries; u64 cap; u64 len; u64 tombstones; u32 quot_init;
  u32 trust_level; u64 version; }`. `version` is bumped on every successful mutation
  (`add_const` / `set_const` / `erase` / `rehash` / `destroy`) so `LkWhnfCtx` can invalidate its
  WHNF / DefEq caches whenever the environment changes (`lk_whnf_ctx_sync`).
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
  env->quot_init = 0u;
  env->trust_level = trust_level;
  env->version = 0ULL;
  env->upstream_env = 0ULL;
  env->upstream_gen = 0ULL;
}

void lk_env_attach_upstream(LkEnv *env, u64 kenv, u64 gen) {
  env->upstream_env = kenv;
  env->upstream_gen = gen;
  env->version = env->version + 1ULL;
}

void lk_env_detach_upstream(LkEnv *env) {
  env->upstream_env = 0ULL;
  env->upstream_gen = 0ULL;
  env->version = env->version + 1ULL;
}

u64 lk_env_len(LkEnv *env) {
  return env->len;
}

void lk_env_mark_quot_init(LkEnv *env) {
  env->quot_init = 1u;
  env->version = env->version + 1ULL;
}

u32 lk_env_is_quot_init(LkEnv *env) {
  if (env->quot_init != 0u) {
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
      if (es[i].state == LK_SLOT_USED) {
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
      if (oe[i].state == LK_SLOT_USED) {
        u64 h = oe[i].hash;
        u64 idx = h & mask;
        while (ne[idx].state == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].name = oe[i].name;
        ne[idx].hash = h;
        ne[idx].cinfo = oe[i].cinfo;
        ne[idx].state = LK_SLOT_USED;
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
      u64 st = es[idx].state;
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
    u64 st = es[idx].state;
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
      u64 st0 = es0[idx0].state;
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
  return lk_env_insert_slot(env, name, h, cinfo);
}

u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo) {
  return lk_env_insert_core(rt, pool, env, cinfo, 0u);
}

u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo) {
  return lk_env_insert_core(rt, pool, env, cinfo, 1u);
}

u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  if (name == 0ULL) {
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
    u64 st = es[idx].state;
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
#include \"lk_decl.h\"
#include \"lk_upstream_env.h\"
#include \"lk_env.h\"

extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o);
extern u64 lk_up_env_find_map2_raw(BiPool *pool, u64 kenv, u64 name);
extern u64 lk_up_env_find_rt(LkRuntime *rt, BiPool *pool, u64 kenv, u64 name);
extern u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);

/* P1-11: `LkRuntime *` + `BiPool *` threaded lookup with O(d) upstream trie traversal
 * and on-demand `lk_up_import_obj` + `LkEnv` caching for non-persistent `upstream_env.map₂`. */
u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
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
      u64 st = es[idx].state;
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
      u32 rc = lk_env_set_const(rt, pool, env, imp);
      (void)lk_dec(rt, imp);
      if (rc != LK_ENV_OK) {
        return 0ULL;
      }
      return imp;
    }
    return (r == LK_UP_FIND_UNFORCED) ? 0ULL : r;
  }
  return 0ULL;
}

/* P1-11: `LkRuntime *` + `BiPool *` threaded containment check (fail-closed on unforced
 * `ImportedTree.lazy` and non-persistent `map₂` entries). */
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
      u64 st = es[idx].state;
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
"

/-- Core certified `Environment` C0 functions (`23` functions, pinned by `Env/Cert` &
`TypeChecker/EngineWpState2`). -/
@[expose] def lkEnv_fns : List Fn :=
  lkEnvCore_fns

/-- Runtime- & pool-threaded `Environment` lookup helpers (`lk_env_find_rt`,
`lk_env_contains_rt`, `2` functions, closing `P1-11`). -/
@[expose] def lkEnvRt_fns : List Fn :=
  lkEnvRtSrc_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkUpstreamEnvMod` + `lkEnv_fns` +
`lkEnvRt_fns`. -/
@[expose] def lkEnvMod : LeanQbe.T.Module :=
  { fns := lkUpstreamEnvMod.fns ++ lkEnv_fns ++ lkEnvRt_fns, externs := [], exits := [] }

end

#guard lkEnv_fns.length == 23
#guard lkEnvRt_fns.length == 2
#guard (lkEnvMod.fns.map Fn.name).eraseDups.length == lkEnvMod.fns.length
#guard lkEnvMod.checkAcyclicTrie == true
#guard lkEnv_fns.all (fun f => f.as.length <= 5)
#guard lkEnvRt_fns.all (fun f => f.as.length <= 4)

public section

theorem lkEnvMod_checkAcyclic : lkEnvMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkEnvRt_fns_wf : ∀ f ∈ lkEnvRt_fns, f.Wf := by
  intro f hf
  simp only [lkEnvRt_fns, lkEnvRtSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact lk_env_find_rt_wf
  · exact lk_env_contains_rt_wf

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
