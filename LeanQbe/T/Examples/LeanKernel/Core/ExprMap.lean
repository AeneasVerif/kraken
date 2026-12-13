/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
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
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq

/-!
# Structural RC-Owned `LkExprMap` & Symmetric `LkExprPairSet` (`Examples/LeanKernel/Core/ExprMap`)

Upstream-faithful `P0-5` containers backing `type_checker::state` (`m_infer_type[2]`,
`m_whnf_core`, `m_whnf`, `m_unfold`, `m_success`, `m_failure` in `src/kernel/expr_maps.h` &
`src/kernel/type_checker.{h,cpp}`):
- **`LkExprMap`** (`expr_map<expr>`): open-addressed structural hash map keyed by cached
  `lk_expr_hash(key)` + `lk_expr_eqv(rt, pool, k1, k2)`, `lk_inc`/`lk_dec`ing **BOTH `key` and
  `val`** (zero pointer-identity misses, zero ABA when `C0MultiHeap` reclaims temporaries).
- **`LkExprPairSet`** (`expr_pair_set`): symmetric structural pair set canonicalizing
  `lk_expr_hash(t) <= lk_expr_hash(s)` on insert and checking both `(t, s)` and `(s, t)` on hash
  ties (exact match to `type_checker::{succeeded_before,cache_success,failed_before,cache_failure}`
  at `type_checker.cpp:916-952`), `lk_inc`/`lk_dec`ing **BOTH `a` and `b`**.
- `0` externs, `0` exits, `0` stackalloc, acyclic, `<= 5` args, UBSan-clean C99 + C++0 RAII header
  `lk_expr_map_cpp.hpp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ExprMap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq

public section

c0_header! "lk_expr_map.h" "
#ifndef LK_EXPR_MAP_H
#define LK_EXPR_MAP_H

#define LK_EMAP_EMPTY 0u
#define LK_EMAP_USED  1u
#define LK_EMAP_OOM   2ULL

typedef struct {
  u64 key;
  u64 val;
  u32 key_hash;
  u32 state;
} LkExprMapEntry;

typedef struct {
  LkExprMapEntry *entries;
  u64             cap;
  u64             len;
} LkExprMap;

typedef struct {
  u64 a;
  u64 b;
  u32 ha;
  u32 hb;
  u64 state;
} LkExprPairEntry;

typedef struct {
  LkExprPairEntry *entries;
  u64              cap;
  u64              len;
} LkExprPairSet;

_Static_assert(sizeof(LkExprMapEntry) == 24, \"LkExprMapEntry size\");
_Static_assert(offsetof(LkExprMapEntry, key) == 0, \"LkExprMapEntry.key\");
_Static_assert(offsetof(LkExprMapEntry, val) == 8, \"LkExprMapEntry.val\");
_Static_assert(offsetof(LkExprMapEntry, key_hash) == 16, \"LkExprMapEntry.key_hash\");
_Static_assert(offsetof(LkExprMapEntry, state) == 20, \"LkExprMapEntry.state\");

_Static_assert(sizeof(LkExprMap) == 24, \"LkExprMap size\");
_Static_assert(offsetof(LkExprMap, entries) == 0, \"LkExprMap.entries\");
_Static_assert(offsetof(LkExprMap, cap) == 8, \"LkExprMap.cap\");
_Static_assert(offsetof(LkExprMap, len) == 16, \"LkExprMap.len\");

_Static_assert(sizeof(LkExprPairEntry) == 32, \"LkExprPairEntry size\");
_Static_assert(offsetof(LkExprPairEntry, a) == 0, \"LkExprPairEntry.a\");
_Static_assert(offsetof(LkExprPairEntry, b) == 8, \"LkExprPairEntry.b\");
_Static_assert(offsetof(LkExprPairEntry, ha) == 16, \"LkExprPairEntry.ha\");
_Static_assert(offsetof(LkExprPairEntry, hb) == 20, \"LkExprPairEntry.hb\");
_Static_assert(offsetof(LkExprPairEntry, state) == 24, \"LkExprPairEntry.state\");

_Static_assert(sizeof(LkExprPairSet) == 24, \"LkExprPairSet size\");
_Static_assert(offsetof(LkExprPairSet, entries) == 0, \"LkExprPairSet.entries\");
_Static_assert(offsetof(LkExprPairSet, cap) == 8, \"LkExprPairSet.cap\");
_Static_assert(offsetof(LkExprPairSet, len) == 16, \"LkExprPairSet.len\");

#endif
"

lk_c0! lkExprMapCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_expr_map.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_hash_u64(u64 x);
extern u64 lk_hash_pair(u64 a, u64 b);
extern u32 lk_expr_hash(u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);

void lk_expr_map_init(LkExprMap *m) {
  m->entries = (LkExprMapEntry *)0ULL;
  m->cap = 0ULL;
  m->len = 0ULL;
}

void lk_expr_map_clear(LkRuntime *rt, LkExprMap *m) {
  LkExprMapEntry *es = m->entries;
  u64 cap = m->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].state == LK_EMAP_USED) {
        (void)lk_dec(rt, es[i].key);
        (void)lk_dec(rt, es[i].val);
        es[i].key = 0ULL;
        es[i].val = 0ULL;
        es[i].key_hash = 0u;
        es[i].state = LK_EMAP_EMPTY;
      }
      i = i + 1ULL;
    }
  }
  m->len = 0ULL;
}

void lk_expr_map_destroy(LkRuntime *rt, LkExprMap *m) {
  lk_expr_map_clear(rt, m);
  u64 p = (u64)m->entries;
  if (p != 0ULL) {
    c0_mheap_free(&rt->mh, p);
  }
  m->entries = (LkExprMapEntry *)0ULL;
  m->cap = 0ULL;
  m->len = 0ULL;
}

u64 lk_expr_map_rehash(LkRuntime *rt, LkExprMap *m, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x04000000ULL || new_cap <= m->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkExprMapEntry *ne = (LkExprMapEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].key = 0ULL;
    ne[i].val = 0ULL;
    ne[i].key_hash = 0u;
    ne[i].state = LK_EMAP_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkExprMapEntry *oe = m->entries;
  u64 old_cap = m->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == LK_EMAP_USED) {
        u32 kh = oe[i].key_hash;
        u64 idx = lk_hash_u64((u64)kh) & mask;
        while (ne[idx].state == LK_EMAP_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].key = oe[i].key;
        ne[idx].val = oe[i].val;
        ne[idx].key_hash = kh;
        ne[idx].state = LK_EMAP_USED;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)oe);
  }
  m->entries = ne;
  m->cap = new_cap;
  return 1ULL;
}

/* Structural lookup in `LkExprMap`: returns borrowed `val` on hit, `0ULL` on miss,
   `LK_EMAP_OOM (2ULL)` if `lk_expr_eqv` encounters OOM. */
u64 lk_expr_map_find(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key) {
  u64 cap = m->cap;
  LkExprMapEntry *es = m->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0ULL;
  }
  u32 kh = lk_expr_hash(key);
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64((u64)kh) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    if (es[idx].state == LK_EMAP_EMPTY) {
      return 0ULL;
    }
    if (es[idx].key_hash == kh) {
      if (es[idx].key == key) {
        return es[idx].val;
      }
      u32 eq = lk_expr_eqv(rt, pool, es[idx].key, key);
      if (eq == LK_RES_OOM) {
        return LK_EMAP_OOM;
      }
      if (eq != 0u) {
        return es[idx].val;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

/* Structural insert into `LkExprMap` (borrows `key` & `val`; `lk_inc`s BOTH on insert, replaces
   and `lk_dec`s old `val` on structural hit): returns `1u` inserted, `0u` updated, `2u` OOM. */
u32 lk_expr_map_insert(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key, u64 val) {
  u64 cap = m->cap;
  if (cap == 0ULL) {
    if (lk_expr_map_rehash(rt, m, 16ULL) == 0ULL) {
      return 2u;
    }
    cap = m->cap;
  } else if ((m->len + 1ULL) * 2ULL > cap) {
    if (lk_expr_map_rehash(rt, m, cap << 1ULL) == 0ULL) {
      return 2u;
    }
    cap = m->cap;
  }
  u32 kh = lk_expr_hash(key);
  u64 mask = cap - 1ULL;
  LkExprMapEntry *es = m->entries;
  u64 idx = lk_hash_u64((u64)kh) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    if (es[idx].state == LK_EMAP_EMPTY) {
      lk_inc(key);
      lk_inc(val);
      es[idx].key = key;
      es[idx].val = val;
      es[idx].key_hash = kh;
      es[idx].state = LK_EMAP_USED;
      m->len = m->len + 1ULL;
      return 1u;
    }
    if (es[idx].key_hash == kh) {
      u32 matched = 0u;
      if (es[idx].key == key) {
        matched = 1u;
      } else {
        u32 eq = lk_expr_eqv(rt, pool, es[idx].key, key);
        if (eq == LK_RES_OOM) {
          return 2u;
        }
        matched = eq;
      }
      if (matched != 0u) {
        lk_inc(val);
        u64 old_v = es[idx].val;
        es[idx].val = val;
        (void)lk_dec(rt, old_v);
        return 0u;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 2u;
}

void lk_expr_pset_init(LkExprPairSet *s) {
  s->entries = (LkExprPairEntry *)0ULL;
  s->cap = 0ULL;
  s->len = 0ULL;
}

void lk_expr_pset_clear(LkRuntime *rt, LkExprPairSet *s) {
  LkExprPairEntry *es = s->entries;
  u64 cap = s->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].state == (u64)LK_EMAP_USED) {
        (void)lk_dec(rt, es[i].a);
        (void)lk_dec(rt, es[i].b);
        es[i].a = 0ULL;
        es[i].b = 0ULL;
        es[i].ha = 0u;
        es[i].hb = 0u;
        es[i].state = (u64)LK_EMAP_EMPTY;
      }
      i = i + 1ULL;
    }
  }
  s->len = 0ULL;
}

void lk_expr_pset_destroy(LkRuntime *rt, LkExprPairSet *s) {
  lk_expr_pset_clear(rt, s);
  u64 p = (u64)s->entries;
  if (p != 0ULL) {
    c0_mheap_free(&rt->mh, p);
  }
  s->entries = (LkExprPairEntry *)0ULL;
  s->cap = 0ULL;
  s->len = 0ULL;
}

u64 lk_expr_pset_rehash(LkRuntime *rt, LkExprPairSet *s, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x04000000ULL || new_cap <= s->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, new_cap * 32ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkExprPairEntry *ne = (LkExprPairEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].a = 0ULL;
    ne[i].b = 0ULL;
    ne[i].ha = 0u;
    ne[i].hb = 0u;
    ne[i].state = (u64)LK_EMAP_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkExprPairEntry *oe = s->entries;
  u64 old_cap = s->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == (u64)LK_EMAP_USED) {
        u32 ha = oe[i].ha;
        u32 hb = oe[i].hb;
        u64 idx = lk_hash_pair((u64)ha, (u64)hb) & mask;
        while (ne[idx].state == (u64)LK_EMAP_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].a = oe[i].a;
        ne[idx].b = oe[i].b;
        ne[idx].ha = ha;
        ne[idx].hb = hb;
        ne[idx].state = (u64)LK_EMAP_USED;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)oe);
  }
  s->entries = ne;
  s->cap = new_cap;
  return 1ULL;
}

/* Ordered structural probe for `(a, b)` inside `LkExprPairSet`: returns `1u` hit, `0u` miss,
   `2u` (`LK_RES_OOM`) on OOM. */
u32 lk_expr_pset_contains_ordered(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 a, u64 b) {
  u64 cap = s->cap;
  LkExprPairEntry *es = s->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u32 ha = lk_expr_hash(a);
  u32 hb = lk_expr_hash(b);
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_pair((u64)ha, (u64)hb) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    if (es[idx].state == (u64)LK_EMAP_EMPTY) {
      return 0u;
    }
    if (es[idx].ha == ha && es[idx].hb == hb) {
      u32 eq_a = (es[idx].a == a) ? 1u : lk_expr_eqv(rt, pool, es[idx].a, a);
      if (eq_a == LK_RES_OOM) {
        return 2u;
      }
      if (eq_a != 0u) {
        u32 eq_b = (es[idx].b == b) ? 1u : lk_expr_eqv(rt, pool, es[idx].b, b);
        if (eq_b == LK_RES_OOM) {
          return 2u;
        }
        if (eq_b != 0u) {
          return 1u;
        }
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

/* Symmetric structural lookup matching upstream `type_checker::{succeeded_before,failed_before}`
   (`type_checker.cpp:916-945`): canonicalizes `hash(t) < hash(u)`, checks both orders on hash tie.
   Returns `1u` hit, `0u` miss, `2u` (`LK_RES_OOM`) on OOM. */
u32 lk_expr_pset_contains(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u) {
  u32 ht = lk_expr_hash(t);
  u32 hu = lk_expr_hash(u);
  if (ht < hu) {
    return lk_expr_pset_contains_ordered(rt, pool, s, t, u);
  }
  if (ht > hu) {
    return lk_expr_pset_contains_ordered(rt, pool, s, u, t);
  }
  u32 r = lk_expr_pset_contains_ordered(rt, pool, s, t, u);
  if (r != 0u) {
    return r;
  }
  return lk_expr_pset_contains_ordered(rt, pool, s, u, t);
}

/* Symmetric structural insert matching upstream `type_checker::{cache_success,cache_failure}`
   (`type_checker.cpp:928-952`): canonicalizes `hash(a) <= hash(b)`, `lk_inc`s BOTH `a` and `b`.
   Returns `1u` newly inserted, `0u` already present, `2u` OOM. */
u32 lk_expr_pset_insert(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u) {
  u32 present = lk_expr_pset_contains(rt, pool, s, t, u);
  if (present != 0u) {
    return (present == 2u) ? 2u : 0u;
  }
  u64 cap = s->cap;
  if (cap == 0ULL) {
    if (lk_expr_pset_rehash(rt, s, 16ULL) == 0ULL) {
      return 2u;
    }
    cap = s->cap;
  } else if ((s->len + 1ULL) * 2ULL > cap) {
    if (lk_expr_pset_rehash(rt, s, cap << 1ULL) == 0ULL) {
      return 2u;
    }
    cap = s->cap;
  }
  u32 ht = lk_expr_hash(t);
  u32 hu = lk_expr_hash(u);
  u64 a = (ht <= hu) ? t : u;
  u64 b = (ht <= hu) ? u : t;
  u32 ha = (ht <= hu) ? ht : hu;
  u32 hb = (ht <= hu) ? hu : ht;
  u64 mask = cap - 1ULL;
  LkExprPairEntry *es = s->entries;
  u64 idx = lk_hash_pair((u64)ha, (u64)hb) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    if (es[idx].state == (u64)LK_EMAP_EMPTY) {
      lk_inc(a);
      lk_inc(b);
      es[idx].a = a;
      es[idx].b = b;
      es[idx].ha = ha;
      es[idx].hb = hb;
      es[idx].state = (u64)LK_EMAP_USED;
      s->len = s->len + 1ULL;
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 2u;
}
"

cpp0_header! "lk_expr_map_cpp.hpp" "
#ifndef LK_EXPR_MAP_CPP_HPP
#define LK_EXPR_MAP_CPP_HPP

#include \"lk_core_cpp.hpp\"
#include \"lk_expr_map.h\"

extern \"C\" {
  void lk_expr_map_init(LkExprMap *m);
  void lk_expr_map_clear(LkRuntime *rt, LkExprMap *m);
  void lk_expr_map_destroy(LkRuntime *rt, LkExprMap *m);
  u64 lk_expr_map_find(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key);
  u32 lk_expr_map_insert(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key, u64 val);
  void lk_expr_pset_init(LkExprPairSet *s);
  void lk_expr_pset_clear(LkRuntime *rt, LkExprPairSet *s);
  void lk_expr_pset_destroy(LkRuntime *rt, LkExprPairSet *s);
  u32 lk_expr_pset_contains(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);
  u32 lk_expr_pset_insert(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);
}

namespace lean {

class expr_map {
private:
  LkRuntime * m_rt;
  BiPool *    m_pool;
  LkExprMap   m_map;
public:
  inline expr_map(LkRuntime * rt, BiPool * pool) : m_rt(rt), m_pool(pool) {
    lk_expr_map_init(&m_map);
  }
  expr_map(const expr_map &) = delete;
  expr_map & operator=(const expr_map &) = delete;
  inline ~expr_map() {
    lk_expr_map_destroy(m_rt, &m_map);
  }
  inline u64 size(void) const { return m_map.len; }
  inline u64 find_raw(u64 key) { return lk_expr_map_find(m_rt, m_pool, &m_map, key); }
  inline u32 insert_raw(u64 key, u64 val) {
    return lk_expr_map_insert(m_rt, m_pool, &m_map, key, val);
  }
  inline void clear(void) { lk_expr_map_clear(m_rt, &m_map); }
};

class expr_pair_set {
private:
  LkRuntime *   m_rt;
  BiPool *      m_pool;
  LkExprPairSet m_set;
public:
  inline expr_pair_set(LkRuntime * rt, BiPool * pool) : m_rt(rt), m_pool(pool) {
    lk_expr_pset_init(&m_set);
  }
  expr_pair_set(const expr_pair_set &) = delete;
  expr_pair_set & operator=(const expr_pair_set &) = delete;
  inline ~expr_pair_set() {
    lk_expr_pset_destroy(m_rt, &m_set);
  }
  inline u64 size(void) const { return m_set.len; }
  inline u32 contains_raw(u64 t, u64 u) {
    return lk_expr_pset_contains(m_rt, m_pool, &m_set, t, u);
  }
  inline u32 insert_raw(u64 t, u64 u) {
    return lk_expr_pset_insert(m_rt, m_pool, &m_set, t, u);
  }
  inline void clear(void) { lk_expr_pset_clear(m_rt, &m_set); }
};

} // namespace lean

#endif
"

/-- All RC-owned structural `LkExprMap` & symmetric `LkExprPairSet` C0 functions (`13` fns). -/
@[expose] def lkExprMap_fns : List Fn :=
  lkExprMapCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprEqMod` + `lkExprMap_fns`. -/
@[expose] def lkExprMapMod : LeanQbe.T.Module :=
  { fns := lkExprEqMod.fns ++ lkExprMap_fns, externs := [], exits := [] }

end

#guard lkExprMap_fns.length == 13
#guard (lkExprMapMod.fns.map Fn.name).eraseDups.length == lkExprMapMod.fns.length
#guard lkExprMapMod.checkAcyclic == true
#guard lkExprMap_fns.all (fun f => f.as.length <= 5)

public section

theorem lkExprMapMod_checkAcyclic : lkExprMapMod.checkAcyclic = true := by t_kernel_rfl

theorem lkExprMap_fns_wf : ∀ f ∈ lkExprMap_fns, f.Wf := by
  intro f hf
  simp only [lkExprMap_fns, lkExprMapCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_map_init_wf
  · exact lk_expr_map_clear_wf
  · exact lk_expr_map_destroy_wf
  · exact lk_expr_map_rehash_wf
  · exact lk_expr_map_find_wf
  · exact lk_expr_map_insert_wf
  · exact lk_expr_pset_init_wf
  · exact lk_expr_pset_clear_wf
  · exact lk_expr_pset_destroy_wf
  · exact lk_expr_pset_rehash_wf
  · exact lk_expr_pset_contains_ordered_wf
  · exact lk_expr_pset_contains_wf
  · exact lk_expr_pset_insert_wf

end

end LeanQbe.T.Examples.LeanKernel.Core.ExprMap
