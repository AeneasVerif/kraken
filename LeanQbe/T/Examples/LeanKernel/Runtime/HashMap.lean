/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# Open-Addressed Kernel Hash Maps & Caches (`Examples/LeanKernel/Runtime/HashMap`)

Open-addressed hash/cache containers over `C0MultiHeap` / `LkRuntime` (`0` externs, `0` exits,
`0` stackalloc, acyclic, `<= 4` args, UBSan-clean C99):
- `LkHashMap` (`u64 -> u64`) with linear probing, tombstones, load-factor rehashing, and RC-aware
  `lk_obj_hmap_insert` / `lk_obj_hmap_erase` / `lk_obj_hmap_destroy` value helpers.
- `LkPtrPairSet` (`(u64, u64)` set, 24 B ABI-compatible for `Core`/`Env`) with 50% load factor
  and capacity-preserving `lk_pset_clear`.
- `LkObjPtrPairSet` (`408` B = 24 B header + inline `m_initial[16]` buffer matching upstream
  `ptr_pair_set.h:21-24`, zero heap allocation for `<= 8` pairs at 50% load factor) with
  **RC-owned**, symmetric-canonicalized `lk_obj_pset_{init,rehash,contains,contains_sym,clear,
  destroy,insert_sym}` (`lk_inc`/`lk_dec` on both `a` and `b`) for ABA-safe `TypeChecker` /
  `WhnfCore` caches.
- `LkReplaceCache16` (`256` B, 16-slot direct-mapped offset-less legacy prototype, 0 callers in
  `Core/`/`Env/`/`TypeChecker/`; superseded by `Core/Replace.lean:LkReplaceCache` matching Lean 4
  `src/kernel/replace_fn.h`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.HashMap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

c0_header! "lk_hash_map.h" "
#ifndef LK_HASH_MAP_H
#define LK_HASH_MAP_H

#define LK_SLOT_EMPTY 0ULL
#define LK_SLOT_USED  1ULL
#define LK_SLOT_TOMB  2ULL

typedef struct {
  u64 key;
  u64 val;
  u64 state;
} LkHashEntry;

typedef struct {
  LkHashEntry *entries;
  u64          cap;
  u64          len;
  u64          tombstones;
} LkHashMap;

typedef struct {
  u64 a;
  u64 b;
  u64 state;
} LkPtrPairEntry;

typedef struct {
  LkPtrPairEntry *entries;
  u64             cap;
  u64             len;
} LkPtrPairSet;

typedef struct {
  LkPtrPairEntry *entries;
  u64             cap;
  u64             len;
  LkPtrPairEntry  m_initial[16];
} LkObjPtrPairSet;

typedef struct {
  u64 keys[16];
  u64 vals[16];
} LkReplaceCache16;

_Static_assert(sizeof(LkHashEntry) == 24, \"LkHashEntry size\");
_Static_assert(offsetof(LkHashEntry, key) == 0, \"LkHashEntry.key\");
_Static_assert(offsetof(LkHashEntry, val) == 8, \"LkHashEntry.val\");
_Static_assert(offsetof(LkHashEntry, state) == 16, \"LkHashEntry.state\");

_Static_assert(sizeof(LkHashMap) == 32, \"LkHashMap size\");
_Static_assert(offsetof(LkHashMap, entries) == 0, \"LkHashMap.entries\");
_Static_assert(offsetof(LkHashMap, cap) == 8, \"LkHashMap.cap\");
_Static_assert(offsetof(LkHashMap, len) == 16, \"LkHashMap.len\");
_Static_assert(offsetof(LkHashMap, tombstones) == 24, \"LkHashMap.tombstones\");

_Static_assert(sizeof(LkPtrPairEntry) == 24, \"LkPtrPairEntry size\");
_Static_assert(offsetof(LkPtrPairEntry, a) == 0, \"LkPtrPairEntry.a\");
_Static_assert(offsetof(LkPtrPairEntry, b) == 8, \"LkPtrPairEntry.b\");
_Static_assert(offsetof(LkPtrPairEntry, state) == 16, \"LkPtrPairEntry.state\");

_Static_assert(sizeof(LkPtrPairSet) == 24, \"LkPtrPairSet size\");
_Static_assert(offsetof(LkPtrPairSet, entries) == 0, \"LkPtrPairSet.entries\");
_Static_assert(offsetof(LkPtrPairSet, cap) == 8, \"LkPtrPairSet.cap\");
_Static_assert(offsetof(LkPtrPairSet, len) == 16, \"LkPtrPairSet.len\");

_Static_assert(sizeof(LkObjPtrPairSet) == 408, \"LkObjPtrPairSet size\");
_Static_assert(offsetof(LkObjPtrPairSet, entries) == 0, \"LkObjPtrPairSet.entries\");
_Static_assert(offsetof(LkObjPtrPairSet, cap) == 8, \"LkObjPtrPairSet.cap\");
_Static_assert(offsetof(LkObjPtrPairSet, len) == 16, \"LkObjPtrPairSet.len\");
_Static_assert(offsetof(LkObjPtrPairSet, m_initial) == 24, \"LkObjPtrPairSet.m_initial\");

_Static_assert(sizeof(LkReplaceCache16) == 256, \"LkReplaceCache16 size\");
_Static_assert(offsetof(LkReplaceCache16, keys) == 0, \"LkReplaceCache16.keys\");
_Static_assert(offsetof(LkReplaceCache16, vals) == 128, \"LkReplaceCache16.vals\");

#endif
"

lk_c0! lkHashMapCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);

u64 lk_hash_u64(u64 x) {
  x = x ^ (x >> 30ULL);
  x = x * 0xbf58476d1ce4e5b9ULL;
  x = x ^ (x >> 27ULL);
  x = x * 0x94d049bb133111ebULL;
  x = x ^ (x >> 31ULL);
  return x;
}

u64 lk_hash_pair(u64 a, u64 b) {
  return lk_hash_u64(a ^ (lk_hash_u64(b) + 0x9e3779b97f4a7c15ULL));
}

void lk_hmap_init(LkHashMap *m) {
  m->entries = (LkHashEntry *)0ULL;
  m->cap = 0ULL;
  m->len = 0ULL;
  m->tombstones = 0ULL;
}

void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m) {
  u64 p = (u64)m->entries;
  if (p != 0ULL) {
    c0_mheap_free(mh, p);
  }
  m->entries = (LkHashEntry *)0ULL;
  m->cap = 0ULL;
  m->len = 0ULL;
  m->tombstones = 0ULL;
}

u64 lk_hmap_rehash(C0MultiHeap *mh, LkHashMap *m, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x08000000ULL || new_cap <= m->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkHashEntry *ne = (LkHashEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].key = 0ULL;
    ne[i].val = 0ULL;
    ne[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkHashEntry *oe = m->entries;
  u64 old_cap = m->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == LK_SLOT_USED) {
        u64 k = oe[i].key;
        u64 v = oe[i].val;
        u64 idx = lk_hash_u64(k) & mask;
        while (ne[idx].state == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].key = k;
        ne[idx].val = v;
        ne[idx].state = LK_SLOT_USED;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(mh, (u64)oe);
  }
  m->entries = ne;
  m->cap = new_cap;
  m->tombstones = 0ULL;
  return 1ULL;
}

u32 lk_hmap_find(LkHashMap *m, u64 key, u64 *out_val) {
  u64 cap = m->cap;
  LkHashEntry *es = m->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      if ((u64)out_val != 0ULL) {
        *out_val = es[idx].val;
      }
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

u64 lk_hmap_get_or(LkHashMap *m, u64 key, u64 dflt) {
  u64 cap = m->cap;
  LkHashEntry *es = m->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return dflt;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return dflt;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      return es[idx].val;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return dflt;
}

u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val) {
  u64 cap = m->cap;
  if (cap != 0ULL && (u64)m->entries != 0ULL) {
    u64 mask0 = cap - 1ULL;
    LkHashEntry *es0 = m->entries;
    u64 idx0 = lk_hash_u64(key) & mask0;
    u64 step0 = 0ULL;
    while (step0 < cap) {
      u64 st0 = es0[idx0].state;
      if (st0 == LK_SLOT_EMPTY) {
        break;
      }
      if (st0 == LK_SLOT_USED && es0[idx0].key == key) {
        es0[idx0].val = val;
        return 1ULL;
      }
      idx0 = (idx0 + 1ULL) & mask0;
      step0 = step0 + 1ULL;
    }
  }
  if (cap == 0ULL) {
    if (lk_hmap_rehash(mh, m, 16ULL) == 0ULL) {
      return 0ULL;
    }
    cap = m->cap;
  } else if ((m->len + m->tombstones + 1ULL) * 4ULL > cap * 3ULL) {
    u64 target = (m->len * 2ULL >= cap) ? (cap << 1ULL) : cap;
    if (lk_hmap_rehash(mh, m, target) == 0ULL) {
      return 0ULL;
    }
    cap = m->cap;
  }
  u64 mask = cap - 1ULL;
  LkHashEntry *es = m->entries;
  u64 idx = lk_hash_u64(key) & mask;
  u64 first_tomb = cap;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      u64 dst = (first_tomb < cap) ? first_tomb : idx;
      if (first_tomb < cap) {
        m->tombstones = m->tombstones - 1ULL;
      }
      es[dst].key = key;
      es[dst].val = val;
      es[dst].state = LK_SLOT_USED;
      m->len = m->len + 1ULL;
      return 1ULL;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      es[idx].val = val;
      return 1ULL;
    }
    if (st == LK_SLOT_TOMB && first_tomb == cap) {
      first_tomb = idx;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  if (first_tomb < cap) {
    m->tombstones = m->tombstones - 1ULL;
    es[first_tomb].key = key;
    es[first_tomb].val = val;
    es[first_tomb].state = LK_SLOT_USED;
    m->len = m->len + 1ULL;
    return 1ULL;
  }
  return 0ULL;
}

u32 lk_hmap_erase(LkHashMap *m, u64 key) {
  u64 cap = m->cap;
  LkHashEntry *es = m->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      es[idx].key = 0ULL;
      es[idx].val = 0ULL;
      es[idx].state = LK_SLOT_TOMB;
      m->len = m->len - 1ULL;
      m->tombstones = m->tombstones + 1ULL;
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

u64 lk_obj_hmap_insert(LkRuntime *rt, LkHashMap *m, u64 key, u64 val) {
  lk_inc(val);
  u64 cap = m->cap;
  if (cap != 0ULL && (u64)m->entries != 0ULL) {
    u64 mask0 = cap - 1ULL;
    LkHashEntry *es0 = m->entries;
    u64 idx0 = lk_hash_u64(key) & mask0;
    u64 step0 = 0ULL;
    while (step0 < cap) {
      u64 st0 = es0[idx0].state;
      if (st0 == LK_SLOT_EMPTY) {
        break;
      }
      if (st0 == LK_SLOT_USED && es0[idx0].key == key) {
        u64 old_val = es0[idx0].val;
        es0[idx0].val = val;
        (void)lk_dec(rt, old_val);
        return 1ULL;
      }
      idx0 = (idx0 + 1ULL) & mask0;
      step0 = step0 + 1ULL;
    }
  }
  if (cap == 0ULL) {
    if (lk_hmap_rehash(&rt->mh, m, 16ULL) == 0ULL) {
      (void)lk_dec(rt, val);
      return 0ULL;
    }
    cap = m->cap;
  } else if ((m->len + m->tombstones + 1ULL) * 4ULL > cap * 3ULL) {
    u64 target = (m->len * 2ULL >= cap) ? (cap << 1ULL) : cap;
    if (lk_hmap_rehash(&rt->mh, m, target) == 0ULL) {
      (void)lk_dec(rt, val);
      return 0ULL;
    }
    cap = m->cap;
  }
  u64 mask = cap - 1ULL;
  LkHashEntry *es = m->entries;
  u64 idx = lk_hash_u64(key) & mask;
  u64 first_tomb = cap;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      u64 dst = (first_tomb < cap) ? first_tomb : idx;
      if (first_tomb < cap) {
        m->tombstones = m->tombstones - 1ULL;
      }
      es[dst].key = key;
      es[dst].val = val;
      es[dst].state = LK_SLOT_USED;
      m->len = m->len + 1ULL;
      return 1ULL;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      u64 old_val = es[idx].val;
      es[idx].val = val;
      (void)lk_dec(rt, old_val);
      return 1ULL;
    }
    if (st == LK_SLOT_TOMB && first_tomb == cap) {
      first_tomb = idx;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  if (first_tomb < cap) {
    m->tombstones = m->tombstones - 1ULL;
    es[first_tomb].key = key;
    es[first_tomb].val = val;
    es[first_tomb].state = LK_SLOT_USED;
    m->len = m->len + 1ULL;
    return 1ULL;
  }
  (void)lk_dec(rt, val);
  return 0ULL;
}

u32 lk_obj_hmap_erase(LkRuntime *rt, LkHashMap *m, u64 key) {
  u64 cap = m->cap;
  LkHashEntry *es = m->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_u64(key) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].key == key) {
      u64 old_val = es[idx].val;
      es[idx].key = 0ULL;
      es[idx].val = 0ULL;
      es[idx].state = LK_SLOT_TOMB;
      m->len = m->len - 1ULL;
      m->tombstones = m->tombstones + 1ULL;
      (void)lk_dec(rt, old_val);
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

void lk_obj_hmap_destroy(LkRuntime *rt, LkHashMap *m) {
  LkHashEntry *es = m->entries;
  u64 cap = m->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].state == LK_SLOT_USED) {
        (void)lk_dec(rt, es[i].val);
      }
      i = i + 1ULL;
    }
  }
  lk_hmap_destroy(&rt->mh, m);
}
"

lk_c0! lkPairCacheCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_hash_u64(u64 x);
extern u64 lk_hash_pair(u64 a, u64 b);

void lk_pset_init(LkPtrPairSet *s) {
  s->entries = (LkPtrPairEntry *)0ULL;
  s->cap = 0ULL;
  s->len = 0ULL;
}

void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s) {
  u64 p = (u64)s->entries;
  if (p != 0ULL) {
    c0_mheap_free(mh, p);
  }
  s->entries = (LkPtrPairEntry *)0ULL;
  s->cap = 0ULL;
  s->len = 0ULL;
}

void lk_pset_clear(LkPtrPairSet *s) {
  LkPtrPairEntry *es = s->entries;
  u64 cap = s->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      es[i].a = 0ULL;
      es[i].b = 0ULL;
      es[i].state = LK_SLOT_EMPTY;
      i = i + 1ULL;
    }
  }
  s->len = 0ULL;
}

u64 lk_pset_rehash(C0MultiHeap *mh, LkPtrPairSet *s, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x08000000ULL || new_cap <= s->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkPtrPairEntry *ne = (LkPtrPairEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].a = 0ULL;
    ne[i].b = 0ULL;
    ne[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkPtrPairEntry *oe = s->entries;
  u64 old_cap = s->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == LK_SLOT_USED) {
        u64 pa = oe[i].a;
        u64 pb = oe[i].b;
        u64 idx = lk_hash_pair(pa, pb) & mask;
        while (ne[idx].state == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].a = pa;
        ne[idx].b = pb;
        ne[idx].state = LK_SLOT_USED;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(mh, (u64)oe);
  }
  s->entries = ne;
  s->cap = new_cap;
  return 1ULL;
}

u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b) {
  u64 cap = s->cap;
  LkPtrPairEntry *es = s->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_pair(a, b) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].a == a && es[idx].b == b) {
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

/* [DIV-ALLOC][DIV-EXN] Returns `1u` inserted, `0u` already present, or `2u` on OOM / capacity cap
   (`0x08000000ULL`) instead of throwing `std::bad_alloc`. */
u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b) {
  if (lk_pset_contains(s, a, b) != 0u) {
    return 0u;
  }
  u64 cap = s->cap;
  if (cap == 0ULL) {
    if (lk_pset_rehash(mh, s, 16ULL) == 0ULL) {
      return 2u;
    }
    cap = s->cap;
  } else if ((s->len + 1ULL) * 2ULL > cap) {
    if (lk_pset_rehash(mh, s, cap << 1ULL) == 0ULL) {
      return 2u;
    }
    cap = s->cap;
  }
  u64 mask = cap - 1ULL;
  LkPtrPairEntry *es = s->entries;
  if ((u64)es == 0ULL) {
    return 2u;
  }
  u64 idx = lk_hash_pair(a, b) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      es[idx].a = a;
      es[idx].b = b;
      es[idx].state = LK_SLOT_USED;
      s->len = s->len + 1ULL;
      return 1u;
    }
    if (st == LK_SLOT_USED && es[idx].a == a && es[idx].b == b) {
      return 0u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 2u;
}

void lk_rcache16_init(LkReplaceCache16 *c) {
  u64 i = 0ULL;
  while (i < 16ULL) {
    c->keys[i] = 0ULL;
    c->vals[i] = 1ULL;
    i = i + 1ULL;
  }
}

u64 lk_rcache16_slot(u64 key) {
  return (lk_hash_u64(key) >> 3ULL) & 15ULL;
}

u64 lk_rcache16_lookup(LkReplaceCache16 *c, u64 key) {
  if (key == 0ULL) {
    return 0ULL;
  }
  u64 slot = lk_rcache16_slot(key);
  if (c->keys[slot] == key) {
    return c->vals[slot];
  }
  return 0ULL;
}

void lk_rcache16_insert(LkRuntime *rt, LkReplaceCache16 *c, u64 key, u64 val) {
  if (key == 0ULL) {
    return;
  }
  u64 slot = lk_rcache16_slot(key);
  lk_inc(val);
  if (c->keys[slot] != 0ULL) {
    (void)lk_dec(rt, c->vals[slot]);
  }
  c->keys[slot] = key;
  c->vals[slot] = val;
}

void lk_rcache16_clear(LkRuntime *rt, LkReplaceCache16 *c) {
  u64 i = 0ULL;
  while (i < 16ULL) {
    if (c->keys[i] != 0ULL) {
      (void)lk_dec(rt, c->vals[i]);
      c->keys[i] = 0ULL;
      c->vals[i] = 1ULL;
    }
    i = i + 1ULL;
  }
}

void lk_obj_pset_init(LkObjPtrPairSet *s) {
  LkPtrPairEntry *init_es = (LkPtrPairEntry *)(((u64)s) + 24ULL);
  u64 i = 0ULL;
  while (i < 16ULL) {
    init_es[i].a = 0ULL;
    init_es[i].b = 0ULL;
    init_es[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  s->entries = init_es;
  s->cap = 16ULL;
  s->len = 0ULL;
}

u64 lk_obj_pset_rehash(C0MultiHeap *mh, LkObjPtrPairSet *s, u64 new_cap) {
  if (new_cap == 0ULL || (new_cap & (new_cap - 1ULL)) != 0ULL ||
      new_cap > 0x08000000ULL || new_cap <= s->len) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkPtrPairEntry *ne = (LkPtrPairEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].a = 0ULL;
    ne[i].b = 0ULL;
    ne[i].state = LK_SLOT_EMPTY;
    i = i + 1ULL;
  }
  u64 mask = new_cap - 1ULL;
  LkPtrPairEntry *oe = s->entries;
  u64 old_cap = s->cap;
  if ((u64)oe != 0ULL) {
    i = 0ULL;
    while (i < old_cap) {
      if (oe[i].state == LK_SLOT_USED) {
        u64 pa = oe[i].a;
        u64 pb = oe[i].b;
        u64 idx = lk_hash_pair(pa, pb) & mask;
        while (ne[idx].state == LK_SLOT_USED) {
          idx = (idx + 1ULL) & mask;
        }
        ne[idx].a = pa;
        ne[idx].b = pb;
        ne[idx].state = LK_SLOT_USED;
      }
      i = i + 1ULL;
    }
    if ((u64)oe != ((u64)s) + 24ULL) {
      c0_mheap_free(mh, (u64)oe);
    }
  }
  s->entries = ne;
  s->cap = new_cap;
  return 1ULL;
}

u32 lk_obj_pset_contains(LkObjPtrPairSet *s, u64 a, u64 b) {
  u64 cap = s->cap;
  LkPtrPairEntry *es = s->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 mask = cap - 1ULL;
  u64 idx = lk_hash_pair(a, b) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].a == a && es[idx].b == b) {
      return 1u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

u32 lk_obj_pset_contains_sym(LkObjPtrPairSet *s, u64 a, u64 b) {
  u64 lo = (a <= b) ? a : b;
  u64 hi = (a <= b) ? b : a;
  return lk_obj_pset_contains(s, lo, hi);
}

void lk_obj_pset_clear(LkRuntime *rt, LkObjPtrPairSet *s) {
  LkPtrPairEntry *es = s->entries;
  u64 cap = s->cap;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].state == LK_SLOT_USED) {
        u64 pa = es[i].a;
        u64 pb = es[i].b;
        es[i].a = 0ULL;
        es[i].b = 0ULL;
        es[i].state = LK_SLOT_EMPTY;
        (void)lk_dec(rt, pa);
        (void)lk_dec(rt, pb);
      }
      i = i + 1ULL;
    }
  }
  s->len = 0ULL;
}

void lk_obj_pset_destroy(LkRuntime *rt, LkObjPtrPairSet *s) {
  lk_obj_pset_clear(rt, s);
  u64 p = (u64)s->entries;
  if (p != 0ULL && p != ((u64)s) + 24ULL) {
    c0_mheap_free(&rt->mh, p);
  }
  s->entries = (LkPtrPairEntry *)0ULL;
  s->cap = 0ULL;
  s->len = 0ULL;
}

/* [DIV-ALLOC][DIV-EXN] Symmetric RC-owned insert; returns `1u` inserted, `0u` already present, or
   `2u` on OOM / capacity cap (`0x08000000ULL`) instead of throwing `std::bad_alloc`. */
u32 lk_obj_pset_insert_sym(LkRuntime *rt, LkObjPtrPairSet *s, u64 a, u64 b) {
  u64 lo = (a <= b) ? a : b;
  u64 hi = (a <= b) ? b : a;
  if (lk_obj_pset_contains(s, lo, hi) != 0u) {
    return 0u;
  }
  u64 cap = s->cap;
  if (cap == 0ULL || (u64)s->entries == 0ULL) {
    lk_obj_pset_init(s);
    cap = s->cap;
  } else if ((s->len + 1ULL) * 2ULL > cap) {
    if (lk_obj_pset_rehash(&rt->mh, s, cap << 1ULL) == 0ULL) {
      return 2u;
    }
    cap = s->cap;
  }
  u64 mask = cap - 1ULL;
  LkPtrPairEntry *es = s->entries;
  u64 idx = lk_hash_pair(lo, hi) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state;
    if (st == LK_SLOT_EMPTY) {
      lk_inc(lo);
      lk_inc(hi);
      es[idx].a = lo;
      es[idx].b = hi;
      es[idx].state = LK_SLOT_USED;
      s->len = s->len + 1ULL;
      return 1u;
    }
    if (st == LK_SLOT_USED && es[idx].a == lo && es[idx].b == hi) {
      return 0u;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 2u;
}
"

/-- All hash map, pointer-pair set, and replace-cache functions (`12 + 18 = 30` functions). -/
@[expose] def lkHashMap_fns : List Fn :=
  lkHashMapCore_fns ++ lkPairCacheCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkLeanObjMod` (`101` fns) + `HashMap` (`30` fns).
-/
@[expose] def lkHashMapMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkHashMap_fns, externs := [], exits := [] }

end

#guard lkHashMapCore_fns.length == 12
#guard lkPairCacheCore_fns.length == 18
#guard lkHashMap_fns.length == 30
#guard lkHashMapMod.fns.length == 131
#guard (lkHashMapMod.fns.map Fn.name).eraseDups.length == 131
#guard lkHashMapMod.checkAcyclic == true
#guard lkHashMapMod.fns.all (fun f => f.as.length <= 4)

public section

theorem lkHashMapMod_checkAcyclic : lkHashMapMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHashMapCore_fns_wf : ∀ f ∈ lkHashMapCore_fns, f.Wf := by
  intro f hf
  simp only [lkHashMapCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_hash_u64_wf
  · exact lk_hash_pair_wf
  · exact lk_hmap_init_wf
  · exact lk_hmap_destroy_wf
  · exact lk_hmap_rehash_wf
  · exact lk_hmap_find_wf
  · exact lk_hmap_get_or_wf
  · exact lk_hmap_insert_wf
  · exact lk_hmap_erase_wf
  · exact lk_obj_hmap_insert_wf
  · exact lk_obj_hmap_erase_wf
  · exact lk_obj_hmap_destroy_wf

theorem lkPairCacheCore_fns_wf : ∀ f ∈ lkPairCacheCore_fns, f.Wf := by
  intro f hf
  simp only [lkPairCacheCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_pset_init_wf
  · exact lk_pset_destroy_wf
  · exact lk_pset_clear_wf
  · exact lk_pset_rehash_wf
  · exact lk_pset_contains_wf
  · exact lk_pset_insert_wf
  · exact lk_rcache16_init_wf
  · exact lk_rcache16_slot_wf
  · exact lk_rcache16_lookup_wf
  · exact lk_rcache16_insert_wf
  · exact lk_rcache16_clear_wf
  · exact lk_obj_pset_init_wf
  · exact lk_obj_pset_rehash_wf
  · exact lk_obj_pset_contains_wf
  · exact lk_obj_pset_contains_sym_wf
  · exact lk_obj_pset_clear_wf
  · exact lk_obj_pset_destroy_wf
  · exact lk_obj_pset_insert_sym_wf

theorem lkHashMap_fns_wf : ∀ f ∈ lkHashMap_fns, f.Wf := by
  intro f hf
  simp only [lkHashMap_fns, List.mem_append] at hf
  rcases hf with hm | hp
  · exact lkHashMapCore_fns_wf f hm
  · exact lkPairCacheCore_fns_wf f hp

theorem lkHashMapMod_wf : ∀ f ∈ lkHashMapMod.fns, f.Wf := by
  intro f hf
  simp only [lkHashMapMod, List.mem_append] at hf
  rcases hf with ho | hm
  · exact lkLeanObjMod_wf f ho
  · exact lkHashMap_fns_wf f hm

end

end LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
