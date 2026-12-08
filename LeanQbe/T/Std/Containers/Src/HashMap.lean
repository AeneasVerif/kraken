/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# Verified `C0Alloc`-Backed Linear-Probing `u64 -> u64` HashMap (`Std/Containers/Src/HashMap.lean`)

Open-addressing linear-probing hash map in Extended C0 (`<= 4` args, acyclic, `0` externs,
`0` exits, UBSan-clean C99, `FastInterp` base-0 safe) linking `C0Alloc` (`c0_malloc`, `c0_free`):
- `c0_map_hash`: 64-bit SplitMix64 mixing function
- `c0_map_insert_fresh`: linear-probing insert into a freshly cleared power-of-2 slot array
- `c0_map_rehash`: OOM-safe resize/tombstone-compaction allocating new array before freeing old
- `c0_map_init`: initialize empty map (`init_cap = 0` lazy, or `rehash` to `>= 8`)
- `c0_map_free`: release slot array via `c0_free` and zero header
- `c0_map_get`: probe lookup returning `(bool, u64)`
- `c0_map_del`: tombstone deletion returning `bool`
- `c0_map_put`: upsert with tombstone reuse, tombstone-purge rehash, and OOM-safe capacity doubling.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.HashMap

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Src.Slab

@[expose] public section

c0_header! "c0_std_map.h" "
#define C0_MAP_EMPTY   0ULL
#define C0_MAP_OCC     1ULL
#define C0_MAP_TOMB    2ULL
#define C0_MAP_MIN_CAP 8ULL
#define C0_MAP_MAX_CAP 0x0400000000000000ULL

typedef C0_RET2(bool, u64) c0_map_opt_t;

typedef struct {
  u64 key;
  u64 val;
  u64 state;
} C0MapSlot;

typedef struct {
  u64 slots;
  u64 len;
  u64 used;
  u64 cap;
} C0Map;

_Static_assert(sizeof(C0MapSlot) == 24, \"C0MapSlot must be 24 bytes\");
_Static_assert(offsetof(C0MapSlot, key) == 0, \"C0MapSlot.key offset\");
_Static_assert(offsetof(C0MapSlot, val) == 8, \"C0MapSlot.val offset\");
_Static_assert(offsetof(C0MapSlot, state) == 16, \"C0MapSlot.state offset\");

_Static_assert(sizeof(C0Map) == 32, \"C0Map must be 32 bytes\");
_Static_assert(offsetof(C0Map, slots) == 0, \"C0Map.slots offset\");
_Static_assert(offsetof(C0Map, len) == 8, \"C0Map.len offset\");
_Static_assert(offsetof(C0Map, used) == 16, \"C0Map.used offset\");
_Static_assert(offsetof(C0Map, cap) == 24, \"C0Map.cap offset\");
"

c0_alloc_c0! c0_map "
#include \"c0_alloc_internal.h\"
#include \"c0_std_map.h\"

extern u64 c0_malloc(C0Heap *h, u64 sz);
extern void c0_free(C0Heap *h, u64 p);

u64 c0_map_hash(u64 k) {
  u64 x = k;
  x = (x ^ (x >> 30ULL)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27ULL)) * 0x94d049bb133111ebULL;
  x = x ^ (x >> 31ULL);
  return x;
}

void c0_map_insert_fresh(C0MapSlot *tbl, u64 cap, u64 key, u64 val) {
  u64 mask = cap - 1ULL;
  u64 idx = c0_map_hash(key) & mask;
  u64 steps = 0ULL;
  while (steps < cap) {
    if (tbl[idx].state == C0_MAP_EMPTY) {
      tbl[idx].key = key;
      tbl[idx].val = val;
      tbl[idx].state = C0_MAP_OCC;
      return;
    }
    idx = (idx + 1ULL) & mask;
    steps = steps + 1ULL;
  }
}

bool c0_map_rehash(C0Heap *h, C0Map *m, u64 new_cap) {
  if (new_cap > C0_MAP_MAX_CAP) {
    return false;
  }
  u64 rcap = C0_MAP_MIN_CAP;
  while (rcap < new_cap) {
    rcap = rcap * 2ULL;
  }
  while ((m->len + 1ULL) * 4ULL > rcap * 3ULL) {
    if (rcap >= C0_MAP_MAX_CAP) {
      return false;
    }
    rcap = rcap * 2ULL;
  }
  u64 p2 = c0_malloc(h, rcap * 24ULL);
  if (p2 == 0ULL) {
    return false;
  }
  C0MapSlot *ns = (C0MapSlot *)p2;
  u64 i = 0ULL;
  while (i < rcap) {
    ns[i].key = 0ULL;
    ns[i].val = 0ULL;
    ns[i].state = C0_MAP_EMPTY;
    i = i + 1ULL;
  }
  u64 old_addr = m->slots;
  u64 old_cap = m->cap;
  if (old_addr != 0ULL && old_cap > 0ULL) {
    C0MapSlot *os = (C0MapSlot *)old_addr;
    u64 j = 0ULL;
    while (j < old_cap) {
      if (os[j].state == C0_MAP_OCC) {
        c0_map_insert_fresh(ns, rcap, os[j].key, os[j].val);
      }
      j = j + 1ULL;
    }
    c0_free(h, old_addr);
  }
  m->slots = p2;
  m->used = m->len;
  m->cap = rcap;
  return true;
}

bool c0_map_init(C0Heap *h, C0Map *m, u64 init_cap) {
  m->slots = 0ULL;
  m->len = 0ULL;
  m->used = 0ULL;
  m->cap = 0ULL;
  if (init_cap == 0ULL) {
    return true;
  }
  return c0_map_rehash(h, m, init_cap);
}

void c0_map_free(C0Heap *h, C0Map *m) {
  c0_free(h, m->slots);
  m->slots = 0ULL;
  m->len = 0ULL;
  m->used = 0ULL;
  m->cap = 0ULL;
}

c0_map_opt_t c0_map_get(C0Map *m, u64 key) {
  u64 cap = m->cap;
  u64 addr = m->slots;
  if (cap == 0ULL || addr == 0ULL) {
    return C0_TUP2(c0_map_opt_t, false, 0ULL);
  }
  C0MapSlot *tbl = (C0MapSlot *)addr;
  u64 mask = cap - 1ULL;
  u64 idx = c0_map_hash(key) & mask;
  u64 steps = 0ULL;
  while (steps < cap) {
    u64 st = tbl[idx].state;
    if (st == C0_MAP_EMPTY) {
      return C0_TUP2(c0_map_opt_t, false, 0ULL);
    }
    if (st == C0_MAP_OCC && tbl[idx].key == key) {
      return C0_TUP2(c0_map_opt_t, true, tbl[idx].val);
    }
    idx = (idx + 1ULL) & mask;
    steps = steps + 1ULL;
  }
  return C0_TUP2(c0_map_opt_t, false, 0ULL);
}

bool c0_map_del(C0Map *m, u64 key) {
  u64 cap = m->cap;
  u64 addr = m->slots;
  if (cap == 0ULL || addr == 0ULL) {
    return false;
  }
  C0MapSlot *tbl = (C0MapSlot *)addr;
  u64 mask = cap - 1ULL;
  u64 idx = c0_map_hash(key) & mask;
  u64 steps = 0ULL;
  while (steps < cap) {
    u64 st = tbl[idx].state;
    if (st == C0_MAP_EMPTY) {
      return false;
    }
    if (st == C0_MAP_OCC && tbl[idx].key == key) {
      tbl[idx].state = C0_MAP_TOMB;
      m->len = m->len - 1ULL;
      return true;
    }
    idx = (idx + 1ULL) & mask;
    steps = steps + 1ULL;
  }
  return false;
}

bool c0_map_put(C0Heap *h, C0Map *m, u64 key, u64 val) {
  u64 cap = m->cap;
  u64 addr = m->slots;
  if (cap > 0ULL && addr != 0ULL) {
    C0MapSlot *tbl = (C0MapSlot *)addr;
    u64 mask = cap - 1ULL;
    u64 idx = c0_map_hash(key) & mask;
    u64 first_tomb = cap;
    u64 steps = 0ULL;
    while (steps < cap) {
      u64 st = tbl[idx].state;
      if (st == C0_MAP_EMPTY) {
        if (first_tomb < cap) {
          tbl[first_tomb].key = key;
          tbl[first_tomb].val = val;
          tbl[first_tomb].state = C0_MAP_OCC;
          m->len = m->len + 1ULL;
          return true;
        }
        if ((m->used + 1ULL) * 4ULL <= cap * 3ULL) {
          tbl[idx].key = key;
          tbl[idx].val = val;
          tbl[idx].state = C0_MAP_OCC;
          m->len = m->len + 1ULL;
          m->used = m->used + 1ULL;
          return true;
        }
        break;
      } else if (st == C0_MAP_OCC && tbl[idx].key == key) {
        tbl[idx].val = val;
        return true;
      } else {
        if (st == C0_MAP_TOMB && first_tomb == cap) {
          first_tomb = idx;
        }
        idx = (idx + 1ULL) & mask;
        steps = steps + 1ULL;
      }
    }
  }
  u64 target_cap = C0_MAP_MIN_CAP;
  if (cap > 0ULL) {
    if ((m->len + 1ULL) * 2ULL >= cap) {
      if (cap >= C0_MAP_MAX_CAP) {
        return false;
      }
      target_cap = cap * 2ULL;
    } else {
      target_cap = cap;
    }
  }
  if (!c0_map_rehash(h, m, target_cap)) {
    return false;
  }
  C0MapSlot *ntbl = (C0MapSlot *)m->slots;
  c0_map_insert_fresh(ntbl, m->cap, key, val);
  m->len = m->len + 1ULL;
  m->used = m->used + 1ULL;
  return true;
}
"

/-- Closed acyclic `LeanQbe.T.Module` linking `c0AllocMod` (`27` fns) + `c0_map_fns` (`8` fns). -/
def c0HashMapMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ c0_map_fns, externs := [], exits := [] }

end

public section

theorem c0HashMapMod_fns : c0HashMapMod.fns = c0AllocMod.fns ++ c0_map_fns := rfl

theorem c0HashMapMod_externs : c0HashMapMod.externs = [] := rfl

theorem c0HashMapMod_noExit : c0HashMapMod.exits = [] := rfl

theorem c0HashMapMod_checkAcyclic : c0HashMapMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0HashMapMod_wf : ∀ f ∈ c0HashMapMod.fns, f.Wf := by
  intro f hf
  simp only [c0HashMapMod, List.mem_append] at hf
  rcases hf with ha | hb
  · exact c0AllocMod_wf f ha
  · exact fns_wf f hb

end

end LeanQbe.T.Std.Containers.Src.HashMap
