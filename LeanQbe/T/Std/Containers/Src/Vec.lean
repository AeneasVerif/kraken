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
# Verified `C0Alloc`-Backed Dynamic `u64` Vector (`Std/Containers/Src/Vec.lean`)

Dynamic `u64` vector in Extended C0 (`<= 4` args, acyclic, `0` externs, `0` exits, UBSan-clean C99,
`FastInterp` base-0 safe) linking `C0Alloc` (`c0_malloc`, `c0_free`, `c0_realloc`):
- `c0_vec_init`: initialize with optional pre-allocated capacity (`0` => lazy empty)
- `c0_vec_free`: release backing buffer via `c0_free` and zero header
- `c0_vec_reserve`: OOM-safe geometric doubling via `c0_realloc`
- `c0_vec_push`: append element with OOM-safe geometric growth
- `c0_vec_pop`: pop last element returning `(bool, u64)`
- `c0_vec_get`: bounds-checked read returning `(bool, u64)`
- `c0_vec_set`: bounds-checked write returning `bool`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.Vec

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Src.Slab

@[expose] public section

c0_header! "c0_std_vec.h" "
#define C0_VEC_MAX_CAP  0x0FFFFFFFFFFFFFFFULL
#define C0_VEC_HALF_CAP 0x07FFFFFFFFFFFFFFULL
#define C0_VEC_INIT_CAP 8ULL

typedef C0_RET2(bool, u64) c0_vec_opt_t;

typedef struct {
  u64 data;
  u64 len;
  u64 cap;
} C0Vec;

_Static_assert(sizeof(C0Vec) == 24, \"C0Vec must be 24 bytes\");
_Static_assert(offsetof(C0Vec, data) == 0, \"C0Vec.data offset\");
_Static_assert(offsetof(C0Vec, len) == 8, \"C0Vec.len offset\");
_Static_assert(offsetof(C0Vec, cap) == 16, \"C0Vec.cap offset\");
"

c0_alloc_c0! c0_vec "
#include \"c0_alloc_internal.h\"
#include \"c0_std_vec.h\"

extern u64 c0_malloc(C0Heap *h, u64 sz);
extern void c0_free(C0Heap *h, u64 p);
extern u64 c0_realloc(C0Heap *h, u64 p, u64 new_sz);

bool c0_vec_init(C0Heap *h, C0Vec *v, u64 init_cap) {
  v->data = 0ULL;
  v->len = 0ULL;
  v->cap = 0ULL;
  if (init_cap == 0ULL) {
    return true;
  }
  if (init_cap > C0_VEC_MAX_CAP) {
    return false;
  }
  u64 p = c0_malloc(h, init_cap * 8ULL);
  if (p == 0ULL) {
    return false;
  }
  v->data = p;
  v->cap = init_cap;
  return true;
}

void c0_vec_free(C0Heap *h, C0Vec *v) {
  c0_free(h, v->data);
  v->data = 0ULL;
  v->len = 0ULL;
  v->cap = 0ULL;
}

bool c0_vec_reserve(C0Heap *h, C0Vec *v, u64 need_cap) {
  if (need_cap <= v->cap) {
    return true;
  }
  if (need_cap > C0_VEC_MAX_CAP) {
    return false;
  }
  u64 new_cap = (v->cap == 0ULL) ? C0_VEC_INIT_CAP : v->cap;
  while (new_cap < need_cap) {
    if (new_cap > C0_VEC_HALF_CAP) {
      new_cap = need_cap;
      break;
    }
    new_cap = new_cap * 2ULL;
  }
  u64 p2 = c0_realloc(h, v->data, new_cap * 8ULL);
  if (p2 == 0ULL) {
    return false;
  }
  v->data = p2;
  v->cap = new_cap;
  return true;
}

bool c0_vec_push(C0Heap *h, C0Vec *v, u64 val) {
  if (v->len >= v->cap) {
    if (v->len >= C0_VEC_MAX_CAP) {
      return false;
    }
    if (!c0_vec_reserve(h, v, v->len + 1ULL)) {
      return false;
    }
  }
  u64 *arr = (u64 *)v->data;
  arr[v->len] = val;
  v->len = v->len + 1ULL;
  return true;
}

c0_vec_opt_t c0_vec_pop(C0Vec *v) {
  if (v->len == 0ULL) {
    return C0_TUP2(c0_vec_opt_t, false, 0ULL);
  }
  u64 nlen = v->len - 1ULL;
  v->len = nlen;
  u64 *arr = (u64 *)v->data;
  return C0_TUP2(c0_vec_opt_t, true, arr[nlen]);
}

c0_vec_opt_t c0_vec_get(C0Vec *v, u64 idx) {
  if (idx >= v->len) {
    return C0_TUP2(c0_vec_opt_t, false, 0ULL);
  }
  u64 *arr = (u64 *)v->data;
  return C0_TUP2(c0_vec_opt_t, true, arr[idx]);
}

bool c0_vec_set(C0Vec *v, u64 idx, u64 val) {
  if (idx >= v->len) {
    return false;
  }
  u64 *arr = (u64 *)v->data;
  arr[idx] = val;
  return true;
}
"

/-- Closed acyclic `LeanQbe.T.Module` linking `c0AllocMod` (`27` fns) + `c0_vec_fns` (`7` fns). -/
def c0VecMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ c0_vec_fns, externs := [], exits := [] }

end

public section

theorem c0VecMod_fns : c0VecMod.fns = c0AllocMod.fns ++ c0_vec_fns := rfl

theorem c0VecMod_externs : c0VecMod.externs = [] := rfl

theorem c0VecMod_noExit : c0VecMod.exits = [] := rfl

theorem c0VecMod_checkAcyclic : c0VecMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0VecMod_wf : ∀ f ∈ c0VecMod.fns, f.Wf := by
  intro f hf
  simp only [c0VecMod, List.mem_append] at hf
  rcases hf with ha | hb
  · exact c0AllocMod_wf f ha
  · exact fns_wf f hb

end

end LeanQbe.T.Std.Containers.Src.Vec
