/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# Out-of-Band `PageMeta` Dyadic Page-Buddy Core (`Std/Alloc/Src/PageBuddy.lean`)

Phase 1a backing `4 KiB` page-buddy allocator in Extended C0 (`<= 3` args, acyclic, `0` externs,
`0` exits, `0` payload reads/writes, UBSan-clean, `FastInterp` base-0 `pool_base == 0` safe):
- `c0_buddy_push`: push free dyadic block `(pidx, ord)` onto `buddy_head[ord]`
- `c0_buddy_unlink`: unlink free dyadic block `(pidx, ord)` from `buddy_head[ord]`
- `c0_buddy_alloc`: `O(1)` `c0_ctz64` order lookup + iterative dyadic splits
- `c0_buddy_free`: instant XOR buddy coalescing + push
- `c0_buddy_free_range`: dyadic range decomposition (`c0_clz32`/`c0_ctz32`)
- `c0_heap_init`: contiguous buffer initialization (handling `pool_base == 0` via `pad = 16`).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Src.PageBuddy

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src

@[expose] public section

c0_alloc_c0! c0_buddy "
#include \"c0_alloc_internal.h\"

void c0_buddy_push(C0Heap *h, u32 pidx, u32 ord) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 old_head = h->buddy_head[ord];
  meta[pidx].state = (u8)C0_PAGE_FREE;
  meta[pidx].sc_or_ord = (u8)ord;
  meta[pidx].run_pages = 1u << ord;
  meta[pidx].prev_page = C0_NIL_PAGE;
  meta[pidx].next_page = old_head;
  if (old_head != C0_NIL_PAGE) {
    meta[old_head].prev_page = pidx;
  }
  h->buddy_head[ord] = pidx;
  h->buddy_nonempty = h->buddy_nonempty | (1ULL << (u64)ord);
}

void c0_buddy_unlink(C0Heap *h, u32 pidx, u32 ord) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 prev = meta[pidx].prev_page;
  u32 next = meta[pidx].next_page;
  if (prev != C0_NIL_PAGE) {
    meta[prev].next_page = next;
  } else {
    h->buddy_head[ord] = next;
    if (next == C0_NIL_PAGE) {
      h->buddy_nonempty = h->buddy_nonempty & ~(1ULL << (u64)ord);
    }
  }
  if (next != C0_NIL_PAGE) {
    meta[next].prev_page = prev;
  }
  meta[pidx].prev_page = C0_NIL_PAGE;
  meta[pidx].next_page = C0_NIL_PAGE;
  meta[pidx].state = (u8)C0_PAGE_INTERIOR;
  meta[pidx].sc_or_ord = (u8)0u;
  meta[pidx].run_pages = 0u;
}

u32 c0_buddy_alloc(C0Heap *h, u32 ord) {
  if (ord >= C0_NUM_ORDERS) {
    return C0_NIL_PAGE;
  }
  u64 avail = h->buddy_nonempty >> (u64)ord;
  if (avail == 0ULL) {
    return C0_NIL_PAGE;
  }
  u32 k = ord + (u32)c0_ctz64(avail);
  u32 pidx = h->buddy_head[k];
  c0_buddy_unlink(h, pidx, k);
  while (k > ord) {
    k = k - 1u;
    u32 right = pidx + (1u << k);
    c0_buddy_push(h, right, k);
  }
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  meta[pidx].state = (u8)C0_PAGE_LARGE;
  meta[pidx].sc_or_ord = (u8)ord;
  meta[pidx].run_pages = 1u << ord;
  h->free_pages = h->free_pages - (1u << ord);
  return pidx;
}

void c0_buddy_free(C0Heap *h, u32 pidx, u32 ord) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  meta[pidx].state = (u8)C0_PAGE_INTERIOR;
  meta[pidx].sc_or_ord = (u8)0u;
  meta[pidx].run_pages = 0u;
  h->free_pages = h->free_pages + (1u << ord);
  u32 cur = pidx;
  u32 cur_ord = ord;
  while (cur_ord + 1u < C0_NUM_ORDERS) {
    u32 span = 1u << cur_ord;
    u32 buddy = cur ^ span;
    if (buddy >= h->num_pages || span > h->num_pages - buddy) {
      break;
    }
    if (meta[buddy].state != (u8)C0_PAGE_FREE || meta[buddy].sc_or_ord != (u8)cur_ord) {
      break;
    }
    c0_buddy_unlink(h, buddy, cur_ord);
    cur = cur & ~span;
    cur_ord = cur_ord + 1u;
  }
  c0_buddy_push(h, cur, cur_ord);
}

void c0_buddy_free_range(C0Heap *h, u32 cur, u32 rem) {
  while (rem > 0u) {
    u32 max_by_rem = 31u - c0_clz32(rem);
    u32 ord = (cur == 0u) ? max_by_rem : c0_ctz32(cur);
    if (ord > max_by_rem) {
      ord = max_by_rem;
    }
    if (ord >= C0_NUM_ORDERS) {
      ord = C0_NUM_ORDERS - 1u;
    }
    c0_buddy_free(h, cur, ord);
    u32 step = 1u << ord;
    cur = cur + step;
    rem = rem - step;
  }
}

u64 c0_heap_init(u64 pool_base, u64 pool_cap) {
  if (pool_cap == 0ULL || pool_base + pool_cap < pool_base) {
    return 0ULL;
  }
  u64 pad = (pool_base == 0ULL) ? 16ULL : ((16ULL - (pool_base & 15ULL)) & 15ULL);
  if (pool_cap < pad + 4416ULL) {
    return 0ULL;
  }
  u64 avail = pool_cap - pad - 272ULL;
  u64 np64 = avail / 4144ULL;
  if (np64 > (u64)C0_MAX_PAGES) {
    np64 = (u64)C0_MAX_PAGES;
  }
  u32 num_pages = (u32)np64;
  u64 h_addr = pool_base + pad;
  u64 meta_addr = h_addr + 272ULL;
  u64 data_base = meta_addr + np64 * 48ULL;
  u64 data_end = data_base + (np64 << C0_PAGE_SHIFT);
  C0Heap *h = (C0Heap *)h_addr;
  h->pool_base = pool_base;
  h->pool_cap = pool_cap;
  h->meta_ptr = meta_addr;
  h->data_base = data_base;
  h->data_end = data_end;
  h->buddy_nonempty = 0ULL;
  h->slab_nonempty = 0ULL;
  h->live_allocs = 0ULL;
  h->live_bytes = 0ULL;
  h->num_pages = num_pages;
  h->free_pages = 0u;
  u32 i = 0u;
  while (i < C0_NUM_ORDERS) {
    h->buddy_head[i] = C0_NIL_PAGE;
    i = i + 1u;
  }
  i = 0u;
  while (i < C0_NUM_CLASSES) {
    h->slab_head[i] = C0_NIL_PAGE;
    i = i + 1u;
  }
  h->flags = 0u;
  C0PageMeta *meta = (C0PageMeta *)meta_addr;
  i = 0u;
  while (i < num_pages) {
    meta[i].bm[0] = 0ULL;
    meta[i].bm[1] = 0ULL;
    meta[i].bm[2] = 0ULL;
    meta[i].bm[3] = 0ULL;
    meta[i].next_page = C0_NIL_PAGE;
    meta[i].prev_page = C0_NIL_PAGE;
    meta[i].run_pages = 0u;
    meta[i].free_cnt = (u16)0u;
    meta[i].state = (u8)C0_PAGE_INTERIOR;
    meta[i].sc_or_ord = (u8)0u;
    i = i + 1u;
  }
  c0_buddy_free_range(h, 0u, num_pages);
  return h_addr;
}
"

/-- Closed acyclic `LeanQbe.T.Module` for Phase 1a out-of-band `PageMeta` dyadic page-buddy. -/
def c0BuddyMod : LeanQbe.T.Module :=
  { fns := c0_buddy_fns, externs := [], exits := [] }

end

#guard c0BuddyMod.fns.length == 6
#guard (c0BuddyMod.fns.map Fn.name).eraseDups.length == 6
#guard c0BuddyMod.checkAcyclic == true
#guard c0BuddyMod.exits.isEmpty
#guard c0BuddyMod.externs.isEmpty
#guard c0BuddyMod.fns.all (fun f => f.as.length <= 4)

public section

theorem c0BuddyMod_fns : c0BuddyMod.fns = c0_buddy_fns := rfl

theorem c0BuddyMod_externs : c0BuddyMod.externs = [] := rfl

theorem c0BuddyMod_noExit : c0BuddyMod.exits = [] := rfl

theorem c0BuddyMod_checkAcyclic : c0BuddyMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0BuddyMod_wf : ∀ f ∈ c0BuddyMod.fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Std.Alloc.Src.PageBuddy
