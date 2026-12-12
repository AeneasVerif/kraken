/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# Growable Multi-Region `C0MultiHeap` Allocator (`Std/Alloc/Growable/Src/MultiHeap.lean`)

Pure Extended C0 multi-region wrapper (`<= 3` args, acyclic, `0` externs, `0` exits, `0` syscalls,
UBSan-clean C99, `FastInterp` base-0 `pad = 16` safe) composing up to `64` verified `C0Heap`
regions from `Std.Alloc.Src.Slab`:
- `c0_mheap_init`: initialize empty `C0MultiHeap`
- `c0_mheap_add_region`: validate disjointness & non-overflow, init region via `c0_heap_init`,
  register it, and make it the active allocation region
- `c0_mheap_find_region`: locate region owning `p` (active-region fast path + linear scan)
- `c0_mheap_malloc`: `O(1)` active-region fast path with automatic fallback across all regions
- `c0_mheap_try_free` / `c0_mheap_free`: total hardened cross-region deallocation
- `c0_mheap_usable_size`: read-only cross-region usable capacity query
- `c0_mheap_realloc`: in-region fast path + cross-region growth preserving `min(old_cap, new_sz)`
  prefix bytes verbatim (and leaving the original block intact on OOM).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Growable.Src

@[expose] public section

c0_alloc_c0! c0_mheap "
#include \"c0_alloc_internal.h\"
#include \"c0_growable_alloc.h\"

extern u64 c0_heap_init(u64 pool_base, u64 pool_cap);
extern u64 c0_malloc(C0Heap *h, u64 sz);
extern u32 c0_try_free(C0Heap *h, u64 p);
extern void c0_free(C0Heap *h, u64 p);
extern u64 c0_malloc_usable_size(C0Heap *h, u64 p);
extern void c0_copy_bytes(u64 dst, u64 src, u64 nbytes);
extern u64 c0_realloc(C0Heap *h, u64 p, u64 new_sz);

void c0_mheap_init(C0MultiHeap *mh) {
  mh->num_regions = 0ULL;
  mh->active = 0ULL;
  u64 i = 0ULL;
  while (i < C0_MHEAP_MAX_REGIONS) {
    mh->heaps[i] = 0ULL;
    mh->bases[i] = 0ULL;
    mh->ends[i] = 0ULL;
    i = i + 1ULL;
  }
}

u64 c0_mheap_add_region(C0MultiHeap *mh, u64 base, u64 len) {
  u64 n = mh->num_regions;
  if (n >= C0_MHEAP_MAX_REGIONS) {
    return 0ULL;
  }
  if (len == 0ULL || base > 0xFFFFFFFFFFFFFFFFULL - len) {
    return 0ULL;
  }
  u64 end = base + len;
  u64 i = 0ULL;
  while (i < n) {
    if (base < mh->ends[i] && mh->bases[i] < end) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  u64 h = c0_heap_init(base, len);
  if (h == 0ULL) {
    return 0ULL;
  }
  mh->heaps[n] = h;
  mh->bases[n] = base;
  mh->ends[n] = end;
  mh->active = n;
  mh->num_regions = n + 1ULL;
  return 1ULL;
}

u64 c0_mheap_find_region(C0MultiHeap *mh, u64 p) {
  u64 n = mh->num_regions;
  if (p == 0ULL || n == 0ULL) {
    return C0_MHEAP_MAX_REGIONS;
  }
  u64 act = mh->active;
  if (act < n && p >= mh->bases[act] && p < mh->ends[act]) {
    return act;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (p >= mh->bases[i] && p < mh->ends[i]) {
      return i;
    }
    i = i + 1ULL;
  }
  return C0_MHEAP_MAX_REGIONS;
}

u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz) {
  u64 n = mh->num_regions;
  if (n == 0ULL) {
    return 0ULL;
  }
  u64 act = mh->active;
  u64 p = c0_malloc((C0Heap *)mh->heaps[act], sz);
  if (p != 0ULL) {
    return p;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (i != act) {
      p = c0_malloc((C0Heap *)mh->heaps[i], sz);
      if (p != 0ULL) {
        mh->active = i;
        return p;
      }
    }
    i = i + 1ULL;
  }
  return 0ULL;
}

u32 c0_mheap_try_free(C0MultiHeap *mh, u64 p) {
  if (p == 0ULL) {
    return C0_FREE_OK;
  }
  u64 idx = c0_mheap_find_region(mh, p);
  if (idx >= mh->num_regions) {
    return C0_FREE_OOB;
  }
  return c0_try_free((C0Heap *)mh->heaps[idx], p);
}

void c0_mheap_free(C0MultiHeap *mh, u64 p) {
  u32 rc = c0_mheap_try_free(mh, p);
  if (rc != C0_FREE_OK) {
    return;
  }
}

u64 c0_mheap_usable_size(C0MultiHeap *mh, u64 p) {
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 idx = c0_mheap_find_region(mh, p);
  if (idx >= mh->num_regions) {
    return 0ULL;
  }
  return c0_malloc_usable_size((C0Heap *)mh->heaps[idx], p);
}

u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz) {
  if (p == 0ULL) {
    return c0_mheap_malloc(mh, new_sz);
  }
  if (new_sz == 0ULL) {
    c0_mheap_free(mh, p);
    return 0ULL;
  }
  u64 idx = c0_mheap_find_region(mh, p);
  if (idx >= mh->num_regions) {
    return 0ULL;
  }
  u64 old_cap = c0_malloc_usable_size((C0Heap *)mh->heaps[idx], p);
  if (old_cap == 0ULL) {
    return 0ULL;
  }
  u64 p2 = c0_realloc((C0Heap *)mh->heaps[idx], p, new_sz);
  if (p2 != 0ULL) {
    return p2;
  }
  u64 p3 = c0_mheap_malloc(mh, new_sz);
  if (p3 == 0ULL) {
    return 0ULL;
  }
  u64 copy_len = old_cap;
  if (new_sz < old_cap) {
    copy_len = new_sz;
  }
  c0_copy_bytes(p3, p, copy_len);
  c0_free((C0Heap *)mh->heaps[idx], p);
  return p3;
}
"

/-- Closed acyclic `LeanQbe.T.Module` for `C0Alloc` + `C0MultiHeap` (`27 + 8 = 35` fns). -/
def c0MultiHeapMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ c0_mheap_fns, externs := [], exits := [] }

end

#guard c0_mheap_fns.length == 8
#guard c0MultiHeapMod.fns.length == 35
#guard (c0MultiHeapMod.fns.map Fn.name).eraseDups.length == 35
#guard c0MultiHeapMod.checkAcyclic == true
#guard c0MultiHeapMod.exits.isEmpty
#guard c0MultiHeapMod.externs.isEmpty
#guard c0MultiHeapMod.fns.all (fun f => f.as.length <= 4)

public section

theorem c0MultiHeapMod_fns : c0MultiHeapMod.fns = c0AllocMod.fns ++ c0_mheap_fns := rfl

theorem c0MultiHeapMod_externs : c0MultiHeapMod.externs = [] := rfl

theorem c0MultiHeapMod_noExit : c0MultiHeapMod.exits = [] := rfl

theorem c0MultiHeapMod_checkAcyclic : c0MultiHeapMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0MultiHeapMod_wf : ∀ f ∈ c0MultiHeapMod.fns, f.Wf := by
  intro f hf
  simp only [c0MultiHeapMod, List.mem_append] at hf
  rcases hf with ha | hm
  · exact c0AllocMod_wf f ha
  · exact fns_wf f hm

end

end LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
