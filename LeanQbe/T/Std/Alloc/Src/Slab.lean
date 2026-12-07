/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# Verified 23-Class Out-of-Band Slab Front-End & Public `C0Alloc` API (`Std/Alloc/Src/Slab.lean`)

Phase 1b `mallocng`-style single-page bitmap-slab allocator + public dynamic memory API in
Extended C0 (`<= 4` args, acyclic, `0` externs, `0` exits, `0` syscalls, UBSan-clean C99,
`FastInterp` base-0 `pool_base == 0` safe):
- Pure size-class / bitmap helpers: `c0_size_to_class`, `c0_slab_stride`, `c0_slab_count`,
  `c0_slab_recip`, `c0_slab_init_word`, `c0_bm_first_bit`, `c0_bm_bit_mask`, `c0_pages_to_order`
- Out-of-band slab index-DLL & bitmap ops: `c0_slab_push`, `c0_slab_unlink`, `c0_slab_alloc`,
  `c0_slab_free`
- Bulk memory helpers: `c0_zero_words`, `c0_copy_bytes`
- Public `C0Alloc` API: `c0_malloc`, `c0_try_free`, `c0_free`, `c0_malloc_usable_size`,
  `c0_calloc`, `c0_freezero`, `c0_realloc`
- Closed full module `c0AllocMod` combining Phase 1a `c0BuddyMod` (`6` fns) + Phase 1b (`21` fns).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Src.Slab

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Src.PageBuddy

@[expose] public section

c0_alloc_c0! c0_slab "
#include \"c0_alloc_internal.h\"

extern u32 c0_buddy_alloc(C0Heap *h, u32 ord);
extern void c0_buddy_free(C0Heap *h, u32 pidx, u32 ord);

u32 c0_size_to_class(u64 sz) {
  if (sz <= 16ULL) { return 0u; }
  if (sz <= 128ULL) { return (u32)((sz - 1ULL) >> 4); }
  if (sz <= 448ULL) {
    if (sz <= 256ULL) {
      if (sz <= 192ULL) {
        if (sz <= 160ULL) { return 8u; }
        return 9u;
      }
      if (sz <= 224ULL) { return 10u; }
      return 11u;
    }
    if (sz <= 336ULL) {
      if (sz <= 288ULL) { return 12u; }
      return 13u;
    }
    if (sz <= 400ULL) { return 14u; }
    return 15u;
  }
  if (sz <= 816ULL) {
    if (sz <= 576ULL) {
      if (sz <= 512ULL) { return 16u; }
      return 17u;
    }
    if (sz <= 672ULL) { return 18u; }
    return 19u;
  }
  if (sz <= 1360ULL) {
    if (sz <= 1024ULL) { return 20u; }
    return 21u;
  }
  return 22u;
}

u64 c0_slab_stride(u32 sc) {
  if (sc < 8u) { return ((u64)sc + 1ULL) << 4; }
  if (sc < 16u) {
    if (sc < 12u) {
      if (sc == 8u) { return 160ULL; }
      if (sc == 9u) { return 192ULL; }
      if (sc == 10u) { return 224ULL; }
      return 256ULL;
    }
    if (sc == 12u) { return 288ULL; }
    if (sc == 13u) { return 336ULL; }
    if (sc == 14u) { return 400ULL; }
    return 448ULL;
  }
  if (sc < 20u) {
    if (sc == 16u) { return 512ULL; }
    if (sc == 17u) { return 576ULL; }
    if (sc == 18u) { return 672ULL; }
    return 816ULL;
  }
  if (sc == 20u) { return 1024ULL; }
  if (sc == 21u) { return 1360ULL; }
  if (sc == 22u) { return 2048ULL; }
  return 16ULL;
}

u32 c0_slab_count(u32 sc) {
  if (sc < 12u) {
    if (sc < 6u) {
      if (sc < 3u) {
        if (sc == 0u) { return 256u; }
        if (sc == 1u) { return 128u; }
        return 85u;
      }
      if (sc == 3u) { return 64u; }
      if (sc == 4u) { return 51u; }
      return 42u;
    }
    if (sc < 9u) {
      if (sc == 6u) { return 36u; }
      if (sc == 7u) { return 32u; }
      return 25u;
    }
    if (sc == 9u) { return 21u; }
    if (sc == 10u) { return 18u; }
    return 16u;
  }
  if (sc < 18u) {
    if (sc < 15u) {
      if (sc == 12u) { return 14u; }
      if (sc == 13u) { return 12u; }
      return 10u;
    }
    if (sc == 15u) { return 9u; }
    if (sc == 16u) { return 8u; }
    return 7u;
  }
  if (sc < 21u) {
    if (sc == 18u) { return 6u; }
    if (sc == 19u) { return 5u; }
    return 4u;
  }
  if (sc == 21u) { return 3u; }
  if (sc == 22u) { return 2u; }
  return 0u;
}

u32 c0_slab_recip(u32 sc) {
  if (sc < 12u) {
    if (sc < 6u) {
      if (sc < 3u) {
        if (sc == 0u) { return 65536u; }
        if (sc == 1u) { return 32768u; }
        return 21846u;
      }
      if (sc == 3u) { return 16384u; }
      if (sc == 4u) { return 13108u; }
      return 10923u;
    }
    if (sc < 9u) {
      if (sc == 6u) { return 9363u; }
      if (sc == 7u) { return 8192u; }
      return 6554u;
    }
    if (sc == 9u) { return 5462u; }
    if (sc == 10u) { return 4682u; }
    return 4096u;
  }
  if (sc < 18u) {
    if (sc < 15u) {
      if (sc == 12u) { return 3641u; }
      if (sc == 13u) { return 3121u; }
      return 2622u;
    }
    if (sc == 15u) { return 2341u; }
    if (sc == 16u) { return 2048u; }
    return 1821u;
  }
  if (sc < 21u) {
    if (sc == 18u) { return 1561u; }
    if (sc == 19u) { return 1286u; }
    return 1024u;
  }
  if (sc == 21u) { return 772u; }
  if (sc == 22u) { return 512u; }
  return 0u;
}

u64 c0_slab_init_word(u32 cnt, u32 base) {
  if (cnt <= base) { return 0ULL; }
  u32 rem = cnt - base;
  if (rem >= 64u) { return 0xFFFFFFFFFFFFFFFFULL; }
  return (1ULL << (u64)rem) - 1ULL;
}

u32 c0_bm_first_bit(u64 w0, u64 w1, u64 w2, u64 w3) {
  if (w0 != 0ULL) { return (u32)c0_ctz64(w0); }
  if (w1 != 0ULL) { return 64u + (u32)c0_ctz64(w1); }
  if (w2 != 0ULL) { return 128u + (u32)c0_ctz64(w2); }
  return 192u + (u32)c0_ctz64(w3);
}

u64 c0_bm_bit_mask(u32 slot, u32 word_idx) {
  if ((slot >> 6) != word_idx) { return 0ULL; }
  return 1ULL << (u64)(slot & 63u);
}

u32 c0_pages_to_order(u64 pages) {
  if (pages <= 1ULL) { return 0u; }
  return 32u - c0_clz32((u32)(pages - 1ULL));
}

void c0_slab_push(C0Heap *h, u32 pidx, u32 sc, u32 free_cnt) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 old_head = h->slab_head[sc];
  meta[pidx].free_cnt = (u16)free_cnt;
  meta[pidx].prev_page = C0_NIL_PAGE;
  meta[pidx].next_page = old_head;
  if (old_head != C0_NIL_PAGE) {
    meta[old_head].prev_page = pidx;
  }
  h->slab_head[sc] = pidx;
  h->slab_nonempty = h->slab_nonempty | (1ULL << (u64)sc);
}

void c0_slab_unlink(C0Heap *h, u32 pidx, u32 sc) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 prev = meta[pidx].prev_page;
  u32 next = meta[pidx].next_page;
  if (prev != C0_NIL_PAGE) {
    meta[prev].next_page = next;
  } else {
    h->slab_head[sc] = next;
    if (next == C0_NIL_PAGE) {
      h->slab_nonempty = h->slab_nonempty & ~(1ULL << (u64)sc);
    }
  }
  if (next != C0_NIL_PAGE) {
    meta[next].prev_page = prev;
  }
  meta[pidx].prev_page = C0_NIL_PAGE;
  meta[pidx].next_page = C0_NIL_PAGE;
  meta[pidx].free_cnt = (u16)0u;
}

u64 c0_slab_alloc(C0Heap *h, u32 sc) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u64 stride = c0_slab_stride(sc);
  u32 pidx = h->slab_head[sc];
  if (pidx == C0_NIL_PAGE) {
    pidx = c0_buddy_alloc(h, 0u);
    if (pidx == C0_NIL_PAGE) {
      return 0ULL;
    }
    u32 cnt = c0_slab_count(sc);
    u64 m0 = c0_slab_init_word(cnt, 0u) & ~1ULL;
    u64 m1 = c0_slab_init_word(cnt, 64u);
    u64 m2 = c0_slab_init_word(cnt, 128u);
    u64 m3 = c0_slab_init_word(cnt, 192u);
    meta[pidx].bm[0] = m0;
    meta[pidx].bm[1] = m1;
    meta[pidx].bm[2] = m2;
    meta[pidx].bm[3] = m3;
    meta[pidx].run_pages = 0u;
    meta[pidx].free_cnt = (u16)0u;
    meta[pidx].state = (u8)C0_PAGE_SLAB;
    meta[pidx].sc_or_ord = (u8)sc;
    c0_slab_push(h, pidx, sc, cnt - 1u);
    h->live_allocs = h->live_allocs + 1ULL;
    h->live_bytes = h->live_bytes + stride;
    return h->data_base + (((u64)pidx) << C0_PAGE_SHIFT);
  }
  u64 w0 = meta[pidx].bm[0];
  u64 w1 = meta[pidx].bm[1];
  u64 w2 = meta[pidx].bm[2];
  u64 w3 = meta[pidx].bm[3];
  u32 slot = c0_bm_first_bit(w0, w1, w2, w3);
  u64 nw0 = w0 & ~c0_bm_bit_mask(slot, 0u);
  u64 nw1 = w1 & ~c0_bm_bit_mask(slot, 1u);
  u64 nw2 = w2 & ~c0_bm_bit_mask(slot, 2u);
  u64 nw3 = w3 & ~c0_bm_bit_mask(slot, 3u);
  meta[pidx].bm[0] = nw0;
  meta[pidx].bm[1] = nw1;
  meta[pidx].bm[2] = nw2;
  meta[pidx].bm[3] = nw3;
  u64 rem = c0_popcnt64(nw0) + c0_popcnt64(nw1) + c0_popcnt64(nw2) + c0_popcnt64(nw3);
  if (rem == 0ULL) {
    c0_slab_unlink(h, pidx, sc);
  } else {
    meta[pidx].free_cnt = (u16)rem;
  }
  h->live_allocs = h->live_allocs + 1ULL;
  h->live_bytes = h->live_bytes + stride;
  return h->data_base + (((u64)pidx) << C0_PAGE_SHIFT) + ((u64)slot) * stride;
}

u32 c0_slab_free(C0Heap *h, u32 pidx, u32 po) {
  if ((po & 15u) != 0u) {
    return C0_FREE_UNALIGNED;
  }
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 sc = (u32)meta[pidx].sc_or_ord;
  u64 stride = c0_slab_stride(sc);
  u32 cnt = c0_slab_count(sc);
  u32 recip = c0_slab_recip(sc);
  u32 slot = ((po >> 4) * recip) >> 16;
  if (slot >= cnt || (u64)slot * stride != (u64)po) {
    return C0_FREE_UNALIGNED;
  }
  u64 m0 = c0_bm_bit_mask(slot, 0u);
  u64 m1 = c0_bm_bit_mask(slot, 1u);
  u64 m2 = c0_bm_bit_mask(slot, 2u);
  u64 m3 = c0_bm_bit_mask(slot, 3u);
  u64 w0 = meta[pidx].bm[0];
  u64 w1 = meta[pidx].bm[1];
  u64 w2 = meta[pidx].bm[2];
  u64 w3 = meta[pidx].bm[3];
  u64 hit = (w0 & m0) | (w1 & m1) | (w2 & m2) | (w3 & m3);
  if (hit != 0ULL) {
    return C0_FREE_DOUBLE;
  }
  u64 nw0 = w0 | m0;
  u64 nw1 = w1 | m1;
  u64 nw2 = w2 | m2;
  u64 nw3 = w3 | m3;
  u64 rem = c0_popcnt64(nw0) + c0_popcnt64(nw1) + c0_popcnt64(nw2) + c0_popcnt64(nw3);
  h->live_allocs = h->live_allocs - 1ULL;
  h->live_bytes = h->live_bytes - stride;
  if (rem == (u64)cnt) {
    c0_slab_unlink(h, pidx, sc);
    meta[pidx].bm[0] = 0ULL;
    meta[pidx].bm[1] = 0ULL;
    meta[pidx].bm[2] = 0ULL;
    meta[pidx].bm[3] = 0ULL;
    meta[pidx].run_pages = 0u;
    meta[pidx].free_cnt = (u16)0u;
    meta[pidx].state = (u8)C0_PAGE_INTERIOR;
    meta[pidx].sc_or_ord = (u8)0u;
    c0_buddy_free(h, pidx, 0u);
    return C0_FREE_OK;
  }
  u16 old_fc = meta[pidx].free_cnt;
  meta[pidx].bm[0] = nw0;
  meta[pidx].bm[1] = nw1;
  meta[pidx].bm[2] = nw2;
  meta[pidx].bm[3] = nw3;
  if (old_fc == (u16)0u) {
    c0_slab_push(h, pidx, sc, (u32)rem);
  } else {
    meta[pidx].free_cnt = (u16)rem;
  }
  return C0_FREE_OK;
}

u64 c0_malloc(C0Heap *h, u64 sz) {
  if (sz <= 2048ULL) {
    u32 sc = c0_size_to_class(sz);
    return c0_slab_alloc(h, sc);
  }
  u64 max_bytes = h->data_end - h->data_base;
  if (sz > max_bytes) {
    return 0ULL;
  }
  u64 pages = (sz + 4095ULL) >> C0_PAGE_SHIFT;
  u32 ord = c0_pages_to_order(pages);
  u32 pidx = c0_buddy_alloc(h, ord);
  if (pidx == C0_NIL_PAGE) {
    return 0ULL;
  }
  u64 cap = ((u64)(1u << ord)) << C0_PAGE_SHIFT;
  h->live_allocs = h->live_allocs + 1ULL;
  h->live_bytes = h->live_bytes + cap;
  return h->data_base + (((u64)pidx) << C0_PAGE_SHIFT);
}

u32 c0_try_free(C0Heap *h, u64 p) {
  if (p == 0ULL) {
    return C0_FREE_OK;
  }
  u64 db = h->data_base;
  u64 de = h->data_end;
  if (p < db || p >= de) {
    return C0_FREE_OOB;
  }
  u64 off = p - db;
  u32 pidx = (u32)(off >> C0_PAGE_SHIFT);
  u32 po = (u32)(off & C0_PAGE_MASK);
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u8 st = meta[pidx].state;
  if (st == (u8)C0_PAGE_SLAB) {
    return c0_slab_free(h, pidx, po);
  }
  if (st == (u8)C0_PAGE_LARGE) {
    if (po != 0u) {
      return C0_FREE_UNALIGNED;
    }
    u32 run = meta[pidx].run_pages;
    u32 ord = c0_ctz32(run);
    u64 cap = ((u64)run) << C0_PAGE_SHIFT;
    h->live_allocs = h->live_allocs - 1ULL;
    h->live_bytes = h->live_bytes - cap;
    c0_buddy_free(h, pidx, ord);
    return C0_FREE_OK;
  }
  return C0_FREE_DOUBLE;
}

void c0_free(C0Heap *h, u64 p) {
  u32 rc = c0_try_free(h, p);
  if (rc != C0_FREE_OK) {
    return;
  }
}

u64 c0_malloc_usable_size(C0Heap *h, u64 p) {
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 db = h->data_base;
  u64 de = h->data_end;
  if (p < db || p >= de) {
    return 0ULL;
  }
  u64 off = p - db;
  u32 pidx = (u32)(off >> C0_PAGE_SHIFT);
  u32 po = (u32)(off & C0_PAGE_MASK);
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u8 st = meta[pidx].state;
  if (st == (u8)C0_PAGE_LARGE) {
    if (po != 0u) {
      return 0ULL;
    }
    return ((u64)meta[pidx].run_pages) << C0_PAGE_SHIFT;
  }
  if (st == (u8)C0_PAGE_SLAB) {
    if ((po & 15u) != 0u) {
      return 0ULL;
    }
    u32 sc = (u32)meta[pidx].sc_or_ord;
    u64 stride = c0_slab_stride(sc);
    u32 cnt = c0_slab_count(sc);
    u32 recip = c0_slab_recip(sc);
    u32 slot = ((po >> 4) * recip) >> 16;
    if (slot >= cnt || (u64)slot * stride != (u64)po) {
      return 0ULL;
    }
    u64 m0 = c0_bm_bit_mask(slot, 0u);
    u64 m1 = c0_bm_bit_mask(slot, 1u);
    u64 m2 = c0_bm_bit_mask(slot, 2u);
    u64 m3 = c0_bm_bit_mask(slot, 3u);
    u64 hit = (meta[pidx].bm[0] & m0) | (meta[pidx].bm[1] & m1) |
              (meta[pidx].bm[2] & m2) | (meta[pidx].bm[3] & m3);
    if (hit != 0ULL) {
      return 0ULL;
    }
    return stride;
  }
  return 0ULL;
}

void c0_zero_words(u64 dst, u64 nbytes) {
  u64 *p = (u64 *)dst;
  u64 nw = nbytes >> 3;
  u64 i = 0ULL;
  while (i < nw) {
    p[i] = 0ULL;
    i = i + 1ULL;
  }
}

void c0_copy_bytes(u64 dst, u64 src, u64 nbytes) {
  u64 *d64 = (u64 *)dst;
  u64 *s64 = (u64 *)src;
  u64 nw = nbytes >> 3;
  u64 i = 0ULL;
  while (i < nw) {
    d64[i] = s64[i];
    i = i + 1ULL;
  }
  u8 *d8 = (u8 *)dst;
  u8 *s8 = (u8 *)src;
  u64 b = nw << 3;
  while (b < nbytes) {
    d8[b] = s8[b];
    b = b + 1ULL;
  }
}

u64 c0_calloc(C0Heap *h, u64 nmemb, u64 esz) {
  u64 total = 0ULL;
  u64 hi = 0ULL;
  C0_TIE2(total, hi, c0_umul128(nmemb, esz));
  if (hi != 0ULL) {
    return 0ULL;
  }
  u64 p = c0_malloc(h, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 cap = c0_malloc_usable_size(h, p);
  c0_zero_words(p, cap);
  return p;
}

u32 c0_freezero(C0Heap *h, u64 p) {
  u64 cap = c0_malloc_usable_size(h, p);
  if (cap > 0ULL) {
    c0_zero_words(p, cap);
  }
  return c0_try_free(h, p);
}

u64 c0_realloc(C0Heap *h, u64 p, u64 new_sz) {
  if (p == 0ULL) {
    return c0_malloc(h, new_sz);
  }
  if (new_sz == 0ULL) {
    c0_free(h, p);
    return 0ULL;
  }
  u64 old_cap = c0_malloc_usable_size(h, p);
  if (old_cap == 0ULL) {
    return 0ULL;
  }
  if (new_sz <= old_cap) {
    if (old_cap <= 2048ULL) {
      u32 new_sc = c0_size_to_class(new_sz);
      if (c0_slab_stride(new_sc) == old_cap) {
        return p;
      }
    } else if (new_sz > (old_cap >> 1)) {
      return p;
    }
  }
  u64 p2 = c0_malloc(h, new_sz);
  if (p2 == 0ULL) {
    return 0ULL;
  }
  u64 copy_len = old_cap;
  if (new_sz < old_cap) {
    copy_len = new_sz;
  }
  c0_copy_bytes(p2, p, copy_len);
  c0_free(h, p);
  return p2;
}
"

/-- Closed acyclic `LeanQbe.T.Module` for full `C0Alloc` (Phase 1a Buddy + Phase 1b Slab/API). -/
def c0AllocMod : LeanQbe.T.Module :=
  { fns := c0BuddyMod.fns ++ c0_slab_fns, externs := [], exits := [] }

end

#guard c0_slab_fns.length == 21
#guard c0AllocMod.fns.length == 27
#guard (c0AllocMod.fns.map Fn.name).eraseDups.length == 27
#guard c0AllocMod.checkAcyclic == true
#guard c0AllocMod.exits.isEmpty
#guard c0AllocMod.externs.isEmpty
#guard c0AllocMod.fns.all (fun f => f.as.length <= 4)

public section

theorem c0AllocMod_fns : c0AllocMod.fns = c0BuddyMod.fns ++ c0_slab_fns := rfl

theorem c0AllocMod_externs : c0AllocMod.externs = [] := rfl

theorem c0AllocMod_noExit : c0AllocMod.exits = [] := rfl

theorem c0AllocMod_checkAcyclic : c0AllocMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0AllocMod_wf : ∀ f ∈ c0AllocMod.fns, f.Wf := by
  intro f hf
  simp only [c0AllocMod, List.mem_append] at hf
  rcases hf with hb | hs
  · exact c0BuddyMod_wf f hb
  · exact fns_wf f hs

end

end LeanQbe.T.Std.Alloc.Src.Slab
