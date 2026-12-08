/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab

/-!
# `C0Alloc` Internal C0 Header (`Std/Alloc/Src/Header.lean`)

Registers `c0_header! "c0_alloc_internal.h"` with the unified out-of-band `PageMeta` layout:
- `C0PageMeta` (`48` B, naturally aligned, `0` padding bytes, `bm[4]` slab bitmap + index DLL +
  run/slab metadata — 100% Phase 1b compatible)
- `C0HeapHdr` (`80` B scalar prefix matching `C0Heap` offsets `0..79` for `c0_record_bytes!`)
- `C0Heap` (`272` B = `17 × 16` B, 16-byte aligned, `buddy_head[24]` + `slab_head[23]` + `flags`)
- `_Static_assert` layout verification on every struct size and field offset.

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "c0_alloc_internal.h" "
#define C0_PAGE_SHIFT     12ULL
#define C0_PAGE_SIZE      4096ULL
#define C0_PAGE_MASK      4095ULL
#define C0_NUM_ORDERS     24u
#define C0_NUM_CLASSES    23u
#define C0_NIL_PAGE       0xFFFFFFFFu
#define C0_MAX_PAGES      0x7FFFFFFFu

#define C0_PAGE_INTERIOR  0u
#define C0_PAGE_FREE      1u
#define C0_PAGE_LARGE     2u
#define C0_PAGE_SLAB      3u

#define C0_FREE_OK        0u
#define C0_FREE_OOB       1u
#define C0_FREE_UNALIGNED 2u
#define C0_FREE_DOUBLE    3u

typedef struct {
  u64 bm[4];
  u32 next_page;
  u32 prev_page;
  u32 run_pages;
  u16 free_cnt;
  u8  state;
  u8  sc_or_ord;
} C0PageMeta;

typedef struct {
  u64 pool_base;
  u64 pool_cap;
  u64 meta_ptr;
  u64 data_base;
  u64 data_end;
  u64 buddy_nonempty;
  u64 slab_nonempty;
  u64 live_allocs;
  u64 live_bytes;
  u32 num_pages;
  u32 free_pages;
} C0HeapHdr;

typedef struct {
  u64 pool_base;
  u64 pool_cap;
  u64 meta_ptr;
  u64 data_base;
  u64 data_end;
  u64 buddy_nonempty;
  u64 slab_nonempty;
  u64 live_allocs;
  u64 live_bytes;
  u32 num_pages;
  u32 free_pages;
  u32 buddy_head[24];
  u32 slab_head[23];
  u32 flags;
} C0Heap;

_Static_assert(sizeof(C0PageMeta) == 48, \"C0PageMeta must be 48 bytes\");
_Static_assert(offsetof(C0PageMeta, bm) == 0, \"C0PageMeta.bm offset\");
_Static_assert(offsetof(C0PageMeta, next_page) == 32, \"C0PageMeta.next_page offset\");
_Static_assert(offsetof(C0PageMeta, prev_page) == 36, \"C0PageMeta.prev_page offset\");
_Static_assert(offsetof(C0PageMeta, run_pages) == 40, \"C0PageMeta.run_pages offset\");
_Static_assert(offsetof(C0PageMeta, free_cnt) == 44, \"C0PageMeta.free_cnt offset\");
_Static_assert(offsetof(C0PageMeta, state) == 46, \"C0PageMeta.state offset\");
_Static_assert(offsetof(C0PageMeta, sc_or_ord) == 47, \"C0PageMeta.sc_or_ord offset\");

_Static_assert(sizeof(C0HeapHdr) == 80, \"C0HeapHdr must be 80 bytes\");
_Static_assert(sizeof(C0Heap) == 272, \"C0Heap must be 272 bytes\");
_Static_assert(offsetof(C0Heap, pool_base) == 0, \"C0Heap.pool_base offset\");
_Static_assert(offsetof(C0Heap, pool_cap) == 8, \"C0Heap.pool_cap offset\");
_Static_assert(offsetof(C0Heap, meta_ptr) == 16, \"C0Heap.meta_ptr offset\");
_Static_assert(offsetof(C0Heap, data_base) == 24, \"C0Heap.data_base offset\");
_Static_assert(offsetof(C0Heap, data_end) == 32, \"C0Heap.data_end offset\");
_Static_assert(offsetof(C0Heap, buddy_nonempty) == 40, \"C0Heap.buddy_nonempty offset\");
_Static_assert(offsetof(C0Heap, slab_nonempty) == 48, \"C0Heap.slab_nonempty offset\");
_Static_assert(offsetof(C0Heap, live_allocs) == 56, \"C0Heap.live_allocs offset\");
_Static_assert(offsetof(C0Heap, live_bytes) == 64, \"C0Heap.live_bytes offset\");
_Static_assert(offsetof(C0Heap, num_pages) == 72, \"C0Heap.num_pages offset\");
_Static_assert(offsetof(C0Heap, free_pages) == 76, \"C0Heap.free_pages offset\");
_Static_assert(offsetof(C0Heap, buddy_head) == 80, \"C0Heap.buddy_head offset\");
_Static_assert(offsetof(C0Heap, slab_head) == 176, \"C0Heap.slab_head offset\");
_Static_assert(offsetof(C0Heap, flags) == 268, \"C0Heap.flags offset\");
"

end

end LeanQbe.T.Std.Alloc.Src
