/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab

/-!
# Growable Multi-Region Allocator & RC Header C0 Definitions (`Std/Alloc/Growable/Src/Header.lean`)

Registers `c0_header! "c0_growable_alloc.h"` with:
- `C0MultiHeap` (`1552` B, naturally 8-byte aligned, `0` padding bytes): up to `64` independent
  `C0Heap` regions (`heaps[64]`, `bases[64]`, `ends[64]`, `num_regions`, `active`), enabling
  `O(1)` active-region allocation and unbounded multi-region growth beyond fixed single slabs
  while preserving `C0Heap` base-0 `pad = 16` non-NULL safety for `FastInterp`.
- `lean_object`-compatible RC header bit constants matching `Logic.Rep.RcOwned.LeanObjHdr`.

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "c0_growable_alloc.h" "
#define C0_MHEAP_MAX_REGIONS 64ULL
#define C0_RC_SCALAR_MASK    1ULL
#define C0_RC_PERSISTENT     0u
#define C0_RC_EXCL           1u

typedef struct {
  u64 num_regions;
  u64 active;
  u64 heaps[64];
  u64 bases[64];
  u64 ends[64];
} C0MultiHeap;

_Static_assert(sizeof(C0MultiHeap) == 1552, \"C0MultiHeap must be 1552 bytes\");
_Static_assert(offsetof(C0MultiHeap, num_regions) == 0, \"C0MultiHeap.num_regions offset\");
_Static_assert(offsetof(C0MultiHeap, active) == 8, \"C0MultiHeap.active offset\");
_Static_assert(offsetof(C0MultiHeap, heaps) == 16, \"C0MultiHeap.heaps offset\");
_Static_assert(offsetof(C0MultiHeap, bases) == 528, \"C0MultiHeap.bases offset\");
_Static_assert(offsetof(C0MultiHeap, ends) == 1040, \"C0MultiHeap.ends offset\");
"

end

end LeanQbe.T.Std.Alloc.Growable.Src
