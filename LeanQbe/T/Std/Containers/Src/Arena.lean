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
# Verified `C0Alloc`-Backed Bump-Pointer Arena (`Std/Containers/Src/Arena.lean`)

Linked-chunk bump-pointer arena in Extended C0 (`<= 4` args, acyclic, `0` externs, `0` exits,
UBSan-clean C99, `FastInterp` base-0 safe) linking `C0Alloc` (`c0_malloc`, `c0_free`):
- `c0_arena_init`: initialize empty arena with clamped 16B-aligned chunk capacity (`>= 64 B`)
- `c0_arena_alloc`: O(1) bump-pointer fast path, `c0_malloc` chunk growth on demand (OOM-safe)
- `c0_arena_mark`: capture current `(head_chunk, used)` LIFO checkpoint
- `c0_arena_reset`: LIFO rewind freeing popped chunks via `c0_free` and restoring `head->used`
- `c0_arena_free`: release all chunks back to `C0Alloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.Arena

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Src.Slab

@[expose] public section

c0_header! "c0_std_arena.h" "
#define C0_ARENA_DEFAULT_CAP 4096ULL
#define C0_ARENA_MIN_CAP     64ULL
#define C0_ARENA_MAX_ALLOC   0xFFFFFFFFFFFFFFC0ULL

typedef C0_RET2(u64, u64) c0_arena_mark_t;

typedef struct {
  u64 head;
  u64 chunk_cap;
} C0Arena;

typedef struct {
  u64 next;
  u64 used;
  u64 cap;
  u64 _pad;
} C0ArenaChunk;

_Static_assert(sizeof(C0Arena) == 16, \"C0Arena must be 16 bytes\");
_Static_assert(offsetof(C0Arena, head) == 0, \"C0Arena.head offset\");
_Static_assert(offsetof(C0Arena, chunk_cap) == 8, \"C0Arena.chunk_cap offset\");

_Static_assert(sizeof(C0ArenaChunk) == 32, \"C0ArenaChunk must be 32 bytes\");
_Static_assert(offsetof(C0ArenaChunk, next) == 0, \"C0ArenaChunk.next offset\");
_Static_assert(offsetof(C0ArenaChunk, used) == 8, \"C0ArenaChunk.used offset\");
_Static_assert(offsetof(C0ArenaChunk, cap) == 16, \"C0ArenaChunk.cap offset\");
_Static_assert(offsetof(C0ArenaChunk, _pad) == 24, \"C0ArenaChunk._pad offset\");
"

c0_alloc_c0! c0_arena "
#include \"c0_alloc_internal.h\"
#include \"c0_std_arena.h\"

extern u64 c0_malloc(C0Heap *h, u64 sz);
extern void c0_free(C0Heap *h, u64 p);

void c0_arena_init(C0Arena *a, u64 chunk_cap) {
  u64 dcap = chunk_cap;
  if (dcap < C0_ARENA_MIN_CAP) {
    dcap = C0_ARENA_DEFAULT_CAP;
  }
  if (dcap > C0_ARENA_MAX_ALLOC) {
    dcap = C0_ARENA_MAX_ALLOC;
  }
  dcap = (dcap + 15ULL) & ~15ULL;
  a->head = 0ULL;
  a->chunk_cap = dcap;
}

u64 c0_arena_alloc(C0Heap *h, C0Arena *a, u64 sz) {
  if (sz > C0_ARENA_MAX_ALLOC) {
    return 0ULL;
  }
  u64 asz = (sz == 0ULL) ? 16ULL : ((sz + 15ULL) & ~15ULL);
  u64 cur_addr = a->head;
  if (cur_addr != 0ULL) {
    C0ArenaChunk *cur = (C0ArenaChunk *)cur_addr;
    if (cur->used <= cur->cap && asz <= cur->cap - cur->used) {
      u64 ptr = cur_addr + 32ULL + cur->used;
      cur->used = cur->used + asz;
      return ptr;
    }
  }
  u64 ccap = a->chunk_cap;
  if (asz > ccap) {
    ccap = asz;
  }
  u64 blk = c0_malloc(h, 32ULL + ccap);
  if (blk == 0ULL) {
    return 0ULL;
  }
  C0ArenaChunk *nc = (C0ArenaChunk *)blk;
  nc->next = cur_addr;
  nc->used = asz;
  nc->cap = ccap;
  nc->_pad = 0ULL;
  a->head = blk;
  return blk + 32ULL;
}

c0_arena_mark_t c0_arena_mark(C0Arena *a) {
  u64 cur_addr = a->head;
  if (cur_addr == 0ULL) {
    return C0_TUP2(c0_arena_mark_t, 0ULL, 0ULL);
  }
  C0ArenaChunk *cur = (C0ArenaChunk *)cur_addr;
  return C0_TUP2(c0_arena_mark_t, cur_addr, cur->used);
}

void c0_arena_reset(C0Heap *h, C0Arena *a, u64 mark_chunk, u64 mark_used) {
  u64 cur_addr = a->head;
  while (cur_addr != 0ULL && cur_addr != mark_chunk) {
    C0ArenaChunk *cur = (C0ArenaChunk *)cur_addr;
    u64 nxt = cur->next;
    c0_free(h, cur_addr);
    cur_addr = nxt;
  }
  a->head = cur_addr;
  if (cur_addr != 0ULL) {
    C0ArenaChunk *cur = (C0ArenaChunk *)cur_addr;
    cur->used = mark_used;
  }
}

void c0_arena_free(C0Heap *h, C0Arena *a) {
  c0_arena_reset(h, a, 0ULL, 0ULL);
}
"

/-- Closed acyclic `LeanQbe.T.Module` linking `c0AllocMod` (`27` fns) + `c0_arena_fns` (`5` fns). -/
def c0ArenaMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ c0_arena_fns, externs := [], exits := [] }

end

public section

theorem c0ArenaMod_fns : c0ArenaMod.fns = c0AllocMod.fns ++ c0_arena_fns := rfl

theorem c0ArenaMod_externs : c0ArenaMod.externs = [] := rfl

theorem c0ArenaMod_noExit : c0ArenaMod.exits = [] := rfl

theorem c0ArenaMod_checkAcyclic : c0ArenaMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0ArenaMod_wf : ∀ f ∈ c0ArenaMod.fns, f.Wf := by
  intro f hf
  simp only [c0ArenaMod, List.mem_append] at hf
  rcases hf with ha | hb
  · exact c0AllocMod_wf f ha
  · exact fns_wf f hb

end

end LeanQbe.T.Std.Containers.Src.Arena
