/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Src.RingBuf
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# `C0BinHeap`: Verified Array-Backed Min-Heap (`Std/Containers/Src/BinaryHeap.lean`)

Caller-backed 0-indexed binary min-heap (`C0BinHeap`, 24 bytes, naturally aligned) with:
- Bottom-up `sift_up` and top-down `sift_down` (overflow-free `half = len >> 1ULL` loop bound)
- Priority queue & Floyd O(n) build-heap operations: `init`, `clear`, `len`, `empty`, `peek`,
  `push`, `pop`, `heapify`
- Bytecode/harness drivers `c0_bheap_exec` (4-arg `NativeProc`) and `c0_bheap_fi6` (6-arg
  `FastInterp` `Verified6` entrypoint)
- Combined P2 module `c0ContainersP2Mod` aggregating
  `c0BitSet_fns ++ c0RingBuf_fns ++ c0BinaryHeap_fns`.

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.BinaryHeap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src

@[expose] public section

c0_header! "c0_std_binheap.h" "
typedef struct {
  u64 data;
  u64 len;
  u64 cap;
} C0BinHeap;

_Static_assert(sizeof(C0BinHeap) == 24, \"C0BinHeap must be 24 bytes\");
_Static_assert(offsetof(C0BinHeap, data) == 0, \"C0BinHeap.data offset\");
_Static_assert(offsetof(C0BinHeap, len) == 8, \"C0BinHeap.len offset\");
_Static_assert(offsetof(C0BinHeap, cap) == 16, \"C0BinHeap.cap offset\");
"

c0_alloc_c0! c0BinaryHeap "
#include \"c0.h\"
#include \"c0_std_binheap.h\"

void c0_bheap_init(C0BinHeap* h, u64* data, u64 cap) {
  h->data = (u64)data;
  h->len = 0ULL;
  h->cap = cap;
}

void c0_bheap_clear(C0BinHeap* h) {
  h->len = 0ULL;
}

u64 c0_bheap_len(C0BinHeap* h) {
  return h->len;
}

u64 c0_bheap_empty(C0BinHeap* h) {
  if (h->len == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 c0_bheap_peek(C0BinHeap* h, u64* out) {
  if (h->len == 0ULL) {
    return 0ULL;
  }
  u64* d = (u64*)(h->data);
  *out = d[0];
  return 1ULL;
}

void c0_bheap_sift_up(u64* data, u64 idx) {
  u64 i = idx;
  while (i > 0ULL) {
    u64 p = (i - 1ULL) >> 1ULL;
    u64 vi = data[i];
    u64 vp = data[p];
    if (vi < vp) {
      data[i] = vp;
      data[p] = vi;
      i = p;
    } else {
      return;
    }
  }
}

void c0_bheap_sift_down(u64* data, u64 len, u64 idx) {
  u64 half = len >> 1ULL;
  u64 i = idx;
  while (i < half) {
    u64 left = (i << 1ULL) + 1ULL;
    u64 best = left;
    u64 best_val = data[left];
    u64 right = left + 1ULL;
    if (right < len) {
      u64 rval = data[right];
      if (rval < best_val) {
        best = right;
        best_val = rval;
      }
    }
    u64 cur = data[i];
    if (best_val < cur) {
      data[i] = best_val;
      data[best] = cur;
      i = best;
    } else {
      return;
    }
  }
}

u64 c0_bheap_push(C0BinHeap* h, u64 val) {
  u64 n = h->len;
  if (n >= h->cap) {
    return 0ULL;
  }
  u64* d = (u64*)(h->data);
  d[n] = val;
  h->len = n + 1ULL;
  c0_bheap_sift_up(d, n);
  return 1ULL;
}

u64 c0_bheap_pop(C0BinHeap* h, u64* out) {
  u64 n = h->len;
  if (n == 0ULL) {
    return 0ULL;
  }
  u64* d = (u64*)(h->data);
  *out = d[0];
  u64 nn = n - 1ULL;
  h->len = nn;
  if (nn > 0ULL) {
    d[0] = d[nn];
    c0_bheap_sift_down(d, nn, 0ULL);
  }
  return 1ULL;
}

void c0_bheap_heapify(C0BinHeap* h) {
  u64 n = h->len;
  if (n <= 1ULL) {
    return;
  }
  u64* d = (u64*)(h->data);
  u64 i = n >> 1ULL;
  while (i > 0ULL) {
    i = i - 1ULL;
    c0_bheap_sift_down(d, n, i);
  }
}

u64 c0_bheap_exec(u64 ops, u64 ops_len, u64 work, u64 work_cap) {
  if (work_cap < 560ULL) {
    if (work != 0ULL && work_cap >= 16ULL) {
      ((u64*)work)[0] = 0ULL;
      ((u64*)work)[1] = 0ULL;
    }
    return 0ULL;
  }
  C0BinHeap* h = (C0BinHeap*)(work + 16ULL);
  u64* tmp = (u64*)(work + 40ULL);
  u64* d = (u64*)(work + 48ULL);
  *tmp = 0ULL;
  c0_bheap_init(h, d, 64ULL);
  u64 nops = ops_len >> 4ULL;
  u64* op_words = (u64*)ops;
  u64 acc = 0ULL;
  u64 oi = 0ULL;
  while (oi < nops) {
    u64 base = oi << 1ULL;
    u64 code = op_words[base];
    u64 arg = op_words[base + 1ULL];
    u64 res = 0ULL;
    if (code == 0ULL) {
      res = c0_bheap_push(h, arg);
    } else if (code == 1ULL) {
      *tmp = 0ULL;
      u64 ok = c0_bheap_pop(h, tmp);
      res = ok ^ ((*tmp) * 3ULL);
    } else if (code == 2ULL) {
      *tmp = 0ULL;
      u64 ok = c0_bheap_peek(h, tmp);
      res = ok ^ ((*tmp) * 5ULL);
    } else if (code == 3ULL) {
      c0_bheap_clear(h);
      res = 1ULL;
    } else if (code == 4ULL) {
      u64 n = h->len;
      if (n < h->cap) {
        d[n] = arg;
        h->len = n + 1ULL;
        res = 1ULL;
      } else {
        res = 0ULL;
      }
    } else if (code == 5ULL) {
      c0_bheap_heapify(h);
      res = 1ULL;
    } else {
      u64 e = c0_bheap_empty(h);
      res = c0_bheap_len(h) ^ (e << 32ULL);
    }
    acc = (acc * 1315423911ULL) ^ (res + (oi * 17ULL) + 1ULL);
    oi = oi + 1ULL;
  }
  ((u64*)work)[0] = acc;
  ((u64*)work)[1] = c0_bheap_len(h);
  return acc;
}

u64 c0_bheap_fi6(u64 p1, u64 l1, u64 p2, u64 l2, u64 po, u64 outlen) {
  u64 acc = c0_bheap_exec(p1, l1, p2, l2);
  if (outlen >= 16ULL) {
    if (l2 >= 16ULL) {
      ((u64*)po)[0] = ((u64*)p2)[0];
      ((u64*)po)[1] = ((u64*)p2)[1];
    } else {
      ((u64*)po)[0] = 0ULL;
      ((u64*)po)[1] = 0ULL;
    }
  }
  return acc;
}
"

def c0BinaryHeapMod : Module :=
  { fns := c0BinaryHeap_fns }

theorem c0BinaryHeapMod_exits : c0BinaryHeapMod.exits = [] := rfl

theorem c0BinaryHeapMod_fns_wf : ∀ fn ∈ c0BinaryHeapMod.fns, fn.Wf := by
  intro fn hfn
  simp only [c0BinaryHeapMod, c0BinaryHeap_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_bheap_init_wf
  · exact c0_bheap_clear_wf
  · exact c0_bheap_len_wf
  · exact c0_bheap_empty_wf
  · exact c0_bheap_peek_wf
  · exact c0_bheap_sift_up_wf
  · exact c0_bheap_sift_down_wf
  · exact c0_bheap_push_wf
  · exact c0_bheap_pop_wf
  · exact c0_bheap_heapify_wf
  · exact c0_bheap_exec_wf
  · exact c0_bheap_fi6_wf

theorem c0BinaryHeapMod_checkAcyclic : c0BinaryHeapMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

def c0ContainersP2Mod : Module :=
  { fns := BitSet.c0BitSet_fns ++ RingBuf.c0RingBuf_fns ++ c0BinaryHeap_fns }

theorem c0ContainersP2Mod_exits : c0ContainersP2Mod.exits = [] := rfl

theorem c0ContainersP2Mod_fns_wf : ∀ fn ∈ c0ContainersP2Mod.fns, fn.Wf := by
  intro fn hfn
  simp only [c0ContainersP2Mod, List.mem_append] at hfn
  rcases hfn with (h1 | h2) | h3
  · exact BitSet.c0BitSetMod_fns_wf fn h1
  · exact RingBuf.c0RingBufMod_fns_wf fn h2
  · exact c0BinaryHeapMod_fns_wf fn h3

theorem c0ContainersP2Mod_checkAcyclic : c0ContainersP2Mod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

end

end LeanQbe.T.Std.Containers.Src.BinaryHeap
