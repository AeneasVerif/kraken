/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# `C0RingBuf`: Verified Bounded Circular Deque (`Std/Containers/Src/RingBuf.lean`)

Caller-backed fixed-capacity circular buffer (`C0RingBuf`, 32 bytes, naturally aligned) with:
- Division-free, overflow-free modular index arithmetic (`tail_room = cap - head`)
- Double-ended queue operations: `init`, `clear`, `len`, `cap`, `empty`, `full`,
  `push_back`, `pop_front`, `peek_front`, `peek_at`, `push_front`, `pop_back`
- Bytecode/harness drivers `c0_ring_exec` (4-arg `NativeProc`) and `c0_ring_fi6` (6-arg
  `FastInterp` `Verified6` entrypoint).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.RingBuf

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src

@[expose] public section

c0_header! "c0_std_ringbuf.h" "
typedef struct {
  u64 data;
  u64 cap;
  u64 head;
  u64 len;
} C0RingBuf;

_Static_assert(sizeof(C0RingBuf) == 32, \"C0RingBuf must be 32 bytes\");
_Static_assert(offsetof(C0RingBuf, data) == 0, \"C0RingBuf.data offset\");
_Static_assert(offsetof(C0RingBuf, cap) == 8, \"C0RingBuf.cap offset\");
_Static_assert(offsetof(C0RingBuf, head) == 16, \"C0RingBuf.head offset\");
_Static_assert(offsetof(C0RingBuf, len) == 24, \"C0RingBuf.len offset\");
"

c0_alloc_c0! c0RingBuf "
#include \"c0.h\"
#include \"c0_std_ringbuf.h\"

void c0_ring_init(C0RingBuf* r, u64* data, u64 cap) {
  r->data = (u64)data;
  r->cap = cap;
  r->head = 0ULL;
  r->len = 0ULL;
}

void c0_ring_clear(C0RingBuf* r) {
  r->head = 0ULL;
  r->len = 0ULL;
}

u64 c0_ring_len(C0RingBuf* r) {
  return r->len;
}

u64 c0_ring_cap(C0RingBuf* r) {
  return r->cap;
}

u64 c0_ring_empty(C0RingBuf* r) {
  if (r->len == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 c0_ring_full(C0RingBuf* r) {
  if (r->len >= r->cap) {
    return 1ULL;
  }
  return 0ULL;
}

u64 c0_ring_push_back(C0RingBuf* r, u64 val) {
  u64 cap = r->cap;
  u64 len = r->len;
  if (len >= cap) {
    return 0ULL;
  }
  u64 head = r->head;
  u64 rem = cap - head;
  u64 pos = 0ULL;
  if (len < rem) {
    pos = head + len;
  } else {
    pos = len - rem;
  }
  u64* d = (u64*)(r->data);
  d[pos] = val;
  r->len = len + 1ULL;
  return 1ULL;
}

u64 c0_ring_pop_front(C0RingBuf* r, u64* out) {
  u64 len = r->len;
  if (len == 0ULL) {
    return 0ULL;
  }
  u64 cap = r->cap;
  u64 head = r->head;
  u64* d = (u64*)(r->data);
  *out = d[head];
  u64 nh = head + 1ULL;
  if (nh >= cap) {
    r->head = 0ULL;
  } else {
    r->head = nh;
  }
  r->len = len - 1ULL;
  return 1ULL;
}

u64 c0_ring_peek_front(C0RingBuf* r, u64* out) {
  if (r->len == 0ULL) {
    return 0ULL;
  }
  u64* d = (u64*)(r->data);
  *out = d[r->head];
  return 1ULL;
}

u64 c0_ring_peek_at(C0RingBuf* r, u64 idx, u64* out) {
  if (idx >= r->len) {
    return 0ULL;
  }
  u64 rem = r->cap - r->head;
  u64 pos = 0ULL;
  if (idx < rem) {
    pos = r->head + idx;
  } else {
    pos = idx - rem;
  }
  u64* d = (u64*)(r->data);
  *out = d[pos];
  return 1ULL;
}

u64 c0_ring_push_front(C0RingBuf* r, u64 val) {
  u64 cap = r->cap;
  u64 len = r->len;
  if (len >= cap) {
    return 0ULL;
  }
  u64 head = r->head;
  u64 nh = 0ULL;
  if (head == 0ULL) {
    nh = cap - 1ULL;
  } else {
    nh = head - 1ULL;
  }
  u64* d = (u64*)(r->data);
  d[nh] = val;
  r->head = nh;
  r->len = len + 1ULL;
  return 1ULL;
}

u64 c0_ring_pop_back(C0RingBuf* r, u64* out) {
  u64 len = r->len;
  if (len == 0ULL) {
    return 0ULL;
  }
  u64 last = len - 1ULL;
  u64 cap = r->cap;
  u64 head = r->head;
  u64 rem = cap - head;
  u64 pos = 0ULL;
  if (last < rem) {
    pos = head + last;
  } else {
    pos = last - rem;
  }
  u64* d = (u64*)(r->data);
  *out = d[pos];
  r->len = last;
  return 1ULL;
}

u64 c0_ring_exec(u64 ops, u64 ops_len, u64 work, u64 work_cap) {
  if (work_cap < 568ULL) {
    if (work != 0ULL && work_cap >= 16ULL) {
      ((u64*)work)[0] = 0ULL;
      ((u64*)work)[1] = 0ULL;
    }
    return 0ULL;
  }
  C0RingBuf* r = (C0RingBuf*)(work + 16ULL);
  u64* tmp = (u64*)(work + 48ULL);
  u64* d = (u64*)(work + 56ULL);
  *tmp = 0ULL;
  c0_ring_init(r, d, 64ULL);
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
      res = c0_ring_push_back(r, arg);
    } else if (code == 1ULL) {
      *tmp = 0ULL;
      u64 ok = c0_ring_pop_front(r, tmp);
      res = ok ^ ((*tmp) * 3ULL);
    } else if (code == 2ULL) {
      res = c0_ring_push_front(r, arg);
    } else if (code == 3ULL) {
      *tmp = 0ULL;
      u64 ok = c0_ring_pop_back(r, tmp);
      res = ok ^ ((*tmp) * 5ULL);
    } else if (code == 4ULL) {
      *tmp = 0ULL;
      u64 ok = c0_ring_peek_front(r, tmp);
      res = ok ^ ((*tmp) * 7ULL);
    } else if (code == 5ULL) {
      *tmp = 0ULL;
      u64 ok = c0_ring_peek_at(r, arg, tmp);
      res = ok ^ ((*tmp) * 11ULL);
    } else if (code == 6ULL) {
      c0_ring_clear(r);
      res = 1ULL;
    } else {
      u64 e = c0_ring_empty(r);
      u64 fl = c0_ring_full(r);
      res = c0_ring_len(r) ^ (e << 32ULL) ^ (fl << 33ULL);
    }
    acc = (acc * 1315423911ULL) ^ (res + (oi * 17ULL) + 1ULL);
    oi = oi + 1ULL;
  }
  ((u64*)work)[0] = acc;
  ((u64*)work)[1] = c0_ring_len(r);
  return acc;
}

u64 c0_ring_fi6(u64 p1, u64 l1, u64 p2, u64 l2, u64 po, u64 outlen) {
  u64 acc = c0_ring_exec(p1, l1, p2, l2);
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

def c0RingBufMod : Module :=
  { fns := c0RingBuf_fns }

theorem c0RingBufMod_exits : c0RingBufMod.exits = [] := rfl

theorem c0RingBufMod_fns_wf : ∀ fn ∈ c0RingBufMod.fns, fn.Wf := by
  intro fn hfn
  simp only [c0RingBufMod, c0RingBuf_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_ring_init_wf
  · exact c0_ring_clear_wf
  · exact c0_ring_len_wf
  · exact c0_ring_cap_wf
  · exact c0_ring_empty_wf
  · exact c0_ring_full_wf
  · exact c0_ring_push_back_wf
  · exact c0_ring_pop_front_wf
  · exact c0_ring_peek_front_wf
  · exact c0_ring_peek_at_wf
  · exact c0_ring_push_front_wf
  · exact c0_ring_pop_back_wf
  · exact c0_ring_exec_wf
  · exact c0_ring_fi6_wf

theorem c0RingBufMod_checkAcyclic : c0RingBufMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

end

end LeanQbe.T.Std.Containers.Src.RingBuf
