/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.Header
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# Lean 4 Kernel `buffer<T, N>` & RC-Aware `obj_buffer<N>` (`Examples/LeanKernel/Runtime/Buffer`)

Stack-inline + `C0MultiHeap`-spilling dynamic buffers matching Lean 4 `src/runtime/buffer.h`:
- `cpp0_header! "lk_buffer.hpp"`:
  - `LkU64Buf`: flat C0-compatible 8-element inline `u64` buffer with heap spill.
  - `lean::buffer<T, N>`: non-copyable RAII template for trivially copyable / POD element types
    `T` with `T m_inline[N]` inline storage, automatic `C0MultiHeap` spill/doubling on
    `reserve`/`push_back`, OOM rollback, and scope-exit `~buffer()` spill reclamation (use
    `lean::obj_buffer<N>` for RC-managed `LkObj` handles).
  - `lean::obj_buffer<N>`: non-copyable RC-aware `LkObj` handle buffer backed by `LkRuntime *`,
    managing `lk_inc`/`lk_dec` on `push_back_borrowed`, `push_back_owned` (including OOM drop),
    `pop_back`, `clear`, and `~obj_buffer()` for zero-leak RAII lifecycle.
- `lk_cpp0! lkBufferSrc`: `extern "C"` flat `LkU64Buf` API (`lk_buf8_*`) plus C++0 template
  verification harnesses (`lk_cpp_buffer_u64_test`, `lk_cpp_buffer_u32_test`,
  `lk_cpp_obj_buffer_raii_test`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.Buffer

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

cpp0_header! "lk_buffer.hpp" "
#ifndef LK_BUFFER_HPP
#define LK_BUFFER_HPP

#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern \"C\" {
  u64 c0_mheap_malloc(C0MultiHeap * mh, u64 sz);
  void c0_mheap_free(C0MultiHeap * mh, u64 p);
  void lk_inc(u64 o);
  u32 lk_dec(LkRuntime * rt, u64 o);
}

typedef struct {
  u64 * data;
  u64   size;
  u64   cap;
  u64   inline_buf[8];
} LkU64Buf;

_Static_assert(sizeof(LkU64Buf) == 88, \"LkU64Buf size\");
_Static_assert(offsetof(LkU64Buf, data) == 0, \"LkU64Buf.data\");
_Static_assert(offsetof(LkU64Buf, size) == 8, \"LkU64Buf.size\");
_Static_assert(offsetof(LkU64Buf, cap) == 16, \"LkU64Buf.cap\");
_Static_assert(offsetof(LkU64Buf, inline_buf) == 24, \"LkU64Buf.inline_buf\");

namespace lean {

/* Trivially copyable / POD element buffer (use `obj_buffer<N>` for RC `LkObj` handles). */
template <typename T, u64 N>
class buffer {
  static_assert(N > 0ULL, \"buffer inline capacity must be positive\");

private:
  C0MultiHeap * m_mh;
  T * m_heap;
  u64 m_size;
  u64 m_cap;
  T m_inline[N];

public:
  inline buffer(C0MultiHeap * mh)
      : m_mh(mh), m_heap(nullptr), m_size(0ULL), m_cap(N) {}

  buffer(const buffer &) = delete;
  buffer & operator=(const buffer &) = delete;

  inline ~buffer() {
    if (m_heap != nullptr) {
      c0_mheap_free(m_mh, reinterpret_cast<u64>(m_heap));
      m_heap = nullptr;
    }
  }

  inline u64 size(void) const { return m_size; }
  inline u64 capacity(void) const { return m_cap; }
  inline bool empty(void) const { return m_size == 0ULL; }
  inline bool is_spilled(void) const { return m_heap != nullptr; }
  inline T get(u64 idx) const {
    return (m_heap != nullptr) ? m_heap[idx] : m_inline[idx];
  }
  inline void set(u64 idx, T val) {
    if (m_heap != nullptr) {
      m_heap[idx] = val;
    } else {
      m_inline[idx] = val;
    }
  }

  inline bool reserve(u64 want) {
    if (want <= m_cap) {
      return true;
    }
    if (want > 0x10000000ULL) {
      return false;
    }
    u64 new_cap = (m_cap == 0ULL) ? 8ULL : (m_cap * 2ULL);
    if (new_cap < m_cap || new_cap > 0x10000000ULL) {
      new_cap = 0x10000000ULL;
    }
    if (new_cap < want) {
      new_cap = want;
    }
    u64 bytes = new_cap * sizeof(T);
    u64 raw = c0_mheap_malloc(m_mh, bytes);
    if (raw == 0ULL) {
      return false;
    }
    T * next = reinterpret_cast<T *>(raw);
    if (m_heap != nullptr) {
      for (u64 i = 0ULL; i < m_size; i++) {
        next[i] = m_heap[i];
      }
      c0_mheap_free(m_mh, reinterpret_cast<u64>(m_heap));
    } else {
      for (u64 i = 0ULL; i < m_size; i++) {
        next[i] = m_inline[i];
      }
    }
    m_heap = next;
    m_cap = new_cap;
    return true;
  }

  inline bool push_back(T val) {
    if (m_size == m_cap) {
      u64 grow = (m_cap == 0ULL) ? 8ULL : (m_cap * 2ULL);
      if (!reserve(grow)) {
        return false;
      }
    }
    if (m_heap != nullptr) {
      m_heap[m_size] = val;
    } else {
      m_inline[m_size] = val;
    }
    m_size += 1ULL;
    return true;
  }

  inline void pop_back(void) {
    if (m_size > 0ULL) {
      m_size -= 1ULL;
    }
  }

  inline void clear(void) {
    m_size = 0ULL;
  }
};

template <u64 N>
class obj_buffer {
  static_assert(N > 0ULL, \"obj_buffer inline capacity must be positive\");

private:
  LkRuntime * m_rt;
  u64 * m_heap;
  u64 m_size;
  u64 m_cap;
  u64 m_inline[N];

public:
  inline obj_buffer(LkRuntime * rt)
      : m_rt(rt), m_heap(nullptr), m_size(0ULL), m_cap(N) {}

  obj_buffer(const obj_buffer &) = delete;
  obj_buffer & operator=(const obj_buffer &) = delete;

  inline ~obj_buffer() {
    if (m_heap != nullptr) {
      for (u64 i = 0ULL; i < m_size; i++) {
        lk_dec(m_rt, m_heap[i]);
      }
      c0_mheap_free(&m_rt->mh, reinterpret_cast<u64>(m_heap));
      m_heap = nullptr;
    } else {
      for (u64 i = 0ULL; i < m_size; i++) {
        lk_dec(m_rt, m_inline[i]);
      }
    }
    m_size = 0ULL;
  }

  inline u64 size(void) const { return m_size; }
  inline u64 capacity(void) const { return m_cap; }
  inline bool empty(void) const { return m_size == 0ULL; }
  inline bool is_spilled(void) const { return m_heap != nullptr; }
  inline u64 * data(void) { return (m_heap != nullptr) ? m_heap : m_inline; }
  inline const u64 * data(void) const { return (m_heap != nullptr) ? m_heap : m_inline; }
  inline u64 get(u64 idx) const {
    return (m_heap != nullptr) ? m_heap[idx] : m_inline[idx];
  }
  inline void set_owned(u64 idx, u64 o) {
    u64 * p = (m_heap != nullptr) ? m_heap : m_inline;
    u64 old = p[idx];
    p[idx] = o;
    lk_dec(m_rt, old);
  }
  inline void shrink(u64 new_sz) {
    while (m_size > new_sz) {
      pop_back();
    }
  }

  inline void clear(void) {
    if (m_heap != nullptr) {
      for (u64 i = 0ULL; i < m_size; i++) {
        lk_dec(m_rt, m_heap[i]);
      }
    } else {
      for (u64 i = 0ULL; i < m_size; i++) {
        lk_dec(m_rt, m_inline[i]);
      }
    }
    m_size = 0ULL;
  }

  inline void pop_back(void) {
    if (m_size > 0ULL) {
      m_size -= 1ULL;
      u64 v = (m_heap != nullptr) ? m_heap[m_size] : m_inline[m_size];
      lk_dec(m_rt, v);
    }
  }

  inline bool reserve(u64 want) {
    if (want <= m_cap) {
      return true;
    }
    if (want > 0x10000000ULL) {
      return false;
    }
    u64 new_cap = (m_cap == 0ULL) ? 8ULL : (m_cap * 2ULL);
    if (new_cap < m_cap || new_cap > 0x10000000ULL) {
      new_cap = 0x10000000ULL;
    }
    if (new_cap < want) {
      new_cap = want;
    }
    u64 raw = c0_mheap_malloc(&m_rt->mh, new_cap << 3ULL);
    if (raw == 0ULL) {
      return false;
    }
    u64 * next = reinterpret_cast<u64 *>(raw);
    if (m_heap != nullptr) {
      for (u64 i = 0ULL; i < m_size; i++) {
        next[i] = m_heap[i];
      }
      c0_mheap_free(&m_rt->mh, reinterpret_cast<u64>(m_heap));
    } else {
      for (u64 i = 0ULL; i < m_size; i++) {
        next[i] = m_inline[i];
      }
    }
    m_heap = next;
    m_cap = new_cap;
    return true;
  }

  inline bool push_back_owned(u64 o) {
    if (m_size == m_cap) {
      u64 grow = (m_cap == 0ULL) ? 8ULL : (m_cap * 2ULL);
      if (!reserve(grow)) {
        lk_dec(m_rt, o);
        return false;
      }
    }
    if (m_heap != nullptr) {
      m_heap[m_size] = o;
    } else {
      m_inline[m_size] = o;
    }
    m_size += 1ULL;
    return true;
  }

  inline bool push_back_borrowed(u64 o) {
    lk_inc(o);
    return push_back_owned(o);
  }
};

} // namespace lean

#endif
"

lk_cpp0! lkBufferSrc "
#include \"lk_buffer.hpp\"

extern \"C\" {
  u64 lk_alloc_ctor(LkRuntime * rt, u32 tag, u32 num_objs, u32 scalar_sz);
  u64 lk_ctor_get_uint64(u64 o, u32 off);
  void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
}

extern \"C\" void lk_buf8_init(LkU64Buf * b) {
  b->data = nullptr;
  b->size = 0ULL;
  b->cap = 8ULL;
}

extern \"C\" u64 lk_buf8_push(C0MultiHeap * mh, LkU64Buf * b, u64 val) {
  if (b->size == b->cap) {
    u64 new_cap = (b->cap == 0ULL) ? 8ULL : (b->cap * 2ULL);
    if (new_cap < b->cap || new_cap > 0x10000000ULL) {
      return 0ULL;
    }
    u64 raw = c0_mheap_malloc(mh, new_cap << 3ULL);
    if (raw == 0ULL) {
      return 0ULL;
    }
    u64 * next = reinterpret_cast<u64 *>(raw);
    if (b->data != nullptr) {
      for (u64 i = 0ULL; i < b->size; i++) {
        next[i] = b->data[i];
      }
      c0_mheap_free(mh, reinterpret_cast<u64>(b->data));
    } else {
      for (u64 i = 0ULL; i < b->size; i++) {
        next[i] = b->inline_buf[i];
      }
    }
    b->data = next;
    b->cap = new_cap;
  }
  if (b->data != nullptr) {
    b->data[b->size] = val;
  } else {
    b->inline_buf[b->size] = val;
  }
  b->size += 1ULL;
  return 1ULL;
}

extern \"C\" u64 lk_buf8_pop(LkU64Buf * b) {
  if (b->size == 0ULL) {
    return 0ULL;
  }
  b->size -= 1ULL;
  return (b->data != nullptr) ? b->data[b->size] : b->inline_buf[b->size];
}

extern \"C\" u64 lk_buf8_get(LkU64Buf * b, u64 idx) {
  if (idx >= b->size) {
    return 0ULL;
  }
  return (b->data != nullptr) ? b->data[idx] : b->inline_buf[idx];
}

extern \"C\" void lk_buf8_destroy(C0MultiHeap * mh, LkU64Buf * b) {
  if (b->data != nullptr) {
    c0_mheap_free(mh, reinterpret_cast<u64>(b->data));
  }
  b->data = nullptr;
  b->size = 0ULL;
  b->cap = 8ULL;
}

extern \"C\" u64 lk_cpp_buffer_u64_test(C0MultiHeap * mh, u64 count) {
  lean::buffer<u64, 4ULL> buf(mh);
  if (!buf.empty() || buf.is_spilled() || buf.capacity() != 4ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  for (u64 i = 0ULL; i < count; i++) {
    if (!buf.push_back(i * 3ULL + 7ULL)) {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
  }
  if (buf.size() != count) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  bool expect_spill = (count > 4ULL);
  if (buf.is_spilled() != expect_spill) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  if (count > 0ULL) {
    buf.set(0ULL, buf.get(0ULL) + 1ULL);
    buf.set(0ULL, buf.get(0ULL) - 1ULL);
  }
  u64 sum = 0ULL;
  for (u64 i = 0ULL; i < buf.size(); i++) {
    sum += buf.get(i);
  }
  if (count > 0ULL) {
    buf.pop_back();
    if (buf.size() != count - 1ULL) {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
  }
  buf.clear();
  if (!buf.empty()) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  return sum;
}

extern \"C\" u64 lk_cpp_buffer_u32_test(C0MultiHeap * mh, u64 count) {
  lean::buffer<u32, 4ULL> buf(mh);
  for (u64 i = 0ULL; i < count; i++) {
    u32 v = static_cast<u32>(i * 5ULL + 1ULL);
    if (!buf.push_back(v)) {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
  }
  if (buf.size() != count) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  bool expect_spill = (count > 4ULL);
  if (buf.is_spilled() != expect_spill) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 sum = 0ULL;
  for (u64 i = 0ULL; i < buf.size(); i++) {
    sum += static_cast<u64>(buf.get(i));
  }
  if (count > 0ULL) {
    buf.pop_back();
  }
  return sum;
}

extern \"C\" u64 lk_cpp_obj_buffer_raii_test(LkRuntime * rt, u64 count) {
  u64 ok = 1ULL;
  {
    lean::obj_buffer<4ULL> ob(rt);
    if (!ob.empty() || ob.is_spilled() || ob.capacity() != 4ULL) {
      return 0ULL;
    }
    for (u64 i = 0ULL; i < count; i++) {
      u64 obj = lk_alloc_ctor(rt, static_cast<u32>(i & 15ULL), 0u, 8u);
      if (obj == 0ULL) {
        return 0ULL;
      }
      lk_ctor_set_uint64(obj, 0u, i * 11ULL + 3ULL);
      if (!ob.push_back_owned(obj)) {
        return 0ULL;
      }
    }
    if (count > 0ULL) {
      u64 shared = ob.get(0ULL);
      if (!ob.push_back_borrowed(shared)) {
        return 0ULL;
      }
      if (!ob.push_back_borrowed(shared)) {
        return 0ULL;
      }
    }
    u64 expected_sz = (count > 0ULL) ? (count + 2ULL) : 0ULL;
    if (ob.size() != expected_sz) {
      ok = 0ULL;
    }
    if (expected_sz > 4ULL && !ob.is_spilled()) {
      ok = 0ULL;
    }
    for (u64 i = 0ULL; i < count; i++) {
      u64 got = lk_ctor_get_uint64(ob.get(i), 0u);
      if (got != i * 11ULL + 3ULL) {
        ok = 0ULL;
      }
    }
    if (count > 0ULL) {
      if (ob.get(count) != ob.get(0ULL) || ob.get(count + 1ULL) != ob.get(0ULL)) {
        ok = 0ULL;
      }
      ob.pop_back();
      ob.pop_back();
    }
    if (ob.size() != count || rt->live_objs != count) {
      ok = 0ULL;
    }
  }
  if (rt->live_objs != 0ULL) {
    return 0ULL;
  }
  return ok;
}
"

/-- All `Buffer` runtime & template verification functions. -/
@[expose] def lkBuffer_fns : List Fn :=
  lkBufferSrc_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkLeanObjMod` + `lkBuffer_fns`. -/
@[expose] def lkBufferMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkBuffer_fns, externs := [], exits := [] }

end

#guard lkBuffer_fns.length > 0
#guard (lkBufferMod.fns.map Fn.name).eraseDups.length == lkBufferMod.fns.length
#guard lkBufferMod.checkAcyclic == true
#guard lkBufferMod.fns.all (fun f => f.as.length <= 4)

public section

theorem lkBufferMod_checkAcyclic : lkBufferMod.checkAcyclic = true := by t_kernel_rfl

theorem lkBuffer_fns_wf : ∀ f ∈ lkBuffer_fns, f.Wf :=
  lkBufferSrc_fns_wf

theorem lkBufferMod_wf : ∀ f ∈ lkBufferMod.fns, f.Wf := by
  intro f hf
  simp only [lkBufferMod, List.mem_append] at hf
  rcases hf with hl | hb
  · exact lkLeanObjMod_wf f hl
  · exact lkBuffer_fns_wf f hb

end

end LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
