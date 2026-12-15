/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap

/-!
# C++0 RAII `lean::u64_rb_map` Wrapper (`Examples/LeanKernel/Runtime/ContainersCpp`)

Registers `cpp0_header! "lk_rb_map_cpp.hpp"` providing a lightweight, move-only owning C++0
`lean::u64_rb_map` wrapper (aliased as `lean::rb_map`) over `RbMap` (`LkCtor` persistent red-black
trees keyed by unsigned `u64` via `lean::u64_cmp`) with:
- Automatic `lk_dec` reclamation on scope exit and O(1) persistent `.clone()` snapshots.
- Consistent unsigned `u64_cmp` ordering across `find` / `find_cmp` / `contains` and FBIP
  `insert_owned` / persistent `erase` wrappers over `lk_rb_insert_owned` / `lk_rb_erase`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ContainersCpp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap

public section

cpp0_header! "lk_rb_map_cpp.hpp" "
#ifndef LK_RB_MAP_CPP_HPP
#define LK_RB_MAP_CPP_HPP

#include \"lk_object_ref.hpp\"
#include \"lk_rb_map.h\"

extern \"C\" {
  u64 lk_ctor_get_uint64(u64 o, u32 off);
  u64 lk_rb_empty(void);
  u32 lk_rb_is_empty(u64 t);
  u32 lk_rb_find(u64 t, u64 key, u64 *out_val);
  u32 lk_rb_contains(u64 t, u64 key);
  u64 lk_rb_insert(LkRuntime *rt, u64 root, u64 key, u64 val);
  u64 lk_rb_insert_owned(LkRuntime *rt, u64 root, u64 key, u64 val);
  u64 lk_rb_erase(LkRuntime *rt, u64 root, u64 key);
  u32 lk_rb_check_inv(LkRuntime *rt, u64 root);
}

namespace lean {

struct u64_cmp {
  static inline i32 cmp(u64 a, u64 b) {
    if (a < b) {
      return -1;
    }
    if (a > b) {
      return 1;
    }
    return 0;
  }
};

/* Move-only owning RAII persistent red-black map (`16B` `.sroa`) fixed to unsigned `u64_cmp`
   ordering (matching `lk_rb_insert_owned` / `lk_rb_erase`), with O(1) `.clone()` snapshots,
   FBIP `insert_owned`, and persistent `erase`. Non-template to prevent comparator mismatch. */
class u64_rb_map {
private:
  LkRuntime * m_rt;
  u64         m_root;
public:
  inline u64_rb_map(LkRuntime * rt) : m_rt(rt), m_root(LK_RB_EMPTY) {}
  inline u64_rb_map(LkRuntime * rt, u64 root_owned) : m_rt(rt), m_root(root_owned) {}
  u64_rb_map(const u64_rb_map &) = delete;
  u64_rb_map & operator=(const u64_rb_map &) = delete;
  inline u64_rb_map(u64_rb_map && o) : m_rt(o.m_rt), m_root(o.m_root) {
    o.m_root = LK_RB_EMPTY;
  }
  inline u64_rb_map & operator=(u64_rb_map && o) {
    if (this != &o) {
      if (m_rt != nullptr) {
        lk_dec(m_rt, m_root);
      }
      m_rt = o.m_rt;
      m_root = o.m_root;
      o.m_root = LK_RB_EMPTY;
    }
    return *this;
  }
  inline ~u64_rb_map() {
    if (m_rt != nullptr) {
      lk_dec(m_rt, m_root);
    }
  }
  inline bool empty(void) const { return lk_rb_is_empty(m_root) != 0u; }
  inline u64 raw(void) const { return m_root; }
  inline u64_rb_map clone(void) const {
    lk_inc(m_root);
    u64_rb_map r(m_rt, m_root);
    return r;
  }
  inline bool find_cmp(u64 key, u64 * out_val) const {
    u64 cur = m_root;
    while (cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
      u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
      i32 c = u64_cmp::cmp(key, ck);
      if (c == 0) {
        if (out_val != nullptr) {
          *out_val = lk_ctor_get(cur, 2u);
        }
        return true;
      }
      if (c < 0) {
        cur = lk_ctor_get(cur, 0u);
      } else {
        cur = lk_ctor_get(cur, 1u);
      }
    }
    return false;
  }
  inline bool find(u64 key, u64 * out_val) const {
    return find_cmp(key, out_val);
  }
  inline bool contains(u64 key) const {
    return find_cmp(key, nullptr);
  }
  inline bool insert_owned(u64 key, u64 val) {
    u64 nr = lk_rb_insert_owned(m_rt, m_root, key, val);
    if (nr == 0ULL) {
      m_root = LK_RB_EMPTY;
      return false;
    }
    m_root = nr;
    return true;
  }
  inline bool erase(u64 key) {
    u64 nr = lk_rb_erase(m_rt, m_root, key);
    if (nr == 0ULL) {
      return false;
    }
    lk_dec(m_rt, m_root);
    m_root = nr;
    return true;
  }
  inline bool check_inv(void) const {
    return lk_rb_check_inv(m_rt, m_root) != 0u;
  }
};

using rb_map = u64_rb_map;

static_assert(sizeof(u64_rb_map) == 16ULL, \"u64_rb_map must be 16B\");

} // namespace lean

#endif
"

lk_cpp0! lkRbMapCppSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_rb_map_cpp.hpp\"

extern \"C\" u64 lk_cpp_rb_map_test(LkRuntime * rt) {
  u64 live0 = rt->live_objs;
  {
    lean::u64_rb_map m(rt);
    if (!m.empty()) {
      return 1ULL;
    }
    u64 i = 0ULL;
    while (i < 16ULL) {
      u64 k = ((i * 7ULL) + 3ULL) % 16ULL;
      if (!m.insert_owned(k, (k << 1ULL) | 1ULL)) {
        return 2ULL;
      }
      i = i + 1ULL;
    }
    if (!m.check_inv() || !m.contains(5ULL)) {
      return 3ULL;
    }
    lean::u64_rb_map snap = m.clone();
    if (!m.erase(5ULL) || m.contains(5ULL) || !snap.contains(5ULL) || !m.check_inv()) {
      return 4ULL;
    }
    if (!m.insert_owned(7ULL, (99ULL << 1ULL) | 1ULL)) {
      return 5ULL;
    }
    u64 out_v = 0ULL;
    if (!m.find_cmp(7ULL, &out_v) || out_v != ((99ULL << 1ULL) | 1ULL)) {
      return 6ULL;
    }
  }
  if (rt->live_objs != live0) {
    return 7ULL;
  }
  return 0ULL;
}
"

/-- All compiled generic C++0 `rb_map` wrapper helper functions. -/
@[expose] def lkContainersCpp_fns : List Fn :=
  lkRbMapCppSrc_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkRbMapMod` and `lkContainersCpp_fns`. -/
@[expose] def lkContainersCppMod : LeanQbe.T.Module :=
  { fns := lkRbMapMod.fns ++ lkContainersCpp_fns, externs := [], exits := [] }

end

#guard lkContainersCpp_fns.length >= 1
#guard (lkContainersCppMod.fns.map Fn.name).eraseDups.length == lkContainersCppMod.fns.length
#guard lkContainersCppMod.checkAcyclic == true

public section

theorem lkContainersCppMod_checkAcyclic : lkContainersCppMod.checkAcyclic = true := by t_kernel_rfl

theorem lkContainersCpp_fns_wf : ∀ f ∈ lkContainersCpp_fns, f.Wf :=
  lkRbMapCppSrc_fns_wf

theorem lkContainersCppMod_wf : ∀ f ∈ lkContainersCppMod.fns, f.Wf := by
  intro f hf
  simp only [lkContainersCppMod, List.mem_append] at hf
  rcases hf with hl | hr
  · exact lkRbMapMod_wf f hl
  · exact lkContainersCpp_fns_wf f hr

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ContainersCpp
