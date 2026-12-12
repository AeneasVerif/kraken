/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# C++0 RAII Smart Pointers `lean::object_ref` & `lean::scoped_obj_ref`

Registers `cpp0_header! "lk_object_ref.hpp"` and compiles verified C++0 lifecycle helpers over
`LeanObj` (`lk_lean_obj.h`):
- `lean::object_ref` (`sizeof == 8`, `.regHandle` copyable anchored view using `C0PP-M4b`
  `CopySem`): default `lk_box(0) = 1ULL`, inc-before-dec self-assign-safe copy assignment, move
  steal, `raw`, `steal`, `release(rt)`, RC/tag predicates, and `operator==` / `operator!=`.
  Requires an outer `scoped_obj_ref` / persistent / scalar anchor (no raw 1-arg adoption ctor;
  `~object_ref()` calls `lk_dec_ref_inline`, whose spec forbids dropping the last ref `1` or `-1`).
- `lean::scoped_obj_ref` (`sizeof == 16`, move-only `.sroa` owning RAII holding
  `{ LkRuntime *, u64 }`): deleted copy ctor/assign, move ctor/assign, `~scoped_obj_ref()`
  invoking full iterative `lk_dec(m_rt, m_obj)` with zero leaks across all control-flow exit
  paths, `share()` returning an independent owning `scoped_obj_ref` (safe to outlive its source!),
  `borrow_view()` returning a lexical `object_ref`, and `reset`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

cpp0_header! "lk_object_ref.hpp" "
#ifndef LK_OBJECT_REF_HPP
#define LK_OBJECT_REF_HPP

#include \"lk_lean_obj.h\"

extern \"C\" {
  void lk_inc(u64 o);
  void lk_inc_n(u64 o, u64 n);
  void lk_dec_ref_inline(u64 o);
  u32 lk_dec(LkRuntime * rt, u64 o);
  u32 lk_is_scalar(u64 o);
  u32 lk_is_exclusive(u64 o);
  u32 lk_is_exclusive_obj(u64 o);
  u32 lk_is_shared(u64 o);
  u32 lk_is_persistent(u64 o);
  u32 lk_obj_tag(u64 o);
  u64 lk_alloc_ctor(LkRuntime * rt, u32 tag, u32 num_objs, u32 scalar_sz);
  u64 lk_ctor_get(u64 o, u32 i);
  void lk_ctor_set(u64 o, u32 i, u64 v);
}

namespace lean {

/* 8-byte anchored RC view (.regHandle): requires scalar/persistent/sticky or an enclosing
   `scoped_obj_ref` anchor so `~object_ref()` never drops the final heap ref (`rc == 1` or `-1`).
   Use `scoped_obj_ref` for standalone owning handles that may drop the final reference. */
class object_ref {
private:
  u64 m_obj;
public:
  inline object_ref() : m_obj(1ULL) {}
  inline object_ref(u64 o, bool inc_flag) : m_obj(o) {
    if (inc_flag) {
      lk_inc(m_obj);
    }
  }
  inline object_ref(const object_ref & o) : m_obj(o.m_obj) {
    lk_inc(m_obj);
  }
  inline object_ref & operator=(const object_ref & o) {
    lk_inc(o.m_obj);
    lk_dec_ref_inline(m_obj);
    m_obj = o.m_obj;
    return *this;
  }
  inline object_ref(object_ref && o) : m_obj(o.m_obj) {
    o.m_obj = 1ULL;
  }
  inline object_ref & operator=(object_ref && o) {
    if (this != &o) {
      lk_dec_ref_inline(m_obj);
      m_obj = o.m_obj;
      o.m_obj = 1ULL;
    }
    return *this;
  }
  inline ~object_ref() {
    lk_dec_ref_inline(m_obj);
  }
  inline u64 raw(void) const { return m_obj; }
  inline u64 steal(void) {
    u64 r = m_obj;
    m_obj = 1ULL;
    return r;
  }
  inline void release(LkRuntime * rt) {
    u64 r = m_obj;
    m_obj = 1ULL;
    lk_dec(rt, r);
  }
  inline bool is_scalar(void) const { return lk_is_scalar(m_obj) != 0u; }
  inline bool is_exclusive(void) const { return lk_is_exclusive(m_obj) != 0u; }
  inline bool is_shared(void) const { return lk_is_shared(m_obj) != 0u; }
  inline bool is_persistent(void) const { return lk_is_persistent(m_obj) != 0u; }
  inline u32 tag(void) const { return lk_obj_tag(m_obj); }
  inline bool operator==(const object_ref & o) const { return m_obj == o.m_obj; }
  inline bool operator!=(const object_ref & o) const { return m_obj != o.m_obj; }
};

static_assert(sizeof(object_ref) == 8ULL, \"object_ref must be 8-byte regHandle\");

class scoped_obj_ref {
private:
  LkRuntime * m_rt;
  u64 m_obj;
public:
  inline scoped_obj_ref(LkRuntime * rt, u64 o) : m_rt(rt), m_obj(o) {}
  scoped_obj_ref(const scoped_obj_ref &) = delete;
  scoped_obj_ref & operator=(const scoped_obj_ref &) = delete;
  inline scoped_obj_ref(scoped_obj_ref && o) : m_rt(o.m_rt), m_obj(o.m_obj) {
    o.m_obj = 1ULL;
  }
  inline scoped_obj_ref & operator=(scoped_obj_ref && o) {
    if (this != &o) {
      lk_dec(m_rt, m_obj);
      m_rt = o.m_rt;
      m_obj = o.m_obj;
      o.m_obj = 1ULL;
    }
    return *this;
  }
  inline ~scoped_obj_ref() {
    lk_dec(m_rt, m_obj);
  }
  inline u64 raw(void) const { return m_obj; }
  inline u64 steal(void) {
    u64 r = m_obj;
    m_obj = 1ULL;
    return r;
  }
  inline scoped_obj_ref share(void) const {
    lk_inc(m_obj);
    scoped_obj_ref r(m_rt, m_obj);
    return r;
  }
  inline object_ref borrow_view(void) const {
    object_ref r(m_obj, true);
    return r;
  }
  inline void reset(u64 o) {
    lk_dec(m_rt, m_obj);
    m_obj = o;
  }
};

static_assert(sizeof(scoped_obj_ref) == 16ULL, \"scoped_obj_ref is 16 bytes\");

/* 16-byte move-only owning RC handle (.sroa) safe for `m_rc == 1` across `expected`/`TRY`.
   Use `rt_ref` (and typed subclasses `rt_name`/`rt_level`/`rt_expr`/`rt_cinfo`/`rt_decl`) for
   all owning locals and return values in `LK-3a..3c`; use `.clone()` for explicit RC bumps. */
class rt_ref {
protected:
  LkRuntime * m_rt;
  u64 m_obj;
public:
  inline rt_ref() : m_rt(nullptr), m_obj(1ULL) {}
  inline rt_ref(LkRuntime * rt, u64 o) : m_rt(rt), m_obj(o) {}
  inline rt_ref(LkRuntime * rt, u64 o, bool inc_flag) : m_rt(rt), m_obj(o) {
    if (inc_flag) {
      lk_inc(m_obj);
    }
  }
  rt_ref(const rt_ref &) = delete;
  rt_ref & operator=(const rt_ref &) = delete;
  inline rt_ref(rt_ref && o) : m_rt(o.m_rt), m_obj(o.m_obj) {
    o.m_obj = 1ULL;
  }
  inline rt_ref & operator=(rt_ref && o) {
    if (this != &o) {
      if (m_rt != nullptr) {
        lk_dec(m_rt, m_obj);
      }
      m_rt = o.m_rt;
      m_obj = o.m_obj;
      o.m_obj = 1ULL;
    }
    return *this;
  }
  inline ~rt_ref() {
    if (m_rt != nullptr) {
      lk_dec(m_rt, m_obj);
    }
  }
  inline rt_ref clone(void) const {
    lk_inc(m_obj);
    rt_ref r(m_rt, m_obj);
    return r;
  }
  inline LkRuntime * rt(void) const { return m_rt; }
  inline u64 raw(void) const { return m_obj; }
  inline u64 steal(void) {
    u64 r = m_obj;
    m_obj = 1ULL;
    return r;
  }
  inline void reset(u64 o) {
    if (m_rt != nullptr) {
      lk_dec(m_rt, m_obj);
    }
    m_obj = o;
  }
  inline bool is_scalar(void) const { return lk_is_scalar(m_obj) != 0u; }
  inline bool is_exclusive(void) const { return lk_is_exclusive(m_obj) != 0u; }
  inline bool is_shared(void) const { return lk_is_shared(m_obj) != 0u; }
  inline bool is_persistent(void) const { return lk_is_persistent(m_obj) != 0u; }
  inline u32 tag(void) const { return lk_obj_tag(m_obj); }
  inline bool operator==(const rt_ref & o) const { return m_obj == o.m_obj; }
  inline bool operator!=(const rt_ref & o) const { return m_obj != o.m_obj; }
};

static_assert(sizeof(rt_ref) == 16ULL, \"rt_ref is 16 bytes\");

} // namespace lean

#endif
"

lk_cpp0! lkObjRefModSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_object_ref.hpp\"

namespace lean {

static u64 take_ref_by_val(object_ref x) {
  return x.raw();
}

static u64 borrow_ref_const(const object_ref & x) {
  return x.raw();
}

static object_ref make_shared_ref(u64 o) {
  object_ref r(o, true);
  return r;
}

} // namespace lean

extern \"C\" u64 lk_objref_copy_roundtrip(u64 o) {
  lean::object_ref a(o, true);
  lean::object_ref b = a;
  lean::object_ref c(a);
  b = b;
  u64 r1 = lean::borrow_ref_const(a);
  u64 r2 = lean::take_ref_by_val(b);
  if (r1 != r2 || !(a == c) || (a != b)) {
    return 0ULL;
  }
  return c.raw();
}

extern \"C\" u64 lk_objref_nrvo_make(u64 o) {
  lean::object_ref r = lean::make_shared_ref(o);
  return r.steal();
}

extern \"C\" u64 lk_scoped_objref_outlive(LkRuntime * rt, u64 o) {
  lean::scoped_obj_ref outer(rt, 1ULL);
  {
    lean::scoped_obj_ref owner(rt, o);
    outer = owner.share();
  }
  return outer.raw();
}

extern \"C\" u64 lk_objref_exit_paths(LkRuntime * rt, u64 o, u32 mode) {
  lean::scoped_obj_ref owner(rt, o);
  if (mode == 0u) {
    lean::object_ref c = owner.borrow_view();
    return c.raw();
  }
  u64 acc = 0ULL;
  if (mode == 1u) {
    u32 i = 0u;
    while (i < 4u) {
      lean::object_ref lp = owner.borrow_view();
      acc = acc + (lp.raw() != 0ULL ? 1ULL : 0ULL);
      if (i == 1u) {
        break;
      }
      i = i + 1u;
    }
    return acc;
  }
  if (mode == 2u) {
    for (u32 i = 0u; i < 3u; i = i + 1u) {
      lean::object_ref lp = owner.borrow_view();
      if (i == 1u) {
        continue;
      }
      acc = acc + (lp.raw() != 0ULL ? 1ULL : 0ULL);
    }
    return acc;
  }
  {
    lean::object_ref g = owner.borrow_view();
    acc = g.raw();
    goto done_exit;
  }
done_exit:
  return acc;
}

extern \"C\" u64 lk_objref_full_lifecycle(LkRuntime * rt, u64 persist_obj) {
  u64 live0 = rt->live_objs;
  u64 rawA = lk_alloc_ctor(rt, 7u, 1u, 0u);
  if (rawA == 0ULL) {
    return 1ULL;
  }
  u64 rawB = lk_alloc_ctor(rt, 9u, 0u, 0u);
  if (rawB == 0ULL) {
    lk_dec(rt, rawA);
    return 2ULL;
  }
  {
    lean::scoped_obj_ref ownA(rt, rawA);
    lean::scoped_obj_ref ownB(rt, rawB);
    lean::scoped_obj_ref ownA2(std::move(ownA));
    if (ownA2.raw() != rawA) {
      return 10ULL;
    }
    u64 rawC = lk_alloc_ctor(rt, 11u, 0u, 0u);
    if (rawC == 0ULL) {
      return 11ULL;
    }
    lean::scoped_obj_ref ownC(rt, rawC);
    ownC = std::move(ownB);
    if (ownC.raw() != rawB) {
      return 12ULL;
    }
    {
      lean::object_ref def_r;
      if (def_r.raw() != 1ULL || !def_r.is_scalar() || def_r.tag() != 0u) {
        return 3ULL;
      }
      lean::object_ref rA = ownA2.borrow_view();
      if (!rA.is_shared() || rA.is_exclusive() || rA.tag() != 7u) {
        return 4ULL;
      }
      lean::object_ref rA2(rA);
      lean::object_ref rA3 = rA2;
      if ((*reinterpret_cast<u64 *>(rawA) & 0xFFFFFFFFULL) != 4ULL) {
        return 5ULL;
      }
      lean::object_ref rB = ownC.borrow_view();
      rA3 = rB;
      if ((*reinterpret_cast<u64 *>(rawA) & 0xFFFFFFFFULL) != 3ULL ||
          (*reinterpret_cast<u64 *>(rawB) & 0xFFFFFFFFULL) != 3ULL) {
        return 6ULL;
      }
      rA3 = rA3;
      if ((*reinterpret_cast<u64 *>(rawB) & 0xFFFFFFFFULL) != 3ULL) {
        return 7ULL;
      }
      lean::object_ref rM(std::move(rA2));
      if (rM.raw() != rawA ||
          (*reinterpret_cast<u64 *>(rawA) & 0xFFFFFFFFULL) != 3ULL) {
        return 8ULL;
      }
      rM = std::move(rB);
      if (rM.raw() != rawB ||
          (*reinterpret_cast<u64 *>(rawA) & 0xFFFFFFFFULL) != 2ULL ||
          (*reinterpret_cast<u64 *>(rawB) & 0xFFFFFFFFULL) != 3ULL) {
        return 9ULL;
      }
    }
    if ((*reinterpret_cast<u64 *>(rawA) & 0xFFFFFFFFULL) != 1ULL ||
        (*reinterpret_cast<u64 *>(rawB) & 0xFFFFFFFFULL) != 1ULL) {
      return 13ULL;
    }
  }
  if (rt->live_objs != live0) {
    return 14ULL;
  }
  if (persist_obj != 0ULL) {
    u64 p_hdr0 = *reinterpret_cast<u64 *>(persist_obj);
    {
      lean::object_ref p1(persist_obj, true);
      lean::object_ref p2 = p1;
      p2 = p1;
      if (!p1.is_persistent() || p1.is_exclusive() || p1.is_shared()) {
        return 15ULL;
      }
    }
    if (*reinterpret_cast<u64 *>(persist_obj) != p_hdr0) {
      return 16ULL;
    }
  }
  {
    lean::object_ref s1(0x15ULL, true);
    lean::object_ref s2 = s1;
    s2 = s1;
    if (!s1.is_scalar() || s1.tag() != 10u || !(s1 == s2)) {
      return 17ULL;
    }
  }
  return 0ULL;
}
"

/-- All compiled `object_ref` / `scoped_obj_ref` runtime helper functions. -/
@[expose] def lkObjRef_fns : List Fn :=
  lkObjRefModSrc_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkLeanObjMod` and `lkObjRef_fns`. -/
@[expose] def lkObjRefMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkObjRef_fns, externs := [], exits := [] }

end

#guard lkObjRef_fns.length >= 4
#guard (lkObjRefMod.fns.map Fn.name).eraseDups.length == lkObjRefMod.fns.length
#guard lkObjRefMod.checkAcyclic == true
#guard lkObjRefMod.fns.all (fun f => f.as.length <= 4)

public section

theorem lkObjRefMod_checkAcyclic : lkObjRefMod.checkAcyclic = true := by t_kernel_rfl

theorem lkObjRef_fns_wf : ∀ f ∈ lkObjRef_fns, f.Wf :=
  lkObjRefModSrc_fns_wf

theorem lkObjRefMod_wf : ∀ f ∈ lkObjRefMod.fns, f.Wf := by
  intro f hf
  simp only [lkObjRefMod, List.mem_append] at hf
  rcases hf with hl | hr
  · exact lkLeanObjMod_wf f hl
  · exact lkObjRef_fns_wf f hr

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
