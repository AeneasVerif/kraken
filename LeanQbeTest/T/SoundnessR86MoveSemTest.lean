/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Hourly Audit R86 C++0 `MoveSem` Soundness Regression Suite (`SoundnessR86MoveSemTest`)

Comprehensive positive runtime (`FlatInterp`, unfused & fused `FastInterp.RB64`, and `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` linked with `C0Alloc`) and
fail-closed compile-time negative tests covering ALL Audit R86 `MoveSem` findings:
- `[P0-4]`: Register synthetic move temps (`dref`/`sref`/`xfer`/`rdst`/`rsrc`/etc.) & `nm` in
  `st.localTys` before recursive lowering of inlined move bodies (`*dst = std::move(*src)` &
  `Wrap w = std::move(*src)` on nested `UniquePtr` subobjects: 0 leaks, 0 double-frees).
- `[P0-5]`: `std::move` of ref-returning function/method calls (`get_slot(s)`, `box.ref()`,
  `p->ref()`) invokes move ctor / move assign and empties the referent (0 double-frees).
- `[P0-6]`: Single lowering of `sub` in `std::move(sub)` (`arr[take_idx(std::move(idx))]` and
  `*dst = std::move(make_track_with_idx(std::move(idx)))`: 0 double-eval, 0 null deref, 0 leaks).
- `[P0-7]`: Defaulted `operator=(T &&) = default;` on `hasUserDtor = true` class with RAII
  subobject follows ISO C++ `[class.copy.assign]/12` memberwise move-assign (0 double-destruction).
- `[P0-8]`: `.labelStmt` preserves declared locals in `st.localTys` (`goto lbl; lbl: auto q = ...`).
- `[P0-9]`: Self-move via reference alias `x = std::move(r)` on `.memOnly` and address-taken locals
  guards `&dst != &src` at runtime (0 self-corruption / UAF).
- `[P0-10]`: `const` member function `.thisExpr` propagates `const` (rejecting `const T &&` steal
  of `this->m_up`, `(*this).m_up`, and `m_arr[0]`).
- `[P0-11]` & `[P1-8]`: Arbitrary nested `std::move(std::move(h))` peels cleanly in `const T &`
  freezing, `.decl`, ctor member-inits, assignments, and returns.
- `[P0-12]`: Rejects casts to reference / move-sensitive class types (`static_cast<T &&>`, `(T)a`,
  `(u64)a`) and ternary `cond ? p : q` on move-only / RAII classes.
- `[P0-13]`: Rejects multi-return tuples with move-only / RAII / `&&` classes (`return (p, 1u)`).
- `[P1-5]`: Rejects user-defined copy `operator=(const T &) { ... }` and never routes `= default`
  lvalue copy-assignment into `operator=(T &&)`.
- `[P1-6]`: Rejects declared-but-undefined move ctor and move assignment.
- `[P1-7]`: Enforces deleted/unavailable move ctor and `.memOnly` / `const` checks on `T &&` ret.
- `[P1-9]`: Direct mem-to-mem move-assign for `.memOnly` local `dst = std::move(*src);`.
- `[P2-2..P2-5]`: Precise `const T &` temp lifetime extension, `mc.inits` staging scan,
  unconditional-`break` loop fixpoint precision, and no duplicate raw `assignOps` check.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR86MoveSemTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src.Slab

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessR86MoveSemTest leaked arch imports: {arch.toList}"

/-! ## 1. Positive Runtime Regression Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) r86_movesem_mod "
struct Audit {
  u32 live;
  u32 moves;
  u32 assigns;
  u32 dtors;
};

// 16B SROA move-only RAII handle
class TrackHandle {
private:
  Audit * m_aud;
  u32 m_id;
public:
  inline TrackHandle() : m_aud(nullptr), m_id(0u) {}
  inline TrackHandle(Audit * a, u32 id) : m_aud(a), m_id(id) {
    if (m_aud != nullptr) { m_aud->live += 1u; }
  }
  TrackHandle(const TrackHandle &) = delete;
  TrackHandle & operator=(const TrackHandle &) = delete;
  inline TrackHandle(TrackHandle && o) : m_aud(o.m_aud), m_id(o.m_id) {
    if (m_aud != nullptr) { m_aud->moves += 1u; }
    o.m_aud = nullptr;
    o.m_id = 0u;
  }
  inline TrackHandle & operator=(TrackHandle && o) {
    if (this != &o) {
      if (m_aud != nullptr) {
        m_aud->live -= 1u;
        m_aud->dtors += 1u;
      }
      m_aud = o.m_aud;
      m_id = o.m_id;
      if (m_aud != nullptr) { m_aud->assigns += 1u; }
      o.m_aud = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~TrackHandle() {
    if (m_aud != nullptr) {
      m_aud->live -= 1u;
      m_aud->dtors += 1u;
    }
  }
  inline u32 id(void) const { return m_id; }
};

// <=8B .regHandle move-only RAII handle
class RegHandle {
private:
  u32 * m_dtors;
public:
  inline RegHandle() : m_dtors(nullptr) {}
  inline RegHandle(u32 * d) : m_dtors(d) {}
  RegHandle(const RegHandle &) = delete;
  RegHandle & operator=(const RegHandle &) = delete;
  inline RegHandle(RegHandle && o) : m_dtors(o.m_dtors) {
    o.m_dtors = nullptr;
  }
  inline RegHandle & operator=(RegHandle && o) {
    if (this != &o) {
      if (m_dtors != nullptr) { *m_dtors += 1u; }
      m_dtors = o.m_dtors;
      o.m_dtors = nullptr;
    }
    return *this;
  }
  inline ~RegHandle() {
    if (m_dtors != nullptr) { *m_dtors += 1u; }
  }
  inline bool alive(void) const { return m_dtors != nullptr; }
};

// [P0-4] Nested UniquePtr inside user move-ctor/move-assign class
struct Wrap {
  UniquePtr<u32> m_p;
  inline Wrap() : m_p() {}
  inline Wrap(UniquePtr<u32> p) : m_p(std::move(p)) {}
  Wrap(const Wrap &) = delete;
  Wrap & operator=(const Wrap &) = delete;
  inline Wrap(Wrap && o) {
    m_p = std::move(o.m_p);
  }
  inline Wrap & operator=(Wrap && o) {
    if (this != &o) {
      m_p = std::move(o.m_p);
    }
    return *this;
  }
};

extern \"C\" u32 test_p04_nested_subobj(void * heap, Wrap * dst, Wrap * src) {
  Wrap::init(dst, MakeUnique<u32>(heap, 10u));
  Wrap::init(src, MakeUnique<u32>(heap, 25u));
  // `*dst = std::move(*src)` MUST free dst->m_p (10u) AND null src->m_p!
  *dst = std::move(*src);
  if (src->m_p != nullptr || dst->m_p == nullptr || *(dst->m_p) != 25u) {
    Wrap::destroy(src);
    Wrap::destroy(dst);
    return 1001u;
  }
  // `Wrap w = std::move(*dst)` MUST move-construct via body `m_p = std::move(o.m_p)`
  // and null dst->m_p!
  u32 out = 0u;
  {
    Wrap w = std::move(*dst);
    if (dst->m_p != nullptr || w.m_p == nullptr) {
      Wrap::destroy(src);
      Wrap::destroy(dst);
      return 1002u;
    }
    Wrap w2 = std::move(w);
    out = *(w2.m_p);
  }
  Wrap::destroy(src);
  Wrap::destroy(dst);
  return out; // 25
}

// [P0-5] std::move of ref-returning free function & method calls
struct TrackBox {
  TrackHandle m_h;
  inline TrackBox() : m_h() {}
  inline TrackBox(Audit * a, u32 id) : m_h(a, id) {}
  inline TrackHandle & ref(void) { return m_h; }
};

struct UptrBox {
  UniquePtr<u32> m_p;
  inline UptrBox() : m_p() {}
  inline UniquePtr<u32> & ref(void) { return m_p; }
};

static TrackHandle & get_track_slot(TrackBox * b) {
  return b->m_h;
}

static UniquePtr<u32> & get_uptr_slot(UptrBox * b) {
  return b->m_p;
}

static TrackHandle steal_via_fn_call(TrackBox * b) {
  return std::move(get_track_slot(b));
}

static TrackHandle steal_via_method_call(TrackBox & b) {
  return std::move(b.ref());
}

static u32 consume_track_val(TrackHandle h) {
  return h.id();
}

extern \"C\" u32 test_p05_ref_returning_move(void * heap, Audit * a,
    TrackBox * tb1, TrackBox * tb2, TrackHandle * dst_h, UptrBox * ub) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  TrackBox::init(tb1, a, 31u);
  TrackBox::init(tb2, a, 42u);
  TrackHandle::init(dst_h, a, 9u);
  u32 acc = 0u;
  {
    // 1. Direct decl init from ref-returning free function
    TrackHandle x1 = std::move(get_track_slot(tb1));
    if (tb1->m_h.id() != 0u) { return 2001u; }
    acc += x1.id();

    // 2. Return from ref-returning method call
    TrackHandle x2 = steal_via_method_call(*tb2);
    if (tb2->m_h.id() != 0u) { return 2002u; }
    acc += x2.id();

    // 3. Re-populate and consume via arrow method call + free-fn return
    tb1->m_h = TrackHandle(a, 15u);
    acc += consume_track_val(std::move(tb1->ref()));
    if (tb1->m_h.id() != 0u) { return 2003u; }

    tb2->m_h = TrackHandle(a, 12u);
    TrackHandle x3 = steal_via_fn_call(tb2);
    if (tb2->m_h.id() != 0u) { return 2004u; }

    // 4. Direct `*dst_h = std::move(tb1->ref())` after repopulating
    tb1->m_h = TrackHandle(a, 7u);
    *dst_h = std::move(tb1->ref());
    if (tb1->m_h.id() != 0u || dst_h->id() != 7u) { return 2005u; }
    acc += x3.id() + dst_h->id();
  }
  TrackHandle::destroy(dst_h);
  TrackBox::destroy(tb2);
  TrackBox::destroy(tb1);
  if (a->live != 0u || a->dtors != 6u || a->moves < 4u) { return 2006u; }

  // 5. Heap-allocated UniquePtr via ref-returning call (0 leaks, 0 double-frees!)
  UptrBox::init(ub);
  ub->m_p = MakeUnique<u32>(heap, 80u);
  {
    UniquePtr<u32> u1 = std::move(get_uptr_slot(ub));
    if (ub->m_p != nullptr || u1 == nullptr) { return 2007u; }
    acc += *u1;
  }
  UptrBox::destroy(ub);
  return acc; // 31 + 42 + 15 + 12 + 7 + 80 = 187
}

// [P0-6] Single lowering of `sub` inside `std::move(sub)`
static u32 take_idx_once(UniquePtr<u32> idx, u32 * calls) {
  *calls += 1u;
  return *idx;
}

static TrackHandle make_track_from_idx(Audit * a, UniquePtr<u32> idx, u32 * calls) {
  *calls += 1u;
  return TrackHandle(a, *idx);
}

extern \"C\" u32 test_p06_single_lower(void * heap, Audit * a, TrackHandle * arr,
    TrackHandle * dst_h, u32 * calls) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  *calls = 0u;
  TrackHandle::init(&arr[0], a, 10u);
  TrackHandle::init(&arr[1], a, 67u);
  TrackHandle::init(dst_h, a, 5u);
  auto idx1 = MakeUnique<u32>(heap, 1u);
  u32 got = consume_track_val(std::move(arr[take_idx_once(std::move(idx1), calls)]));
  if (*calls != 1u || arr[1].id() != 0u || arr[0].id() != 10u) { return 3001u; }
  // Also verify `.assign` fallback path lowers `sub` only ONCE!
  auto idx2 = MakeUnique<u32>(heap, 33u);
  *dst_h = std::move(make_track_from_idx(a, std::move(idx2), calls));
  if (*calls != 2u || dst_h->id() != 33u) { return 3002u; }
  u32 res = got + dst_h->id();
  TrackHandle::destroy(dst_h);
  TrackHandle::destroy(&arr[1]);
  TrackHandle::destroy(&arr[0]);
  if (a->live != 0u) { return 3003u; }
  return res; // 67 + 33 = 100
}

// [P0-7] Defaulted `operator=(T &&) = default` on `hasUserDtor = true` class w/ RAII subobject
struct ParentDefAssign {
  TrackHandle m_h;
  u32 * m_pdtors;
  inline ParentDefAssign(Audit * a, u32 id, u32 * pd) : m_h(a, id), m_pdtors(pd) {}
  ParentDefAssign(const ParentDefAssign &) = delete;
  ParentDefAssign & operator=(const ParentDefAssign &) = delete;
  ParentDefAssign(ParentDefAssign &&) = default;
  ParentDefAssign & operator=(ParentDefAssign &&) = default;
  inline ~ParentDefAssign() {
    if (m_pdtors != nullptr) { *m_pdtors += 1u; }
  }
};

extern \"C\" u32 test_p07_default_assign_user_dtor(Audit * a, u32 * pdtors) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  *pdtors = 0u;
  u32 fin_id = 0u;
  {
    ParentDefAssign p1(a, 11u, pdtors);
    ParentDefAssign p2(a, 22u, pdtors);
    // MUST destroy old p2.m_h ONCE (NOT twice!) and MUST NOT call ~ParentDefAssign() here!
    p2 = std::move(p1);
    if (a->live != 1u || a->dtors != 1u || *pdtors != 0u) { return 4001u; }
    fin_id = p2.m_h.id();
  }
  // Scope exit runs ~p2 once (pdtors == 1, a->dtors == 2, a->live == 0); p1 suppressed!
  if (a->live != 0u || a->dtors != 2u || *pdtors != 1u) { return 4002u; }
  return fin_id * 10u + *pdtors; // 111
}

// [P0-8] `.labelStmt` preserving declared local in `st.localTys` & keeping pre-stmts after label
static (u32, u32) label_pair(u32 x) {
  return (x, x + 1u);
}

static UniquePtr<u32> label_decl_return(void * heap, bool jump_now) {
  auto p = MakeUnique<u32>(heap, 55u);
  if (jump_now) {
    goto lbl_init;
  }
  *p = 66u;
lbl_init:
  ;
  auto q = std::move(p);
  return std::move(q);
}

extern \"C\" u32 test_p08_label_decl(void * heap, Audit * a) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  u32 sum = 0u;
  {
    auto u1 = label_decl_return(heap, true);
    auto u2 = label_decl_return(heap, false);
    sum = *u1 + *u2;
    // Labeled callStmt declaration `(u32 a0, u32 b0) = label_pair(...)` preserves `a0`, `b0`!
    {
      goto lbl_tie;
    lbl_tie:
      (u32 a0, u32 b0) = label_pair(10u);
      sum += a0 + b0; // +21
    }
    // Labeled move-consuming call: `pre` transfer temp MUST stay AFTER `lbl_mv:`!
    {
      TrackHandle h(a, 5u);
      goto lbl_mv;
    lbl_mv:
      sum += consume_track_val(std::move(h)); // +5
    }
  }
  if (a->live != 0u || a->dtors != 1u) { return 4501u; }
  return sum; // 55 + 66 + 21 + 5 = 147
}

// [P0-9] & [P1-9] Self-move via ref alias on `.memOnly` / addr-taken locals & `dst = std::move(*s)`
class MemTrack {
private:
  u64 m_pad0;
  u64 m_pad1;
  Audit * m_aud;
  u32 m_id;
public:
  inline MemTrack() : m_pad0(0ULL), m_pad1(0ULL), m_aud(nullptr), m_id(0u) {}
  inline MemTrack(Audit * a, u32 id) : m_pad0(1ULL), m_pad1(2ULL), m_aud(a), m_id(id) {
    if (m_aud != nullptr) { m_aud->live += 1u; }
  }
  MemTrack(const MemTrack &) = delete;
  MemTrack & operator=(const MemTrack &) = delete;
  inline MemTrack(MemTrack && o)
      : m_pad0(o.m_pad0), m_pad1(o.m_pad1), m_aud(o.m_aud), m_id(o.m_id) {
    if (m_aud != nullptr) { m_aud->moves += 1u; }
    o.m_aud = nullptr;
    o.m_id = 0u;
  }
  inline MemTrack & operator=(MemTrack && o) {
    if (this != &o) {
      if (m_aud != nullptr) {
        m_aud->live -= 1u;
        m_aud->dtors += 1u;
      }
      m_pad0 = o.m_pad0;
      m_pad1 = o.m_pad1;
      m_aud = o.m_aud;
      m_id = o.m_id;
      if (m_aud != nullptr) { m_aud->assigns += 1u; }
      o.m_aud = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~MemTrack() {
    if (m_aud != nullptr) {
      m_aud->live -= 1u;
      m_aud->dtors += 1u;
    }
  }
  inline u32 id(void) const { return m_id; }
};

extern \"C\" u32 test_p09_memonly_ptr_alias(Audit * a, MemTrack * slot_a, MemTrack * slot_b) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  MemTrack::init(slot_a, a, 21u);
  MemTrack::init(slot_b, a, 35u);
  MemTrack & ra = *slot_a;
  MemTrack & rb = *slot_b;
  // Self-move via aliased refs MUST be a no-op!
  ra = std::move(*slot_a);
  if (slot_a->id() != 21u || a->live != 2u || a->dtors != 0u) { return 5101u; }
  // Distinct-ref move-assign MUST transfer and destroy old slot_a!
  ra = std::move(rb);
  if (slot_a->id() != 35u || slot_b->id() != 0u || a->live != 1u || a->dtors != 1u) {
    return 5102u;
  }
  u32 res = slot_a->id();
  MemTrack::destroy(slot_b);
  MemTrack::destroy(slot_a);
  if (a->live != 0u || a->dtors != 2u) { return 5103u; }
  return res; // 35
}

extern \"C\" u32 test_p09_p19_memonly_alias_and_deref(Audit * a, MemTrack * ext_src) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  u32 out = 0u;
  {
    // [P0-9] `.memOnly` local self-move via reference alias MUST be a safe no-op!
    MemTrack x(a, 7u);
    MemTrack & r = x;
    x = std::move(r);
    if (x.id() != 7u || a->live != 1u || a->dtors != 0u) { return 5001u; }

    // Non-self ref alias move-assign MUST transfer and destroy old x!
    // (R95 P0-8 now properly forbids reading moved-from `y.id()` after `std::move(ry)`.)
    MemTrack y(a, 19u);
    MemTrack & ry = y;
    x = std::move(ry);
    if (x.id() != 19u || a->live != 1u || a->dtors != 1u) { return 5002u; }

    // [P1-9] `.memOnly` local `dst = std::move(*ext_src);` direct mem-to-mem move-assign!
    MemTrack::init(ext_src, a, 43u);
    x = std::move(*ext_src);
    if (x.id() != 43u || ext_src->id() != 0u || a->live != 1u || a->dtors != 2u) { return 5003u; }
    MemTrack::destroy(ext_src);

    // [P0-9] Address-taken `.sroa` local self-move via reference alias MUST also be a no-op!
    TrackHandle tx(a, 13u);
    TrackHandle & tr = tx;
    tx = std::move(tr);
    if (tx.id() != 13u || a->live != 2u || a->dtors != 2u) { return 5004u; }

    out = x.id() + tx.id(); // 43 + 13 = 56
  }
  if (a->live != 0u || a->dtors != 4u) { return 5005u; }
  return out; // 56
}

// [P1-5] Copyable class with `= default` copy-assign + user move-assign MUST NOT route copy to move
struct DualAssign {
  u32 * m_moves;
  u32 m_val;
  inline DualAssign(u32 * mv, u32 v) : m_moves(mv), m_val(v) {}
  inline DualAssign(const DualAssign & o) : m_moves(o.m_moves), m_val(o.m_val) {}
  DualAssign & operator=(const DualAssign &) = default;
  inline DualAssign(DualAssign && o) : m_moves(o.m_moves), m_val(o.m_val) {
    *m_moves += 1u;
    o.m_val = 0u;
  }
  inline DualAssign & operator=(DualAssign && o) {
    if (this != &o) {
      m_moves = o.m_moves;
      m_val = o.m_val;
      *m_moves += 1u;
      o.m_val = 0u;
    }
    return *this;
  }
};

extern \"C\" u32 test_p15_copy_not_move(u32 * moves) {
  *moves = 0u;
  DualAssign a(moves, 17u);
  DualAssign b(moves, 1u);
  b = a; // lvalue copy-assign: MUST preserve `a.m_val == 17u` and keep `*moves == 0u`!
  if (a.m_val != 17u || b.m_val != 17u || *moves != 0u) { return 6001u; }
  b = std::move(a); // rvalue move-assign: MUST increment `*moves`!
  if (b.m_val != 17u || *moves != 1u) { return 6002u; }
  return b.m_val * 10u + *moves; // 171
}

// [P1-8] Nested `std::move(std::move(x))` in decl, ctor member-init, and return
class NestedInitBox {
private:
  UniquePtr<u32> m_p;
public:
  inline NestedInitBox(UniquePtr<u32> p) : m_p(std::move(std::move(p))) {}
  inline u32 val(void) const { return *m_p; }
};

static UniquePtr<u32> ret_nested_move(void * heap) {
  auto p = MakeUnique<u32>(heap, 29u);
  return std::move(std::move(p));
}

extern \"C\" u32 test_p18_nested_move(void * heap) {
  u32 sum = 0u;
  {
    auto a = MakeUnique<u32>(heap, 11u);
    UniquePtr<u32> b = std::move(std::move(a));
    NestedInitBox nb(std::move(std::move(b)));
    auto c = ret_nested_move(heap);
    sum = nb.val() + *c;
  }
  return sum; // 40
}

// [P2-2], [P2-3], [P2-4] Precise temp lifetime extension, `mc.inits` staging, uncond-break loops
static u32 & pick_arr_elem(u32 * arr, u32 idx) {
  return arr[idx];
}

static u32 take_reg_idx(const RegHandle & r) {
  return r.alive() ? 1u : 0u;
}

class InitMethReg {
private:
  u32 * m_p;
public:
  inline InitMethReg() : m_p(nullptr) {}
  inline InitMethReg(u32 * p) : m_p(p) {}
  inline u32 * take(void) { u32 * r = m_p; m_p = nullptr; return r; }
  InitMethReg(const InitMethReg &) = delete;
  InitMethReg & operator=(const InitMethReg &) = delete;
  // [P2-3] Mutating method `o.take()` in member-initializer list with EMPTY body!
  inline InitMethReg(InitMethReg && o) : m_p(o.take()) {}
  inline ~InitMethReg() { if (m_p != nullptr) { *m_p += 1u; } }
  inline bool alive(void) const { return m_p != nullptr; }
};

struct RegPair {
  InitMethReg a;
  InitMethReg b;
  inline RegPair(u32 * p1, u32 * p2) : a(p1), b(p2) {}
  RegPair(const RegPair &) = delete;
  RegPair(RegPair &&) = default;
};

static bool consume_uptr_bool(UniquePtr<u32> p, u32 * sum) {
  *sum += *p;
  return true;
}

extern \"C\" u32 test_p2_all(void * heap, u32 * arr, u32 * d1, u32 * d2,
    u32 * sum_out, bool cond) {
  *d1 = 0u; *d2 = 0u; *sum_out = 0u;
  arr[0] = 5u; arr[1] = 8u;
  u32 acc = 0u;

  // [P2-2] Non-const `u32 &` bound to call taking temp RegHandle MUST destroy temp at full-expr!
  {
    RegHandle h1(d1);
    u32 & slot = pick_arr_elem(arr, take_reg_idx(RegHandle(std::move(h1))));
    if (*d1 != 1u || slot != 8u) { return 7001u; }
    // Direct `const RegHandle &` MUST still lifetime-extend temp until scope exit!
    RegHandle h2(d1);
    const RegHandle & cr = RegHandle(std::move(h2));
    if (*d1 != 1u || !cr.alive()) { return 7002u; }
    acc += slot;
  }
  if (*d1 != 2u) { return 7003u; }

  // [P2-3] Non-mem `.sroa` RegPair move-construct stages `.regHandle` `InitMethReg` for `o.take()`
  {
    RegPair rp1(d1, d2);
    RegPair rp2 = std::move(rp1);
    if (!rp2.a.alive() || !rp2.b.alive()) { return 7004u; }
  }
  if (*d1 != 3u || *d2 != 1u) { return 7005u; }

  // [P2-4] Unconditional-`break` loops: NO false-positive UAM!
  {
    auto p = MakeUnique<u32>(heap, 1u);
    auto q = std::move(p);
    while (true) {
      p = MakeUnique<u32>(heap, 30u);
      break;
    }
    acc += *p + *q;

    auto r = MakeUnique<u32>(heap, 12u);
    while (cond && consume_uptr_bool(std::move(r), sum_out)) {
      break;
    }
    acc += *sum_out;

    auto s = MakeUnique<u32>(heap, 4u);
    auto t = std::move(s);
    do {
      s = MakeUnique<u32>(heap, 6u);
      break;
    } while (cond);
    acc += *s + *t;
  }
  return acc; // 8 + 31 + 12 + 10 = 61 (when cond = true)
}
"

/-! ## 2. Closed Module Linking `C0Alloc` + `r86_movesem_mod`, `FlatInterp`, `FastInterp` & ASan -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allR86Fns : List Fn := c0AllocMod.fns ++ r86_movesem_mod_fns

private def r86FullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allR86Fns.length [] allR86Fns
    externs := []
    exits := ["c0_abort"] }

private def r86FastMod : LeanQbe.T.Module :=
  { fns := r86FullMod.fns.filter Fn.noStackAlloc
    externs := []
    exits := ["c0_abort"] }

#guard r86FullMod.checkAcyclic == true
#guard r86FastMod.checkAcyclic == true
#guard (PrintC.ppTModule r86FullMod).isOk
#guard (PrintC.ppTHeader r86FullMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatCall (fn : Sym) (argTys retTys : List Ty) (args : Tup Val argTys)
    (m0 : Mem 64) (fuel : Nat := 800000) : IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack r86FullMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

-- 2.1 `FlatInterp` end-to-end runtime verification (including C0Heap 0-leak / 0-double-free!)
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((hAddr, ()), mh0) ← runFlatCall "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (hAddr != 0#64) true "c0_heap_init ok"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)

  let ((r04, ()), m1) ← runFlatCall "test_p04_nested_subobj" [i64, i64, i64] [i32]
    (hAddr, sc + 64#64, sc + 128#64, ()) mh0
  assertEqIO r04 25#32 "P0-4 test_p04_nested_subobj"
  assertEqIO (loadVal m1 i64 (hAddr + 56#64)) (some 0#64) "P0-4 live_allocs == 0"

  let ((r05, ()), m2) ← runFlatCall "test_p05_ref_returning_move"
    [i64, i64, i64, i64, i64, i64] [i32]
    (hAddr, sc, sc + 64#64, sc + 128#64, sc + 192#64, sc + 256#64, ()) m1
  assertEqIO r05 187#32 "P0-5 test_p05_ref_returning_move"
  assertEqIO (loadVal m2 i64 (hAddr + 56#64)) (some 0#64) "P0-5 live_allocs == 0"

  let ((r06, ()), m3) ← runFlatCall "test_p06_single_lower" [i64, i64, i64, i64, i64] [i32]
    (hAddr, sc, sc + 64#64, sc + 192#64, sc + 32#64, ()) m2
  assertEqIO r06 100#32 "P0-6 test_p06_single_lower"
  assertEqIO (loadVal m3 i64 (hAddr + 56#64)) (some 0#64) "P0-6 live_allocs == 0"

  let ((r07, ()), m4) ← runFlatCall "test_p07_default_assign_user_dtor" [i64, i64] [i32]
    (sc, sc + 32#64, ()) m3
  assertEqIO r07 111#32 "P0-7 test_p07_default_assign_user_dtor"

  let ((r08, ()), m5) ← runFlatCall "test_p08_label_decl" [i64, i64] [i32] (hAddr, sc, ()) m4
  assertEqIO r08 147#32 "P0-8 test_p08_label_decl"
  assertEqIO (loadVal m5 i64 (hAddr + 56#64)) (some 0#64) "P0-8 live_allocs == 0"

  let ((r09p, ()), m5b) ← runFlatCall "test_p09_memonly_ptr_alias" [i64, i64, i64] [i32]
    (sc, sc + 320#64, sc + 384#64, ()) m5
  assertEqIO r09p 35#32 "P0-9 test_p09_memonly_ptr_alias"

  let ((r09, ()), m6) ← runFlatCall "test_p09_p19_memonly_alias_and_deref" [i64, i64] [i32]
    (sc, sc + 320#64, ()) m5b
  assertEqIO r09 56#32 "P0-9/P1-9 test_p09_p19_memonly_alias_and_deref"

  let ((r15, ()), m7) ← runFlatCall "test_p15_copy_not_move" [i64] [i32] (sc + 32#64, ()) m6
  assertEqIO r15 171#32 "P1-5 test_p15_copy_not_move"

  let ((r18, ()), m8) ← runFlatCall "test_p18_nested_move" [i64] [i32] (hAddr, ()) m7
  assertEqIO r18 40#32 "P1-8 test_p18_nested_move"
  assertEqIO (loadVal m8 i64 (hAddr + 56#64)) (some 0#64) "P1-8 live_allocs == 0"

  let ((rp2, ()), m9a) ← runFlatCall "test_p2_all" [i64, i64, i64, i64, i64, .bool] [i32]
    (hAddr, sc + 400#64, sc + 32#64, sc + 40#64, sc + 48#64, true, ()) m8
  assertEqIO rp2 61#32 "P2-2..4 test_p2_all (cond=true)"
  let ((rp2f, ()), m9) ← runFlatCall "test_p2_all" [i64, i64, i64, i64, i64, .bool] [i32]
    (hAddr, sc + 400#64, sc + 32#64, sc + 40#64, sc + 48#64, false, ()) m9a
  assertEqIO rp2f 49#32 "P2-2..4 test_p2_all (cond=false)"
  assertEqIO (loadVal m9 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0"
  assertEqIO (loadVal m9 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0"
  assertEqIO (loadVal m9 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored"

-- 2.2 Unfused & Fused `FastInterp.RB64` parity checks (stackalloc-free slice)
private def runFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt r86FastMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp compile failed (fused={fused})")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 800000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let poolCap : Nat := 65536
  let sc : UInt64 := poolCap.toUInt64
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let (h, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (r04, m2) ← run1 "test_p04_nested_subobj" [h, sc + 64, sc + 128] m1
  assertEqIO r04.toUInt32 25 s!"FastInterp(fused={fused}) P0-4"
  let (r05, m3) ← run1 "test_p05_ref_returning_move"
    [h, sc, sc + 64, sc + 128, sc + 192, sc + 256] m2
  assertEqIO r05.toUInt32 187 s!"FastInterp(fused={fused}) P0-5"
  let (r06, m4) ← run1 "test_p06_single_lower" [h, sc, sc + 64, sc + 192, sc + 32] m3
  assertEqIO r06.toUInt32 100 s!"FastInterp(fused={fused}) P0-6"
  let (r07, m5) ← run1 "test_p07_default_assign_user_dtor" [sc, sc + 32] m4
  assertEqIO r07.toUInt32 111 s!"FastInterp(fused={fused}) P0-7"
  let (r08, m6) ← run1 "test_p08_label_decl" [h, sc] m5
  assertEqIO r08.toUInt32 147 s!"FastInterp(fused={fused}) P0-8"
  let (r09p, m7) ← run1 "test_p09_memonly_ptr_alias" [sc, sc + 320, sc + 384] m6
  assertEqIO r09p.toUInt32 35 s!"FastInterp(fused={fused}) P0-9"
  let (r15, m8) ← run1 "test_p15_copy_not_move" [sc + 32] m7
  assertEqIO r15.toUInt32 171 s!"FastInterp(fused={fused}) P1-5"
  let (r18, m9) ← run1 "test_p18_nested_move" [h] m8
  assertEqIO r18.toUInt32 40 s!"FastInterp(fused={fused}) P1-8"
  let (rp2, m10) ← run1 "test_p2_all" [h, sc + 400, sc + 32, sc + 40, sc + 48, 1] m9
  assertEqIO rp2.toUInt32 61 s!"FastInterp(fused={fused}) P2-2..4 (cond=true)"
  let (rp2f, _) ← run1 "test_p2_all" [h, sc + 400, sc + 32, sc + 40, sc + 48, 0] m10
  assertEqIO rp2f.toUInt32 49 s!"FastInterp(fused={fused}) P2-2..4 (cond=false)"

#eval runFastSuite false
#eval runFastSuite true

-- 2.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r86_c0.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  size_t pool_sz = 128u * 1024u;\n" ++
  "  uint8_t * pool = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  ASSERT(pool != NULL);\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  "  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);\n" ++
  "  uint8_t scratch[1024];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 200u; it++) {\n" ++
  "    ASSERT(test_p04_nested_subobj(h, sc + 64ULL, sc + 128ULL) == 25u);\n" ++
  "    ASSERT(test_p05_ref_returning_move(h, sc, sc + 64ULL, sc + 128ULL,\n" ++
  "                                       sc + 192ULL, sc + 256ULL) == 187u);\n" ++
  "    ASSERT(test_p06_single_lower(h, sc, sc + 64ULL, sc + 192ULL, sc + 32ULL) == 100u);\n" ++
  "    ASSERT(test_p07_default_assign_user_dtor(sc, sc + 32ULL) == 111u);\n" ++
  "    ASSERT(test_p08_label_decl(h, sc) == 147u);\n" ++
  "    ASSERT(test_p09_memonly_ptr_alias(sc, sc + 320ULL, sc + 384ULL) == 35u);\n" ++
  "    ASSERT(test_p09_p19_memonly_alias_and_deref(sc, sc + 320ULL) == 56u);\n" ++
  "    ASSERT(test_p15_copy_not_move(sc + 32ULL) == 171u);\n" ++
  "    ASSERT(test_p18_nested_move(h) == 40u);\n" ++
  "    ASSERT(test_p2_all(h, sc + 400ULL, sc + 32ULL, sc + 40ULL, sc + 48ULL, 1) == 61u);\n" ++
  "    ASSERT(test_p2_all(h, sc + 400ULL, sc + 32ULL, sc + 40ULL, sc + 48ULL, 0) == 49u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R86_MOVESEM_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule r86FullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader r86FullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r86_movesem_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "r86_c0.h"
    let cFile := dir / "r86_c0.c"
    let drvFile := dir / "driver.c"
    let binFile := dir / "r86_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile c99AsanDriver
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "R86_MOVESEM_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- Direct AST regression for [P0-8]: `.labelStmt "lbl" (.decl ty "q" (.expr (.stdMove (.var "p"))))`
-- followed by `return std::move(q);` MUST preserve `"q"` in `st.localTys` so `mkMarkDead "q"` is
-- emitted and Pass 4 + `pruneMovedDtors` suppresses `~q` (0 UAF / 0 double-free!).
private partial def stmtHasMarkDead (varNm : String) : CppStmt → Bool
  | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) => nm == varNm
  | .block ss => ss.any (stmtHasMarkDead varNm)
  | .labelStmt _ inner => stmtHasMarkDead varNm inner
  | .ifStmt _ t e? => stmtHasMarkDead varNm t || (e?.any (stmtHasMarkDead varNm))
  | _ => false

#eval show IO Unit from do
  let src := "
  struct Box {
    u32 x;
    Box(u32 v) : x(v) {}
    Box(const Box &) = delete;
    Box & operator=(const Box &) = delete;
    Box(Box && o) : x(o.x) { o.x = 0u; }
    ~Box() { x = 0u; }
  };
  Box f(void) {
    Box p(7u);
    return std::move(p);
  }
  "
  let unit0 ← IO.ofExcept (parseCpp0 src {})
  let (unit1, sym1) ← IO.ofExcept (resolveNamespacesAndCollect unit0)
  let (unit1m, sym1h, hPlan) ← IO.ofExcept (buildClassHierarchies unit1 sym1)
  let sym2 ← IO.ofExcept (collectClassesWithPlan hPlan unit1m sym1h)
  let (unit1mv, sym2b, mt) ← IO.ofExcept (collectMoveSemantics unit1m sym2)
  let boxTy := QualType.plain (.structTag ["Box"] false)
  let lblBody : List CppStmt := [
    .decl boxTy "p" (.ctorArgs [.call ["Box__ctor__u"] true [.intLit 7 .u true]]),
    .gotoStmt "lbl",
    .labelStmt "lbl" (.decl boxTy "q" (.expr (.stdMove (.var "p")))),
    .retStmt [.stdMove (.var "q")]
  ]
  let patchedDecls := unit1mv.decls.map fun
    | .fnDecl fd => if fd.name == "f" then .fnDecl { fd with body := some lblBody } else .fnDecl fd
    | d => d
  let (lowered, _) ← IO.ofExcept
    (checkAndLowerMoves fullHooks sym2b mt { decls := patchedDecls })
  let hasDeadQ := lowered.decls.any fun
    | .fnDecl fd => fd.name == "f" && (fd.body.getD []).any (stmtHasMarkDead "q")
    | _ => false
  if !hasDeadQ then
    throw (IO.userError "P0-8 regression: `.labelStmt` erased 'q' from `st.localTys`!")

/-! ## 3. Fail-Closed Compile-Time Negative Regression Tests (`#guard errHas ...`) -/

section NegativeRegressionTests

-- [P0-5] Moving from `const T &`-returning function or method call MUST be rejected
#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
};
struct Box {
  H m_h;
  Box(u32 v) : m_h(v) {}
  const H & cref() const { return m_h; }
};
u32 bad(const Box & b) {
  H stolen = std::move(b.cref());
  return stolen.x;
}
") "const"

-- [P0-10] `const` member function `.thisExpr`: `peek_crr(std::move(m_up))` MUST be rejected
#guard errHas (compileCpp0ToC0 "
void peek_crr(const UniquePtr<u32> && p) {}
struct ConstBox {
  UniquePtr<u32> m_up;
  ConstBox(void * h) : m_up(MakeUnique<u32>(h, 9u)) {}
  void corrupt() const {
    peek_crr(std::move(m_up));
  }
};
") "const"

-- [P0-10] `const` method `(*this).m_up` and `m_arr[0]` steal MUST also be rejected
#guard errHas (compileCpp0ToC0 "
void peek_crr(const UniquePtr<u32> && p) {}
struct ConstBox2 {
  UniquePtr<u32> m_up;
  ConstBox2(void * h) : m_up(MakeUnique<u32>(h, 9u)) {}
  void corrupt() const {
    peek_crr(std::move((*this).m_up));
  }
};
") "const"

#guard errHas (compileCpp0ToC0 "
void peek_crr(const UniquePtr<u32> && p) {}
struct ConstArrBox {
  UniquePtr<u32> m_arr[2];
  void corrupt() const {
    peek_crr(std::move(m_arr[0]));
  }
};
") "const"

-- [P0-11] `const T & r = std::move(std::move(h));` MUST still freeze `h`!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  RH & operator=(RH && o) { p = o.p; o.p = nullptr; return *this; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
bool bad(u32 * p) {
  RH h(p);
  const RH & r = std::move(std::move(h));
  h = RH(p);
  return r.ok();
}
") "while const reference 'r' aliases it"

-- [P0-11] `const auto & r = std::move(std::move(h));` MUST also freeze `h`!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  RH & operator=(RH && o) { p = o.p; o.p = nullptr; return *this; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
bool bad(u32 * p) {
  RH h(p);
  const auto & r = std::move(std::move(h));
  h = RH(p);
  return r.ok();
}
") "while const reference 'r' aliases it"

-- [P0-11] Moving frozen `h` via nested `std::move(std::move(h))` MUST be rejected!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
bool bad(u32 * p) {
  RH h(p);
  const RH & r = h;
  RH b = std::move(std::move(h));
  return r.ok() && b.ok();
}
") "while const reference 'r' aliases it"

-- [P0-12] `static_cast<T &&>(a)` on const or non-const move-only handle REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  const RH a(p);
  RH b = static_cast<RH &&>(a);
}
") "cannot cast to reference type"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  RH a(p);
  RH b = static_cast<RH &&>(a);
}
") "cannot cast to reference type"

-- [P0-12] C-style `(T)a` cast on move-only/RAII class REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  const RH a(p);
  RH b = (RH)a;
}
") "cannot cast to move-only/RAII class"

-- [P0-12] Casting move-only/RAII `.regHandle` to scalar `(u64)a` REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
u64 bad(u32 * p) {
  RH a(p);
  return (u64)a;
}
") "cannot cast move-only/RAII class"

-- [P0-12] Ternary `cond ? p : q` on const/non-const UniquePtr REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h, bool cond) {
  const UniquePtr<u32> p = MakeUnique<u32>(h, 1u);
  const UniquePtr<u32> q = MakeUnique<u32>(h, 2u);
  auto stolen = cond ? p : q;
  return *stolen;
}
") "ternary '?:' on move-only/RAII class"

#guard errHas (compileCpp0ToC0 "
u32 bad(void * h, bool cond) {
  auto p = MakeUnique<u32>(h, 1u);
  auto q = MakeUnique<u32>(h, 2u);
  auto stolen = std::move(cond ? p : q);
  return *stolen;
}
") "ternary '?:' on move-only/RAII class"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
bool bad(u32 * p, bool cond) {
  RH h1(p);
  RH h2(p);
  const RH & r = cond ? h1 : h2;
  return r.ok();
}
") "ternary '?:' on move-only/RAII class"

-- [P0-13] Multi-return tuple returning UniquePtr/RAII/NoMove REJECTED!
#guard errHas (compileCpp0ToC0 "
(UniquePtr<u32>, u32) bad(void * h) {
  auto p = MakeUnique<u32>(h, 7u);
  return (p, 1u);
}
") "multi-return tuple"

#guard errHas (compileCpp0ToC0 "
(UniquePtr<u32>, u32) bad(void * h) {
  auto p = MakeUnique<u32>(h, 7u);
  return (std::move(p), 1u);
}
") "multi-return tuple"

#guard errHas (compileCpp0ToC0 "
struct NoMove {
  u32 x;
  NoMove(u32 v) : x(v) {}
  NoMove(const NoMove &) = delete;
  NoMove(NoMove &&) = delete;
};
(NoMove, u32) bad(void);
") "multi-return tuple"

-- [P1-5] Non-deleted user-defined copy `operator=(const T &)` REJECTED (never silently dropped)!
#guard errHas (compileCpp0ToC0 "
struct UserCopyAssign {
  u32 x;
  UserCopyAssign(u32 v) : x(v) {}
  UserCopyAssign & operator=(const UserCopyAssign & o) {
    x = o.x + 1u;
    return *this;
  }
};
u32 bad(void) {
  UserCopyAssign a(1u);
  UserCopyAssign b(2u);
  b = a;
  return b.x;
}
") "user-defined copy assignment"

-- [P1-6] Declared-but-undefined move constructor REJECTED!
#guard errHas (compileCpp0ToC0 "
struct UndefMc {
  u32 x;
  UndefMc(u32 v) : x(v) {}
  UndefMc(const UndefMc &) = delete;
  UndefMc(UndefMc && o);
};
u32 bad(void) {
  UndefMc a(1u);
  UndefMc b = std::move(a);
  return b.x;
}
") "declared without a definition"

-- [P1-6] Declared-but-undefined move assignment REJECTED!
#guard errHas (compileCpp0ToC0 "
struct UndefMa {
  u32 x;
  UndefMa(u32 v) : x(v) {}
  UndefMa(const UndefMa &) = delete;
  UndefMa & operator=(const UndefMa &) = delete;
  UndefMa & operator=(UndefMa && o);
};
u32 bad(void) {
  UndefMa a(1u);
  UndefMa b(2u);
  b = std::move(a);
  return b.x;
}
") "declared without a definition"

-- [P1-7] `NoMove &&` return type bypasses deleted move-ctor checks -> REJECTED!
#guard errHas (compileCpp0ToC0 "
struct NoMove {
  u32 x;
  NoMove(u32 v) : x(v) {}
  NoMove(const NoMove &) = delete;
  NoMove(NoMove &&) = delete;
};
NoMove && bad(NoMove & r) {
  return std::move(r);
}
") "move constructor is deleted or unavailable"

#guard errHas (compileCpp0ToC0 "
struct NoMove {
  u32 x;
  NoMove(u32 v) : x(v) {}
  NoMove(const NoMove &) = delete;
  NoMove(NoMove &&) = delete;
};
NoMove && bad(void) {
  NoMove x(5u);
  return std::move(x);
}
") "move constructor is deleted or unavailable"

#guard errHas (compileCpp0ToC0 "
const UniquePtr<u32> && bad(const UniquePtr<u32> & r) {
  return std::move(r);
}
") "const"

-- [P1-8] UAM after nested `std::move(std::move(a))` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  auto a = MakeUnique<u32>(h, 1u);
  auto b = std::move(std::move(a));
  return *a + *b;
}
") "moved-from variable 'a'"

end NegativeRegressionTests

end LeanQbeTest.T.SoundnessR86MoveSemTest
