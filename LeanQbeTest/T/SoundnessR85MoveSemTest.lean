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
# Hourly Audit R85 C++0 `MoveSem.lean` Soundness Regression Suite (`SoundnessR85MoveSemTest`)

Comprehensive positive runtime (`FlatInterp`, unfused & fused `FastInterp`, and `PrintC` C99
`gcc -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined` linked with `C0Alloc`) and
fail-closed compile-time negative tests covering ALL 9 Audit R85 `MoveSem` findings:
1. `[P0-5]`: Per-iteration loop-condition `std::move` & short-circuit lowering (`while`,
   `do-while`, `do-while` with `continue`, and `for`).
2. `[P0-6]`: Non-consuming `std::move(x)` (`!= nullptr`, `.get()`, `const RegHandle &`,
   `const T &` param, discarded expr) and standalone/non-consuming `C(std::move(x))` temporary
   destruction & lifetime extension (`0` leaks, `0` UAF, `0` double-frees).
3. `[P0-7]`: `return std::move(r);` on lvalue reference `T & r` invokes `T(T &&)` / empties `*r`.
4. `[P0-8]`: Early `return *this;` / `return;` inside user move-assign & move-ctor jumps to a
   fresh exit label (including with local RAII guards before and after early returns).
5. `[P0-9]`: Hygienic inlining of user move-ctor & move-assign bodies (`.block`, alpha-renaming
   of locals & labels, bare `this` / `*this`, and `.callExpr`).
6. `[P0-10]`: Class-field member-inits (`mi?`), `fieldDefaults`, subobject user move ctors &
   move assigns preserving non-zero sentinels (`fd = -1`), non-mem `std::move(s.f)`, and
   declaration-order constructor member-initializer evaluation `: m_sub(std::move(p)), ...`.
7. `[P0-11]`: Shadowing-safe `restrictMoveEnv` across inner blocks, `for`-init, move-before-shadow,
   and `break` out of shadowed inner blocks.
8. `[P0-12]`: Fail-closed rejection of `std::move` from `const` in field-assign & deref,
   `const T &&` mutation/move/NRVO, and passing `std::move(x)` to `NoMove &&` / deleted moves.
9. `[P1-4]`: `.array` unwrapping in `anyFieldMoveOnly` and `allFieldsCanMove` enforcement on
   explicit `= default` move constructors and move assignments.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR85MoveSemTest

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
    throwError "SoundnessR85MoveSemTest leaked arch imports: {arch.toList}"

/-! ## 1. Positive Runtime Regression Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) r85_movesem_mod "
struct Audit {
  u32 live;
  u32 moves;
  u32 assigns;
  u32 dtors;
};

// SROA move-only RAII handle (16B, 2 fields)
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

// <= 8B .regHandle move-only RAII handle (8B, single pointer field)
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

// [P0-5] Loop-condition std::move & short-circuit per-iteration lowering
static bool consume_and_add(TrackHandle h, u32 * sum, u32 stop_id) {
  *sum += h.id();
  return h.id() != stop_id;
}

extern \"C\" u32 test_p05_loops(Audit * a, u32 * sum_out) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  *sum_out = 0u;

  // 1. while with short-circuit && std::move (stops at n == 2, final h destroyed at scope exit)
  {
    TrackHandle h(a, 1u);
    u32 n = 0u;
    while (n < 2u && consume_and_add(std::move(h), sum_out, 999u)) {
      h = TrackHandle(a, 10u + n);
      n += 1u;
    }
  }
  if (a->live != 0u || a->dtors != 3u || *sum_out != 11u) { return 1001u; }

  // 2. while where consume returns false on iteration 2 (h moved-from on exit -> no double dtor!)
  *sum_out = 0u;
  {
    TrackHandle h(a, 5u);
    u32 n = 0u;
    while (n < 4u && consume_and_add(std::move(h), sum_out, 20u)) {
      h = TrackHandle(a, 20u + n);
      n += 1u;
    }
  }
  if (a->live != 0u || a->dtors != 5u || *sum_out != 25u) { return 1002u; }

  // 3. do-while with std::move + continue in body (must NOT hoist move before iteration 1!)
  *sum_out = 0u;
  {
    TrackHandle h;
    u32 n = 0u;
    do {
      h = TrackHandle(a, 30u + n);
      n += 1u;
      if (n == 1u) {
        continue;
      }
      *sum_out += 1u;
    } while (n < 3u && consume_and_add(std::move(h), sum_out, 999u));
  }
  // iter 1: h=30, n=1, continue -> 1<3 && consume(30) [sum=30]
  // iter 2: h=31, n=2, sum+=1 [sum=31] -> 2<3 && consume(31) [sum=62]
  // iter 3: h=32, n=3, sum+=1 [sum=63] -> 3<3 false -> h=32 destroyed at scope exit!
  if (a->live != 0u || a->dtors != 8u || *sum_out != 63u) { return 1003u; }

  // 4. for loop with short-circuit && std::move in condition
  *sum_out = 0u;
  {
    TrackHandle h(a, 2u);
    for (u32 i = 0u; i < 2u && consume_and_add(std::move(h), sum_out, 999u); i++) {
      h = TrackHandle(a, 40u + i);
    }
  }
  // i=0: consume(2), h=40; i=1: consume(40), h=41; i=2: short-circuit, h=41 destroyed at exit!
  if (a->live != 0u || a->dtors != 11u || *sum_out != 42u) { return 1004u; }

  return a->dtors * 100u + *sum_out;
}

// [P0-6] Non-consuming std::move(x) & standalone/non-consuming C(std::move(x))
static u32 inspect_reg(const RegHandle & r) {
  return r.alive() ? 1u : 0u;
}

extern \"C\" u32 test_p06_nonconsuming(void * heap, u32 * reg_dtors) {
  *reg_dtors = 0u;
  u32 acc = 0u;

  // 1. UniquePtr: std::move(up) != nullptr, std::move(up).get(), discarded std::move(up);
  //    and standalone UniquePtr<u32>(std::move(up2));
  {
    auto up1 = MakeUnique<u32>(heap, 41u);
    if (std::move(up1) != nullptr) {
      acc += 1u;
    }
    u32 * raw = std::move(up1).get();
    if (raw == nullptr || *raw != 41u) { return 2001u; }
    std::move(up1);
    acc += *up1;

    auto up2 = MakeUnique<u32>(heap, 59u);
    UniquePtr<u32>(std::move(up2));

    auto up3 = MakeUnique<u32>(heap, 61u);
    if (UniquePtr<u32>(std::move(up3)).get() == nullptr) { return 2010u; }
  }
  if (acc != 42u) { return 2002u; }

  // 2. RegHandle: const RegHandle & r = std::move(h), inspect(std::move(h)),
  //    RegHandle(std::move(h)).alive(), const RegHandle & r = RegHandle(std::move(h))
  {
    RegHandle h1(reg_dtors);
    const RegHandle & r1 = std::move(h1);
    if (!r1.alive()) { return 2003u; }

    RegHandle h2(reg_dtors);
    if (inspect_reg(std::move(h2)) != 1u) { return 2004u; }

    RegHandle h3(reg_dtors);
    bool a3 = RegHandle(std::move(h3)).alive();
    // Temporary RegHandle(std::move(h3)) MUST already be destroyed at end of full-expression!
    if (!a3 || *reg_dtors != 1u) { return 2005u; }

    RegHandle h4(reg_dtors);
    const RegHandle & r4 = RegHandle(std::move(h4));
    // Lifetime-extended temporary MUST still be alive here (dtors still 1)!
    if (!r4.alive() || *reg_dtors != 1u) { return 2006u; }

    RegHandle h5(reg_dtors);
    if (inspect_reg(RegHandle(std::move(h5))) != 1u) { return 2007u; }
    // Temporary passed to const & param MUST be destroyed at full-expression exit (dtors == 2)!
    if (*reg_dtors != 2u) { return 2008u; }
  }
  // Scope exit destroys r4's lifetime-extended temp, h2, h1 -> total dtors == 5!
  if (*reg_dtors != 5u) { return 2009u; }
  return acc * 10u + *reg_dtors;
}

// [P0-7] return std::move(r) on lvalue reference T & r
static TrackHandle steal_track_ref(TrackHandle & r) {
  return std::move(r);
}

static UniquePtr<u32> steal_uptr_ref(UniquePtr<u32> & r) {
  return std::move(r);
}

static RegHandle steal_reg_ref(RegHandle & r) {
  return std::move(r);
}

extern \"C\" u32 test_p07_return_move_ref(void * heap, Audit * a, u32 * reg_dtors,
    TrackHandle * slot_t, RegHandle * slot_r) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  *reg_dtors = 0u;

  TrackHandle::init(slot_t, a, 73u);
  u32 tid = 0u;
  {
    TrackHandle owned = steal_track_ref(*slot_t);
    tid = owned.id();
    // *slot_t MUST be emptied by move ctor inside steal_track_ref!
    if (slot_t->id() != 0u) { return 3001u; }
  }
  TrackHandle::destroy(slot_t);
  if (a->live != 0u || a->dtors != 1u || a->moves < 1u) { return 3002u; }

  auto slot_u = MakeUnique<UniquePtr<u32>>(heap);
  *slot_u = MakeUnique<u32>(heap, 88u);
  u32 uval = 0u;
  {
    UniquePtr<u32> u2 = steal_uptr_ref(*slot_u);
    if (*slot_u != nullptr) { return 3003u; }
    uval = *u2;
  }

  RegHandle::init(slot_r, reg_dtors);
  {
    RegHandle r2 = steal_reg_ref(*slot_r);
    if (slot_r->alive() || !r2.alive()) { return 3004u; }
  }
  RegHandle::destroy(slot_r);
  if (*reg_dtors != 1u) { return 3005u; }

  return tid + uval + *reg_dtors;
}

// [P0-8] Early return *this; / return; inside user move-assign & move-ctor
class ScopeTick {
private:
  u32 * m_p;
public:
  inline ScopeTick(u32 * p) : m_p(p) {}
  inline ~ScopeTick() { *m_p += 1u; }
};

class EarlyRetObj {
private:
  u32 * m_log;
  u32 * m_ticks;
  u32 m_val;
public:
  inline EarlyRetObj(u32 * log, u32 * ticks, u32 v) : m_log(log), m_ticks(ticks), m_val(v) {}
  EarlyRetObj(const EarlyRetObj &) = delete;
  EarlyRetObj & operator=(const EarlyRetObj &) = delete;
  inline EarlyRetObj(EarlyRetObj && o) : m_log(o.m_log), m_ticks(o.m_ticks), m_val(o.m_val) {
    if (m_val == 0u) {
      return;
    }
    ScopeTick g(m_ticks);
    *m_log += 10u;
    if (m_val == 77u) {
      o.m_val = 0u;
      return;
    }
    *m_log += 1000u;
    o.m_val = 0u;
  }
  inline EarlyRetObj & operator=(EarlyRetObj && o) {
    if (this == &o) {
      return *this;
    }
    for (u32 k = 0u; k < 1u; k++) {
      if (o.m_val == 44u) {
        m_val = 44u;
        o.m_val = 0u;
        *m_log += 300u;
        return *this;
      }
    }
    if (o.m_val == 55u) {
      m_val = 55u;
      o.m_val = 0u;
      *m_log += 100u;
      return *this;
    }
    ScopeTick g(m_ticks);
    if (o.m_val == 66u) {
      m_val = 66u;
      o.m_val = 0u;
      *m_log += 200u;
      return *this;
    }
    m_val = o.m_val;
    o.m_val = 0u;
    *m_log += 1u;
    return *this;
  }
  inline u32 val(void) const { return m_val; }
};

extern \"C\" u32 test_p08_early_return(u32 * log, u32 * ticks) {
  *log = 0u;
  *ticks = 0u;
  EarlyRetObj z(log, ticks, 0u);
  EarlyRetObj z2 = std::move(z);     // early return BEFORE ScopeTick -> log+0, ticks+0
  EarlyRetObj s(log, ticks, 77u);
  EarlyRetObj s2 = std::move(s);     // early return AFTER ScopeTick -> log+10, ticks+1 (NOT +1000!)
  EarlyRetObj a(log, ticks, 55u);
  s2 = std::move(a);                 // early return BEFORE ScopeTick -> log+100, ticks+0 (NOT +1!)
  EarlyRetObj b(log, ticks, 66u);
  s2 = std::move(b);                 // early return AFTER ScopeTick -> log+200, ticks+1 (NOT +1!)
  EarlyRetObj c(log, ticks, 8u);
  s2 = std::move(c);                 // normal fallthrough -> log+1, ticks+1
  // Also test early return inside a `for` loop in `operator=` AND in a `for` step!
  for (u32 i = 0u; i < 1u; s2 = EarlyRetObj(log, ticks, 44u)) {
    i += 1u;
  }
  // Expected: log = 311 + 300 = 611, ticks = 3, s2.val() = 44, z2.val() = 0
  if (z2.val() != 0u || s2.val() != 44u) { return 4001u; }
  return (*log) * 10u + (*ticks);
}

// [P0-9] Hygienic inlining: .block, alpha-renaming locals/labels, bare this/*this, .callExpr
static u32 bump_x2(u32 x) { return x * 2u; }
static (u32, u32) split_pair(u32 x) { return (x, 1u); }

class HygienicObj {
private:
  u32 m_v;
  u32 (*m_cb)(u32);
public:
  inline HygienicObj(u32 v, u32 (*cb)(u32)) : m_v(v), m_cb(cb) {}
  HygienicObj(const HygienicObj &) = delete;
  HygienicObj & operator=(const HygienicObj &) = delete;
  inline HygienicObj(HygienicObj && other) : m_v(0u), m_cb(other.m_cb) {
    auto [tmp, extra] = split_pair(other.m_v);
    if (tmp == 0u) { goto done_mv; }
    (*this).m_v = m_cb(tmp) + extra - 1u;
  done_mv:
    other.m_v = 0u;
  }
  inline HygienicObj & operator=(HygienicObj && other) {
    if (this != &other) {
      u32 tmp = other.m_v;
      if (tmp == 0u) { goto done_asg; }
      (*this).m_v = other.m_cb(tmp) + 1u;
    done_asg:
      m_cb = other.m_cb;
      other.m_v = 0u;
    }
    return *this;
  }
  inline u32 val(void) const { return m_v; }
};

struct MemThisObj {
  u64 pad[2];
  u32 tag;
  static void stamp_ptr(MemThisObj * self, u32 v) { self->tag = v; }
  inline MemThisObj() : tag(0u) {}
  inline MemThisObj(u32 v) : tag(v) {}
  MemThisObj(const MemThisObj &) = delete;
  MemThisObj & operator=(const MemThisObj &) = delete;
  inline MemThisObj(MemThisObj && o) : tag(0u) {
    MemThisObj::stamp_ptr(this, o.tag + 5u);
    o.tag = 0u;
  }
  inline MemThisObj & operator=(MemThisObj && o) {
    if (this != &o) {
      MemThisObj::stamp_ptr(this, o.tag + 7u);
      o.tag = 0u;
    }
    return *this;
  }
};

struct OuterCaller {
  u32 dummy;
  inline OuterCaller(u32 d) : dummy(d) {}
  inline u32 move_mem_inside_method(MemThisObj * dst, MemThisObj * src) {
    *dst = std::move(*src);
    return dst->tag + dummy;
  }
};

extern \"C\" u32 test_p09_hygiene(MemThisObj * dst, MemThisObj * src) {
  u32 tmp = 100u;
  u32 extra = 50u;
  HygienicObj a(7u, bump_x2);
  HygienicObj b = std::move(a);      // b.val = 14; caller `tmp` & `extra` MUST stay intact!
  HygienicObj c = std::move(b);      // c.val = 28; duplicate label `done_mv` MUST be alpha-renamed!
  HygienicObj d(3u, bump_x2);
  c = std::move(d);                  // c.val = 7
  HygienicObj e(4u, bump_x2);
  c = std::move(e);                  // c.val = 9; duplicate label `done_asg` MUST be alpha-renamed!
  if (tmp != 100u || extra != 50u) { return 5001u; }

  // Source variable itself named `tmp` colliding with body-local `u32 tmp`!
  u32 inner_v = 0u;
  {
    HygienicObj tmp(6u, bump_x2);
    HygienicObj dst_h = std::move(tmp);
    inner_v = dst_h.val(); // 12
  }

  // Bare `this` inside MemThisObj::operator= called from OuterCaller's method
  MemThisObj::init(dst, 1u);
  MemThisObj::init(src, 20u);
  OuterCaller oc(2u);
  // Direct mem-to-mem move-assign: *dst gets src->tag + 7 -> 27, + dummy 2 -> 29!
  u32 mem_v = oc.move_mem_inside_method(dst, src);
  if (src->tag != 0u || dst->tag != 27u) { return 5002u; }
  return tmp + c.val() + inner_v + mem_v; // 100 + 9 + 12 + 29 = 150
}

// [P0-10] Subobject user move ctors/assigns (sentinel -1), mi?, fieldDefaults, non-mem s.f,
//         and declaration-order `: m_sub(std::move(p)), m_step(...)`
class FdHandle {
private:
  u32 * m_log;
  i32 m_fd;
public:
  inline FdHandle() : m_log(nullptr), m_fd(-1) {}
  inline FdHandle(u32 * log, i32 fd) : m_log(log), m_fd(fd) {}
  FdHandle(const FdHandle &) = delete;
  FdHandle & operator=(const FdHandle &) = delete;
  inline FdHandle(FdHandle && o) : m_log(o.m_log), m_fd(o.m_fd) {
    if (m_log != nullptr) { *m_log = (*m_log) * 10u + 1u; }
    o.m_fd = -1;
  }
  inline FdHandle & operator=(FdHandle && o) {
    if (this != &o) {
      if (m_log != nullptr && m_fd >= 0) { *m_log = (*m_log) * 10u + 8u; }
      m_log = o.m_log;
      m_fd = o.m_fd;
      if (m_log != nullptr) { *m_log = (*m_log) * 10u + 2u; }
      o.m_fd = -1;
    }
    return *this;
  }
  inline ~FdHandle() {
    if (m_log != nullptr && m_fd >= 0) { *m_log = (*m_log) * 10u + 9u; }
  }
  inline i32 fd(void) const { return m_fd; }
};

struct FdPair {
  FdHandle a;
  FdHandle b;
  inline FdPair(u32 * log, i32 fa, i32 fb) : a(log, fa), b(log, fb) {}
  FdPair(const FdPair &) = delete;
  FdPair & operator=(const FdPair &) = delete;
  FdPair(FdPair &&) = default;
  FdPair & operator=(FdPair &&) = default;
};

struct CustomMoveInit {
  FdHandle m_in;
  FdHandle m_swapped;
  u32 m_defaulted = 77u;
  inline CustomMoveInit(u32 * log, i32 x) : m_in(log, x), m_swapped(log, -1) {}
  CustomMoveInit(const CustomMoveInit &) = delete;
  // Explicitly initializes m_in(log, 42) (NOT moving o.m_in!) and m_swapped(std::move(o.m_in))!
  // Leaves m_defaulted omitted so fieldDefaults (77u) MUST apply!
  inline CustomMoveInit(CustomMoveInit && o)
      : m_in(nullptr, 42), m_swapped(std::move(o.m_in)) {}
};

static u32 record_step2(u32 * log) {
  *log = (*log) * 10u + 3u;
  return *log;
}

class OrderedCtor {
private:
  FdHandle m_sub;
  u32 m_step;
  u32 m_def = 55u;
public:
  inline OrderedCtor(FdHandle p, u32 * log)
      : m_sub(std::move(p)), m_step(record_step2(log)) {}
  inline i32 sub_fd(void) const { return m_sub.fd(); }
  inline u32 step(void) const { return m_step; }
  inline u32 def(void) const { return m_def; }
};

struct ImplicitFdPair {
  FdHandle a;
  FdHandle b;
};

static FdHandle steal_fd_ref(FdHandle & r) {
  return std::move(r);
}

extern \"C\" u32 test_p10_subobj_and_inits(u32 * log, FdHandle * slot_fd) {
  // 0. Implicit (undeclared) memberwise move ctor & move assign + return std::move(FdHandle &)
  *log = 0u;
  {
    ImplicitFdPair ip1;
    ip1.a = FdHandle(log, 11);
    ip1.b = FdHandle(log, 12);
    ImplicitFdPair ip2 = std::move(ip1);
    if (ip2.a.fd() != 11 || ip2.b.fd() != 12) { return 6008u; }
    FdHandle::init(slot_fd);
    *slot_fd = std::move(ip2.a);
    if (ip2.a.fd() != -1) { return 6011u; }
    FdHandle stolen = steal_fd_ref(*slot_fd);
    if (slot_fd->fd() != -1 || stolen.fd() != 11) { return 6009u; }
    FdHandle::destroy(slot_fd);
  }
  // log: 22 (ip1.a/b op=), 11 (ip2 move), 12 (*slot_fd = move(ip2.a)), 1 (steal_fd_ref),
  //      99 (~stolen, ~ip2.b; ip2.a & *slot_fd are -1 so skipped!)
  if (*log != 221112199u) { return 6010u; }

  // 1. Defaulted move ctor & move assign on FdPair MUST invoke FdHandle's user move ctor/assign!
  *log = 0u;
  {
    FdPair p1(log, 4, 5);
    FdPair p2 = std::move(p1); // FdHandle(FdHandle&&) x2 -> log = 11; p1.a.fd == -1, p1.b.fd == -1!
    FdPair p3(log, 6, 7);
    p2 = std::move(p3);        // FdHandle::op= x2: close(4)->8, asg->2, close(5)->8, asg->2!
    if (p2.a.fd() != 6 || p2.b.fd() != 7) { return 6001u; }
    // 2. Non-mem std::move(s.f) MUST call FdHandle(FdHandle&&) and set p2.a.fd = -1 (NOT 0!)
    FdHandle ext = std::move(p2.a);
    if (p2.a.fd() != -1 || ext.fd() != 6) { return 6002u; }
  }
  // Expected log: 11 (p2 move) -> 118282 (p2=p3) -> 1182821 (ext=move(p2.a)) -> 118282199 (~ext,~b)
  if (*log != 118282199u) { return 6003u; }

  // 3. User move ctor with explicit class-field mi? and omitted fieldDefaults!
  *log = 0u;
  {
    CustomMoveInit c1(log, 9);
    CustomMoveInit c2 = std::move(c1);
    if (c2.m_in.fd() != 42 || c2.m_swapped.fd() != 9 || c2.m_defaulted != 77u) {
      return 6004u;
    }
  }
  // log: 1 (m_swapped move) -> 19 (~c2.m_swapped; c2.m_in has log=nullptr, c1 suppressed)
  if (*log != 19u) { return 6005u; }

  // 4. Constructor `: m_sub(std::move(p)), m_step(record_step2(log))` declaration order!
  *log = 0u;
  {
    FdHandle h(log, 3);
    OrderedCtor oc(std::move(h), log);
    // Transfer h -> param p (log: 1), then m_sub(std::move(p)) (log: 11),
    // then m_step(record_step2(log)) (log: 113)!
    if (oc.sub_fd() != 3 || oc.step() != 113u || oc.def() != 55u) { return 6006u; }
  }
  // ~oc destroys m_sub (log: 1139); param p & h suppressed!
  if (*log != 1139u) { return 6007u; }

  return 777u;
}

// [P0-11] Positive test: shadowing a LIVE outer variable in inner block preserves outer live state
extern \"C\" u32 test_p11_shadow_live(void * heap) {
  auto p = MakeUnique<u32>(heap, 33u);
  u32 inner_sum = 0u;
  {
    u32 p = 11u;
    inner_sum = p;
  }
  return inner_sum + *p; // 44
}

// [P1-4] Positive test: valid `= default` move ctor & assign when all fields are movable
struct MovableTok {
  u32 id;
  inline MovableTok(u32 v) : id(v) {}
  MovableTok(const MovableTok &) = delete;
  MovableTok & operator=(const MovableTok &) = delete;
  MovableTok(MovableTok &&) = default;
  MovableTok & operator=(MovableTok &&) = default;
};

struct GoodDefWrap {
  MovableTok tok;
  inline GoodDefWrap(u32 v) : tok(v) {}
  GoodDefWrap(GoodDefWrap &&) = default;
  GoodDefWrap & operator=(GoodDefWrap &&) = default;
};

extern \"C\" u32 test_p14_good_default(void) {
  GoodDefWrap a(19u);
  GoodDefWrap b = std::move(a);
  GoodDefWrap c(25u);
  b = std::move(c);
  return b.tok.id; // 25
}
"

/-! ## 2. Closed Module Linking `C0Alloc` + `r85_movesem_mod`, `FlatInterp`, `FastInterp` & ASan -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allR85Fns : List Fn := c0AllocMod.fns ++ r85_movesem_mod_fns

private def r85FullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allR85Fns.length [] allR85Fns
    externs := []
    exits := ["c0_abort"] }

#guard r85FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r85FullMod).isOk
#guard (PrintC.ppTHeader r85FullMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatCall (fn : Sym) (argTys retTys : List Ty) (args : Tup Val argTys)
    (m0 : Mem 64) (fuel : Nat := 800000) : IO (Tup Val retTys × Mem 64) :=
  match interpModule r85FullMod fuel fn argTys retTys args m0 with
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
  let scratch : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 512)
  let ((hAddr, ()), mh0) ← runFlatCall "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (hAddr != 0#64) true "c0_heap_init ok"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)

  let ((r05, ()), m1) ← runFlatCall "test_p05_loops" [i64, i64] [i32]
    (scratch, scratch + 32#64, ()) mh0
  assertEqIO r05 1142#32 "P0-5 test_p05_loops"

  let ((r06, ()), m2) ← runFlatCall "test_p06_nonconsuming" [i64, i64] [i32]
    (hAddr, scratch + 40#64, ()) m1
  assertEqIO r06 425#32 "P0-6 test_p06_nonconsuming"
  assertEqIO (loadVal m2 i64 (hAddr + 56#64)) (some 0#64) "P0-6 C0Heap live_allocs == 0"
  assertEqIO (loadVal m2 i64 (hAddr + 64#64)) (some 0#64) "P0-6 C0Heap live_bytes == 0"
  assertEqIO (loadVal m2 i32 (hAddr + 76#64)) free0 "P0-6 C0Heap free_pages restored"

  let ((r07, ()), m3) ← runFlatCall "test_p07_return_move_ref" [i64, i64, i64, i64, i64] [i32]
    (hAddr, scratch, scratch + 40#64, scratch + 64#64, scratch + 128#64, ()) m2
  assertEqIO r07 162#32 "P0-7 test_p07_return_move_ref"
  assertEqIO (loadVal m3 i64 (hAddr + 56#64)) (some 0#64) "P0-7 C0Heap live_allocs == 0"

  let ((r08, ()), m4) ← runFlatCall "test_p08_early_return" [i64, i64] [i32]
    (scratch + 48#64, scratch + 56#64, ()) m3
  assertEqIO r08 6113#32 "P0-8 test_p08_early_return"

  let ((r09, ()), m5) ← runFlatCall "test_p09_hygiene" [i64, i64] [i32]
    (scratch + 160#64, scratch + 224#64, ()) m4
  assertEqIO r09 150#32 "P0-9 test_p09_hygiene"

  let ((r10, ()), m6) ← runFlatCall "test_p10_subobj_and_inits" [i64, i64] [i32]
    (scratch + 48#64, scratch + 288#64, ()) m5
  assertEqIO r10 777#32 "P0-10 test_p10_subobj_and_inits"

  let ((r11, ()), m7) ← runFlatCall "test_p11_shadow_live" [i64] [i32] (hAddr, ()) m6
  assertEqIO r11 44#32 "P0-11 test_p11_shadow_live"
  assertEqIO (loadVal m7 i64 (hAddr + 56#64)) (some 0#64) "P0-11 C0Heap live_allocs == 0"

  let ((r14, ()), _) ← runFlatCall "test_p14_good_default" [] [i32] () m7
  assertEqIO r14 25#32 "P1-4 test_p14_good_default"

-- 2.2 Unfused & Fused `FastInterp` parity checks
private def runFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt r85FullMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp compile failed (fused={fused})")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 800000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let poolCap : Nat := 65536
  let scratch : UInt64 := poolCap.toUInt64
  let m0 := zeroMemRegion 0#64 (poolCap + 512)
  let (h, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (r05, m2) ← run1 "test_p05_loops" [scratch, scratch + 32] m1
  assertEqIO r05.toUInt32 1142 s!"FastInterp(fused={fused}) P0-5"
  let (r06, m3) ← run1 "test_p06_nonconsuming" [h, scratch + 40] m2
  assertEqIO r06.toUInt32 425 s!"FastInterp(fused={fused}) P0-6"
  let (r07, m4) ← run1 "test_p07_return_move_ref"
    [h, scratch, scratch + 40, scratch + 64, scratch + 128] m3
  assertEqIO r07.toUInt32 162 s!"FastInterp(fused={fused}) P0-7"
  let (r08, m5) ← run1 "test_p08_early_return" [scratch + 48, scratch + 56] m4
  assertEqIO r08.toUInt32 6113 s!"FastInterp(fused={fused}) P0-8"
  let (r09, m6) ← run1 "test_p09_hygiene" [scratch + 160, scratch + 224] m5
  assertEqIO r09.toUInt32 150 s!"FastInterp(fused={fused}) P0-9"
  let (r10, m7) ← run1 "test_p10_subobj_and_inits" [scratch + 48, scratch + 288] m6
  assertEqIO r10.toUInt32 777 s!"FastInterp(fused={fused}) P0-10"
  let (r11, m8) ← run1 "test_p11_shadow_live" [h] m7
  assertEqIO r11.toUInt32 44 s!"FastInterp(fused={fused}) P0-11"
  let (r14, _) ← run1 "test_p14_good_default" [] m8
  assertEqIO r14.toUInt32 25 s!"FastInterp(fused={fused}) P1-4"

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
  "#include \"r85_c0.h\"\n\n" ++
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
  "  uint8_t scratch[512];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 200u; it++) {\n" ++
  "    ASSERT(test_p05_loops(sc, sc + 32ULL) == 1142u);\n" ++
  "    ASSERT(test_p06_nonconsuming(h, sc + 40ULL) == 425u);\n" ++
  "    ASSERT(test_p07_return_move_ref(h, sc, sc + 40ULL, sc + 64ULL,\n" ++
  "                                    sc + 128ULL) == 162u);\n" ++
  "    ASSERT(test_p08_early_return(sc + 48ULL, sc + 56ULL) == 6113u);\n" ++
  "    ASSERT(test_p09_hygiene(sc + 160ULL, sc + 224ULL) == 150u);\n" ++
  "    ASSERT(test_p10_subobj_and_inits(sc + 48ULL, sc + 288ULL) == 777u);\n" ++
  "    ASSERT(test_p11_shadow_live(h) == 44u);\n" ++
  "    ASSERT(test_p14_good_default() == 25u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R85_MOVESEM_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule r85FullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader r85FullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r85_movesem_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "r85_c0.h"
    let cFile := dir / "r85_c0.c"
    let drvFile := dir / "driver.c"
    let binFile := dir / "r85_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile c99AsanDriver
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "R85_MOVESEM_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Compile-Time Negative Regression Tests (`#guard errHas ...`) -/

section NegativeRegressionTests

-- [P0-6] Use-after-move after standalone `UniquePtr(std::move(up));` MUST be rejected
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  auto up = MakeUnique<u32>(h, 1u);
  UniquePtr<u32>(std::move(up));
  return *up;
}
") "moved-from variable 'up'"

-- [P0-6] Mutating local while `const RegHandle & r = std::move(h)` aliases it MUST be rejected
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
  const RH & r = std::move(h);
  h = RH(p);
  return r.ok();
}
") "while const reference 'r' aliases it"

-- [P0-9] Bare `this` escape inside move ctor of non-memory `.regHandle` class REJECTED
#guard errHas (compileCpp0ToC0 "
struct BadRegThis {
  u32 x;
  static void touch(BadRegThis * p) { p->x = 1u; }
  BadRegThis(u32 v) : x(v) {}
  BadRegThis(const BadRegThis &) = delete;
  BadRegThis(BadRegThis && o) : x(o.x) { BadRegThis::touch(this); o.x = 0u; }
};
u32 bad(void) {
  BadRegThis a(5u);
  BadRegThis b = std::move(a);
  return b.x;
}
") "bare 'this' pointer"

-- [P0-10] Out-of-order ctor member-init UAM (`m_a` declared before `m_b` moves `p` first!)
#guard errHas (compileCpp0ToC0 "
struct Tok {
  u32 x;
  Tok(u32 v) : x(v) {}
  Tok(const Tok &) = delete;
  Tok(Tok && o) : x(o.x) { o.x = 0u; }
  u32 get() const { return x; }
};
struct BadOrder {
  Tok m_a;
  u32 m_b;
  BadOrder(Tok p) : m_b(p.get()), m_a(std::move(p)) {}
};
u32 bad(void) {
  Tok t(5u);
  BadOrder bo(std::move(t));
  return bo.m_b;
}
") "moved-from variable 'p'"

-- [P0-11] Inner-block variable shadowing MUST NOT resurrect outer moved-from variable!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  auto p = MakeUnique<u32>(h, 42u);
  auto q = std::move(p);
  {
    u32 p = 1u;
  }
  return *p + *q;
}
") "moved-from variable 'p'"

-- [P0-11] `for`-init shadowing MUST NOT resurrect outer moved-from variable!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  auto p = MakeUnique<u32>(h, 42u);
  auto q = std::move(p);
  for (u32 p = 0u; p < 1u; p++) {}
  return *p + *q;
}
") "moved-from variable 'p'"

-- [P0-11] Move BEFORE shadow inside inner block MUST still mark outer variable moved on exit!
#guard errHas (compileCpp0ToC0 "
void sink(UniquePtr<u32> && x) {}
u32 bad(void * h) {
  auto p = MakeUnique<u32>(h, 42u);
  {
    sink(std::move(p));
    u32 p = 1u;
  }
  return *p;
}
") "moved-from variable 'p'"

-- [P0-11] `break` out of shadowed inner block MUST NOT leak inner `.live` onto outer moved `p`!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h, bool cond) {
  auto p = MakeUnique<u32>(h, 42u);
  auto q = std::move(p);
  while (cond) {
    {
      u32 p = 1u;
      break;
    }
  }
  return *p + *q;
}
") "moved-from variable 'p'"

-- [P0-12] Field-assign `box.h = std::move(*const_ptr)` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H() : x(0u) {}
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
  H & operator=(H && o) { x = o.x; o.x = 0u; return *this; }
};
struct Box { H h; };
void bad(const H * cp) {
  Box box;
  box.h = std::move(*cp);
}
") "const"

-- [P0-12] Direct move-init from `std::move(*const_ptr)` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
};
u32 bad(const H * cp) {
  H h = std::move(*cp);
  return h.x;
}
") "const"

-- [P0-12] Mutating / moving / NRVO-returning `const T &&` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H() : x(0u) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
  H & operator=(H && o) { x = o.x; o.x = 0u; return *this; }
};
void bad(const H && r) {
  r = H();
}
") "const"

#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H() : x(0u) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
  H & operator=(H && o) { x = o.x; o.x = 0u; return *this; }
};
struct Box { H h; };
void bad(const Box && b) {
  b.h = H();
}
") "const"

#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
};
void bad(const H && r) {
  H dst = std::move(r);
}
") "const"

#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
};
H bad(const H && r) {
  return r;
}
") "cannot return lvalue of move-only"

-- [P0-12] Passing `std::move(x)` to `void f(NoMove && r)` when move ctor deleted REJECTED!
#guard errHas (compileCpp0ToC0 "
struct NoMove {
  u32 x;
  NoMove(u32 v) : x(v) {}
  NoMove(const NoMove &) = delete;
  NoMove(NoMove &&) = delete;
};
void take_rv(NoMove && r) {}
void bad(void) {
  NoMove x(5u);
  take_rv(std::move(x));
}
") "move constructor is deleted or unavailable"

#guard errHas (compileCpp0ToC0 "
struct NoMove {
  u32 x;
  NoMove(u32 v) : x(v) {}
  NoMove(const NoMove &) = delete;
  NoMove(NoMove &&) = delete;
};
NoMove bad(NoMove & r) {
  return std::move(r);
}
") "deleted"

#guard errHas (compileCpp0ToC0 "
struct CopyOnly {
  u32 x;
  CopyOnly(u32 v) : x(v) {}
  CopyOnly(CopyOnly &&) = delete;
};
void bad(void) {
  CopyOnly a(1u);
  CopyOnly b = std::move(a);
}
") "deleted"

-- [P1-4] Copying struct containing array of non-RAII move-only types REJECTED!
#guard errHas (compileCpp0ToC0 "
struct MoveOnlyTok {
  u32 id;
  MoveOnlyTok() : id(0u) {}
  MoveOnlyTok(const MoveOnlyTok &) = delete;
  MoveOnlyTok(MoveOnlyTok &&) = default;
};
struct ArrHolder {
  MoveOnlyTok toks[2];
};
void bad(const ArrHolder * src, ArrHolder * dst) {
  *dst = *src;
}
") "move-only"

-- [P1-4] Explicit `= default` move ctor/assign with immovable field REJECTED!
#guard errHas (compileCpp0ToC0 "
struct Immovable {
  u32 x;
  Immovable(u32 v) : x(v) {}
  Immovable(const Immovable &) = delete;
  Immovable(Immovable &&) = delete;
  Immovable & operator=(const Immovable &) = delete;
  Immovable & operator=(Immovable &&) = delete;
};
struct BadDefWrap {
  Immovable m;
  BadDefWrap(u32 v) : m(v) {}
  BadDefWrap(BadDefWrap &&) = default;
};
void bad(void) {
  BadDefWrap a(1u);
  BadDefWrap b = std::move(a);
}
") "deleted"

#guard errHas (compileCpp0ToC0 "
struct Immovable {
  u32 x;
  Immovable(u32 v) : x(v) {}
  Immovable(const Immovable &) = delete;
  Immovable(Immovable &&) = delete;
  Immovable & operator=(const Immovable &) = delete;
  Immovable & operator=(Immovable &&) = delete;
};
struct BadDefWrap {
  Immovable m;
  BadDefWrap(u32 v) : m(v) {}
  BadDefWrap(BadDefWrap &&) = default;
};
void bad(void) {
  BadDefWrap a(1u);
  BadDefWrap b(std::move(a));
}
") "deleted"

#guard errHas (compileCpp0ToC0 "
struct Immovable {
  u32 x;
  Immovable(u32 v) : x(v) {}
  Immovable(const Immovable &) = delete;
  Immovable(Immovable &&) = delete;
  Immovable & operator=(const Immovable &) = delete;
  Immovable & operator=(Immovable &&) = delete;
};
struct BadDefAssign {
  Immovable m;
  BadDefAssign(u32 v) : m(v) {}
  BadDefAssign & operator=(BadDefAssign &&) = default;
};
void bad(void) {
  BadDefAssign a(1u);
  BadDefAssign b(2u);
  b = std::move(a);
}
") "deleted"

#guard errHas (compileCpp0ToC0 "
struct MoveOnlyTok {
  u32 id;
  MoveOnlyTok() : id(0u) {}
  MoveOnlyTok(const MoveOnlyTok &) = delete;
  MoveOnlyTok(MoveOnlyTok &&) = default;
};
struct BadDefArr {
  MoveOnlyTok arr[2];
  BadDefArr() {}
  BadDefArr(BadDefArr &&) = default;
};
void bad(void) {
  BadDefArr a;
  BadDefArr b = std::move(a);
}
") "deleted"

end NegativeRegressionTests

end LeanQbeTest.T.SoundnessR85MoveSemTest
