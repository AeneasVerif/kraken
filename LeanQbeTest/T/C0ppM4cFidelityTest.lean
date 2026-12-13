/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# `C0PP-M4c` Fidelity Verification Suite (6 Upstream Porting-Fidelity Additions)

Comprehensive 4-way differential verification (`FlatInterp`, unfused & fused `FastInterp.RB64`,
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, and `PrintCpp`
emission checks), fail-closed compile-time negative guards, and `#assert_std3` axiom audit:
1. **`expected<T, E>` & `optional<T>` with 8B `.regHandle` RAII `T` + nested
   `expected<optional<T>, E>` (`StdTypesRaii`)** (copyable `object_ref` & move-only `UniqueHandle`).
2. **Transparent single-inheritance `.regHandle` (`class expr : public object_ref`,
   `class app : public expr`, `template<typename T> class list_ref : public object_ref`)**.
3. **`operator->` overloading** (non-const & const, field read/write/inc, write-only nested dot,
   methods, out-of-line, template `SmartPtr<T>`, 2-step chaining).
4. **`if (auto x = expr)` & C++17 `if (init; cond)`** (RAII lifetime, structured bindings,
   `else if`, `if constexpr`, non-ambiguity).
5. **`mutable` data fields in `const` methods** (direct, `this->`, `&m_hits`, `T &` arg,
   subobject mutating method, inherited `mutable`, nested `const Outer`, alias soundness).
6. **Multi-TU `static const` table isolation (`CppConstTableDecl.isStatic`)** & `CopySem`
   discarded/temp-bound return leak checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0ppM4cFidelityTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: 0 X64/Arm64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "C0ppM4cFidelityTest leaked arch imports: {arch.toList}"

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Stackalloc-Free Positive Module (`M4c #1-#5` + `CopySem` Temp Checks) -/

cpp0_decl! (wf := true, prune_inline := true) m4c_fast_mod "
struct RcAudit {
  u32 incs;
  u32 decs;
  u32 frees;
};

struct LeanObj {
  i32 m_rc;
  u32 m_tag;
  u64 m_payload;
  RcAudit * m_aud;
};

enum class KErrTag : u32 {
  None = 0u,
  Fail = 1u,
  BadArg = 2u
};

static inline void lean_inc(LeanObj * o) {
  u64 raw = reinterpret_cast<u64>(o);
  if (raw == 0ULL || (raw & 1ULL) != 0ULL) { return; }
  if (o->m_rc > 0) {
    o->m_rc += 1;
    o->m_aud->incs += 1u;
  }
}

static inline void lean_dec(LeanObj * o) {
  u64 raw = reinterpret_cast<u64>(o);
  if (raw == 0ULL || (raw & 1ULL) != 0ULL) { return; }
  if (o->m_rc > 0) {
    o->m_rc -= 1;
    o->m_aud->decs += 1u;
    if (o->m_rc == 0) {
      o->m_aud->frees += 1u;
    }
  }
}

class object_ref {
protected:
  LeanObj * m_obj;
public:
  inline object_ref() : m_obj(nullptr) {}
  inline object_ref(LeanObj * o) : m_obj(o) {}
  inline object_ref(const object_ref & o) : m_obj(o.m_obj) {
    lean_inc(m_obj);
  }
  inline object_ref & operator=(const object_ref & o) {
    lean_inc(o.m_obj);
    lean_dec(m_obj);
    m_obj = o.m_obj;
    return *this;
  }
  inline object_ref(object_ref && o) : m_obj(o.m_obj) {
    o.m_obj = nullptr;
  }
  inline object_ref & operator=(object_ref && o) {
    if (this != &o) {
      lean_dec(m_obj);
      m_obj = o.m_obj;
      o.m_obj = nullptr;
    }
    return *this;
  }
  inline ~object_ref() {
    lean_dec(m_obj);
  }
  inline LeanObj * raw(void) const { return m_obj; }
  inline void reset(void) {
    lean_dec(m_obj);
    m_obj = nullptr;
  }
  inline u64 payload(void) const {
    return (m_obj == nullptr) ? 0ULL : m_obj->m_payload;
  }
  inline explicit operator bool(void) const {
    return m_obj != nullptr;
  }
  inline bool operator==(const object_ref & o) const {
    return m_obj == o.m_obj;
  }
};

class expr : public object_ref {
public:
  using object_ref::object_ref;
};

class app : public expr {
public:
  using expr::expr;
};

template<typename T>
class list_ref : public object_ref {
public:
  using object_ref::object_ref;
};

static_assert(sizeof(object_ref) == 8ULL, \"object_ref must be 8B\");
static_assert(sizeof(expr) == 8ULL, \"expr must be 8B\");
static_assert(sizeof(app) == 8ULL, \"app must be 8B\");
static_assert(sizeof(list_ref<expr>) == 8ULL, \"list_ref<expr> must be 8B\");

static bool is_shared(const object_ref & o) {
  LeanObj * p = o.raw();
  if (p == nullptr) { return false; }
  return p->m_rc > 1;
}

static bool is_eqp(const object_ref & a, const object_ref & b) {
  return a.raw() == b.raw();
}

static u64 tag_kind(const object_ref & o) {
  return (o.raw() != nullptr) ? 10ULL : 0ULL;
}

static u64 tag_kind(const expr & e) {
  return (e.raw() != nullptr) ? 20ULL : 0ULL;
}

static object_ref make_obj_owned(LeanObj * o) {
  lean_inc(o);
  object_ref r(o);
  return r;
}

static expr make_expr(LeanObj * o) {
  lean_inc(o);
  expr e(o);
  return e;
}

static app make_app(LeanObj * o) {
  lean_inc(o);
  app a(o);
  return a;
}

static list_ref<expr> make_list_expr(LeanObj * o) {
  lean_inc(o);
  list_ref<expr> ls(o);
  return ls;
}

static u64 borrow_obj_payload(const object_ref & o) {
  return o.payload();
}

static optional<object_ref> make_opt_obj(LeanObj * o, bool present) {
  if (!present) { return std::nullopt; }
  object_ref r = make_obj_owned(o);
  optional<object_ref> res = optional<object_ref>::some(std::move(r));
  return res;
}

static expected<object_ref, KErrTag> make_exp_obj(LeanObj * o, bool ok) {
  if (!ok) { return expected<object_ref, KErrTag>::err(KErrTag::Fail); }
  return expected<object_ref, KErrTag>::ok(make_obj_owned(o));
}

static expected<optional<expr>, KErrTag> find_expr_opt(LeanObj * o, u32 mode) {
  if (mode == 0u) { return expected<optional<expr>, KErrTag>::err(KErrTag::Fail); }
  if (mode == 1u) {
    optional<expr> empty = std::nullopt;
    return expected<optional<expr>, KErrTag>::ok(std::move(empty));
  }
  expr e = make_expr(o);
  optional<expr> some_e = optional<expr>::some(std::move(e));
  return expected<optional<expr>, KErrTag>::ok(std::move(some_e));
}

static u64 borrow_opt(const optional<object_ref> & o) {
  if (!o) { return 0ULL; }
  return o.value().payload();
}

static u64 take_opt_by_val(optional<object_ref> o) {
  if (!o.has_value()) { return 0ULL; }
  return (*o).payload();
}

static expected<u64, KErrTag> try_chain_obj(LeanObj * o1, LeanObj * o2, bool fail_second) {
  TRY(object_ref a, make_exp_obj(o1, true));
  TRY(const object_ref & b, make_exp_obj(o2, !fail_second));
  TRY_VOID(make_exp_obj(o1, true));
  return expected<u64, KErrTag>::ok(a.payload() + b.payload());
}

static expected<u64, KErrTag> tc_step(LeanObj * o, u32 mode) {
  TRY(auto opt, find_expr_opt(o, mode));
  if (auto v = std::move(opt)) {
    u64 p = v.value().payload();
    u64 sh = is_shared(v.value()) ? 1ULL : 0ULL;
    return expected<u64, KErrTag>::ok(p + sh);
  }
  return expected<u64, KErrTag>::ok(2ULL);
}

class UniqueHandle {
private:
  u32 * m_cnt;
public:
  inline UniqueHandle() : m_cnt(nullptr) {}
  inline UniqueHandle(u32 * c) : m_cnt(c) {}
  UniqueHandle(const UniqueHandle &) = delete;
  UniqueHandle & operator=(const UniqueHandle &) = delete;
  inline UniqueHandle(UniqueHandle && o) : m_cnt(o.m_cnt) { o.m_cnt = nullptr; }
  inline UniqueHandle & operator=(UniqueHandle && o) {
    if (this != &o) {
      if (m_cnt != nullptr) { *m_cnt += 1u; }
      m_cnt = o.m_cnt;
      o.m_cnt = nullptr;
    }
    return *this;
  }
  inline ~UniqueHandle() {
    if (m_cnt != nullptr) { *m_cnt += 1u; }
  }
  inline u64 tag(void) const { return (m_cnt != nullptr) ? 7ULL : 0ULL; }
};

static optional<UniqueHandle> make_opt_uh(u32 * cnt, bool present) {
  if (!present) { return std::nullopt; }
  UniqueHandle h(cnt);
  return optional<UniqueHandle>::some(std::move(h));
}

static expected<UniqueHandle, KErrTag> make_exp_uh(u32 * cnt, bool ok) {
  if (!ok) { return expected<UniqueHandle, KErrTag>::err(KErrTag::Fail); }
  UniqueHandle h(cnt);
  return expected<UniqueHandle, KErrTag>::ok(std::move(h));
}

static expected<u64, KErrTag> try_uh(u32 * cnt, bool ok) {
  TRY(UniqueHandle h, make_exp_uh(cnt, ok));
  return expected<u64, KErrTag>::ok(h.tag());
}

u64 test_m4c_raii_opt_exp(u64 aud_addr, u64 o1_addr, u64 o2_addr, u64 cnt_addr) {
  RcAudit * aud = reinterpret_cast<RcAudit *>(aud_addr);
  LeanObj * o1 = reinterpret_cast<LeanObj *>(o1_addr);
  LeanObj * o2 = reinterpret_cast<LeanObj *>(o2_addr);
  u32 * cnt = reinterpret_cast<u32 *>(cnt_addr);
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  o1->m_rc = 1; o1->m_tag = 1u; o1->m_payload = 10ULL; o1->m_aud = aud;
  o2->m_rc = 1; o2->m_tag = 2u; o2->m_payload = 20ULL; o2->m_aud = aud;
  *cnt = 0u;
  u64 sum = 0ULL;
  {
    object_ref r1 = make_obj_owned(o1);
    object_ref r2 = make_obj_owned(o2);
    optional<object_ref> o_lval = optional<object_ref>::some(r1);
    sum += o_lval.value().payload();
    auto o_cp = o_lval;
    sum += (*o_cp).payload();
    auto o_mv = std::move(o_lval);
    sum += o_mv.value().payload();
    optional<object_ref> o_none = std::nullopt;
    sum += o_none.value_or(r2).payload();
    sum += o_cp.value_or(r2).payload();
    sum += borrow_opt(o_cp);
    sum += take_opt_by_val(o_cp);
    sum += take_opt_by_val(std::move(o_mv));
    o_cp = optional<object_ref>::some(r2);
    sum += o_cp.value().payload();
    o_cp = std::nullopt;
    sum += o_cp.has_value() ? 1ULL : 0ULL;
    o_cp = o_cp;
    optional<object_ref> o_cm = make_opt_obj(o1, true);
    if (o2->m_payload > 10ULL) {
      auto tmp = std::move(o_cm);
      sum += tmp.value().payload();
    }
    o_cm = make_opt_obj(o2, true);
    sum += o_cm.value().payload();
    make_opt_obj(o1, true);
    sum += make_opt_obj(o2, true).has_value() ? 1ULL : 0ULL;
    auto t_ok = try_chain_obj(o1, o2, false);
    if (t_ok.is_ok()) { sum += t_ok.value(); }
    auto t_err = try_chain_obj(o1, o2, true);
    if (t_err.is_err() && t_err.error() == KErrTag::Fail) { sum += 5ULL; }
    auto u1 = make_opt_uh(cnt, true);
    UniqueHandle h1 = std::move(u1).value();
    sum += h1.tag();
    auto u2 = make_opt_uh(cnt, true);
    UniqueHandle h2 = *std::move(u2);
    sum += h2.tag();
    auto u3 = make_opt_uh(cnt, false);
    u3 = make_opt_uh(cnt, true);
    auto uh_ok = try_uh(cnt, true);
    if (uh_ok.is_ok()) { sum += uh_ok.value(); }
    auto uh_err = try_uh(cnt, false);
    if (uh_err.is_err()) { sum += 3ULL; }
    optional<object_ref> o_a = make_opt_obj(o1, true);
    optional<object_ref> o_b = make_opt_obj(o2, true);
    o_a = o_b;
    sum += o_a.value().payload();
    expected<object_ref, KErrTag> e_a = make_exp_obj(o1, true);
    expected<object_ref, KErrTag> e_b = make_exp_obj(o2, true);
    e_a = e_b;
    sum += e_a.value().payload();
    auto u4 = make_opt_uh(cnt, false);
    UniqueHandle h4 = std::move(u4).value_or(UniqueHandle(cnt));
    sum += h4.tag();
    UniqueHandle h5 = make_opt_uh(cnt, true).value_or(UniqueHandle(cnt));
    sum += h5.tag();
    auto u6 = make_opt_uh(cnt, true);
    UniqueHandle fb6(cnt);
    UniqueHandle h6 = std::move(u6).value_or(std::move(fb6));
    sum += h6.tag();
    auto u7 = make_opt_uh(cnt, true);
    std::move(u7).value_or(UniqueHandle(cnt));
    UniqueHandle h8 = make_exp_uh(cnt, true).value_or(UniqueHandle(cnt));
    sum += h8.tag();
    auto e9 = make_exp_uh(cnt, false);
    UniqueHandle h9 = std::move(e9).value_or(UniqueHandle(cnt));
    sum += h9.tag();
    make_obj_owned(o1);
    sum += borrow_obj_payload(make_obj_owned(o2));
  }
  if (aud->incs != aud->decs || aud->frees != 0u ||
      o1->m_rc != 1 || o2->m_rc != 1 || *cnt != 14u) {
    return 0ULL;
  }
  return 1000ULL + sum;
}

u64 test_m4c_inherit_and_tc_pattern(u64 aud_addr, u64 o1_addr, u64 o2_addr) {
  RcAudit * aud = reinterpret_cast<RcAudit *>(aud_addr);
  LeanObj * o1 = reinterpret_cast<LeanObj *>(o1_addr);
  LeanObj * o2 = reinterpret_cast<LeanObj *>(o2_addr);
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  o1->m_rc = 1; o1->m_tag = 1u; o1->m_payload = 10ULL; o1->m_aud = aud;
  o2->m_rc = 1; o2->m_tag = 2u; o2->m_payload = 20ULL; o2->m_aud = aud;
  u64 sum = 0ULL;
  {
    expr e1 = make_expr(o1);
    app a1 = make_app(o2);
    list_ref<expr> ls = make_list_expr(o1);
    if (is_shared(e1)) { sum += 1ULL; }
    if (is_shared(a1)) { sum += 2ULL; }
    if (is_shared(make_expr(o1))) { sum += 4ULL; }
    if (is_eqp(e1, ls)) { sum += 8ULL; }
    {
      const object_ref & r = e1;
      sum += tag_kind(e1);
      sum += tag_kind(r);
    }
    if (e1) { sum += 1ULL; }
    if (e1 == ls) { sum += 1ULL; }
    if (e1.raw() == o1) { sum += 1ULL; }
    e1.reset();
    if (!e1) { sum += 1ULL; }
    {
      expr e2 = make_expr(o1);
      i32 rc0 = o1->m_rc;
      const object_ref & rx = make_expr(o1);
      const object_ref & ra = make_app(o1);
      const object_ref & rcp = expr(e2);
      if (o1->m_rc != rc0 + 3) { return 0ULL; }
      sum += rx.payload() + ra.payload() + rcp.payload();
    }
    auto r2 = tc_step(o1, 2u);
    if (r2.is_ok()) { sum += r2.value(); }
    auto r1 = tc_step(o1, 1u);
    if (r1.is_ok()) { sum += r1.value(); }
    auto r0 = tc_step(o1, 0u);
    if (r0.is_err() && r0.error() == KErrTag::Fail) { sum += 3ULL; }
    auto c2 = find_expr_opt(o2, 2u);
    auto c2_cp = c2;
    sum += c2_cp.value().value().payload();
    auto c1 = find_expr_opt(o2, 1u);
    auto c1_cp = c1;
    if (c1_cp.is_ok() && !c1_cp.value().has_value()) { sum += 1ULL; }
    auto c0 = find_expr_opt(o2, 0u);
    auto c0_cp = c0;
    if (c0_cp.is_err()) { sum += 1ULL; }
  }
  if (aud->incs != aud->decs || aud->frees != 0u || o1->m_rc != 1 || o2->m_rc != 1) {
    return 0ULL;
  }
  return 2000ULL + sum;
}

// M4c #3 (`operator->`) & M4c #4 (`if (auto x = ...)` / `if (init; cond)`)
struct Inner {
  u32 x;
  u32 y;
  inline u32 sum(u32 k) const { return x + y + k; }
  inline void bump(u32 d) { x += d; }
};

struct Outer {
  Inner sub;
};

template<typename T>
class SmartPtr {
private:
  T * m_p;
public:
  inline SmartPtr(T * p) : m_p(p) {}
  inline T * operator->(void) { return m_p; }
  inline const T * operator->(void) const { return m_p; }
};

class OutArrow {
private:
  Inner * m_p;
public:
  inline OutArrow(Inner * p) : m_p(p) {}
  Inner * operator->(void);
};

Inner * OutArrow::operator->(void) {
  return m_p;
}

class ChainB {
private:
  Inner * m_p;
public:
  inline ChainB(Inner * p) : m_p(p) {}
  inline Inner * operator->(void) const { return m_p; }
};

class ChainA {
private:
  Inner * m_p;
public:
  inline ChainA(Inner * p) : m_p(p) {}
  inline ChainB operator->(void) { return ChainB(m_p); }
};

namespace ifns {
  constexpr u32 kFlag = 1u;
}

static u32 id_u32(u32 v) { return v; }

struct TinyFoo {
  u32 v;
  inline TinyFoo(u32 x) : v(x) {}
};

static C0_RET2(u32, u32) make_pair_u32(u32 a, u32 b) {
  return C0_TUP2(C0_RET2(u32, u32), a, b);
}

static optional<u32> make_opt_u32(bool has, u32 val) {
  if (!has) { return std::nullopt; }
  return optional<u32>::some(val);
}

class IfGuard {
private:
  u32 * m_cnt;
public:
  inline IfGuard(u32 * c) : m_cnt(c) {}
  inline ~IfGuard() { if (m_cnt != nullptr) { *m_cnt += 1u; } }
  inline bool ok(void) const { return m_cnt != nullptr; }
};

static void write_only_arrow_dot(Outer * box, u32 val) {
  SmartPtr<Outer> op(box);
  op->sub.y = val;
}

u64 test_m4c_arrow_and_if_init(u64 box_addr, u64 cnt_addr) {
  Outer * box = reinterpret_cast<Outer *>(box_addr);
  u32 * cnt = reinterpret_cast<u32 *>(cnt_addr);
  box->sub.x = 5u;
  box->sub.y = 7u;
  *cnt = 0u;
  u64 sum = 0ULL;
  SmartPtr<Inner> sp(&box->sub);
  sum += static_cast<u64>(sp->x);
  sp->x = 10u;
  sp->x++;
  sp->bump(3u);
  sum += static_cast<u64>(sp->sum(1u));
  const SmartPtr<Inner> csp(&box->sub);
  sum += static_cast<u64>(csp->sum(2u));
  OutArrow oa(&box->sub);
  sum += static_cast<u64>(oa->x);
  write_only_arrow_dot(box, 8u);
  sum += static_cast<u64>(box->sub.y);
  ChainA ca(&box->sub);
  sum += static_cast<u64>(ca->x);
  if (auto opt = make_opt_u32(true, 10u)) {
    sum += static_cast<u64>(opt.value());
  } else {
    sum += 99ULL;
  }
  if (const auto & v = make_opt_u32(false, 5u)) {
    sum += 99ULL;
  } else {
    sum += 4ULL;
  }
  if (u32 k = 7u; k > 5u) {
    sum += static_cast<u64>(k);
  }
  if (auto [a, b] = make_pair_u32(3u, 6u); a < b) {
    sum += static_cast<u64>(a + b);
  }
  if (IfGuard g(cnt); g.ok()) {
    sum += 5ULL;
  } else {
    sum += 99ULL;
  }
  if (*cnt == 1u) { sum += 1ULL; }
  if (auto x = make_opt_u32(false, 1u)) {
    sum += 99ULL;
  } else if (auto y = make_opt_u32(true, 8u)) {
    sum += static_cast<u64>(y.value());
  }
  if constexpr (constexpr u32 ck = 2u; ck > 1u) {
    sum += static_cast<u64>(ck);
  }
  if (box->sub.x == 14u) { sum += 1ULL; }
  if ((u32)box->sub.y == 8u) { sum += 1ULL; }
  if (ifns::kFlag > 0u) { sum += 1ULL; }
  if (id_u32(1u) > 0u) { sum += 1ULL; }
  if (TinyFoo(1u).v > 0u) { sum += 1ULL; }
  return sum;
}

// M4c #5 (`mutable` data fields in `const` methods)
struct SubCounter {
  u32 n;
  inline void inc(void) { n += 1u; }
};

class BaseCache {
public:
  mutable u32 m_base_hits;
  inline BaseCache() : m_base_hits(0u) {}
};

static void bump_u32_ref(u32 & r) {
  r += 1u;
}

class Cache : public BaseCache {
private:
  u32 m_key;
public:
  mutable u32 m_hits;
  mutable u64 m_last;
  mutable SubCounter m_sub;
  inline Cache(u32 k) : BaseCache(), m_key(k), m_hits(0u), m_last(0ULL) {
    m_sub.n = 0u;
  }
  inline void init(u32 k) {
    m_key = k; m_hits = 0u; m_last = 0ULL; m_base_hits = 0u; m_sub.n = 0u;
  }
  inline u64 lookup(u64 arg) const {
    bump_u32_ref(m_hits);
    this->m_last += arg;
    m_base_hits += 1u;
    m_sub.inc();
    return static_cast<u64>(m_key) + arg;
  }
  inline bool operator==(u32 k) const {
    m_hits += 1u;
    return m_key == k;
  }
};

static u64 check_mutable_alias(const Cache & c, const u32 & h) {
  u64 before = static_cast<u64>(h);
  u64 mid = c.lookup(7ULL);
  u64 after = static_cast<u64>(h);
  return before + mid + after;
}

u64 test_m4c_mutable_const(u64 cache_addr, u64 cache2_addr) {
  Cache * c = reinterpret_cast<Cache *>(cache_addr);
  Cache * c2 = reinterpret_cast<Cache *>(cache2_addr);
  c->init(40u);
  c2->init(10u);
  const Cache & cref = *c;
  u64 r1 = cref.lookup(5ULL);
  u64 r2 = check_mutable_alias(cref, cref.m_hits);
  const Cache & cref2 = *c2;
  u64 r3 = cref2.lookup(3ULL);
  u64 r5 = (cref2 == 10u) ? 1ULL : 0ULL;
  u64 r4 = static_cast<u64>(cref2.m_hits);
  return r1 + r2 + r3 + r4 + r5 + static_cast<u64>(c->m_hits) + c->m_last +
    static_cast<u64>(c->m_base_hits) + static_cast<u64>(c->m_sub.n);
}
"

private def m4cFastMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4c_fast_mod_fns.length [] m4c_fast_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4cFastMod.checkAcyclic == true
#guard (PrintC.ppTModule m4cFastMod).isOk
#guard (PrintC.ppTHeader m4cFastMod).isOk
#guard (PrintCpp.ppTModule m4cFastMod).isOk

-- 1.1 `FlatInterp` parity on `m4cFastMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 512
  let ((r1, ()), m1) ← runFlatOn m4cFastMod "test_m4c_raii_opt_exp"
    [i64, i64, i64, i64] [i64] (32#64, 64#64, 96#64, 128#64, ()) m0
  assertEqIO r1 1295#64 "FlatInterp test_m4c_raii_opt_exp"
  let ((r2, ()), m2) ← runFlatOn m4cFastMod "test_m4c_inherit_and_tc_pattern"
    [i64, i64, i64] [i64] (32#64, 64#64, 96#64, ()) m1
  assertEqIO r2 2117#64 "FlatInterp test_m4c_inherit_and_tc_pattern"
  let ((r3, ()), m3) ← runFlatOn m4cFastMod "test_m4c_arrow_and_if_init"
    [i64, i64] [i64] (160#64, 192#64, ()) m2
  assertEqIO r3 137#64 "FlatInterp test_m4c_arrow_and_if_init"
  let ((r4, ()), _) ← runFlatOn m4cFastMod "test_m4c_mutable_const"
    [i64, i64] [i64] (256#64, 320#64, ()) m3
  assertEqIO r4 129#64 "FlatInterp test_m4c_mutable_const"

-- 1.2 Unfused & Fused `FastInterp.RB64` parity on stackalloc-free subset of `m4cFastMod`
private def filterNoStackAllocMod (m : LeanQbe.T.Module) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && f.checkCallsOk sigs m.exits then acc ++ [f] else acc) []
  { m with fns := kept }

private def runM4cFastSuite (fused : Bool) : IO Unit := do
  let fastSub := filterNoStackAllocMod m4cFastMod
  let prog ← match FastInterp.RB64.compileModuleOpt fastSub fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused}): {repr e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let m0 := zeroMemRegion 0#64 512
  let (r1, m1) ← run1 "test_m4c_raii_opt_exp" [32, 64, 96, 128] m0
  assertEqIO r1 1295 s!"FastInterp(fused={fused}) test_m4c_raii_opt_exp"
  let (r2, _) ← run1 "test_m4c_inherit_and_tc_pattern" [32, 64, 96] m1
  assertEqIO r2 2117 s!"FastInterp(fused={fused}) test_m4c_inherit_and_tc_pattern"

#eval runM4cFastSuite false
#eval runM4cFastSuite true

/-! ## 2. Mini-TU with ONLY `optional<ObjRef>` (Verifies `extraDtorValClasses` Synthesis!) -/

cpp0_decl! (wf := true, prune_inline := true) m4c_opt_only_mod "
struct OptAudit {
  u32 incs;
  u32 decs;
};

struct OptNode {
  i32 rc;
  u64 val;
  OptAudit * aud;
};

static inline void opt_inc(OptNode * o) {
  if (o != nullptr) { o->rc += 1; o->aud->incs += 1u; }
}

static inline void opt_dec(OptNode * o) {
  if (o != nullptr) { o->rc -= 1; o->aud->decs += 1u; }
}

class OnlyOptRef {
private:
  OptNode * m_o;
public:
  inline OnlyOptRef() : m_o(nullptr) {}
  inline OnlyOptRef(OptNode * o) : m_o(o) { opt_inc(m_o); }
  inline OnlyOptRef(const OnlyOptRef & o) : m_o(o.m_o) { opt_inc(m_o); }
  inline OnlyOptRef(OnlyOptRef && o) : m_o(o.m_o) { o.m_o = nullptr; }
  inline ~OnlyOptRef() { opt_dec(m_o); }
  inline u64 val(void) const { return (m_o != nullptr) ? m_o->val : 0ULL; }
};

u64 test_m4c_opt_only(u64 aud_addr, u64 node_addr) {
  OptAudit * aud = reinterpret_cast<OptAudit *>(aud_addr);
  OptNode * nd = reinterpret_cast<OptNode *>(node_addr);
  aud->incs = 0u; aud->decs = 0u;
  nd->rc = 1; nd->val = 42ULL; nd->aud = aud;
  u64 v = 0ULL;
  {
    optional<OnlyOptRef> o = optional<OnlyOptRef>::some(OnlyOptRef(nd));
    if (o) { v = o.value().val(); }
  }
  if (aud->incs != aud->decs || nd->rc != 1) { return 0ULL; }
  return 100ULL + v;
}
"

private def m4cOptOnlyMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4c_opt_only_mod_fns.length [] m4c_opt_only_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4cOptOnlyMod.checkAcyclic == true
#guard (PrintC.ppTModule m4cOptOnlyMod).isOk
#guard (PrintC.ppTHeader m4cOptOnlyMod).isOk
#guard (PrintCpp.ppTModule m4cOptOnlyMod).isOk

#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 128
  let ((r, ()), _) ← runFlatOn m4cOptOnlyMod "test_m4c_opt_only"
    [i64, i64] [i64] (0#64, 32#64, ()) m0
  assertEqIO r 142#64 "FlatInterp test_m4c_opt_only"
  for fused in [false, true] do
    let prog ← match FastInterp.RB64.compileModuleOpt m4cOptOnlyMod fused fused true with
      | .ok p => pure p
      | .error _ => throw (IO.userError s!"FastInterp opt_only compile failed (fused={fused})")
    let st0 := FastInterp.AVM.init prog "test_m4c_opt_only" [0, 32] m0
    match FastInterp.AVM.run prog 200000 st0 with
    | .done [rv] _ => assertEqIO rv 142 s!"FastInterp(fused={fused}) test_m4c_opt_only"
    | _ => throw (IO.userError s!"FastInterp(fused={fused}) test_m4c_opt_only failed")

/-! ## 3. Memory-Backed Positive Module (`&m_hits` in `const` Method + `object_ref * p = &e`) -/

cpp0_decl! (wf := true, prune_inline := true) m4c_mem_mod "
struct MemAudit {
  u32 incs;
  u32 decs;
};

struct MemObj {
  i32 rc;
  u64 payload;
  MemAudit * aud;
};

class MemBaseRef {
protected:
  MemObj * m_o;
public:
  inline MemBaseRef() : m_o(nullptr) {}
  inline MemBaseRef(MemObj * o) : m_o(o) {
    if (m_o != nullptr) { m_o->rc += 1; m_o->aud->incs += 1u; }
  }
  inline MemBaseRef(const MemBaseRef & o) : m_o(o.m_o) {
    if (m_o != nullptr) { m_o->rc += 1; m_o->aud->incs += 1u; }
  }
  inline MemBaseRef(MemBaseRef && o) : m_o(o.m_o) { o.m_o = nullptr; }
  inline ~MemBaseRef() {
    if (m_o != nullptr) { m_o->rc -= 1; m_o->aud->decs += 1u; }
  }
  inline u64 payload(void) const { return (m_o != nullptr) ? m_o->payload : 0ULL; }
};

class MemExpr : public MemBaseRef {
public:
  using MemBaseRef::MemBaseRef;
};

static void inc_ptr(u32 * p) { *p += 1u; }

class AddrMutCache {
public:
  mutable u32 m_hits;
  inline AddrMutCache() : m_hits(0u) {}
  inline u32 bump_via_addr(void) const {
    u32 * p = &m_hits;
    inc_ptr(p);
    *p += 1u;
    return m_hits;
  }
};

static u64 fnref_take_opt(optional<MemBaseRef> o) {
  if (o) { return o.value().payload(); }
  return 0ULL;
}

static u64 fnref_take_exp(expected<MemBaseRef, u32> e) {
  if (e.is_ok()) { return e.value().payload(); }
  return 0ULL;
}

static u64 run_opt_cb(cpp0::function_ref<u64(optional<MemBaseRef>)> cb, MemObj * o) {
  return cb(optional<MemBaseRef>::some(MemBaseRef(o)));
}

static u64 run_exp_cb(cpp0::function_ref<u64(expected<MemBaseRef, u32>)> cb, MemObj * o) {
  return cb(expected<MemBaseRef, u32>::ok(MemBaseRef(o)));
}

u64 test_m4c_mem_features(u64 aud_addr, u64 obj_addr) {
  MemAudit * aud = reinterpret_cast<MemAudit *>(aud_addr);
  MemObj * obj = reinterpret_cast<MemObj *>(obj_addr);
  aud->incs = 0u; aud->decs = 0u;
  obj->rc = 1; obj->payload = 33ULL; obj->aud = aud;
  u64 pval = 0ULL;
  {
    MemExpr e(obj);
    MemBaseRef * p = &e;
    pval = p->payload();
    pval += run_opt_cb(fnref_take_opt, obj);
    pval += run_exp_cb(fnref_take_exp, obj);
  }
  const AddrMutCache c;
  u32 hits = c.bump_via_addr();
  if (aud->incs != aud->decs || obj->rc != 1) { return 0ULL; }
  return 300ULL + pval + static_cast<u64>(hits);
}
"

private def m4cMemMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4c_mem_mod_fns.length [] m4c_mem_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4cMemMod.checkAcyclic == true
#guard (PrintC.ppTModule m4cMemMod).isOk
#guard (PrintC.ppTHeader m4cMemMod).isOk
#guard (PrintCpp.ppTModule m4cMemMod).isOk

#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 128
  let ((r, ()), _) ← runFlatOn m4cMemMod "test_m4c_mem_features"
    [i64, i64] [i64] (0#64, 32#64, ()) m0
  assertEqIO r 401#64 "FlatInterp test_m4c_mem_features"

/-! ## 4. Multi-TU `static const` Table Isolation (`M4c #6`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/c0pp_m4c_multitu_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "shared_tbl.hpp"
  let tuAPath := tmpDir / "tu_a.cpp"
  let tuBPath := tmpDir / "tu_b.cpp"
  IO.FS.writeFile hdrPath "
static const u8 kShared[4] = { 1u, 2u, 3u, 4u };
u64 read_tu_a(u64 i);
u64 read_tu_b(u64 i);
"
  IO.FS.writeFile tuAPath "
#include \"shared_tbl.hpp\"

static const u8 kTbl[4] = { 10u, 20u, 30u, 40u };

static inline u64 read_inline_a(u64 i) {
  return static_cast<u64>(kTbl[i]) + static_cast<u64>(kShared[i]);
}

u64 read_tu_a(u64 i) {
  u64 base = read_inline_a(i);
  u64 acc = 0ULL;
  for (u8 kTbl = 0u, j = 1u; kTbl < 2u; kTbl++) {
    acc += static_cast<u64>(kTbl) + static_cast<u64>(j);
  }
  u8 kTbl = 5u;
  return base + static_cast<u64>(kTbl) + acc;
}

u64 test_m4c_multitu_static_tbl(u64 i) {
  return read_tu_a(i) + read_tu_b(i);
}
"
  IO.FS.writeFile tuBPath "
#include \"shared_tbl.hpp\"

static const u8 kTbl[4] = { 100u, 110u, 120u, 130u };

static inline u64 read_inline_b(u64 i) {
  return static_cast<u64>(kTbl[i]) + static_cast<u64>(kShared[i]);
}

u64 read_tu_b(u64 i) {
  return read_inline_b(i);
}
"
  try
    elabCpp0Files (some `m4c_multitu_mod) [tuAPath.toString, tuBPath.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tuAPath catch _ => pure ()
    try IO.FS.removeFile tuBPath catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def m4cMultiTuMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4c_multitu_mod_fns.length [] m4c_multitu_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4cMultiTuMod.checkAcyclic == true
#guard (PrintC.ppTModule m4cMultiTuMod).isOk
#guard (PrintC.ppTHeader m4cMultiTuMod).isOk
#guard (PrintCpp.ppTModule m4cMultiTuMod).isOk

#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 64
  let ((r, ()), _) ← runFlatOn m4cMultiTuMod "test_m4c_multitu_static_tbl" [i64] [i64] (2#64, ()) m0
  assertEqIO r 164#64 "FlatInterp test_m4c_multitu_static_tbl(2)"

/-! ## 5. `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` -/

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def m4cAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"m4c_fast.h\"\n" ++
  "#include \"m4c_opt_only.h\"\n" ++
  "#include \"m4c_mem.h\"\n" ++
  "#include \"m4c_multitu.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t scratch[512];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 100u; it++) {\n" ++
  "    ASSERT(test_m4c_raii_opt_exp(base + 32ULL, base + 64ULL, base + 96ULL,\n" ++
  "                                 base + 128ULL) == 1295ULL);\n" ++
  "    ASSERT(test_m4c_inherit_and_tc_pattern(base + 32ULL, base + 64ULL,\n" ++
  "                                           base + 96ULL) == 2117ULL);\n" ++
  "    ASSERT(test_m4c_arrow_and_if_init(base + 160ULL, base + 192ULL) == 137ULL);\n" ++
  "    ASSERT(test_m4c_mutable_const(base + 256ULL, base + 320ULL) == 129ULL);\n" ++
  "    ASSERT(test_m4c_opt_only(base, base + 32ULL) == 142ULL);\n" ++
  "    ASSERT(test_m4c_mem_features(base, base + 32ULL) == 401ULL);\n" ++
  "    ASSERT(test_m4c_multitu_static_tbl(2ULL) == 164ULL);\n" ++
  "  }\n" ++
  "  printf(\"C0PP_M4C_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let fastC ← match PrintC.ppTModule m4cFastMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let fastH ← match PrintC.ppTHeader m4cFastMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let optC ← match PrintC.ppTModule m4cOptOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let optH ← match PrintC.ppTHeader m4cOptOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let memC ← match PrintC.ppTModule m4cMemMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let memH ← match PrintC.ppTHeader m4cMemMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let mtC ← match PrintC.ppTModule m4cMultiTuMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let mtH ← match PrintC.ppTHeader m4cMultiTuMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/c0pp_m4c_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "m4c_fast.h") fastH
    IO.FS.writeFile (dir / "m4c_fast.c") fastC
    IO.FS.writeFile (dir / "m4c_opt_only.h") optH
    IO.FS.writeFile (dir / "m4c_opt_only.c") optC
    IO.FS.writeFile (dir / "m4c_mem.h") memH
    IO.FS.writeFile (dir / "m4c_mem.c") memC
    IO.FS.writeFile (dir / "m4c_multitu.h") mtH
    IO.FS.writeFile (dir / "m4c_multitu.c") mtC
    IO.FS.writeFile (dir / "driver.c") m4cAsanDriver
    let bin := dir / "m4c_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "m4c_fast.c").toString, (dir / "m4c_opt_only.c").toString
       , (dir / "m4c_mem.c").toString, (dir / "m4c_multitu.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "C0PP_M4C_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    for f in ["m4c_fast.h", "m4c_fast.c", "m4c_opt_only.h", "m4c_opt_only.c",
              "m4c_mem.h", "m4c_mem.c", "m4c_multitu.h", "m4c_multitu.c",
              "driver.c", "m4c_asan"] do
      try IO.FS.removeFile (dir / f) catch _ => pure ()
    try IO.FS.removeDir dir catch _ => pure ()

/-! ## 6. Fail-Closed Negative Compile-Time Guards (`M4c #1-#6`) -/

section NegativeGuards

private def rcPreamble : String := "
class Rc {
  u32 * p;
public:
  Rc(u32 * x) : p(x) {}
  Rc(const Rc & o) : p(o.p) { if (p) *p += 1u; }
  ~Rc() { if (p) *p -= 1u; }
};
class Uh {
  u32 * p;
public:
  Uh(u32 * x) : p(x) {}
  Uh(const Uh &) = delete;
  Uh & operator=(const Uh &) = delete;
  Uh(Uh && o) : p(o.p) { o.p = nullptr; }
  Uh & operator=(Uh && o) { p = o.p; o.p = nullptr; return *this; }
  ~Uh() { if (p) *p += 1u; }
};
"

-- 6.1 M4c #1: RAII error type in expected REJECTED
#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
expected<u32, Rc> bad(u32 * p) { return expected<u32, Rc>::ok(1u); }
")) "expected<T, E> error type"

-- 6.2 M4c #1: .sroa RAII inside optional REJECTED
#guard errHas (compileCpp0ToC0 "
class SroaRaii {
  u64 a; u64 b;
public:
  SroaRaii(u64 x) : a(x), b(x) {}
  SroaRaii(SroaRaii && o) : a(o.a), b(o.b) { o.a = 0ULL; }
  ~SroaRaii() { a = 0ULL; }
};
optional<SroaRaii> bad(void) { return std::nullopt; }
") ".regHandle"

-- 6.3 M4c #1: non-copyable & non-movable RAII inside optional REJECTED
#guard errHas (compileCpp0ToC0 "
class LockedGuard {
  u32 * p;
public:
  LockedGuard(u32 * x) : p(x) {}
  LockedGuard(const LockedGuard &) = delete;
  ~LockedGuard() { if (p) *p += 1u; }
};
optional<LockedGuard> bad(void) { return std::nullopt; }
") ".regHandle"

-- 6.4 M4c #1: RAII optional as struct field REJECTED
#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
struct BadHolder { optional<Rc> f; };
")) "RAII payload inside optional/expected"

-- 6.5 M4c #1: copying move-only optional<Uh> REJECTED
#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
void bad(u32 * p) {
  optional<Uh> o1 = optional<Uh>::some(Uh(p));
  optional<Uh> o2 = o1;
}
")) "move-only"

-- 6.6 M4c #1: lvalue .value() on move-only optional<Uh> REJECTED
#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
void bad(u32 * p) {
  optional<Uh> o1 = optional<Uh>::some(Uh(p));
  Uh h = o1.value();
}
")) "move-only"

-- 6.7 M4c #1: ISO C++ post-move `has_value()` inspection on std::move(opt) & std::move(opt).value()
#guard (compileCpp0ToC0 (rcPreamble ++ "
u32 ok_post_move_rc(u32 * p) {
  optional<Rc> o1 = optional<Rc>::some(Rc(p));
  auto o2 = std::move(o1);
  return o1.has_value() ? 1u : 0u;
}
")).isOk

#guard (compileCpp0ToC0 (rcPreamble ++ "
u32 ok_post_move_uh(u32 * p) {
  optional<Uh> o1 = optional<Uh>::some(Uh(p));
  Uh h = std::move(o1).value();
  return o1.has_value() ? 1u : 0u;
}
")).isOk

-- 6.8 M4c #2: value slicing, unrelated using ctor, private inheritance REJECTED
#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
class DerivedRc : public Rc { public: using Rc::Rc; };
void bad(u32 * p) {
  DerivedRc d(p);
  Rc sliced = d;
}
")) "expected 'Rc', got 'DerivedRc'"

#guard errHas (compileCpp0ToC0 "
struct BaseS { u64 x; };
struct DerS : public BaseS { u64 y; };
void bad(void) {
  DerS d;
  d.x = 1ULL;
  d.y = 2ULL;
  BaseS sliced = d;
}
") "object slicing"

#guard errHas (compileCpp0ToC0 "
class A { public: u64 x; A(u64 v) : x(v) {} };
class B { public: u64 y; using A::A; };
") "without inheriting"

#guard errHas (compileCpp0ToC0 (rcPreamble ++ "
class PrivRc : private Rc { public: using Rc::Rc; };
")) "public"

-- 6.9 M4c #3: operator-> negative guards (free, static, args, const write, non-ptr, cycle)
#guard errHas (compileCpp0ToC0 "
struct S { u32 x; };
S * operator->(const S & s) { return nullptr; }
") "non-static member"

#guard errHas (compileCpp0ToC0 "
struct S { u32 x; static S * operator->(void) { return nullptr; } };
") "static"

#guard errHas (compileCpp0ToC0 "
struct S { u32 x; S * operator->(u32 k) { return nullptr; } };
") "expects 0 parameter"

#guard errHas (compileCpp0ToC0 "
struct S { u32 x; };
class CPtr {
  S * p;
public:
  CPtr(S * q) : p(q) {}
  const S * operator->(void) const { return p; }
};
void bad(const CPtr & cp) { cp->x = 1u; }
") "const"

#guard errHas (compileCpp0ToC0 "
class BadArrow {
public:
  u32 x;
  u32 operator->(void) { return x; }
};
u32 bad(BadArrow & a) { return a->x; }
") "non-pointer"

#guard errHas (compileCpp0ToC0 "
class Cyc {
public:
  u32 x;
  Cyc operator->(void) const { return *this; }
};
u32 bad(Cyc & a) { return a->x; }
") "depth"

-- 6.10 M4c #4: if (auto [a, b] = f()) without `;` and out-of-scope init REJECTED
#guard errHas (compileCpp0ToC0 "
struct P { u32 a; u32 b; };
P mk(void) { P p; p.a = 1u; p.b = 2u; return p; }
u32 bad(void) { if (auto [a, b] = mk()) { return a; } return 0u; }
") "condition"

#guard errHas (compileCpp0ToC0 "
u32 bad(void) { if (u32 x = 1u; x > 0u) {} return x; }
") "unbound identifier"

-- 6.11 M4c #5: mutable negative guards
#guard errHas (compileCpp0ToC0 "struct S { mutable const u32 x; };") "mutable"
#guard errHas (compileCpp0ToC0 "struct S { mutable static u32 x; };") "mutable"
#guard errHas (compileCpp0ToC0 "struct S { mutable void f(void) {} };") "mutable"
#guard errHas (compileCpp0ToC0 "struct S { mutable u32 & r; };") "mutable"
#guard errHas (compileCpp0ToC0 "
class S { u32 x; public: void bad(void) const { x = 1u; } };
") "const"
#guard errHas (compileCpp0ToC0 "u32 bad(void) { mutable u32 x = 1u; return x; }") "mutable"
#guard errHas (compileCpp0ToC0 "
struct MutRo { u32 k; mutable u32 hits; };
static const u8 kRaw[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
void bad(void) {
  const MutRo * p = reinterpret_cast<const MutRo *>(&kRaw[0]);
  p->hits = 1u;
}
") "mutable"
#guard errHas (compileCpp0ToC0 "
struct MutRo { u32 k; mutable u32 hits; };
static const u8 kRaw[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
void bad(void) {
  const MutRo * p = (const MutRo *)kRaw;
  p->hits = 1u;
}
") "mutable"
#guard errHas (preprocessCpp0Rodata "
struct MutRo { u32 k; mutable u32 hits; };
static const MutRo kTbl[1] = { { 1u, 0u } };
u32 bad(void) { kTbl[0].hits = 1u; return kTbl[0].k; }
" {}) "mutable"
#guard errHas (preprocessCpp0Rodata "
struct MutRo { u32 k; mutable u32 hits; };
static const MutRo kUnused[1] = { { 1u, 0u } };
u32 bad(void) { return 0u; }
" {}) "mutable"

-- 6.12 M4c #6: differing non-static const tables across TUs & static extern const REJECTED
#guard errHas (compileCpp0MultiToC0 [
  ("const u8 kT[2] = { 1u, 2u }; u8 f(void) { return kT[0]; }", {}),
  ("const u8 kT[2] = { 3u, 4u }; u8 g(void) { return kT[0]; }", {})
]) "conflicting"

#guard errHas (compileCpp0ToC0 "static extern const u8 kT[2] = { 1u, 2u };") "static"

end NegativeGuards

/-! ## 7. `<= std3` Axiom Audit Gate -/

theorem c0pp_m4c_wf_std3 :
    (∀ f ∈ m4c_fast_mod_fns, f.Wf) ∧
    (∀ f ∈ m4c_opt_only_mod_fns, f.Wf) ∧
    (∀ f ∈ m4c_mem_mod_fns, f.Wf) ∧
    (∀ f ∈ m4c_multitu_mod_fns, f.Wf) :=
  ⟨m4c_fast_mod_fns_wf, m4c_opt_only_mod_fns_wf, m4c_mem_mod_fns_wf, m4c_multitu_mod_fns_wf⟩

#assert_std3 c0pp_m4c_wf_std3

end LeanQbeTest.T.C0ppM4cFidelityTest
