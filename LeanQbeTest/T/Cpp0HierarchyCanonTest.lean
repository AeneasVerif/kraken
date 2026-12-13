/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Regression Suite: `Obj.Hierarchy` Canonical Type Equality (`Cpp0HierarchyCanonTest`)

Covers the Audit 30 `canonTypeEq` fix in `LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy`:
1. Direct unit checks on `qualTypeCanonEq` and `paramTypesEqCore` (`.structTag` vs `.named`,
   `optional<const T>` vs `optional<T>`, `expected`, `fnPtr`, and fail-closed pointee `const`).
2. Single-TU and multi-TU header + out-of-line `Cls::method` / `Cls::Cls` definitions whose
   parameters or return types use typedef aliases (`const` value aliases, `optional<const T>`,
   `expected<const T, E>`, function-pointer aliases, and virtual override canonical returns).
3. Fail-closed negative checks verifying genuine mismatches (`const T *` vs `T *`, `const T &` vs
   `T &`, `span<const u32>` vs `span<u32>`, `T &` vs `T`, `u64` vs `u32`, `const` method mismatch)
   are still rejected.
4. Elaborated `cpp0_decl! (wf := true)` witness + `#assert_std3` axiom audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpp0HierarchyCanonTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (r : Except String α) (needle : String) : Bool :=
  match r with
  | .ok _ => false
  | .error msg => strHas msg needle

/-! ## 1. Direct `qualTypeCanonEq` & `paramTypesEqCore` Unit Checks -/

private def mkSymWithNode : SymbolTable :=
  let nodeCi : ClassInfo := {
    canonName := "Node", rawName := "Node", nsPath := []
    sizeBytes := 8, alignBytes := 8, kind := .regHandle 8
  }
  { classes := ({} : Std.HashMap String ClassInfo).insert "Node" nodeCi }

private def qStructNode : QualType := QualType.plain (.structTag ["Node"] false)
private def qNamedNode : QualType := QualType.plain (.named ["Node"] false)
private def qConstNode : QualType := QualType.mkConst (.structTag ["Node"] false)
private def qConstPtrNode : QualType := QualType.plain (.ptr qConstNode)
private def qMutPtrNode : QualType := QualType.plain (.ptr qStructNode)
private def qConstRefNode : QualType := QualType.plain (.ref qConstNode)
private def qMutRefNode : QualType := QualType.plain (.ref qStructNode)

#guard qualTypeCanonEq mkSymWithNode false qStructNode qNamedNode == true
#guard qualTypeCanonEq mkSymWithNode true qConstNode qNamedNode == true
#guard qualTypeCanonEq mkSymWithNode false qConstNode qNamedNode == false
#guard qualTypeCanonEq mkSymWithNode false qConstPtrNode qMutPtrNode == false
#guard qualTypeCanonEq mkSymWithNode true qConstPtrNode qMutPtrNode == false
#guard qualTypeCanonEq mkSymWithNode false qConstRefNode qMutRefNode == false
#guard qualTypeCanonEq mkSymWithNode true qConstRefNode qMutRefNode == false
#guard qualTypeCanonEq mkSymWithNode false
    (QualType.plain (.optional qConstNode))
    (QualType.plain (.optional qNamedNode)) == true
#guard qualTypeCanonEq mkSymWithNode false
    (QualType.plain (.span (QualType.mkConst CppType.u32)))
    (QualType.plain (.span (QualType.plain CppType.u32))) == false

#guard paramTypesEqCore false
    [{ ty := qStructNode, name := some "a" }]
    [{ ty := qNamedNode, name := some "b" }] mkSymWithNode == true
#guard paramTypesEqCore true
    [{ ty := qConstNode, name := some "a" }]
    [{ ty := qNamedNode, name := some "b" }] mkSymWithNode == true
#guard paramTypesEqCore true
    [{ ty := qConstRefNode, name := some "a" }]
    [{ ty := qMutRefNode, name := some "b" }] mkSymWithNode == false

/-! ## 2. Typedef-Aliased Out-of-Line Methods, Ctors, Multi-TU Headers & Virtual Overrides -/

private def hdrSrc : String := "
#ifndef HIER_CANON_HPP
#define HIER_CANON_HPP

namespace lk {

struct Val {
  u64 raw;
  Val(u64 r) : raw(r) {}
};

using ValAlias = Val;
using ConstU64 = const u64;
using OptVal = optional<Val>;
using ExpVal = expected<Val, u32>;
using MapFn = u64 (*)(const u64);

class Eval {
  u64 bias;
public:
  Eval(ConstU64 b);
  OptVal eval_opt(const ValAlias & v, u64 k) const;
  ExpVal eval_exp(Val v, ConstU64 tag) const;
  u64 apply_cb(MapFn cb, u64 x) const;
};

} // namespace lk

#endif
"

private def implTuSrc : String := "
#include \"hier_canon.hpp\"

namespace lk {

using RawVal = struct Val;
using OptConstVal = optional<const RawVal>;
using ExpConstVal = expected<const RawVal, const u32>;
using PlainCb = u64 (*)(u64);

Eval::Eval(u64 b) : bias(b) {}

OptConstVal Eval::eval_opt(const struct Val & v, const u64 k) const {
  Val r(v.raw + k + bias);
  return optional<Val>::some(r);
}

ExpConstVal Eval::eval_exp(const RawVal v, u64 tag) const {
  if (tag == 0ULL) {
    return expected<Val, u32>::err(7u);
  }
  Val r(v.raw + bias + tag);
  return expected<Val, u32>::ok(r);
}

u64 Eval::apply_cb(PlainCb cb, const u64 x) const {
  return cb(x + bias);
}

} // namespace lk
"

private def driverTuSrc : String := "
#include \"hier_canon.hpp\"

static u64 add3(u64 v) { return v + 3ULL; }

extern \"C\" u64 run_hier_canon_multitu(u64 x) {
  lk::Eval ev(10ULL);
  lk::Val v(x);
  auto o = ev.eval_opt(v, 5ULL);
  if (!o.has_value()) { return 0ULL; }
  auto e = ev.eval_exp(o.value_unchecked(), 2ULL);
  if (!e.is_ok()) { return 1ULL; }
  return ev.apply_cb(add3, e.value_unchecked().raw);
}
"

private def hdrMap : Std.HashMap String String :=
  ({} : Std.HashMap String String).insert "hier_canon.hpp" hdrSrc

-- Multi-TU header + out-of-line typedef-aliased definitions compile cleanly!
#guard (compileCpp0MultiToC0WithAttrs
    [(implTuSrc, hdrMap), (driverTuSrc, hdrMap)]).isOk

-- Single-TU elaboration witness via `cpp0_decl! (wf := true)`
cpp0_decl! (wf := true) hier_canon_mod "
namespace lk {

struct Val {
  u64 raw;
  Val(u64 r) : raw(r) {}
};

using ConstU64 = const u64;
using OptVal = optional<Val>;
using ExpVal = expected<Val, u32>;

class Eval {
  u64 bias;
public:
  Eval(ConstU64 b);
  OptVal eval_opt(const Val & v, u64 k) const;
  ExpVal eval_exp(Val v, ConstU64 tag) const;
};

using RawVal = struct Val;
using OptConstVal = optional<const RawVal>;
using ExpConstVal = expected<const RawVal, const u32>;

Eval::Eval(u64 b) : bias(b) {}

OptConstVal Eval::eval_opt(const struct Val & v, const u64 k) const {
  Val r(v.raw + k + bias);
  return optional<Val>::some(r);
}

ExpConstVal Eval::eval_exp(const RawVal v, u64 tag) const {
  if (tag == 0ULL) {
    return expected<Val, u32>::err(7u);
  }
  Val r(v.raw + bias + tag);
  return expected<Val, u32>::ok(r);
}

class PolyBase {
public:
  virtual ~PolyBase() {}
  virtual OptVal fetch(OptVal v, u64 x) const = 0;
};

class PolySub : public PolyBase {
  u64 add;
public:
  PolySub(u64 a) : add(a) {}
  OptConstVal fetch(OptConstVal v, u64 x) const override {
    u64 base = v.has_value() ? v.value_unchecked().raw : 0ULL;
    Val r(base + x + add);
    return optional<Val>::some(r);
  }
};

extern \"C\" u64 hier_canon_entry(u64 x) {
  Eval ev(10ULL);
  Val v(x);
  auto o = ev.eval_opt(v, 5ULL);
  if (!o.has_value()) { return 0ULL; }
  auto e = ev.eval_exp(o.value_unchecked(), 2ULL);
  if (!e.is_ok()) { return 1ULL; }
  return e.value_unchecked().raw;
}

} // namespace lk
"

#guard hier_canon_mod_module.checkAcyclic == true

/-! ## 3. Fail-Closed Negative Regression Checks -/

-- Pointee const mismatch on reference parameter rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 get(const u32 & x) const;
};
u32 C::get(u32 & x) const { return x; }
") "does not match any declaration in class 'C'"

-- Pointee const mismatch on pointer parameter rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 get(const u32 * p) const;
};
u32 C::get(u32 * p) const { return *p; }
") "does not match any declaration in class 'C'"

-- Pointee const mismatch on span parameter rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u64 len(span<const u32> s) const;
};
u64 C::len(span<u32> s) const { return s.size(); }
") "does not match any declaration in class 'C'"

-- Pointee const mismatch on pointer return type rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 v;
  const u32 * ptr() const;
};
u32 * C::ptr() const { return nullptr; }
") "return type does not match declaration"

-- Pointee const mismatch on reference return type rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 v;
  const u32 & ref() const;
};
u32 & C::ref() const { return v; }
") "return type does not match declaration"

-- Reference vs value return type mismatch rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 v;
  u32 & ref();
};
u32 C::ref() { return v; }
") "return type does not match declaration"

-- Scalar return type width mismatch rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 get() const;
};
u64 C::get() const { return 0ULL; }
") "return type does not match declaration"

-- Method `const` qualifier mismatch rejected
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 x;
  u32 get() const;
};
u32 C::get() { return x; }
") "does not match any declaration in class 'C'"

/-! ## 3b. P1-1 & P1-2 `[dcl.fct]/5` & `[class.virtual]/8` Edge Cases -/

-- P1-1: `u64 f(u64 x) override` overrides `virtual u64 f(const u64 x)` and mutates `x` in body;
-- `u64 g(const u64 x) override` overrides `virtual u64 g(u64 x)`; scalar `const u64` return OK.
#guard (compileCpp0ToC0 "
struct Val { u64 raw; Val(u64 r) : raw(r) {} };
class Base {
public:
  virtual ~Base() {}
  virtual u64 f(const u64 x) const = 0;
  virtual u64 g(u64 x) const = 0;
  virtual const u64 h() const = 0;
  virtual const Val k() const = 0;
};
class Sub : public Base {
public:
  u64 f(u64 x) const override { x = x + 1ULL; return x; }
  u64 g(const u64 x) const override { return x + 2ULL; }
  u64 h() const override { return 3ULL; }
  const struct Val k() const override { return Val(4ULL); }
};
extern \"C\" u64 test_p1_virt(void) {
  Sub s;
  const Base * b = &s;
  return b->f(10ULL) + b->g(20ULL) + b->h() + b->k().raw;
}
").isOk

-- P1-2: Out-of-line definition's own top-level `const` on param is preserved in body!
#guard (compileCpp0ToC0 "
struct C {
  u64 inc(const u64 x) const;
};
u64 C::inc(u64 x) const { x = x + 1ULL; return x; }
").isOk

#guard errHas (compileCpp0ToC0 "
struct C {
  u64 inc(u64 x) const;
};
u64 C::inc(const u64 x) const { x = x + 1ULL; return x; }
") "cannot modify const variable 'x'"

-- P1-2: Override definition's own top-level `const` on param is preserved in body!
#guard errHas (compileCpp0ToC0 "
class Base {
public:
  virtual ~Base() {}
  virtual u64 f(u64 x) const = 0;
};
class Sub : public Base {
public:
  u64 f(const u64 x) const override { x = x + 1ULL; return x; }
};
") "cannot modify const variable 'x'"

-- P1-2: By-value class return `const` mismatch rejected (`[class.virtual]/8`)!
#guard errHas (compileCpp0ToC0 "
struct Val { u64 raw; Val(u64 r) : raw(r) {} };
struct C {
  const Val make() const;
};
Val C::make() const { return Val(1ULL); }
") "return type does not match declaration"

#guard errHas (compileCpp0ToC0 "
struct Val { u64 raw; Val(u64 r) : raw(r) {} };
class Base {
public:
  virtual ~Base() {}
  virtual const Val make() const = 0;
};
class Sub : public Base {
public:
  Val make() const override { return Val(1ULL); }
};
") "return type incompatible"

#guard errHas (compileCpp0ToC0 "
struct Val { u64 raw; Val(u64 r) : raw(r) {} };
class Base {
public:
  virtual ~Base() {}
  virtual Val make() const = 0;
};
class Sub : public Base {
public:
  const Val make() const override { return Val(1ULL); }
};
") "return type incompatible"

/-! ## 4. Strict `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.Cpp0HierarchyCanonTest.hier_canon_mod_fns_wf

end LeanQbeTest.T.Cpp0HierarchyCanonTest
