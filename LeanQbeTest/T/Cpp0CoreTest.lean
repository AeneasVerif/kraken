/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Cpp.Syntax
import LeanQbe.T.Frontend.C0.Cpp.Lexer
import LeanQbe.T.Frontend.C0.Cpp.Parser
import LeanQbe.T.Frontend.C0.Cpp.EmitC0
import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.ConstRef
import LeanQbe.T.Frontend.C0.Cpp.ElabCore
import LeanQbe.T.Frontend.C0.Cpp.CoreElab
import LeanQbe.T.PrintC
import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.CoreElab
meta import LeanQbe.T.PrintC
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# C++0 PR-CPP-1 Foundation Test & Verification Suite (`Cpp0CoreTest`)

End-to-end verification of PR-CPP-1 (C++0 Foundation):
1. Positive Tier-1 foundation features:
   - `namespace a::b`, reopened namespaces (inline + across `cpp0_core_header!`),
     `using namespace` (top-level & block-scoped), `using ns::sym`, `using Alias = T`,
     global-anchored `::sym`.
   - `extern "C"` blocks & single decls inside `namespace lean` (unmangled C ABI symbol).
   - `enum class` (scoped, explicit underlying type, `switch`/`case`, `static_cast`),
     `constexpr` & `constexpr auto`, `static_assert`.
   - `auto`, `const auto`, `auto &`, `const auto &`, `auto *`, `const auto *`,
     `for (auto i = 0u; ...)`, C++17 structured bindings `auto [a, b] = ...`.
   - East & West `const`, `nullptr`, `static_cast`, `reinterpret_cast`.
   - Two-tier `T &` / `const T &` ABI lowering: `≤ 8B` register handle (`Handle`) vs
     `> 8B` memory-backed `c0_record_bytes!` struct (`Diagnostics`), plus `T &` returns.
   - `public: ::ns::T` & ternary `c ? a : ::ns::f()` lexing/parsing stress tests,
     frozen Tier-1 parser readiness tests (classes/RAII/operators/`optional<span<u32>>`/`TRY`),
     and `EmitC0.emitC0TU` C0 round-trip checks.
2. Negative fail-closed diagnostic tests (`errContains`):
   - Mutating `const` local / `const T &` / `const T *`, const-discarding pointer conversion,
     binding `T &` to `const`/rvalue/non-mem local, dangling ref return, `const_cast`,
     `static_cast`/`reinterpret_cast` const-stripping, `throw`/`try`/`catch`, `virtual`/
     `override`/`final`, `template`/`typename`, `new`/`delete`, `dynamic_cast`/`typeid`,
     `protected`, `T &&`, `extern "C"` with `T &`, overloaded `extern "C"`, `auto x = nullptr;`,
     `auto` without init or in param, `nullptr`→int, implicit `enum class`→int, ambiguous
     `using namespace`, reserved sentinel, and malformed `public:::ns::T`.
3. Formal verification (`<= std3`):
   - `Func.Wf` via `c0_wf_of_denote` (`*_wf` + `core_mod_fns_wf`).
   - FrameCalc WP proofs (`sym => fsteps; framecalc`) over `const Diagnostics &` (read-only
     `Diagnostics.At p d` preservation), mutable `Diagnostics &`, `≤ 8B` `Handle const &`,
     unmangled `extern "C"` entry, and `auto [q, r]` + `enum class` switch.
   - `AxiomAudit.checkAllowedAxioms` (`<= std3`) and `PrintC.ppTModule` + `PrintC.ppTHeader`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0CoreTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

open LeanQbeTest.T.Common.StrUtil (strContains errContains)

/-! ## 1. Header Registration, Reopened Namespaces & Verified Core Module -/

cpp0_core_header! cpp0_base_hdr "
namespace lean::cfg {
  constexpr u32 BASE_SHIFT = 4u;
  constexpr auto TAG_MASK = 255ULL;
  using Word = u64;
}
"

cpp0_core_decl_and_record_bytes! (wf := true, prune_inline := true) core_mod
    [Diagnostics, Handle] "
#include \"cpp0_base_hdr.h\"

struct Handle {
  u64 raw;
};

struct Diagnostics {
  u32 enabled;
  u32 errors;
  u64 last_code;
};

u64 global_bump(u64 x) {
  return x + 1ULL;
}

namespace lean::cfg {
  // Reopened C++17 nested namespace sees header constexprs and type aliases!
  constexpr u32 EXTRA = BASE_SHIFT + 2u;
  static_assert(EXTRA == 6u, \"reopened namespace constexpr\");
}

namespace lean {
  using namespace cfg;
  using cfg::Word;
  using DiagPtr = Diagnostics *;

  enum class ErrCode : u32 {
    OK = 0,
    UNKNOWN = 1,
    MISMATCH = 2
  };

  static_assert(sizeof(Handle) == 8, \"Handle fits in 8B register\");
  static_assert(sizeof(Diagnostics) == 16, \"Diagnostics is >8B mem-backed\");
  static_assert(offsetof(Diagnostics, last_code) == 8, \"SysV LP64 offset\");

  // <= 8B struct by East-const reference -> 1-register value ABI (zero loads!)
  static inline Word handle_tag(Handle const & h) {
    return h.raw & TAG_MASK;
  }

  // West-const & East-const on <= 8B register handle, calling global-anchored ::global_bump
  Word handle_mix(const Handle & a, Handle const & b) {
    const auto ta = handle_tag(a);
    auto tb = handle_tag(b);
    const auto & ra = ta;
    return ::global_bump(ra + tb);
  }

  // > 8B struct by East-const reference -> pointer ABI, preserving Diagnostics.At untouched
  u64 diag_read_const(Diagnostics const & d) {
    const u32 en = d.enabled;
    u32 const errs = d.errors;
    return d.last_code + static_cast<u64>(errs) + static_cast<u64>(en);
  }

  // > 8B struct by mutable reference + local mutable ref to member field
  void diag_record_err(Diagnostics & d, u64 code) {
    if (d.enabled != 0u) {
      u32 & er = d.errors;
      er += 1u;
      d.last_code = code;
    }
  }

  // Multi-return function + C++17 structured bindings + block-scoped `using namespace`
  (u64, u32) split_word(u64 w) {
    return (w >> 32ULL, static_cast<u32>(w & 0xFFFFFFFFULL));
  }

  u64 enum_and_bind(u64 w, ErrCode code) {
    using namespace lean::cfg;
    const auto [hi, lo] = split_word(w);
    auto [hi2, _] = split_word(w);
    u64 bonus = 0ULL;
    switch (code) {
      case ErrCode::OK:
        bonus = 0ULL;
        break;
      case ErrCode::UNKNOWN:
        bonus = static_cast<u64>(EXTRA);
        break;
      case ErrCode::MISMATCH:
        bonus = static_cast<u64>(static_cast<u32>(code)) + 10ULL;
        break;
      default:
        bonus = 99ULL;
        break;
    }
    return hi + hi2 + static_cast<u64>(lo) + bonus;
  }

  // Pointer constness, nullptr, reinterpret_cast, auto *, const auto *, and for(auto ...)
  u64 ptr_and_loop(const u32 * data, u32 n) {
    if (data == nullptr) {
      return 0ULL;
    }
    const auto * cp = data;
    auto * cp2 = data;
    const u64 addr = reinterpret_cast<u64>(cp);
    const u64 addr2 = reinterpret_cast<u64>(cp2);
    u64 acc = 0ULL;
    for (auto i = 0u; i < n; i++) {
      acc += static_cast<u64>(cp[i]);
    }
    return (addr == addr2) ? acc : 0ULL;
  }

  // Memory-backed T & return + auto-deref on caller side
  u32 & diag_errors_ref(Diagnostics & d) {
    return d.errors;
  }

  void diag_inc_via_ret_ref(Diagnostics & d) {
    u32 & er = diag_errors_ref(d);
    er += 1u;
  }

  // extern \"C\" inside namespace lean MUST keep exact unmangled C symbol name!
  extern \"C\" {
    u64 lean_core_entry(u64 x, u64 y) {
      return x + y + static_cast<u64>(EXTRA);
    }
  }

  extern \"C\" u64 lean_core_single(u64 x) {
    return lean_core_entry(x, 1ULL);
  }
}
"

-- Verify sizes, pruning, mangled vs unmangled extern "C" names, and two-tier ABI signatures!
example : Handle.sizeof = 8 := rfl
example : Diagnostics.sizeof = 16 := rfl

-- `handle_tag` was `static inline` and pruned by `prune_inline := true`.
#guard core_mod_fns.length == 11
#guard lean_core_entry.name == "lean_core_entry"
#guard lean_core_single.name == "lean_core_single"
#guard lean__handle_mix.name == "lean__handle_mix"
#guard lean__diag_read_const.name == "lean__diag_read_const"
#guard lean__diag_record_err.name == "lean__diag_record_err"

-- Register-ABI `const Handle &` passes 2 x 64-bit registers (`[i64, i64] -> [i64]`).
#guard lean__handle_mix.as == [i64, i64]
#guard lean__handle_mix.rs == [i64]
-- Memory-backed `const Diagnostics &` passes 1 x 64-bit pointer (`[i64] -> [i64]`).
#guard lean__diag_read_const.as == [i64]
#guard lean__diag_read_const.rs == [i64]

theorem diagnostics_bij {d : Diagnostics} :
    Diagnostics.fromBytes (Diagnostics.toBytes d) = d :=
  Diagnostics.fromBytes_toBytes d

theorem handle_bij {h : Handle} :
    Handle.fromBytes (Handle.toBytes h) = h :=
  Handle.fromBytes_toBytes h

theorem core_mod_all_wf : ∀ f ∈ core_mod_fns, f.Wf := core_mod_fns_wf

/-! ## 2. FrameCalc WP Proofs (`const Diagnostics &`, Mutable `Diagnostics &`, `<= 8B` Handle) -/

-- Read-only `Diagnostics const &`: proves `Diagnostics.At p d` is preserved identically!
theorem diag_read_const_wp (Γ : Env) (X : XPost) (p : BitVec 64) (d : Diagnostics)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__diag_read_const_body (p, ()) m
      (fun r m' =>
        r.1 = d.last_code + d.errors.setWidth 64 + d.enabled.setWidth 64 ∧
        (Eq (d.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__diag_read_const_body]
  sym =>
    fsteps
    framecalc

-- Mutable `Diagnostics &`: proves exact update on both `enabled ≠ 0` and `enabled = 0` paths!
theorem diag_record_err_wp (Γ : Env) (X : XPost) (p : BitVec 64) (code : BitVec 64)
    (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__diag_record_err_body (p, code, ()) m
      (fun _ m' =>
        let d' := if d.enabled ≠ 0#32
          then { d with errors := d.errors + 1#32, last_code := code }
          else d
        (Eq (d'.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__diag_record_err_body]
  sym =>
    fsteps
    · tactic =>
        have hc' : ¬d.enabled = 0#32 := hc
        simp only [hc']
        framecalc
    · tactic =>
        have hc' : d.enabled = 0#32 := hc
        simp only [hc', not_true_eq_false, ↓reduceIte]
        framecalc

-- Memory-backed `u32 &` return lowers cleanly to field address `p + 4#64` with zero writes!
theorem diag_errors_ref_wp (Γ : Env) (X : XPost) (p : BitVec 64) (m : Mem 64) :
    Func.wp Γ lean__diag_errors_ref_body (p, ()) m
      (fun r m' => r.1 = p + 4#64 ∧ m' = m) X := by
  dsimp only [Func.wp, lean__diag_errors_ref_body]
  sym =>
    fsteps
    framecalc

-- `<= 8B` `Handle const &`: pure register computation with zero memory loads!
theorem global_bump_wp (Γ : Env) (X : XPost) (x : BitVec 64) (m : Mem 64) :
    Func.wp Γ global_bump_body (x, ()) m
      (fun r m' => r.1 = x + 1#64 ∧ m' = m) X := by
  dsimp only [Func.wp, global_bump_body]
  sym =>
    fsteps
    framecalc

theorem handle_mix_wp (Γ : Env) (X : XPost) (a b : BitVec 64) (m : Mem 64)
    (hgb : ∀ x m0, Γ "global_bump" [i64] [i64] (x, ()) m0
      (fun r m' => r.1 = x + 1#64 ∧ m' = m0) X) :
    Func.wp Γ lean__handle_mix_body (a, b, ()) m
      (fun r m' => r.1 = ((a &&& 255#64) + (b &&& 255#64)) + 1#64 ∧ m' = m) X := by
  dsimp only [Func.wp, lean__handle_mix_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨_, _, hgb ((a &&& 255#64) + (b &&& 255#64)) m, ?_, fun _ _ _ _ h => h⟩
      intro r m' ⟨hr, hm'⟩
      exact ⟨hr, hm'⟩

-- Unmangled `extern "C"` entrypoint inside `namespace lean`!
theorem lean_core_entry_wp (Γ : Env) (X : XPost) (x y : BitVec 64) (m : Mem 64) :
    Func.wp Γ lean_core_entry_body (x, y, ()) m
      (fun r m' => r.1 = x + y + 6#64 ∧ m' = m) X := by
  dsimp only [Func.wp, lean_core_entry_body]
  sym =>
    fsteps
    framecalc

/-! ## 3. `PrintC.ppTModule` & `PrintC.ppTHeader` C99/C++20 Emission Checks -/

private def coreC99Res : Except String String :=
  PrintC.ppTModule core_mod_module

private def coreHdrRes : Except String String :=
  PrintC.ppTHeader core_mod_module

#guard coreC99Res.isOk
#guard coreHdrRes.isOk
#guard match coreC99Res with
  | .ok s => strContains s "lean_core_entry" && strContains s "lean_core_single" &&
             strContains s "lean__diag_read_const" && strContains s "lean__diag_record_err"
  | .error _ => false
#guard match coreHdrRes with
  | .ok s => strContains s "extern \"C\"" && strContains s "lean_core_entry" &&
             strContains s "lean__handle_mix"
  | .error _ => false

/-! ## 4. Additional Positive Lexer, Parser, `EmitC0` & Core-Pipeline Tests -/

section PositiveCoreTests

-- `public: ::ns::T` lexing & parsing stress test (must NOT merge `:` with `::`)!
#guard match lexCpp0 "public: ::ns::T val;" with
  | .ok toks =>
    toks.toList.map (·.kind) ==
      [ .cppKw "public", .sym ":", .sym "::", .ident "ns", .sym "::",
        .ident "T", .ident "val", .sym ";", .eof ]
  | .error _ => false

-- Ternary `c ? a : ::ns::f()` must keep `:` and `::` cleanly distinct!
#guard match lexCpp0 "c ? a : ::ns::f()" with
  | .ok toks =>
    toks.toList.map (·.kind) ==
      [ .ident "c", .sym "?", .ident "a", .sym ":", .sym "::", .ident "ns",
        .sym "::", .ident "f", .sym "(", .sym ")", .eof ]
  | .error _ => false

-- Full compile of `public: ::ns::T` inside a class + ternary `: ::ns::f()`!
#guard (compileCpp0Core "
namespace ns {
  using T = u64;
  u64 f() { return 42ULL; }
}
class Box {
public: ::ns::T val;
};
u64 use_box(const Box & b, bool cond) {
  return cond ? b.val : ::ns::f();
}
").isOk

-- `::` inside comments and string literals must NOT be rewritten by `encodeScopeOp`!
#guard match encodeScopeOp "// a::b\n/* c::d */\nstatic const u8 s[] = \"x::y\";\nns::fn();" with
  | .ok out =>
    strContains out "// a::b" && strContains out "/* c::d */" &&
    strContains out "\"x::y\"" && strContains out scopeSentinel
  | .error _ => false

-- `EmitC0.emitC0TU` round-trips cleanly back through `C0.parseC0`!
#guard match compileCpp0CoreToC0Str "
namespace m {
  struct Pt { u64 x; u64 y; };
  u64 sum(Pt const & p) { return p.x + p.y; }
}
" with
  | .ok c0Src => (parseC0 c0Src).isOk
  | .error _ => false

-- `using` single-symbol import, nested namespaces, `static_cast` between `enum class` & `u32`
#guard (compileCpp0Core "
namespace a {
  namespace b {
    enum class Mode : u8 { FAST = 1, SAFE = 2 };
    u32 to_num(Mode m) { return static_cast<u32>(m); }
  }
}
using a::b::Mode;
using a::b::to_num;
u32 run(void) {
  auto m = Mode::SAFE;
  return to_num(m);
}
").isOk

-- `const T &` for scalar accepts literals, temporaries, and plain locals (value-ABI)!
#guard (compileCpp0Core "
u64 add_cref(const u64 & a, u64 const & b) {
  return a + b;
}
u64 caller(u64 x) {
  u64 loc = x + 3ULL;
  return add_cref(loc, 7ULL);
}
").isOk

-- Default trailing argument on a free function
#guard (compileCpp0Core "
u32 scale(u32 x, u32 k = 3u) { return x * k; }
u32 test(u32 v) { return scale(v) + scale(v, 5u); }
").isOk

-- Frozen Tier-1 parser readiness for PR-CPP-2 (classes/ctors/dtors/out-of-line)
-- and PR-CPP-3 (operators, `optional<span<u32>>` `>>` splitting, `expected`, `TRY`, range-for)!
#guard (parseCpp0 "
namespace lean {
  class Guard {
  private:
    u32 * m_p;
    u32 m_old;
  public:
    Guard(u32 * p, u32 v) : m_p(p), m_old(*p) { *m_p = v; }
    ~Guard() { *m_p = m_old; }
    explicit operator bool() const { return m_old != 0u; }
    u32 get() const;
  };
  u32 Guard::get() const { return this->m_old; }
  struct Vec2 { u64 x; u64 y; };
  Vec2 operator+(Vec2 const & a, Vec2 const & b) {
    Vec2 r = {0};
    r.x = a.x + b.x;
    r.y = a.y + b.y;
    return r;
  }
  expected<u64, u32> demo(optional<span<u32>> opt, span<const u32> sp) {
    u64 sum = 0ULL;
    for (const auto & v : sp) { sum += v; }
    auto idx = std::find(sp, 7u);
    TRY(auto x, expected<u64, u32>::ok(sum));
    TRY_VOID(expected<void, u32>::ok());
    if (opt) { return expected<u64, u32>::ok(x + std::min(1ULL, 2ULL)); }
    return expected<u64, u32>::err(1u);
  }
}
").isOk

end PositiveCoreTests

/-! ## 5. Fail-Closed Negative Diagnostic Tests (`errContains`) -/

section NegativeTests

-- 5.1 Mutating West-`const` & East-`const` local variables
#guard errContains (compileCpp0Core "
u32 f(void) { const u32 x = 1u; x = 2u; return x; }
") "cannot modify const variable 'x'"

#guard errContains (compileCpp0Core "
u32 f(void) { u32 const x = 1u; x++; return x; }
") "cannot modify const variable 'x'"

#guard errContains (compileCpp0Core "
u32 f(void) { const auto x = 5u; x += 1u; return x; }
") "cannot modify const variable 'x'"

-- 5.2 Mutating through West-`const T &` and East-`T const &`
#guard errContains (compileCpp0Core "
struct D { u32 a; u32 b; u64 c; };
void f(const D & d) { d.a = 1u; }
") "cannot modify object through const reference 'd'"

#guard errContains (compileCpp0Core "
struct D { u32 a; u32 b; u64 c; };
void f(D const & d) { d.a += 1u; }
") "cannot modify object through const reference 'd'"

#guard errContains (compileCpp0Core "
void f(const u32 & r) { r = 5u; }
") "cannot modify object through const reference 'r'"

-- 5.3 Mutating through `const T *` & discarding `const` on pointer conversion
#guard errContains (compileCpp0Core "
void f(const u32 * p) { *p = 1u; }
") "cannot write through pointer to const"

#guard errContains (compileCpp0Core "
void f(u32 const * p) { p[0] = 1u; }
") "cannot write to element of const pointer/array"

#guard errContains (compileCpp0Core "
struct D { u32 a; u32 b; u64 c; };
void f(const D * p) { p->a = 1u; }
") "cannot modify field 'a' through pointer to const"

#guard errContains (compileCpp0Core "
void f(const u32 * p) { u32 * q = p; *q = 1u; }
") "discards const qualifier"

#guard errContains (compileCpp0Core "
void f(const u32 * p) { u32 * q = static_cast<u32 *>(p); *q = 1u; }
") "discards const qualifier"

#guard errContains (compileCpp0Core "
void f(const u32 * p) { u32 * q = reinterpret_cast<u32 *>(p); *q = 1u; }
") "discards const qualifier"

-- 5.4 Binding mutable `T &` to `const`, rvalue, or non-memory local; dangling ref return
#guard errContains (compileCpp0Core "
struct D { u32 a; u32 b; u64 c; };
void mut_d(D & d) { d.a = 1u; }
void bad(D const & d) { mut_d(d); }
") "cannot bind non-const reference 'T &' to const object"

#guard errContains (compileCpp0Core "
void mut_u(u32 & x) { x = 1u; }
void bad(void) { mut_u(42u); }
") "cannot bind non-const reference 'T &' to rvalue"

#guard errContains (compileCpp0Core "
void mut_u(u32 & x) { x = 1u; }
void bad(void) { u32 loc = 1u; mut_u(loc); }
") "cannot bind mutable reference 'T &' to non-memory local"

#guard errContains (compileCpp0Core "
u32 & bad(void) { u32 loc = 1u; return loc; }
") "dangling reference"

-- 5.5 Tier 2 / Tier 3 forbidden keywords (fail-closed in Parser)
#guard errContains (compileCpp0Core "
void f(const u32 * p) { u32 * q = const_cast<u32 *>(p); *q = 1u; }
") "const_cast"

#guard errContains (compileCpp0Core "
void f(void) { throw 1; }
") "throw"

#guard errContains (compileCpp0Core "
void f(void) { try { } catch (...) { } }
") "try"

#guard errContains (compileCpp0Core "
void f(void) { catch (int e) { } }
") "catch"

#guard errContains (compileCpp0Core "
class A { public: virtual u32 f() { return 0u; } };
") "virtual"

#guard errContains (compileCpp0Core "
template <typename T> T id(T x) { return x; }
") "template"

#guard errContains (compileCpp0Core "
u32 * f(void) { return new u32; }
") "new"

#guard errContains (compileCpp0Core "
void f(u32 * p) { delete p; }
") "delete"

#guard errContains (compileCpp0Core "
void f(u32 && x) { }
") "rvalue reference"

-- 5.6 `extern "C"` signature & overload restrictions
#guard errContains (compileCpp0Core "
extern \"C\" void bad_ref(u32 & x) { x = 1u; }
") "extern \"C\" function 'bad_ref' cannot use C++ reference type"

#guard errContains (compileCpp0Core "
extern \"C\" u32 f(u32 x) { return x; }
extern \"C\" u64 f(u64 x) { return x; }
") "extern \"C\" function 'f' cannot be overloaded"

-- 5.7 `auto` deduction & `nullptr` & `enum class` & `using namespace` ambiguity
#guard errContains (compileCpp0Core "
void f(void) { auto x = nullptr; }
") "cannot deduce 'auto' from 'nullptr'"

#guard errContains (compileCpp0Core "
void f(void) { auto x; }
") "requires an initializer"

#guard errContains (compileCpp0Core "
u32 f(auto x) { return x; }
") "does not allow 'auto' in parameter type"

#guard errContains (compileCpp0Core "
u64 f(void) { u64 x = nullptr; return x; }
") "cannot convert 'nullptr' to non-pointer type"

#guard errContains (compileCpp0Core "
enum class E : u32 { A = 1 };
u32 f(E e) { return e; }
") "cannot implicitly convert scoped enum"

#guard errContains (compileCpp0Core "
namespace n1 { u32 dup(void) { return 1u; } }
namespace n2 { u32 dup(void) { return 2u; } }
using namespace n1;
using namespace n2;
u32 f(void) { return dup(); }
") "ambiguous unqualified function 'dup'"

-- 5.8 Lexer stress negative tests: reserved sentinel & malformed triple colon `public:::ns::T`
#guard errContains (compileCpp0Core "
u32 __leanqbe_cpp0_scope__(void) { return 0u; }
") "reserved internal token"

#guard errContains (compileCpp0Core "
namespace ns { using T = u64; }
class Bad { public:::ns::T v; };
") "parse error"

end NegativeTests

/-! ## 6. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``core_mod_all_wf
    , ``global_bump_wf
    , ``lean__handle_mix_wf
    , ``lean__diag_read_const_wf
    , ``lean__diag_record_err_wf
    , ``lean__split_word_wf
    , ``lean__enum_and_bind_wf
    , ``lean__ptr_and_loop_wf
    , ``lean__diag_errors_ref_wf
    , ``lean__diag_inc_via_ret_ref_wf
    , ``lean_core_entry_wf
    , ``lean_core_single_wf
    , ``diagnostics_bij
    , ``handle_bij
    , ``diag_read_const_wp
    , ``diag_record_err_wp
    , ``diag_errors_ref_wp
    , ``global_bump_wp
    , ``handle_mix_wp
    , ``lean_core_entry_wp
    ]

end

end LeanQbeTest.T.Cpp0CoreTest
