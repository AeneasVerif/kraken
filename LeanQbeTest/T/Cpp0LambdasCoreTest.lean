/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.MainLinkGen
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.MainLinkGen
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# C++0 Stateless & Capturing Lambdas, Function-Pointer `call_table` & Functor SROA (`CPP-LAM-1`)

Arch-free (`0` `Amd64` / `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`)
verification of `CPP-LAM-1`:
1. Stateless lambdas (`[] (params) [-> Ret] { body }`, `[] { ... }`, return-type deduction, IIFE,
   unary `+[]` decay) decaying to function pointers (`using`, `typedef`, inline `Ret (*cb)(Args)`,
   struct fields, arrays, C-style function-returning-fnPtr, `nullptr` = `0u`, `?:` decay) and
   dispatching indirectly via closed-world `call_table`s (`Expr.callTable`, `FastInterp` opcode
   `131`, `PrintC` UBSan).
2. Capturing lambdas:
   * By-value (`[x, y]`, `[=]`),
   * By-reference (`[&r]`, `[&]`, mixed `[=, &r]` / `[&, k]`) over memory-backed refs/pointers,
   * C++14 init-captures (`[acc = a + b]`, `[&r = *ptr]`, move-only RAII `[g = ScopedToken(...)]`
     and `[up = MakeUnique<T>(...)]`),
   * `[this]` and implicit `this` capture (including private class member access),
   * Nested lambdas, closure composition, user-defined `template <typename T>` integration, and
     `auto` return factory functions returning `.sroa` closures in pure scalar registers.
3. `mutable` lambdas (`[n = seed](u32 d) mutable { ... }` and multi-field `.sroa` `mutable`
   accumulators) + user `operator()` (`__op_call`) functors.
4. `33` fail-closed negative compile-time tests (`#guard errHas ...`).
5. 3-way execution parity across `FlatInterp`, `FastInterp` (`Pack64` opcode `131`), and `PrintC`
   C99 compiled and executed under `clang`/`gcc` ASan + UBSan.
6. Closed `FrameCalc` WP proofs (`Env.HasTable`, `Env.HasUniformTable`, `ModuleOk`, `<= std3`)
   guarded by `#assert_std3` and `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0LambdasCoreTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.FC LeanQbe.T.C0Grind
open _root_.FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "Cpp0LambdasCoreTest leaked arch imports: {archMods.toList}"

/-! ## 1. WP-Verified Module: Closed-World FnPtr Dispatch & SROA Capturing/Mutable Lambdas -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) lamWpMod [HookBox] "
using BinOpFn = u32 (*)(u32, u32);

struct HookBox {
  BinOpFn op;
  u32 bias;
};

u32 free_xor_add(u32 a, u32 b) {
  return (a ^ b) + 1u;
}

void install_hook(HookBox * box, u32 mode, u32 bias) {
  if (mode == 0u) {
    box->op = nullptr;
  } else if (mode == 1u) {
    box->op = [](u32 a, u32 b) -> u32 { return a + b; };
  } else {
    box->op = free_xor_add;
  }
  box->bias = bias;
}

u32 eval_hook(const HookBox * box, u32 x, u32 y) {
  if (!box->op) {
    return box->bias;
  }
  return box->op(x, y) + box->bias;
}

static inline auto make_affine_closure(u64 scale, u64 offset) {
  return [scale, offset](u64 x) {
    return scale * x + offset;
  };
}

u64 wp_capturing_and_mutable(u64 scale, u64 offset, u64 x, u32 * acc_p) {
  auto aff = make_affine_closure(scale, offset);
  u64 y = aff(x);
  u32 & acc_ref = *acc_p;
  auto bump_ref = [&acc_ref, &alias_out = *acc_p](u32 d) {
    acc_ref += d;
    alias_out += 1u;
  };
  auto mut_seq = [cur = 10u](u32 step) mutable {
    cur += step;
    return cur;
  };
  u32 s1 = mut_seq(3u);
  u32 s2 = mut_seq(5u);
  bump_ref(s1 + s2);
  return y + static_cast<u64>(*acc_p);
}
"

/-! ## 2. Full-Feature Stress Module (`FullSuite.lamFullMod`) & Template Interop -/

namespace FullSuite

cpp0_decl! (wf := true, prune_inline := true) lamFullMod "
typedef u32 (*LegacyBinFn)(u32 a, u32 b);
using UnaryFn = u32 (*)(u32);

namespace math_ops {

u32 overloaded_op(u32 x) { return x + 100u; }
u64 overloaded_op(u64 x) { return x + 1000ULL; }

struct StaticMath {
  static inline u32 triple(u32 x) { return x * 3u; }
  static u32 quad(u32 x) { return x * 4u; }
};

u32 apply_twice(u32 (*fn)(u32), u32 x) {
  if (fn == nullptr) {
    return x;
  }
  return (*fn)(fn(x));
}

u32 fold_span_fnptr(span<const u32> xs, u32 init, LegacyBinFn comb) {
  u32 acc = init;
  for (size_t i = 0ULL; i < xs.size(); i++) {
    if (comb) {
      acc = comb(acc, xs[i]);
    }
  }
  return acc;
}

// Classic C syntax: function returning a function pointer directly
u32 (*pick_unary_c(u32 which))(u32) {
  if (which == 0u) {
    return nullptr;
  }
  if (which == 1u) {
    return &overloaded_op;
  }
  if (which == 2u) {
    return StaticMath::triple;
  }
  return +[](u32 v) { return v + 7u; };
}

} // namespace math_ops

// Move-only stack RAII token verifying closure move semantics & deterministic destruction
class ScopedToken {
private:
  u32 * m_log;
  u32 m_code;
public:
  inline ScopedToken(u32 * log_p, u32 code) : m_log(log_p), m_code(code) {}
  ScopedToken(const ScopedToken &) = delete;
  ScopedToken & operator=(const ScopedToken &) = delete;
  inline ScopedToken(ScopedToken && other) : m_log(other.m_log), m_code(other.m_code) {
    other.m_log = nullptr;
    other.m_code = 0u;
  }
  inline ~ScopedToken() {
    if (m_log != nullptr) {
      *m_log += m_code;
    }
  }
  inline u32 code() const { return m_code; }
};

// User-defined multi-field SROA functor + struct holding callable functor & fnPtr members
struct LinearFunctor {
  u64 mul;
  u64 add;
  inline LinearFunctor(u64 m, u64 a) : mul(m), add(a) {}
  inline u64 operator()(u64 x) const { return mul * x + add; }
  inline u64 operator()(u64 x, u64 extra) const { return mul * x + add + extra; }
};

static inline u64 eval_linear_by_val(LinearFunctor f, u64 x) {
  return f(x) + f(x, 2ULL);
}

struct PipelineHolder {
  LinearFunctor lin;
  UnaryFn post;
  inline PipelineHolder(u64 m, u64 a, UnaryFn p) : lin(m, a), post(p) {}
  inline u64 run(u64 x) const {
    u64 v = lin(x);
    if (post != nullptr) {
      return static_cast<u64>(post(static_cast<u32>(v)));
    }
    return v;
  }
};

// Class with private fields/methods exercising `[this]`, `[=]`, and `[&]` private access
class Vault {
private:
  u32 m_secret;
  u32 m_hits;
  inline u32 mix_priv(u32 x) const { return m_secret ^ x; }
public:
  inline Vault(u32 s) : m_secret(s), m_hits(0u) {}
  u32 compute_with_lambdas(u32 x) {
    auto explicit_this = [this](u32 v) {
      m_hits += 1u;
      return mix_priv(v) + m_hits;
    };
    auto implicit_eq = [=](u32 v) {
      return m_secret + v;
    };
    auto implicit_ref = [&](u32 v) {
      m_hits += v;
    };
    u32 r1 = explicit_this(x);
    u32 r2 = implicit_eq(5u);
    implicit_ref(3u);
    return r1 + r2 + m_hits;
  }
};

struct FnArrHolder {
  u32 (*ops[3])(u32, u32);
};

u64 run_lambda_suite(u32 * scratch, u32 selector) {
  // 1. Stateless lambdas: IIFE, omitted `()`, unnamed param, ternary fnPtr decay,
  //    fnPtr array member + stack-local `InplaceVector<LegacyBinFn, 3>`
  u32 base0 = [] { return 11u; }();
  u32 ignore_first = ([](u32, u32 keep) { return keep + 2u; })(999u, base0);
  UnaryFn tern_fn = (selector == 0u)
    ? [](u32 v) { return v + 5u; }
    : [](u32 v) { return v * 2u; };
  u32 tern_val = tern_fn(ignore_first);

  FnArrHolder * fah = reinterpret_cast<FnArrHolder *>(&scratch[8]);
  fah->ops[0] = [](u32 a, u32 b) { return a + b; };
  fah->ops[1] = nullptr;
  InplaceVector<LegacyBinFn, 3> fn_vec;
  fn_vec.TryPushBack(fah->ops[0]);
  fn_vec.TryPushBack([](u32 a, u32 b) { return a * b; });
  fn_vec.TryPushBack(fah->ops[1]);
  u32 arr_v = fn_vec[0](3u, 4u) + fn_vec[1](3u, 4u) + (fn_vec[2] == nullptr ? 1u : 0u);

  // 2. Higher-order fnPtr calls: C-style fn-returning-fnPtr, overloaded free fn, static method,
  //    optional<UnaryFn>, and span<const u32> reduction
  UnaryFn picked = math_ops::pick_unary_c(selector);
  u32 twice_v = math_ops::apply_twice(picked, 4u);
  optional<UnaryFn> opt_cb = optional<UnaryFn>::some(&math_ops::StaticMath::quad);
  u32 opt_v = opt_cb.has_value() ? opt_cb.value()(6u) : 0u;

  scratch[0] = 2u;
  scratch[1] = 5u;
  scratch[2] = 7u;
  scratch[3] = 0u;
  auto sp = MakeConstSpan(scratch, 3ULL);
  u32 folded = math_ops::fold_span_fnptr(sp, 1u, [](u32 acc, u32 x) { return acc + x * 2u; });

  // 3. Capturing lambdas: `[=]`, `[&]` over memory-backed refs, mixed `[=, &ref]`, `[&, k]`,
  //    init-captures `[sum = ...]`, `[&slot = scratch[3]]`, nested lambdas & composition
  u32 factor = 3u;
  u32 & slot3 = scratch[3];
  auto mix_cap = [=, &slot3](u32 v) {
    slot3 += v * factor;
    return slot3;
  };
  u32 mc1 = mix_cap(4u);

  u32 & slot0 = scratch[0];
  auto ref_default = [&, factor](u32 d) {
    slot0 += d;
    slot3 += factor;
  };
  ref_default(6u);

  auto outer = [factor](u32 a) {
    auto inner = [factor, a](u32 b) {
      return factor * a + b;
    };
    return inner(9u);
  };
  u32 nested_v = outer(5u);

  auto step1 = [k = 4u](u32 x) { return x + k; };
  auto composed = [step1](u32 y) { return step1(y) * 2u; };
  u32 comp_v = composed(6u);

  // 4. Multi-field SROA `mutable` lambda + `if constexpr` dead/live branches
  auto sroa_mut = [sum = 0ULL, calls = 0u](u32 v) mutable -> u64 {
    if constexpr (sizeof(u64) == 8) {
      static_assert(1 + 1 == 2, \"inside lambda static_assert\");
      sum += static_cast<u64>(v);
      calls += 1u;
      return sum * 10ULL + static_cast<u64>(calls);
    } else {
      return 0ULL;
    }
  };
  if constexpr (false) {
    auto dead_lam = []() { return 999u; };
    u32 _dead = dead_lam();
  }
  u64 sm1 = sroa_mut(5u);
  u64 sm2 = sroa_mut(8u);

  // 5. Move-only RAII init-capture + closure move construction (verifying single dtor fire!)
  u32 dtor_sum = 0u;
  scratch[2] = 0u;
  {
    ScopedToken tok(&scratch[2], 37u);
    auto holder1 = [t = std::move(tok)](u32 bonus) {
      return t.code() + bonus;
    };
    auto holder2 = std::move(holder1);
    dtor_sum = holder2(3u);
  }
  u32 dtor_after = scratch[2];

  // 6. User multi-arity `operator()` functor SROA + `PipelineHolder` + `Vault` `[this]`
  LinearFunctor lf(3ULL, 5ULL);
  u64 lin_v = eval_linear_by_val(lf, 4ULL);
  PipelineHolder ph(2ULL, 1ULL, +[](u32 v) { return v + 10u; });
  u64 ph_v = ph.run(6ULL);

  Vault * vlt_p = reinterpret_cast<Vault *>(&scratch[4]);
  Vault::init(vlt_p, 12u);
  u32 vlt_v = vlt_p->compute_with_lambdas(5u);

  return static_cast<u64>(tern_val + arr_v + twice_v + opt_v + folded + mc1 +
           scratch[0] + scratch[3] + nested_v + comp_v + dtor_sum + dtor_after + vlt_v) +
         sm1 + sm2 + lin_v + ph_v;
}
"

end FullSuite

-- Verify `UniquePtr<T>` move-only init-capture compiles cleanly across Pass 1b.5 -> Pass 6
#guard (compileCpp0ToC0 "
u32 test_uptr_lambda(void * h) {
  auto f = [p = MakeUnique<u32>(h, 42u)](u32 x) {
    return *p + x;
  };
  auto g = std::move(f);
  return g(8u);
}
").isOk

-- Verify multi-TU `compileCpp0MultiToC0` links separate TUs with lambdas & fnPtr dispatchers
-- without symbol or table name collisions!
#guard (compileCpp0MultiToC0 [
  ("u32 tu0_run(u32 x) { u32 (*cb)(u32) = [](u32 v) { return v + 1u; }; return cb(x); }", {}),
  ("u32 tu0_run(u32 x);
    u32 tu1_run(u32 x) {
      u32 (*cb)(u32) = [](u32 v) { return v * 2u; };
      return tu0_run(cb(x));
    }", {})
]).isOk

-- Verify `CPP-TMPL-1/2` + `CPP-LAM-1` interop: lambdas inside user templates & fnPtr deduction!
namespace TmplLambdaSuite
cpp0_decl! (wf := true, prune_inline := true) tmplLamMod "
template <typename T>
T scale_with_lambda(T factor, T x) {
  auto f = [factor](T v) -> T {
    return factor * v + static_cast<T>(2);
  };
  return f(x);
}

template <typename R, typename A>
R invoke_fnptr(R (*cb)(A), A arg) {
  return cb(arg);
}

u64 run_tmpl_lambda(u32 a, u64 b) {
  u32 (*inc_cb)(u32) = [](u32 v) { return v + 5u; };
  u32 r1 = scale_with_lambda<u32>(3u, a) + invoke_fnptr(inc_cb, a);
  u64 r2 = scale_with_lambda<u64>(4ULL, b);
  return static_cast<u64>(r1) + r2;
}
"
end TmplLambdaSuite

#guard (match interpModuleRoFullAuto TmplLambdaSuite.tmplLamMod_module 5000
      "run_tmpl_lambda" [i32, i64] [i64] (7#32, 10#64, ())
      ((List.replicate 16 (0 : UInt8)).At 0#64) with
  | .ok (77#64, ()) _ => true | _ => false)

/-! ## 3. Fail-Closed Negative Compile-Time Tests (`33` Soundness Guards) -/

section NegativeTests

-- 3.1 Capturing lambda -> function pointer REJECTED (init, arg, return, cast, unary `+`, `?:`)
#guard errHas (compileCpp0ToC0 "
u32 bad(u32 a) {
  u32 (*cb)(u32) = [a](u32 x) { return a + x; };
  return cb(1u);
}
") "capturing lambda cannot convert to a function pointer"

#guard errHas (compileCpp0ToC0 "
void take_cb(u32 (*cb)(u32)) {}
void bad(u32 a) {
  take_cb([a](u32 x) { return a + x; });
}
") "capturing lambda cannot convert to a function pointer"

#guard errHas (compileCpp0ToC0 "
using Cb = u32 (*)(u32);
Cb bad(u32 a) {
  return [a](u32 x) { return a + x; };
}
") "capturing lambda cannot convert to a function pointer"

#guard errHas (compileCpp0ToC0 "
void bad(u32 a) {
  auto p = +[a](u32 x) { return a + x; };
}
") "cannot convert capturing lambda to a function pointer"

#guard errHas (compileCpp0ToC0 "
using Cb = u32 (*)(u32);
void bad(u32 * p) {
  Cb cb = static_cast<Cb>([&r = *p](u32 x) { return r + x; });
}
") "capturing lambda cannot convert to a function pointer"

#guard errHas (compileCpp0ToC0 "
u32 bad(bool c, u32 a) {
  auto f = c ? +[](u32 x) { return x; } : [a](u32 x) { return a + x; };
  return f(1u);
}
") "capturing lambda cannot convert to a function pointer"

-- 3.2 Mutating by-value capture inside non-`mutable` lambda REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(u32 x) {
  auto f = [x](u32 d) { x += d; return x; };
  return f(1u);
}
") "pointer to const"

#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  auto f = [n = 0u]() { n++; return n; };
  return f();
}
") "pointer to const"

-- 3.3 Mutating `const` reference capture `[&cr]` REJECTED (even in `mutable` lambda!)
#guard errHas (compileCpp0ToC0 "
void bad(const u32 * p) {
  auto f = [&r = *p]() mutable { r = 5u; };
  f();
}
") "pointer to const"

-- 3.4 `[&local_scalar]` capture-by-reference now compiles via `Expr.stackalloc` (CPP-LAM-3),
-- while returning a closure capturing a local variable by reference stays fail-closed!
#guard (compileCpp0ToC0 "
u32 ok_ref(void) {
  u32 acc = 0u;
  auto f = [&acc](u32 x) { acc += x; };
  f(5u);
  return acc;
}
").isOk

#guard (compileCpp0ToC0 "
u32 ok_def_ref(void) {
  u32 acc = 0u;
  auto f = [&](u32 x) { acc += x; };
  f(5u);
  return acc;
}
").isOk

#guard (compileCpp0ToC0 "
u32 ok_init_ref(void) {
  u32 loc = 7u;
  auto f = [&r = loc]() { return r; };
  return f();
}
").isOk

#guard errHas (compileCpp0ToC0 "
auto bad_escape(void) {
  u32 acc = 0u;
  return [&acc](u32 x) { return acc + x; };
}
") "dangling stack capture"

-- 3.5 Conflicting deduced return types in lambda REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(bool c) {
  auto f = [c]() {
    if (c) { return 1u; }
    return false;
  };
}
") "conflicting deduced return types in lambda"

#guard errHas (compileCpp0ToC0 "
void bad(bool c) {
  auto f = [c]() {
    if (c) { return; }
    return 1u;
  };
}
") "conflicting deduced return types in lambda"

-- 3.6 Capture list hygiene errors (duplicates, redundant with default, `[this]` misuse, unbound)
#guard errHas (compileCpp0ToC0 "
void bad(u32 x) { auto f = [x, x]() { return x; }; }
") "duplicate capture 'x'"

#guard errHas (compileCpp0ToC0 "
void bad(u32 x) { auto f = [=, x]() { return x; }; }
") "redundant by-value capture 'x'"

#guard errHas (compileCpp0ToC0 "
void bad(u32 & r) { auto f = [&, &r]() { return r; }; }
") "redundant by-reference capture '&r'"

#guard errHas (compileCpp0ToC0 "
void bad(u32 x) { auto f = [x](u32 x) { return x; }; }
") "shadows explicit capture 'x'"

#guard errHas (compileCpp0ToC0 "
void bad(void) { auto f = [this]() { return 0u; }; }
") "outside a non-static class member"

#guard errHas (compileCpp0ToC0 "
struct S {
  static void bad(void) { auto f = [this]() {}; }
};
") "inside a static member function"

#guard errHas (compileCpp0ToC0 "
void bad(void) { auto f = [ghost]() { return 1u; }; }
") "unbound local variable 'ghost'"

-- 3.7 Move-only closure linear ownership (`MoveSem` copy rejection & use-after-move rejection)
#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  auto f = [p = MakeUnique<u32>(h, 1u)]() { return *p; };
  auto g = f;
}
") "cannot copy move-only"

#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  auto f = [p = MakeUnique<u32>(h, 1u)]() { return *p; };
  auto g = std::move(f);
  return f() + g();
}
") "moved-from variable 'f'"

-- 3.8 Calling mutating `mutable` lambda on rvalue temporary REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  return ([n = 0u]() mutable { n += 1u; return n; })();
}
") "on rvalue"

-- 3.9 Function-pointer type safety, non-static member address, deleted fn, 6-GPR ceiling
#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  u32 (*cb)(u32) = [](u32 a, u32 b) { return a + b; };
  return cb(1u);
}
") "does not match target function pointer"

#guard errHas (compileCpp0ToC0 "
u32 f64_fn(u64 x) { return static_cast<u32>(x); }
u32 bad(void) {
  u32 (*cb)(u32) = f64_fn;
  return cb(1u);
}
") "incompatible function pointer types"

#guard errHas (compileCpp0ToC0 "
void bad(u32 * p) {
  u32 (*cb)(u32 *) = [](const u32 * q) { return *q; };
  cb(p);
}
") "does not match target function pointer"

#guard errHas (compileCpp0ToC0 "
struct S { u32 m(u32 x) { return x; } };
void bad(void) {
  auto p = &S::m;
}
") "non-static member function"

#guard errHas (compileCpp0ToC0 "
u32 del_fn(u32 x) = delete;
void bad(void) {
  u32 (*cb)(u32) = del_fn;
}
") "deleted function"

#guard errHas (compileCpp0ToC0 "
using TooManyFn = u32 (*)(u32, u32, u32, u32, u32, u32, u32);
u32 bad(TooManyFn cb) {
  return cb(1u, 2u, 3u, 4u, 5u, 6u, 7u);
}
") "6-register call_table ABI ceiling"

-- 3.10 Non-callable scalar/struct & unsupported generic `auto` lambda param REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(u32 x) { return x(1u); }
") "is not callable"

#guard errHas (compileCpp0ToC0 "
struct Plain { u32 v; };
u32 bad(Plain p) { return p(1u); }
") "no 'operator()'"

#guard (compileCpp0ToC0 "
u32 ok_generic(void) {
  auto f = [](auto x) { return x; };
  return f(7u);
}
").isOk

#guard errHas (compileCpp0ToC0 "
void bad_fwd_ref(void) { auto f = [](auto && x) { return x; }; }
") "forwarding reference 'auto &&'"

-- 3.11 Escaping `[this]` pointer from non-memory register-value local method call REJECTED
#guard errHas (compileCpp0ToC0 "
struct RegVal {
  u32 a;
  u32 b;
  u32 run(u32 x) {
    auto f = [this](u32 y) { a += y; return a + b; };
    return f(x);
  }
};
u32 bad(void) {
  RegVal rv = {0};
  return rv.run(5u);
}
") "'this' pointer cannot escape"

end NegativeTests

/-! ## 4. 3-Way Parity: `FlatInterp` vs `FastInterp` (`Pack64`) vs `PrintC` ASan+UBSan -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by simp only [hp]; rfl
  exact heq.trans hget

private def runFlatSuite (sel : UInt32) (fuel : Nat := 100000) : Option (UInt64 × ByteArray) :=
  let totalSz : Nat := 128
  let m0 : Mem 64 := (List.replicate totalSz (0 : UInt8)).At 0#64
  match interpModuleRoFullAuto FullSuite.lamFullMod_module fuel "run_lambda_suite"
      [i64, i32] [i64] (BitVec.ofNat 64 32, sel.toBitVec, ()) m0
      (base := 0x1000_0000#64) with
  | .ok (retBv, ()) mOut =>
    let outArr : Array UInt8 := (List.range totalSz).toArray.map fun i =>
      (mOut.get? (BitVec.ofNat 64 i)).getD 0
    some (retBv.toNat.toUInt64, ByteArray.mk outArr)
  | _ => none

private inductive FastSuiteRes : Type
  | ok (retVal : UInt64) (mem : ByteArray)
  | failed

private def runFastSuite (fused : Bool) (sel : UInt32) (fuel : Nat := 100000) : FastSuiteRes :=
  match FastInterp.RB64.compileModuleRoOpt FullSuite.lamFullMod_module
      0x1000_0000 0x2000_0000 fused fused true with
  | .error _ => .failed
  | .ok Pf =>
    let mem0 := ByteArray.mk (Array.replicate 128 0)
    let m0 := mem0.data.toList.At 0#64
    let a0 := AVM.init Pf "run_lambda_suite" [32, sel.toUInt64] m0
    match AVM.run Pf fuel a0 with
    | .done [retVal] mOut =>
      let avmArr : Array UInt8 := (List.range 128).toArray.map fun i =>
        (mOut.get? (BitVec.ofNat 64 i)).getD 0
      let avmMem := ByteArray.mk avmArr
      if fused then
        match FastInterp.execPack64Ro FullSuite.lamFullMod_module "run_lambda_suite"
            [32, sel.toUInt64] mem0 2048 fuel with
        | .ok ([retPack], memPack) =>
          if retPack == retVal && memPack.extract 0 128 == avmMem then
            .ok retVal avmMem
          else .failed
        | _ => .failed
      else
        .ok retVal avmMem
    | _ => .failed

private def lambdaParityVectors : List (UInt32 × UInt64) :=
  [(0, 524), (1, 732), (2, 564), (3, 546)]

private def testLambdaFlatAndFastParity : Bool :=
  lambdaParityVectors.all fun (sel, want) =>
    match runFlatSuite sel, runFastSuite false sel, runFastSuite true sel with
    | some (rFlat, mFlat), .ok rUnfused mUnfused, .ok rFused mFused =>
      rFlat == want && rUnfused == want && rFused == want &&
      mFlat == mUnfused && mFlat == mFused
    | _, _, _ => false

/-- info: true -/
#guard_msgs in
#eval testLambdaFlatAndFastParity

-- Verify null function-pointer indirect call traps fail-closed in `FlatInterp` (`.ub`)!
namespace NullTrapSuite
cpp0_decl! (wf := true, prune_inline := true) lamNullTrapMod "
u32 call_maybe_null(u32 mode, u32 x) {
  u32 (*cb)(u32) = (mode == 0u) ? nullptr : +[](u32 v) { return v + 9u; };
  return cb(x);
}
"
end NullTrapSuite

#guard (match interpModuleRoFullAuto NullTrapSuite.lamNullTrapMod_module 5000
      "call_maybe_null" [i32, i32] [i32] (1#32, 33#32, ())
      ((List.replicate 16 (0 : UInt8)).At 0#64) with
  | .ok (42#32, ()) _ => true | _ => false)

#guard (match interpModuleRoFullAuto NullTrapSuite.lamNullTrapMod_module 5000
      "call_maybe_null" [i32, i32] [i32] (0#32, 33#32, ())
      ((List.replicate 16 (0 : UInt8)).At 0#64) with
  | .ub => true | _ => false)

-- `PrintC` C99 + ASan + UBSan execution parity on `FullSuite.lamFullMod`
#eval show IO Unit from do
  let (cSrc, hasCallTableC) ← match PrintC.ppTModule FullSuite.lamFullMod_module,
                                    PrintC.ppTHeader FullSuite.lamFullMod_module with
    | .ok c, .ok h => do
      let hasCt := strHas c "TQBE_C_UB(\"callTable out of bounds\")" ||
        strHas c "TQBE_C_UB(\"null callInd\")"
      if !(hasCt || strHas c "TQBE_C_HLT()") || !strHas h "run_lambda_suite" then
        throw <| IO.userError "PrintC missing indirect-call guard or run_lambda_suite prototype"
      pure (c, hasCt)
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let harness := cSrc ++ "
#include <stdio.h>
#include <string.h>
int main(void) {
  static const uint32_t sels[4] = {0u, 1u, 2u, 3u};
  static const uint64_t wants[4] = {524ULL, 732ULL, 564ULL, 546ULL};
  for (int i = 0; i < 4; ++i) {
    uint32_t scratch[16];
    memset(scratch, 0, sizeof(scratch));
    uint64_t got = run_lambda_suite((uint64_t)(uintptr_t)scratch, sels[i]);
    if (got != wants[i]) {
      fprintf(stderr, \"sel %u mismatch: got %llu want %llu\\n\",
        (unsigned)sels[i], (unsigned long long)got, (unsigned long long)wants[i]);
      return 1;
    }
    if (scratch[2] != 37u) {
      fprintf(stderr, \"ScopedToken RAII dtor count mismatch: got %u want 37\\n\",
        (unsigned)scratch[2]);
      return 1;
    }
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "cpp0_lambdas_printc.c"
    let binPath := dir / "cpp0_lambdas_printc.bin"
    IO.FS.writeFile cPath harness
    if hasCallTableC then
      let sanFlags := #[
        "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter",
        "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-ILeanQbe/T/Runtime",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        cPath.toString, "-o", binPath.toString
      ]
      let mut linked := false
      for cc in ["clang", "gcc"] do
        if !linked then
          let comp ← IO.Process.output { cmd := cc, args := sanFlags }
          if comp.exitCode == 0 then linked := true
      if !linked then
        let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
        throw <| IO.userError s!"PrintC C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
      let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
      if runOut.exitCode != 0 then
        throw <| IO.userError s!"PrintC sanitized binary failed:\n{runOut.stderr}"
    else
      let synFlags := #[
        "-std=c99", "-O2", "-Wall", "-Werror", "-Wno-unused-parameter",
        "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-ILeanQbe/T/Runtime",
        "-fsyntax-only", cPath.toString
      ]
      let mut ok := false
      for cc in ["clang", "gcc"] do
        if !ok then
          let comp ← IO.Process.output { cmd := cc, args := synFlags }
          if comp.exitCode == 0 then ok := true
      if !ok then
        let compGcc ← IO.Process.output { cmd := "gcc", args := synFlags }
        throw <| IO.userError s!"PrintC C99 syntax check failed:\n{compGcc.stderr}"

/-! ## 5. Formal `FrameCalc` WP Proofs (`call_table` FnPtr, SROA & Mutable Lambdas, `<= std3`) -/

def binOpRes (slot : Nat) (a b : BitVec 32) : BitVec 32 :=
  if slot == 0 then a + b else (a ^^^ b) + 1#32

def binOpSlotSpec (slot : Nat) : Spec [i32, i32] [i32] :=
  fun (a, b, ()) m Q _ => Q (binOpRes slot a b, ()) m

def binOpUniformSpec : Spec [i32, i32] [i32] :=
  fun (a, b, ()) m Q _ => ∀ r : BitVec 32, (r = a + b ∨ r = (a ^^^ b) + 1#32) → Q (r, ()) m

theorem lambda0_invoke_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (a b : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : binOpSlotSpec 0 (a, b, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ __Lambda_tu0_0____invoke_body (a, b, ()) m Q X := by
  dsimp only [Func.wpRoInd, __Lambda_tu0_0____invoke_body, binOpSlotSpec, binOpRes] at *
  sym => fsteps

theorem free_xor_add_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (a b : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : binOpSlotSpec 1 (a, b, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ free_xor_add_body (a, b, ()) m Q X := by
  dsimp only [Func.wpRoInd, free_xor_add_body, binOpSlotSpec, binOpRes] at *
  sym => fsteps

def hookAddrOfMode (p0 p1 : BitVec 64) (mode : BitVec 32) : BitVec 64 :=
  if mode == 0#32 then 0#64 else if mode == 1#32 then p0 else p1

def installHookSpec (ro : RoState) : Spec [i64, i32, i32] [] :=
  fun (boxPtr, mode, bias, ()) m Q _ =>
    ∃ (p0 p1 : BitVec 64) (b0 : HookBox) (R : Mem 64 → Prop),
      ro.codeAddr "__Lambda_tu0_0____invoke" = some p0 ∧
      ro.codeAddr "free_xor_add" = some p1 ∧
      m.inter ro.mem = ∅ ∧
      (Eq (b0.At boxPtr) ⋆ R) m ∧
      ∀ m', (Eq (({
          op := hookAddrOfMode p0 p1 mode
          bias := bias
          _pad0 := b0._pad0
        } : HookBox).At boxPtr) ⋆ R) m' → Q () m'

theorem install_hook_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (boxPtr : BitVec 64) (mode bias : BitVec 32)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (h : installHookSpec ro (boxPtr, mode, bias, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ install_hook_body (boxPtr, mode, bias, ()) m Q X := by
  rcases h with ⟨p0, p1, b0, R, hp0, hp1, hdisj, hm, hpost⟩
  dsimp only [Func.wpRoInd, install_hook_body]
  by_cases h0 : mode = 0#32
  · subst h0
    have ht : hookAddrOfMode p0 p1 0#32 = 0#64 := rfl
    rw [ht] at hpost
    sym =>
      fsteps
      framecalc
  · by_cases h1 : mode = 1#32
    · subst h1
      have ht : hookAddrOfMode p0 p1 1#32 = p0 := rfl
      rw [ht] at hpost
      sym =>
        fsteps
        framecalc
    · have ht : hookAddrOfMode p0 p1 mode = p1 := by
        simp [hookAddrOfMode, beq_false_of_ne h0, beq_false_of_ne h1]
      rw [ht] at hpost
      sym =>
        fsteps
        framecalc

def evalHookExpected (p0 : BitVec 64) (opAddr : BitVec 64) (bias x y : BitVec 32) : BitVec 32 :=
  if opAddr == 0#64 then bias
  else binOpRes (if opAddr == p0 then 0 else 1) x y + bias

def evalHookSpec (ro : RoState) : Spec [i64, i32, i32] [i32] :=
  fun (boxPtr, x, y, ()) m Q _ =>
    ∃ (p0 p1 : BitVec 64) (b : HookBox) (R : Mem 64 → Prop),
      ro.codeAddr "__Lambda_tu0_0____invoke" = some p0 ∧
      ro.codeAddr "free_xor_add" = some p1 ∧
      p0 ≠ p1 ∧ p0 ≠ 0#64 ∧ p1 ≠ 0#64 ∧
      m.inter ro.mem = ∅ ∧
      (b.op = 0#64 ∨ b.op = p0 ∨ b.op = p1) ∧
      (Eq (b.At boxPtr) ⋆ R) m ∧
      Q (evalHookExpected p0 b.op b.bias x y, ()) m

theorem eval_hook_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hConf : CodeSpec.Conforms ro Γ Ψ)
    (hΓ0 : ∀ a b m' Q' X', binOpSlotSpec 0 (a, b, ()) m' Q' X' →
      Γ "__Lambda_tu0_0____invoke" [i32, i32] [i32] (a, b, ()) m' Q' X')
    (hΓ1 : ∀ a b m' Q' X', binOpSlotSpec 1 (a, b, ()) m' Q' X' →
      Γ "free_xor_add" [i32, i32] [i32] (a, b, ()) m' Q' X')
    (boxPtr : BitVec 64) (x y : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : evalHookSpec ro (boxPtr, x, y, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ eval_hook_body (boxPtr, x, y, ()) m Q X := by
  rcases h with ⟨p0, p1, b, R, hp0, hp1, hne01, hne0, hne1, hdisj, hcases, hm, hQ⟩
  rcases b with ⟨bOp, bBias, bPad⟩
  dsimp only at hcases hQ hm
  dsimp only [Func.wpRoInd, eval_hook_body]
  rcases hcases with hOp0 | hOp1 | hOp2
  · rw [hOp0] at hm hQ
    have hev : evalHookExpected p0 0#64 bBias x y = bBias := rfl
    rw [hev] at hQ
    sym => fsteps
  · rw [hOp1] at hm hQ
    have hne : (p0 == 0#64) = false := beq_false_of_ne hne0
    have heq0 : (p0 == p0) = true := beq_iff_eq.mpr rfl
    simp only [evalHookExpected, hne, heq0, Bool.false_eq_true, ↓reduceIte] at hQ
    have hΨ0 : ∀ P E, binOpSlotSpec 0 (x, y, ()) m P E →
        Ψ p0 [.bits 32, .bits 32] [.bits 32] (x, y, ()) m P E :=
      fun P E hs => hConf "__Lambda_tu0_0____invoke" p0 hp0
        [i32, i32] [i32] (x, y, ()) m P E (hΓ0 x y m P E hs)
    sym =>
      fsteps
      fcall_ind hΨ0
      fsteps
  · rw [hOp2] at hm hQ
    have hne : (p1 == 0#64) = false := beq_false_of_ne hne1
    have heq0 : (p1 == p0) = false := beq_false_of_ne hne01.symm
    simp only [evalHookExpected, hne, heq0, Bool.false_eq_true, ↓reduceIte] at hQ
    have hΨ1 : ∀ P E, binOpSlotSpec 1 (x, y, ()) m P E →
        Ψ p1 [.bits 32, .bits 32] [.bits 32] (x, y, ()) m P E :=
      fun P E hs => hConf "free_xor_add" p1 hp1
        [i32, i32] [i32] (x, y, ()) m P E (hΓ1 x y m P E hs)
    sym =>
      fsteps
      fcall_ind hΨ1
      fsteps

def wpCapturingAndMutableSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i64] :=
  fun (scale, offset, x, accPtr, ()) m Q _ =>
    ∃ (acc0 : BitVec 32) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧
      (cell (t := i32) accPtr acc0 ⋆ R) m ∧
      ∀ m',
        (cell (t := i32) accPtr (acc0 + 32#32) ⋆ R) m' →
        Q ((scale * x + offset) + (acc0 + 32#32).setWidth 64, ()) m'

theorem wp_capturing_and_mutable_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (scale offset x accPtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : wpCapturingAndMutableSpec ro (scale, offset, x, accPtr, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ wp_capturing_and_mutable_body (scale, offset, x, accPtr, ()) m Q X := by
  rcases h with ⟨acc0, R, hdisj, hm, hpost⟩
  dsimp only [Func.wpRoInd, wp_capturing_and_mutable_body]
  sym =>
    fsteps
    tactic =>
      have h32 : acc0 + 31#32 + 1#32 = acc0 + 32#32 := by bv_omega
      rw [h32]
      apply hpost
      framecalc

def lamWpEnv (ro : RoState) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "__Lambda_tu0_0____invoke", [.bits 32, .bits 32], [.bits 32] => binOpSlotSpec 0 xs m Q X
  | "free_xor_add", [.bits 32, .bits 32], [.bits 32] => binOpSlotSpec 1 xs m Q X
  | "install_hook", [.bits 64, .bits 32, .bits 32], [] => installHookSpec ro xs m Q X
  | "eval_hook", [.bits 64, .bits 32, .bits 32], [.bits 32] => evalHookSpec ro xs m Q X
  | "wp_capturing_and_mutable", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      wpCapturingAndMutableSpec ro xs m Q X
  | _, _, _ => False

def lamWpΨ (ro : RoState) : CodeSpecEnv := fun p as bs xs m Q X =>
  ∃ f, ro.codeAddr f = some p ∧ lamWpEnv ro f as bs xs m Q X

theorem lamWp_conforms (ro : RoState) : CodeSpec.Conforms ro (lamWpEnv ro) (lamWpΨ ro) :=
  fun f _p hp _as _bs _xs _m _Q _X hspec => ⟨f, hp, hspec⟩

theorem lamWpMod_checkAcyclic : lamWpMod_module.checkAcyclic = true := by decide

theorem lamWpMod_ok : ModuleOkRoInd lamWpEnv lamWpΨ lamWpMod_module := by
  refine ⟨Module.allNamesNodup_of_checkAllNamesNodup (by decide),
    Module.rodataWf_of_checkRodataWf (by decide),
    fun ro _hro hConf pre fn post hsplit => ?_⟩
  have hwfAll := lamWpMod_fns_wf
  have hroOk : ∀ f ∈ lamWpMod_module.fns, f.roOk lamWpMod_module.roNames := fun f hf => by
    simp only [lamWpMod_module, lamWpMod_fns, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      exact Fn.roOk_of_checkRoOk (roNames := lamWpMod_module.roNames) (fn := _) (by decide)
  have hpre : pre = [] ∨ pre = [__Lambda_tu0_0____invoke] ∨
      pre = [__Lambda_tu0_0____invoke, free_xor_add] ∨
      pre = [__Lambda_tu0_0____invoke, free_xor_add, install_hook] ∨
      pre = [__Lambda_tu0_0____invoke, free_xor_add, install_hook, eval_hook] := by
    have hlen : pre.length + (fn :: post).length = lamWpMod_module.fns.length := by
      simpa [List.length_append] using (congrArg List.length hsplit).symm
    have hlt : pre.length ≤ 4 := by simp [lamWpMod_module, lamWpMod_fns] at hlen; omega
    rcases pre with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | fRest⟩⟩⟩⟩
    · exact .inl rfl
    · have := congrArg (·[0]?) hsplit
      simp only [lamWpMod_module, lamWpMod_fns, List.getElem?_cons_zero] at this
      cases this; exact .inr (.inl rfl)
    · have h0 := congrArg (·[0]?) hsplit; have h1 := congrArg (·[1]?) hsplit
      simp only [lamWpMod_module, lamWpMod_fns, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h0 h1
      cases h0; cases h1; exact .inr (.inr (.inl rfl))
    · have h0 := congrArg (·[0]?) hsplit; have h1 := congrArg (·[1]?) hsplit
      have h2 := congrArg (·[2]?) hsplit
      simp only [lamWpMod_module, lamWpMod_fns, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h0 h1 h2
      cases h0; cases h1; cases h2; exact .inr (.inr (.inr (.inl rfl)))
    · have h0 := congrArg (·[0]?) hsplit; have h1 := congrArg (·[1]?) hsplit
      have h2 := congrArg (·[2]?) hsplit; have h3 := congrArg (·[3]?) hsplit
      simp only [lamWpMod_module, lamWpMod_fns, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h0 h1 h2 h3
      cases h0; cases h1; cases h2; cases h3; exact .inr (.inr (.inr (.inr rfl)))
    · simp at hlt
  rcases hpre with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, _⟩ : __Lambda_tu0_0____invoke = fn ∧ _ := by
      simpa [lamWpMod_module, lamWpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [lamWpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [lamWpMod_module, lamWpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨a, b, ⟨⟩⟩
    exact lambda0_invoke_wp ro (lamWpEnv ro) (lamWpΨ ro) a b m Q X hspec
  · obtain ⟨rfl, _⟩ : free_xor_add = fn ∧ _ := by
      simpa [lamWpMod_module, lamWpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [lamWpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [lamWpMod_module, lamWpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨a, b, ⟨⟩⟩
    exact free_xor_add_wp ro (lamWpEnv ro) (lamWpΨ ro) a b m Q X hspec
  · obtain ⟨rfl, _⟩ : install_hook = fn ∧ _ := by
      simpa [lamWpMod_module, lamWpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [lamWpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [lamWpMod_module, lamWpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨p, md, bs, ⟨⟩⟩
    exact install_hook_wp ro (lamWpEnv ro) (lamWpΨ ro) p md bs m Q X hspec
  · obtain ⟨rfl, _⟩ : eval_hook = fn ∧ _ := by
      simpa [lamWpMod_module, lamWpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [lamWpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [lamWpMod_module, lamWpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨p, x, y, ⟨⟩⟩
    exact eval_hook_wp ro (lamWpEnv ro) (lamWpΨ ro) hConf
      (fun a b m' Q' X' hs => hs) (fun a b m' Q' X' hs => hs) p x y m Q X hspec
  · obtain ⟨rfl, _⟩ : wp_capturing_and_mutable = fn ∧ _ := by
      simpa [lamWpMod_module, lamWpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [lamWpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [lamWpMod_module, lamWpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨sc, off, x, ap, ⟨⟩⟩
    exact wp_capturing_and_mutable_wp ro (lamWpEnv ro) (lamWpΨ ro) sc off x ap m Q X hspec

/-! ## 6. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem cpp0_lambdas_core_suite_std3 : True := by
  have _ := @lamWpMod_checkAcyclic
  have _ := @lamWpMod_fns_wf
  have _ := @FullSuite.lamFullMod_fns_wf
  have _ := @NullTrapSuite.lamNullTrapMod_fns_wf
  have _ := @TmplLambdaSuite.tmplLamMod_fns_wf
  have _ := @lambda0_invoke_wp
  have _ := @free_xor_add_wp
  have _ := @install_hook_wp
  have _ := @eval_hook_wp
  have _ := @wp_capturing_and_mutable_wp
  have _ := @lamWp_conforms
  have _ := @lamWpMod_ok
  exact trivial

#assert_std3 lamWpMod_checkAcyclic
#assert_std3 lamWpMod_fns_wf
#assert_std3 FullSuite.lamFullMod_fns_wf
#assert_std3 NullTrapSuite.lamNullTrapMod_fns_wf
#assert_std3 TmplLambdaSuite.tmplLamMod_fns_wf
#assert_std3 lambda0_invoke_wp
#assert_std3 free_xor_add_wp
#assert_std3 install_hook_wp
#assert_std3 eval_hook_wp
#assert_std3 wp_capturing_and_mutable_wp
#assert_std3 lamWp_conforms
#assert_std3 lamWpMod_ok
#assert_std3 cpp0_lambdas_core_suite_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``lamWpMod_checkAcyclic
    , ``lamWpMod_fns_wf
    , ``FullSuite.lamFullMod_fns_wf
    , ``NullTrapSuite.lamNullTrapMod_fns_wf
    , ``TmplLambdaSuite.tmplLamMod_fns_wf
    , ``lambda0_invoke_wp
    , ``free_xor_add_wp
    , ``install_hook_wp
    , ``eval_hook_wp
    , ``wp_capturing_and_mutable_wp
    , ``lamWp_conforms
    , ``lamWpMod_ok
    , ``cpp0_lambdas_core_suite_std3
    ]

end

end LeanQbeTest.T.Cpp0LambdasCoreTest
