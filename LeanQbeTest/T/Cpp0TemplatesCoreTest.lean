/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# C++0 User-Defined Templates Core Suite (`Cpp0TemplatesCoreTest`)

Comprehensive verification of `CPP-TMPL-1` (`ParseBase`, `ConstEval`, `TemplateMangle`,
`TemplateSubst`, `TemplateDeduce`, `MonoTemplates`, `operator()` `__op_call` SROA, `alignof`):
1. Architecture-isolation guard (`0` X64/Arm64 imports, all private imports per M6).
2. Core class, function, member, and alias templates:
   - `fixed_buffer<T, N = 16>` (deferred `T data[N]`, `static_assert`, `using value_type = T`,
     `static constexpr CAP = N`, out-of-line `template<...> fixed_buffer<T, N>::push`,
     member template `for_each<F>` explicit & deduced, `UniquePtr<fixed_buffer<u8, 32>>`,
     `fixed_buffer<optional<u32>, 8>` `>>` split, `SmallBuf<T>` alias template,
     `using Word = u32` alias equivalence `fixed_buffer<Word, 8> === fixed_buffer<u32, 8>`).
   - `dyn_buffer<T>` (`C0Alloc`-backed `.sroa` 4-GPR RAII dynamic buffer with move semantics
     and 0-leak `C0Heap` audit).
   - `for_each_fn<T, F>`, `for_each_ref<T, F>`, `for_each_buf<T, N, F>` (deducing `T` and NTTP
     `N` via `instOrigin`), `swap_vals<T>`, `tri_sum<N>` (recursive `if constexpr` termination),
     `InplaceVector<T, N + 1>`, `alignof(T)`, `sizeof(Box<T>)`, `(N >> 1)` shift NTTP,
     stateless/capturing/mutating `operator()` functors, namespaced & anonymous-namespace
     templates.
3. >= 32 fail-closed compile-time negative tests (`#guard errHas ...`).
4. 3-way execution parity across `FlatInterp`, unfused & fused `FastInterp`, and `PrintC` C99
   (`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) linked with `C0Alloc`.
5. Formal `FrameCalc` WP proofs (`<= std3`) + `#assert_std3` + `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0TemplatesCoreTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src.Slab
open scoped LeanQbe.T.FC

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend tests import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Cpp0TemplatesCoreTest leaked arch imports: {arch.toList}"

/-! ## 1. Elaborated Core User-Defined Templates Module (`tmpl_core_mod`) -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) tmpl_core_mod
    [fixed_buffer__t2_Tu32_Vu64_8, Box__t1_Tu32] "
extern \"C\" {
  u64 c0_calloc(void * h, u64 count, u64 elem_size);
  void c0_free(void * h, u64 p);
}

// 1.1 Generic Box<T> exercising sizeof/alignof inside NTTPs
template<typename T>
struct Box {
  T val;
  u32 tag;
  inline Box(T v, u32 t) : val(v), tag(t) {}
};

// 1.2 Generic fixed_buffer<T, N = 16> with deferred T data[N], static_assert,
//     using value_type, static constexpr CAP, out-of-line push(), and member template for_each<F>
template<typename T, size_t N = 16>
struct fixed_buffer {
  static_assert(N > 0, \"fixed_buffer capacity must be positive\");
  using value_type = T;
  static constexpr size_t CAP = N;

  T data[N];
  size_t len;

  inline fixed_buffer() : len(0ULL) {}
  bool push(T v);
  inline size_t size() const { return len; }
  inline T get(size_t i) const { return data[i]; }

  template<typename F>
  void for_each(F f) const {
    for (size_t i = 0ULL; i < len; i++) {
      f(data[i]);
    }
  }
};

template<typename T, size_t N>
bool fixed_buffer<T, N>::push(T v) {
  if (len >= N) {
    return false;
  }
  data[len] = v;
  len += 1ULL;
  return true;
}

// 1.3 Alias templates & concrete type alias equivalence (`Word` === `u32`)
template<typename T>
using SmallBuf = fixed_buffer<T, 16>;

using Word = u32;

// 1.4 Deferred InplaceVector<T, N + 1> and alignof(T) / (N >> 1) NTTP arithmetic
template<typename T, size_t N>
struct PaddedScratch {
  static constexpr size_t ALIGN = alignof(T);
  static constexpr size_t HALF = (N >> 1);
  u8 pad[N + alignof(T)];
  size_t used;
};

template<typename T, size_t N>
u64 sum_inplace_plus_one(T base) {
  InplaceVector<T, N + 1> iv;
  for (size_t i = 0ULL; i < N + 1ULL; i++) {
    iv.TryPushBack(base + static_cast<T>(i));
  }
  u64 total = 0ULL;
  for (size_t i = 0ULL; i < iv.size(); i++) {
    total += static_cast<u64>(iv[i]);
  }
  return total;
}

// 1.5 Dynamic C0Alloc-backed RAII buffer template (`dyn_buffer<T>` -> 4-GPR .sroa!)
template<typename T>
class dyn_buffer {
private:
  void * m_heap;
  T * m_data;
  size_t m_len;
  size_t m_cap;

public:
  inline dyn_buffer(void * heap, size_t cap)
      : m_heap(heap), m_data(nullptr), m_len(0ULL), m_cap(0ULL) {
    if (cap > 0ULL) {
      T * p = reinterpret_cast<T *>(c0_calloc(heap, cap, sizeof(T)));
      if (p != nullptr) {
        m_data = p;
        m_cap = cap;
      }
    }
  }

  dyn_buffer(const dyn_buffer &) = delete;
  dyn_buffer & operator=(const dyn_buffer &) = delete;

  inline dyn_buffer(dyn_buffer && other)
      : m_heap(other.m_heap), m_data(other.m_data),
        m_len(other.m_len), m_cap(other.m_cap) {
    other.m_data = nullptr;
    other.m_len = 0ULL;
    other.m_cap = 0ULL;
  }

  inline dyn_buffer & operator=(dyn_buffer && other) {
    if (this != &other) {
      if (m_data != nullptr) {
        c0_free(m_heap, reinterpret_cast<u64>(m_data));
      }
      m_heap = other.m_heap;
      m_data = other.m_data;
      m_len = other.m_len;
      m_cap = other.m_cap;
      other.m_data = nullptr;
      other.m_len = 0ULL;
      other.m_cap = 0ULL;
    }
    return *this;
  }

  inline ~dyn_buffer() {
    if (m_data != nullptr) {
      c0_free(m_heap, reinterpret_cast<u64>(m_data));
      m_data = nullptr;
    }
  }

  inline bool push(T v) {
    if (m_len >= m_cap) {
      return false;
    }
    m_data[m_len] = v;
    m_len += 1ULL;
    return true;
  }

  inline size_t size() const { return m_len; }
  inline span<const T> as_span() const { return span<const T>(m_data, m_len); }
};

// 1.6 Functors with `operator()` lowered to `__op_call` (stateless, ptr-capturing, SROA mutable)
template<typename T>
struct DefaultLess {
  inline bool operator()(T a, T b) const { return a < b; }
};

struct Adder {
  u32 * acc;
  inline Adder(u32 * p) : acc(p) {}
  inline void operator()(u32 x) const { *acc += x; }
};

struct Stats {
  u64 sum;
  u32 count;
  u32 maxv;
  inline Stats() : sum(0ULL), count(0u), maxv(0u) {}
  inline void operator()(u32 x) {
    sum += static_cast<u64>(x);
    count += 1u;
    if (x > maxv) {
      maxv = x;
    }
  }
};

template<typename T, typename Cmp = DefaultLess<T>>
struct CmpHolder {
  Cmp cmp;
  inline CmpHolder() {}
  inline bool lt(T a, T b) const { return cmp(a, b); }
};

// 1.7 Function templates: deduction from span<const T>, fixed_buffer<T, N> (via instOrigin),
//     T&, and recursive `if constexpr` termination (`tri_sum<N>`)
template<typename T, typename F>
void for_each_fn(span<const T> xs, F f) {
  for (size_t i = 0ULL; i < xs.size(); i++) {
    f(xs[i]);
  }
}

template<typename T, typename F>
void for_each_ref(span<const T> xs, F & f) {
  for (size_t i = 0ULL; i < xs.size(); i++) {
    f(xs[i]);
  }
}

template<typename T, size_t N, typename F>
u64 for_each_buf(const fixed_buffer<T, N> & b, F f) {
  for (size_t i = 0ULL; i < b.size(); i++) {
    f(b.get(i));
  }
  return static_cast<u64>(N);
}

template<typename T>
void swap_vals(T & a, T & b) {
  T tmp = a;
  a = b;
  b = tmp;
}

template<size_t N>
u32 tri_sum() {
  if constexpr (N == 0) {
    return 0u;
  } else {
    return static_cast<u32>(N) + tri_sum<N - 1>();
  }
}

namespace util {
template<typename T>
T clamp_lo(T x, T lo) {
  if (x < lo) { return lo; }
  return x;
}
}

namespace {
template<typename T>
T anon_double(T x) {
  return x + x;
}
}

// 1.8 WP verification targets (clean flat functions over monomorphized templates)
bool wp_buf_push(fixed_buffer<u32, 8> * b, u32 v) {
  return b->push(v);
}

u32 wp_sum_span_with_adder(const u32 * data, u64 len, u32 * acc_p) {
  span<const u32> xs = span<const u32>(data, len);
  Adder a(acc_p);
  for_each_fn(xs, a);
  return *acc_p;
}

// Helper taking fixed_buffer<Word, 8>* to verify alias equivalence (`Word` === `u32`)
u64 sum_word_buf(const fixed_buffer<Word, 8> * b) {
  u64 total = 0ULL;
  for (size_t i = 0ULL; i < b->size(); i++) {
    total += static_cast<u64>(b->get(i));
  }
  return total;
}

// 1.9 End-to-end driver exercising ALL core template features + C0Alloc 0-leak RAII
u64 run_core_templates(void * heap, u32 seed) {
  // A. fixed_buffer<u32, 8> via UniquePtr + out-of-line push + alias equiv + instOrigin deduction
  auto up = MakeUnique<fixed_buffer<u32, 8>>(heap);
  fixed_buffer<u32, 8>::init(up.get());
  up->push(seed + 1u);
  up->push(seed + 2u);
  up->push(seed + 3u);
  u64 aliasSum = sum_word_buf(up.get());

  auto memAcc = MakeUnique<u32>(heap, 0u);
  Adder a1(memAcc.get());
  up->for_each<Adder>(a1); // explicit member template arg
  up->for_each(a1);        // deduced member template arg (doubles *memAcc!)

  auto bufAcc = MakeUnique<u32>(heap, 0u);
  Adder a2(bufAcc.get());
  u64 deducedN = for_each_buf(*up, a2); // deduces T=u32, N=8 via instOrigin!

  // B. SmallBuf<u8> alias template + UniquePtr<fixed_buffer<u8, 32>>
  auto up8 = MakeUnique<fixed_buffer<u8, 32>>(heap);
  fixed_buffer<u8, 32>::init(up8.get());
  up8->push(static_cast<u8>(5u));
  up8->push(static_cast<u8>(7u));
  u64 smallCap = SmallBuf<u8>::CAP; // 16

  // C. Nested `>>` splitting: `Box<optional<u32>>`, `fixed_buffer<Box<u32>, 8>`
  auto upOptBox = MakeUnique<Box<optional<u32>>>(heap);
  Box<optional<u32>>::init(upOptBox.get(), optional<u32>::some(10u), 1u);
  auto upNoneBox = MakeUnique<Box<optional<u32>>>(heap);
  Box<optional<u32>>::init(upNoneBox.get(), optional<u32>::none(), 2u);
  auto upBoxBuf = MakeUnique<fixed_buffer<Box<u32>, 8>>(heap);
  fixed_buffer<Box<u32>, 8>::init(upBoxBuf.get());
  upBoxBuf->push(Box<u32>(20u, 1u));
  Box<u32> b0 = upBoxBuf->get(0ULL);
  u64 optSum = static_cast<u64>(upOptBox->val.value_or(0u)) +
    static_cast<u64>(upNoneBox->val.value_or(1u)) +
    static_cast<u64>(b0.val);

  // D. dyn_buffer<u32> (4-GPR .sroa stack-local RAII + move ctor + 0-leak teardown!)
  dyn_buffer<u32> db0(heap, 4ULL);
  db0.push(10u);
  db0.push(20u);
  db0.push(30u);
  dyn_buffer<u32> db(std::move(db0));
  auto stPtr = MakeUnique<Stats>(heap);
  Stats::init(stPtr.get());
  for_each_ref(db.as_span(), *stPtr); // deduces T=u32, F=Stats; mutates via Stats&!
  Stats stLocal;
  stLocal(10u);
  stLocal(20u); // mutating `operator()` directly on stack-local `.sroa` in registers!
  auto fnAcc = MakeUnique<u32>(heap, 0u);
  Adder a3(fnAcc.get());
  for_each_fn(db.as_span(), a3);  // deduces T=u32, F=Adder

  // E. swap_vals deduction, tri_sum<6> (`if constexpr`), util::clamp_lo, anon_double
  auto mx = MakeUnique<u32>(heap, 3u);
  auto my = MakeUnique<u32>(heap, 9u);
  swap_vals(*mx, *my); // *mx = 9, *my = 3
  u32 tri = tri_sum<6>(); // 21
  u32 cl = util::clamp_lo(*my, 5u); // 5
  u32 ad = anon_double(4u); // 8

  // F. DefaultLess temporary + CmpHolder callable field + alignof/sizeof + InplaceVector<T, N+1>
  CmpHolder<u32> ch;
  u64 cmpScore = (ch.lt(2u, 5u) ? 1ULL : 0ULL) + (DefaultLess<u32>()(9u, 2u) ? 10ULL : 0ULL);
  u64 scratchSz = sizeof(PaddedScratch<u64, 16>);
  u64 boxSz = sizeof(Box<u32>); // 8
  u64 ivSum = sum_inplace_plus_one<u32, 3>(10u); // 10+11+12+13 = 46
  u64 halfN = PaddedScratch<u64, 16>::HALF; // 8

  return aliasSum + static_cast<u64>(*memAcc) + static_cast<u64>(*bufAcc) + deducedN +
    smallCap + static_cast<u64>(up8->get(0ULL)) + static_cast<u64>(up8->get(1ULL)) +
    optSum + stPtr->sum + static_cast<u64>(stPtr->count) + static_cast<u64>(stPtr->maxv) +
    stLocal.sum + static_cast<u64>(*fnAcc) + static_cast<u64>(*mx) + static_cast<u64>(tri) +
    static_cast<u64>(cl) + static_cast<u64>(ad) + cmpScore +
    (scratchSz > 0ULL ? 1ULL : 0ULL) + boxSz + ivSum + halfN;
}
"

/-! ## 2. Fail-Closed Negative Diagnostic Tests (>= 32 tests) -/

section NegativeTemplateTests

-- 2.1 Non-trailing variadic type parameter pack in primary class template rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Args, typename Tail> struct Pack { u32 x; };
") "template parameter pack must be the last parameter"

-- 2.2 Default argument on variadic NTTP parameter pack rejected
#guard errHas (compileCpp0ToC0 "
template<size_t... Ns = 1> struct NPack { u32 x; };
") "cannot have a default argument"

-- 2.3 Template-template parameter rejected
#guard errHas (compileCpp0ToC0 "
template<template<typename> class C> struct Higher { u32 x; };
") "template-template parameters"

-- 2.4 C++20 `concept` rejected
#guard errHas (compileCpp0ToC0 "
concept Integral = true;
") "concept"

-- 2.5 C++20 `requires` rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> requires true T id(T x) { return x; }
") "requires"

-- 2.6 Class template recursion depth limit (> 64) rejected
#guard errHas (compileCpp0ToC0 "
template<size_t N>
struct Inf {
  Inf<N + 1> * next;
};
u32 f(Inf<0> * p) { return p != nullptr ? 1u : 0u; }
") "depth limit"

-- 2.7 Function template recursion depth limit (> 64, missing `if constexpr`) rejected
#guard errHas (compileCpp0ToC0 "
template<size_t N>
u32 inf_fn() {
  if (N == 0) { return 0u; }
  return 1u + inf_fn<N - 1>();
}
u32 f() { return inf_fn<3>(); }
") "depth limit"

-- 2.8 Modifying NTTP (`N = 5`) rejected
#guard errHas (compileCpp0ToC0 "
template<size_t N>
u64 bad() { N = 5ULL; return N; }
u64 f() { return bad<4>(); }
") "cannot modify non-type template parameter 'N'"

-- 2.9 Incrementing NTTP (`N++`) rejected
#guard errHas (compileCpp0ToC0 "
template<size_t N>
u64 bad() { N++; return N; }
u64 f() { return bad<4>(); }
") "cannot modify non-type template parameter 'N'"

-- 2.10 Taking address of NTTP (`&N`) rejected
#guard errHas (compileCpp0ToC0 "
template<size_t N>
const size_t * bad() { return &N; }
u32 f() { return bad<4>() != nullptr ? 1u : 0u; }
") "cannot take address of non-type template parameter 'N'"

-- 2.11 Mangling collision with user-defined identifier rejected
#guard errHas (compileCpp0ToC0 "
struct Box__t1_Tu32 { u32 a; };
template<typename T> struct Box { T v; };
u32 f(Box<u32> b) { return b.v; }
") "mangling collision"

-- 2.12 Too few template arguments rejected
#guard errHas (compileCpp0ToC0 "
template<typename T, size_t N> struct Buf { T d[N]; };
u32 f(Buf<u32> * b) { return b != nullptr ? 1u : 0u; }
") "too few template arguments"

-- 2.13 Too many template arguments rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> struct Box { T v; };
u32 f(Box<u32, u64> b) { return b.v; }
") "too many template arguments"

-- 2.14 Kind mismatch: expression where type expected
#guard errHas (compileCpp0ToC0 "
template<typename T> struct Box { T v; };
u32 f(Box<42> b) { return 0u; }
") "expects a type"

-- 2.15 Kind mismatch: type where NTTP expected
#guard errHas (compileCpp0ToC0 "
template<size_t N> struct Arr { u32 d[N]; };
u32 f(Arr<u32> * a) { return 0u; }
") "expects a value"

-- 2.16 Function template deduction failure (unbound return type param)
#guard errHas (compileCpp0ToC0 "
template<typename R, typename T> R conv(T x) { return static_cast<R>(x); }
u64 f(u32 x) { return conv(x); }
") "could not deduce template type parameter 'R'"

-- 2.17 Conflicting type parameter deduction (`T` bound to `u32` and `u64`)
#guard errHas (compileCpp0ToC0 "
template<typename T> T add2(T a, T b) { return a + b; }
u64 f(u32 a, u64 b) { return add2(a, b); }
") "conflicting deduction"

-- 2.18 Ambiguous overloaded function templates
#guard errHas (compileCpp0ToC0 "
template<typename T, typename U> u32 amb(T * a, U b) { return 1u; }
template<typename T, typename U> u32 amb(T a, U * b) { return 2u; }
u32 f(u32 * p, u32 * q) { return amb(p, q); }
") "ambiguous call to overloaded function template"

-- 2.19 Negative array dimension after substitution
#guard errHas (compileCpp0ToC0 "
template<int64_t N> struct BadArr { u32 d[N - 5]; };
u32 f(BadArr<2> * p) { return 0u; }
") "negative array dimension"

-- 2.20 Negative InplaceVector capacity after substitution
#guard errHas (compileCpp0ToC0 "
template<int64_t N>
u64 bad_iv() {
  InplaceVector<u32, N - 10> iv;
  return iv.size();
}
u64 f() { return bad_iv<2>(); }
") "negative InplaceVector capacity"

-- 2.21 Non-constant array dimension rejected
#guard errHas (compileCpp0ToC0 "
u32 f(size_t n) {
  u32 a[n];
  return a[0];
}
") "not a compile-time constant"

-- 2.22 Non-integral NTTP (`double`) rejected
#guard errHas (compileCpp0ToC0 "
template<double X> struct BadNttp { u32 v; };
u32 f(BadNttp<1> b) { return b.v; }
") "must have integral, bool, or enum type"

-- 2.23 Duplicate template parameter name rejected
#guard errHas (compileCpp0ToC0 "
template<typename T, typename T> struct Dup { T v; };
") "duplicate template parameter"

-- 2.24 Non-trailing default template argument on class template rejected
#guard errHas (compileCpp0ToC0 "
template<typename T = u32, typename U> struct BadDef { T a; U b; };
") "non-trailing default template argument"

-- 2.25 Class-body `static_assert` failure on bad instantiation
#guard errHas (compileCpp0ToC0 "
template<typename T, size_t N>
struct PosBuf {
  static_assert(N > 0, \"N must be positive\");
  T d[N];
};
u32 f(PosBuf<u32, 0> * p) { return 0u; }
") "static assertion failed"

-- 2.26 Free `operator()` rejected
#guard errHas (compileCpp0ToC0 "
struct S { u32 x; };
u32 operator()(S s) { return s.x; }
") "operator() must be declared as a non-static member function"

-- 2.27 Static member `operator()` rejected
#guard errHas (compileCpp0ToC0 "
struct S {
  static u32 operator()(u32 x) { return x; }
};
") "cannot be declared 'static'"

-- 2.28 Calling non-callable scalar variable rejected
#guard errHas (compileCpp0ToC0 "
u32 f(u32 x) { return x(1u); }
") "not callable"

-- 2.29 Calling non-const `operator()` on const functor rejected
#guard errHas (compileCpp0ToC0 "
struct MutF {
  u32 n;
  void operator()(u32 x) { n += x; }
};
void f(const MutF & g) { g(1u); }
") "cannot call non-const method"

-- 2.30 Partial specialization of function template rejected per ISO C++
#guard errHas (compileCpp0ToC0 "
template<typename T> u64 hash_val(T x) { return static_cast<u64>(x); }
template<typename T> u64 hash_val<T *>(T * p) { return 1ULL; }
") "partial specialization of function template"

-- 2.31 `alignof` on non-type expression rejected
#guard errHas (compileCpp0ToC0 "
u64 f() { return alignof(123); }
") "alignof"

-- 2.32 Incomplete forward-declared class template instantiation rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> struct Fwd;
u32 f(Fwd<u32> * p) { return p != nullptr ? 1u : 0u; }
") "incomplete forward-declared class template"

-- 2.33 Out-of-line template member parameter count mismatch rejected
#guard errHas (compileCpp0ToC0 "
template<typename T, size_t N> struct Buf { T d[N]; u32 len(); };
template<typename T> u32 Buf<T>::len() { return 0u; }
") "parameter count mismatch"

-- 2.34 Template inside `extern "C"` rejected
#guard errHas (compileCpp0ToC0 "
extern \"C\" {
  template<typename T> T id(T x) { return x; }
}
") "extern \"C\""

end NegativeTemplateTests

/-! ## 3. 3-Way Execution Parity: `FlatInterp`, `FastInterp` (Unfused/Fused) & `PrintC` C99 ASan -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allTmplFns : List Fn := c0AllocMod.fns ++ tmpl_core_mod_fns

private def tmplFullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allTmplFns.length [] allTmplFns
    externs := []
    exits := ["c0_abort"] }

#guard tmplFullMod.checkAcyclic == true
#guard tmplFullMod.externs.isEmpty
#guard tmplFullMod.exits == ["c0_abort"]
#guard (PrintC.ppTModule tmplFullMod).isOk
#guard (PrintC.ppTHeader tmplFullMod).isOk

/-- Pure Lean specification of `run_core_templates(heap, seed)`. -/
private def expectedRunCoreTemplates (seed : Nat) : BitVec 64 :=
  let aliasSum := (seed + 1) + (seed + 2) + (seed + 3)
  let memAcc := 2 * aliasSum
  let bufAcc := aliasSum
  let deducedN := 8
  let smallCap := 16
  let up8Sum := 5 + 7
  let optSum := 10 + 1 + 20
  let stSum := 10 + 20 + 30
  let stCount := 3
  let stMax := 30
  let stLocalSum := 30
  let fnAcc := 60
  let xSwapped := 9
  let tri := 21
  let cl := 5
  let ad := 8
  let cmpScore := 1
  let scratchOk := 1
  let boxSz := 8
  let ivSum := 10 + 11 + 12 + 13
  let halfN := 8
  BitVec.ofNat 64 (aliasSum + memAcc + bufAcc + deducedN + smallCap + up8Sum + optSum +
    stSum + stCount + stMax + stLocalSum + fnAcc + xSwapped + tri + cl + ad + cmpScore +
    scratchOk + boxSz + ivSum + halfN)

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatCall (mMod : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 600000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule mMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"{fn}: ub")
  | .outOfFuel => throw (IO.userError s!"{fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"{fn}: exit {f}")

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

-- 3.1 `FlatInterp` end-to-end execution + 0-leak `C0Heap` audit
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let m0 := zeroMemRegion 0#64 (poolCap + 256)
  let ((hAddr, ()), mh0) ← runFlatCall tmplFullMod "c0_heap_init"
    [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEq (hAddr != 0#64) true "c0_heap_init succeeded"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)

  let ((r1, ()), mh1) ← runFlatCall tmplFullMod "run_core_templates"
    [i64, i32] [i64] (hAddr, 10#32, ()) mh0
  assertEq r1 (expectedRunCoreTemplates 10) "FlatInterp run_core_templates(10)"
  assertEq (loadVal mh1 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 (seed=10)"
  assertEq (loadVal mh1 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 (seed=10)"
  assertEq (loadVal mh1 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored (seed=10)"

  let ((r2, ()), mh2) ← runFlatCall tmplFullMod "run_core_templates"
    [i64, i32] [i64] (hAddr, 42#32, ()) mh1
  assertEq r2 (expectedRunCoreTemplates 42) "FlatInterp run_core_templates(42)"
  assertEq (loadVal mh2 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 (seed=42)"
  assertEq (loadVal mh2 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 (seed=42)"
  assertEq (loadVal mh2 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored (seed=42)"

-- 3.2 Unfused & Fused `FastInterp` VM parity + 0-leak `C0Heap` check
private def leToU32 (m : Mem 64) (addr : Nat) : BitVec 32 :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def leToU64 (m : Mem 64) (addr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def runFastInterpTemplates (fused : Bool) : Option (Bool × BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile tmplFullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let poolCap : Nat := 65536
  let m0 : Mem 64 := (List.replicate (poolCap + 256) (0 : UInt8)).At 0#64
  let stInit := FastInterp.AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0
  let (hU64, m1) ← match FastInterp.AVM.run prog 500000 stInit with
    | .done [h] m' => some (h, m')
    | _ => none
  let hNat := hU64.toNat
  let free0 := leToU32 m1 (hNat + 76)
  let st1 := FastInterp.AVM.init prog "run_core_templates" [hU64, 10] m1
  let (r1, m2) ← match FastInterp.AVM.run prog 500000 st1 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let st2 := FastInterp.AVM.init prog "run_core_templates" [hU64, 42] m2
  let (r2, m3) ← match FastInterp.AVM.run prog 500000 st2 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let cleanHeap :=
    leToU64 m3 (hNat + 56) == 0#64 &&
    leToU64 m3 (hNat + 64) == 0#64 &&
    leToU32 m3 (hNat + 76) == free0
  some (cleanHeap, r1, r2)

#guard runFastInterpTemplates false ==
  some (true, expectedRunCoreTemplates 10, expectedRunCoreTemplates 42)

#guard runFastInterpTemplates true ==
  some (true, expectedRunCoreTemplates 10, expectedRunCoreTemplates 42)

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99AsanDriver (exp10 exp42 : Nat) : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdbool.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"tmpl_core_c0.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  static uint8_t pool[65536];\n" ++
  "  memset(pool, 0, sizeof(pool));\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)sizeof(pool));\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  s!"  uint64_t r10 = run_core_templates(h, 10u);\n" ++
  s!"  ASSERT(r10 == {exp10}ULL);\n" ++
  s!"  uint64_t r42 = run_core_templates(h, 42u);\n" ++
  s!"  ASSERT(r42 == {exp42}ULL);\n" ++
  "  uint64_t live_allocs = *(uint64_t *)(uintptr_t)(h + 56ULL);\n" ++
  "  uint64_t live_bytes = *(uint64_t *)(uintptr_t)(h + 64ULL);\n" ++
  "  ASSERT(live_allocs == 0ULL);\n" ++
  "  ASSERT(live_bytes == 0ULL);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_cpp0_tmpl_core_asan_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "tmpl_core_c0.h"
    let cPath := tmpDir / "tmpl_core_c0.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "test_bin"
    let hSrc ← expectOk (PrintC.ppTHeader tmplFullMod)
    let cSrc ← expectOk (PrintC.ppTModule tmplFullMod)
    IO.FS.writeFile hPath hSrc
    IO.FS.writeFile cPath cSrc
    IO.FS.writeFile dPath (c99AsanDriver
      (expectedRunCoreTemplates 10).toNat (expectedRunCoreTemplates 42).toNat)
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
       , cPath.toString, dPath.toString, "-o", binPath.toString ]
    let _ ← runCmdChecked binPath.toString #[]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 4. Formal `FrameCalc` WP Proofs (`<= std3`) -/

theorem tmpl_core_mod_all_wf : ∀ f ∈ tmpl_core_mod_fns, f.Wf :=
  tmpl_core_mod_fns_wf

private theorem fixed_buf_u32_8_bij (b : fixed_buffer__t2_Tu32_Vu64_8) :
    fixed_buffer__t2_Tu32_Vu64_8.fromBytes (fixed_buffer__t2_Tu32_Vu64_8.toBytes b) = b :=
  fixed_buffer__t2_Tu32_Vu64_8.fromBytes_toBytes b

private theorem box_u32_bij (b : Box__t1_Tu32) :
    Box__t1_Tu32.fromBytes (Box__t1_Tu32.toBytes b) = b :=
  Box__t1_Tu32.fromBytes_toBytes b

/-- Formal `FrameCalc` WP proof of monomorphized `fixed_buffer<u32, 8>::push` when full (`len ≥ 8`):
returns `false` and leaves the buffer memory completely unchanged! -/
theorem wp_buf_push_full (Γ : Env) (X : XPost) (pBuf : BitVec 64) (v : BitVec 32)
    (b : fixed_buffer__t2_Tu32_Vu64_8) (R : Mem 64 → Prop) (m : Mem 64)
    (hfull : 8 ≤ b.len.toNat)
    (hm : (Eq (b.At pBuf) ⋆ R) m) :
    Func.wp Γ wp_buf_push_body (pBuf, v, ()) m
      (fun r m' => r.1 = false ∧ (Eq (b.At pBuf) ⋆ R) m') X := by
  dsimp only [Func.wp, wp_buf_push_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try bv_omega
        refine ⟨rfl, ?_⟩
        framecalc

/-- Pure prefix sum specification over `List (BitVec 32)`. -/
def sumPrefix32 (xs : List (BitVec 32)) (k : Nat) : BitVec 32 :=
  (xs.take k).foldl (· + ·) 0#32

private theorem sumPrefix32_succ {xs : List (BitVec 32)} {k : Nat} (hk : k < xs.length) :
    sumPrefix32 xs (k + 1) = sumPrefix32 xs k + xs[k]'hk := by
  simp only [sumPrefix32, List.take_succ_eq_append_getElem hk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Formal `FrameCalc` + `fwhile` WP proof of monomorphized `for_each_fn` instantiated with
`Adder` functor (`wp_sum_span_with_adder`): proves `*acc_p' = *acc_p + sum(xs)` over
`array (t := i32) pData xs` (`<= std3`)! -/
theorem wp_sum_span_with_adder_wp (Γ : Env) (X : XPost) (pData len pAcc : BitVec 64)
    (initAcc : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : len.toNat = xs.length) (hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) pData xs ⋆ cell (t := i32) pAcc initAcc ⋆ R) m) :
    Func.wp Γ wp_sum_span_with_adder_body (pData, len, pAcc, ()) m
      (fun r m' =>
        let finalAcc := initAcc + sumPrefix32 xs xs.length
        r.1 = finalAcc ∧
        (array (t := i32) pData xs ⋆ cell (t := i32) pAcc finalAcc ⋆ R) m') X := by
  dsimp only [Func.wp, wp_sum_span_with_adder_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun st : BitVec 64 => (st, ()))
        (μ := fun st => len.toNat - st.toNat)
        (inv := fun st => st.toNat ≤ len.toNat)
        (mem := fun st => cell (t := i32) pAcc (initAcc + sumPrefix32 xs st.toNat))
        (R := array (t := i32) pData xs ⋆ R)
      · rename_i J hJ
        simp only [wp]
        apply hJ 0#64 m (Nat.zero_le _)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, sumPrefix32, List.take_zero, List.foldl_nil,
          BitVec.add_zero]
        framecalc
      · rename_i Jlp i ml hle hml hBack
        sym =>
          fsteps
          · tactic => c0_grind
          · tactic => c0_grind
          · tactic =>
              have hsucc := sumPrefix32_succ (xs := xs) (k := i.toNat) (by omega)
              have hi1 :
                  (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat = i.toNat + 1 := by
                c0_grind
              have hidx : (i * 4#64).toNat / 4 = i.toNat := by bv_omega
              rw [hi1, hsucc, ← BitVec.add_assoc]
              simp only [hidx] at *
              framecalc
          · tactic =>
              have heq : i.toNat = xs.length := by omega
              rw [heq]
              refine ⟨rfl, ?_⟩
              framecalc

#assert_std3 tmpl_core_mod_all_wf
#assert_std3 fixed_buf_u32_8_bij
#assert_std3 box_u32_bij
#assert_std3 wp_buf_push_full
#assert_std3 wp_sum_span_with_adder_wp

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``tmpl_core_mod_all_wf
    , ``fixed_buf_u32_8_bij
    , ``box_u32_bij
    , ``wp_buf_push_full
    , ``wp_sum_span_with_adder_wp
    ]

end

end LeanQbeTest.T.Cpp0TemplatesCoreTest
