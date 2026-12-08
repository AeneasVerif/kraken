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
# C++0 Specializations, Variadic Packs, Fold Expressions & Functor Stress Suite (`CPP-TMPL-2`)

M6 private-import leaf test verifying every feature of `CPP-TMPL-2` (`<= std3`):
1. Architecture-isolation guard (`0` X64/Arm64 imports).
2. Explicit & partial class/function template specialization with skolemized partial ordering
   (`Hash<T>` / `Hash<u64>` / `Hash<u32>` / `Hash<T*>` / `Hash<const T*>`, `Trait<Box<T*>>`,
   `Pair<T, T>`, `SpecBuf<T*, 0>` > `SpecBuf<T, 0>`, explicit `spec_hash_fn<u64>`/`<u32>`).
3. Lazy class-template method instantiation (`LazyBox<OpaqueKey>::get_tag()` succeeds without
   instantiating invalid `doubled()`), explicit instantiation (`template struct ExplicitBox<u32>;`),
   and intrinsic C++17 type traits (`std::is_same_v`, `cpp0::is_pointer_v`, `is_const_v`, etc.).
4. Variadic parameter packs (`typename... Ts`, `size_t... Ns`, `Ts... args`, `args...`,
   `sizeof...(Ts)`, `sizeof...(args)`), variadic partial specs (`TypeListSum<Head, Tail...>`
   + `<T>` + `<>`), recursive variadic functions, and all 4 C++17 fold expression forms
   (unary left/right, binary left/right, empty `&&`/`||`, and comma folds `(f(args), ...)`).
5. BoringSSL & higher-order functor composition stress test (`Compose<F, G>`, variadic `pipe_val`,
   `SpanView<const u8*>` / `SpanView<u8*>`, `C0Alloc`-backed `dyn_vec<T>` with 0-leak audit).
6. >= 24 fail-closed negative diagnostic tests (ambiguity, duplicates, pack/fold, lambda gate).
7. 3-way execution parity (`FlatInterp`, unfused & fused `FastInterp`, `PrintC` C99 ASan+UBSan)
   + formal `FrameCalc` WP proofs (`<= std3`) + `#assert_std3` + `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0TemplatesSpecPackTest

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
    throwError "Cpp0TemplatesSpecPackTest leaked arch imports: {arch.toList}"

/-! ## 1. Elaborated Spec/Pack/Fold/Functor Module (`tmpl_spec_pack_mod`) -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) tmpl_spec_pack_mod
    [SpecBuf__t2_Tu32_Vu64_8, Hash__t1_Tu64] "
extern \"C\" {
  u64 c0_calloc(void * h, u64 count, u64 elem_size);
  void c0_free(void * h, u64 p);
}

// 1.1 Explicit & partial class template specialization + skolemized partial ordering
template<typename T>
struct Hash {
  static constexpr u64 KIND = 1ULL;
  u64 seed;
  inline Hash(u64 s) : seed(s) {}
  inline u64 mix(T x) const { return seed ^ static_cast<u64>(x); }
};

template<>
struct Hash<u64> {
  static constexpr u64 KIND = 10ULL;
  u64 seed;
  inline Hash(u64 s) : seed(s) {}
  inline u64 mix(u64 x) const { return (seed ^ x) * 3ULL + 7ULL; }
};

template<>
struct Hash<u32> {
  static constexpr u64 KIND = 20ULL;
  u64 seed;
  inline Hash(u64 s) : seed(s) {}
  inline u64 mix(u32 x) const { return seed + static_cast<u64>(x) * 5ULL; }
};

template<typename T>
struct Hash<T *> {
  static constexpr u64 KIND = 30ULL;
  static inline u64 tag() { return 30ULL; }
};

template<typename T>
struct Hash<const T *> {
  static constexpr u64 KIND = 40ULL;
  static inline u64 tag() { return 40ULL; }
};

// Nested class-template partial specialization ranking: Trait<Box<T*>> > Trait<Box<T>> > Trait<T>
template<typename T>
struct Box {
  T val;
  inline Box(T v) : val(v) {}
};

template<typename T>
struct Trait {
  static constexpr u64 RANK = 1ULL;
};

template<typename T>
struct Trait<const T> {
  static constexpr u64 RANK = 2ULL;
};

template<typename T>
struct Trait<Box<T>> {
  static constexpr u64 RANK = 3ULL;
};

template<typename T>
struct Trait<Box<T *>> {
  static constexpr u64 RANK = 4ULL;
};

// Same-type partial specialization Pair<T, T> > Pair<T, U>
template<typename T, typename U>
struct PairKind {
  static constexpr u64 VAL = 1ULL;
};

template<typename T>
struct PairKind<T, T> {
  static constexpr u64 VAL = 2ULL;
};

// Partial ordering with NTTP + pointer: SpecBuf<T*, 0> > SpecBuf<T, 0> > SpecBuf<T, N>
template<typename T, size_t N>
struct SpecBuf {
  static constexpr u64 KIND = 1ULL;
  T data[N];
  size_t len;

  inline SpecBuf() : len(0ULL) {}
  inline bool push(T v) {
    if (len >= N) { return false; }
    data[len] = v;
    len += 1ULL;
    return true;
  }
  inline size_t size() const { return len; }
  inline T get(size_t i) const { return data[i]; }
};

template<typename T>
struct SpecBuf<T, 0> {
  static constexpr u64 KIND = 2ULL;
  u32 empty_tag;
  inline SpecBuf() : empty_tag(2u) {}
};

template<typename T>
struct SpecBuf<T *, 0> {
  static constexpr u64 KIND = 3ULL;
  u32 ptr_empty_tag;
  inline SpecBuf() : ptr_empty_tag(3u) {}
};

// Explicit function template specializations (both explicit `<u64>` and deduced `<u32>`)
template<typename T>
u64 spec_hash_fn(T x) {
  return static_cast<u64>(x) + 1ULL;
}

template<>
u64 spec_hash_fn<u64>(u64 x) {
  return x * 11ULL + 2ULL;
}

template<>
u64 spec_hash_fn(u32 x) {
  return static_cast<u64>(x) * 7ULL + 3ULL;
}

// 1.2 Lazy class-template method instantiation & explicit instantiation
struct OpaqueKey {
  u32 lo;
  u32 hi;
  inline OpaqueKey() : lo(0u), hi(0u) {}
  inline OpaqueKey(u32 a, u32 b) : lo(a), hi(b) {}
};

template<typename T>
struct LazyBox {
  T val;
  u32 tag;
  inline LazyBox(T v, u32 t) : tag(t) { val = v; }
  inline u32 get_tag() const { return tag; }
  // Invalid for OpaqueKey (no operator+): never instantiated unless called!
  inline T doubled() const { return val + val; }
};

template<typename T>
struct ExplicitBox {
  T v;
  inline ExplicitBox(T x) : v(x) {}
  inline T get() const { return v; }
  inline T twice() const { return v + v; }
};

template struct ExplicitBox<u32>;

// 1.3 Intrinsic C++17 type traits + if constexpr + alias equivalence
using Word32 = u32;

template<typename T>
u64 classify_type() {
  if constexpr (std::is_same_v<T, Word32>) {
    return 100ULL;
  } else if constexpr (std::is_same<T, u64>::value) {
    return 200ULL;
  } else if constexpr (cpp0::is_pointer_v<T>) {
    return 300ULL;
  } else if constexpr (std::is_const_v<T>) {
    return 400ULL;
  } else if constexpr (std::is_signed_v<T>) {
    return 500ULL;
  } else if constexpr (std::is_void_v<T>) {
    return 600ULL;
  } else if constexpr (std::is_integral_v<T> && std::is_unsigned_v<T>) {
    return 700ULL;
  } else {
    return 999ULL;
  }
}

// 1.4 Variadic parameter packs, sizeof...(Ts), & variadic partial specializations
template<typename... Ts>
struct TypePackStats {
  static constexpr size_t COUNT = sizeof...(Ts);
  static constexpr size_t TOTAL_BYTES = (0ULL + ... + sizeof(Ts));
  static constexpr bool ALL_UNSIGNED = (std::is_unsigned_v<Ts> && ...);
  static constexpr bool ANY_PTR = (std::is_pointer_v<Ts> || ...);
};

template<typename... Ts>
struct TypeListSum {
  static constexpr u64 VAL = 0ULL;
};

template<>
struct TypeListSum<> {
  static constexpr u64 VAL = 0ULL;
};

template<typename T>
struct TypeListSum<T> {
  static constexpr u64 VAL = sizeof(T) * 10ULL;
};

template<typename Head, typename... Tail>
struct TypeListSum<Head, Tail...> {
  static constexpr u64 VAL = sizeof(Head) + TypeListSum<Tail...>::VAL;
};

template<size_t... Ns>
struct PackMath {
  static constexpr size_t COUNT = sizeof...(Ns);
  static constexpr size_t SUM = (0ULL + ... + Ns);
  static constexpr size_t PROD = (1ULL * ... * Ns);
};

// Recursive variadic function template (sum_rec(T) > sum_rec(Head, Tail...))
template<typename T>
u64 sum_rec(T x) {
  return static_cast<u64>(x);
}

template<typename Head, typename... Tail>
u64 sum_rec(Head h, Tail... rest) {
  return static_cast<u64>(h) + sum_rec(rest...);
}

// 1.5 All 4 C++17 fold expression forms + empty-pack &&/|| + comma fold + transformed pack forward
template<typename... Ts>
i32 fold_sub_unary_left(Ts... args) {
  return (... - args);
}

template<typename... Ts>
i32 fold_sub_unary_right(Ts... args) {
  return (args - ...);
}

template<typename... Ts>
i32 fold_sub_binary_left(i32 init, Ts... args) {
  return (init - ... - args);
}

template<typename... Ts>
i32 fold_sub_binary_right(i32 init, Ts... args) {
  return (args - ... - init);
}

template<typename... Bs>
bool fold_all_true(Bs... bs) {
  return (bs && ...);
}

template<typename... Bs>
bool fold_any_true(Bs... bs) {
  return (bs || ...);
}

template<typename... Ts>
u64 fold_sum_u64(Ts... args) {
  return (0ULL + ... + static_cast<u64>(args));
}

template<typename... Ts>
u64 forward_inc_sum(Ts... args) {
  return static_cast<u64>(sizeof...(args)) + fold_sum_u64((args + 1u)...);
}

template<typename F, typename... Args>
void apply_all(F & f, Args... args) {
  (f(args), ...);
}

template<typename T, size_t N, typename... Args>
void push_all(SpecBuf<T, N> & buf, Args... args) {
  (buf.push(args), ...);
}

// 1.6 BoringSSL / Higher-Order Functor Composition Stress Test (ZERO Lambdas!)
struct AddConst {
  u32 k;
  inline AddConst() : k(0u) {}
  inline AddConst(u32 c) : k(c) {}
  inline u32 operator()(u32 x) const { return x + k; }
};

struct MulConst {
  u32 m;
  inline MulConst() : m(1u) {}
  inline MulConst(u32 c) : m(c) {}
  inline u32 operator()(u32 x) const { return x * m; }
};

struct XorMix {
  u32 mask;
  inline XorMix() : mask(0u) {}
  inline XorMix(u32 c) : mask(c) {}
  inline u32 operator()(u32 x) const { return x ^ mask; }
};

template<typename F, typename G>
struct Compose {
  F f;
  G g;
  u32 tag;
  inline Compose(F f0, G g0) : tag(1u) {
    f = f0;
    g = g0;
  }
  inline u32 operator()(u32 x) const { return g(f(x)); }
};

struct AccFunctor {
  u64 sum;
  u32 count;
  inline AccFunctor() : sum(0ULL), count(0u) {}
  inline void operator()(u32 x) {
    sum += static_cast<u64>(x);
    count += 1u;
  }
};

// Variadic higher-order functor pipeline: pipe_val(x, f1, f2, f3) == f3(f2(f1(x)))
template<typename T>
T pipe_val(T x) {
  return x;
}

template<typename T, typename F, typename... Fs>
T pipe_val(T x, F f, Fs... rest) {
  return pipe_val(f(x), rest...);
}

template<typename T, typename F>
u32 map_sum_span(span<const T> xs, const F & f) {
  u32 acc = 0u;
  for (size_t i = 0ULL; i < xs.size(); i++) {
    acc += f(xs[i]);
  }
  return acc;
}

template<typename T, typename F, typename G>
u32 map_compose_span(span<const T> xs, F f, G g) {
  u32 acc = 0u;
  for (size_t i = 0ULL; i < xs.size(); i++) {
    acc += g(f(xs[i]));
  }
  return acc;
}

// BoringSSL-style SpanView specialized for `const u8 *` vs `u8 *`
template<typename PtrT>
struct SpanChecksum {
  static constexpr u64 MODE = 0ULL;
  static inline u64 run(PtrT p, size_t n) { return static_cast<u64>(n); }
};

template<>
struct SpanChecksum<const u8 *> {
  static constexpr u64 MODE = 2ULL;
  static inline u64 run(const u8 * p, size_t n) {
    u64 acc = 0ULL;
    for (size_t i = 0ULL; i < n; i++) {
      acc = acc * 31ULL + static_cast<u64>(p[i]);
    }
    return acc;
  }
};

template<typename T>
class dyn_vec {
private:
  void * m_heap;
  T * m_data;
  size_t m_len;
  size_t m_cap;

public:
  inline dyn_vec(void * heap, size_t cap)
      : m_heap(heap), m_data(nullptr), m_len(0ULL), m_cap(0ULL) {
    if (cap > 0ULL) {
      T * p = reinterpret_cast<T *>(c0_calloc(heap, cap, sizeof(T)));
      if (p != nullptr) {
        m_data = p;
        m_cap = cap;
      }
    }
  }
  dyn_vec(const dyn_vec &) = delete;
  dyn_vec & operator=(const dyn_vec &) = delete;
  inline ~dyn_vec() {
    if (m_data != nullptr) {
      c0_free(m_heap, reinterpret_cast<u64>(m_data));
      m_data = nullptr;
    }
  }
  inline bool push(T v) {
    if (m_len >= m_cap) { return false; }
    m_data[m_len] = v;
    m_len += 1ULL;
    return true;
  }
  inline const T * data() const { return m_data; }
  inline size_t size() const { return m_len; }
  inline span<const T> as_span() const { return span<const T>(m_data, m_len); }
};

// 1.7 WP verification targets
template<typename... Ts>
u32 fold_weighted2(Ts... args) {
  return (0u + ... + (args * 2u));
}

u32 wp_fold_weighted4(u32 a, u32 b, u32 c, u32 d) {
  return fold_weighted2(a, b, c, d);
}

u32 wp_composed_span_sum(const u32 * data, u64 len, u32 k, u32 m) {
  span<const u32> xs = span<const u32>(data, len);
  AddConst f1(k);
  MulConst f2(m);
  return map_compose_span(xs, f1, f2);
}

// 1.8 End-to-end driver exercising ALL CPP-TMPL-2 features + C0Alloc 0-leak audit
u64 run_spec_pack_stress(void * heap, u32 seed) {
  // A. Explicit & partial class/fn specializations + ranking
  Hash<u64> h64(5ULL);
  Hash<u32> h32(5ULL);
  Hash<u8> h8(5ULL);
  u64 specScore =
    Hash<u8>::KIND + Hash<u64>::KIND + Hash<u32>::KIND +
    Hash<u32 *>::KIND + Hash<const u32 *>::KIND +
    h64.mix(10ULL) + h32.mix(4u) + h8.mix(static_cast<u8>(2u)) +
    Trait<u32>::RANK + Trait<const u32>::RANK +
    Trait<Box<u32>>::RANK + Trait<Box<u32 *>>::RANK +
    PairKind<u32, u64>::VAL + PairKind<u32, u32>::VAL +
    SpecBuf<u32, 8>::KIND + SpecBuf<u32, 0>::KIND + SpecBuf<u32 *, 0>::KIND +
    spec_hash_fn<u8>(static_cast<u8>(4u)) + spec_hash_fn(10ULL) + spec_hash_fn(6u);

  // B. Lazy method instantiation on non-addable OpaqueKey + ExplicitBox<u32>
  LazyBox<OpaqueKey> okBox(OpaqueKey(1u, 2u), 42u);
  LazyBox<u32> uBox(11u, 7u);
  ExplicitBox<u32> eBox(9u);
  u64 lazyScore = static_cast<u64>(okBox.get_tag()) +
    static_cast<u64>(uBox.doubled()) + static_cast<u64>(eBox.twice());

  // C. Intrinsic C++17 type traits
  u64 traitScore = classify_type<u32>() + classify_type<u64>() + classify_type<u32 *>() +
    classify_type<const i32>() + classify_type<i32>() + classify_type<void>() +
    classify_type<u8>();

  // D. Variadic class templates, sizeof...(Ts), TypeListSum, PackMath, recursive sum_rec
  u64 packScore =
    static_cast<u64>(TypePackStats<u8, u32, u64>::COUNT) +
    static_cast<u64>(TypePackStats<u8, u32, u64>::TOTAL_BYTES) +
    (TypePackStats<u8, u32, u64>::ALL_UNSIGNED ? 1ULL : 0ULL) +
    (TypePackStats<u8, u32 *>::ANY_PTR ? 1ULL : 0ULL) +
    (TypePackStats<>::ALL_UNSIGNED ? 1ULL : 0ULL) +
    (TypePackStats<>::ANY_PTR ? 100ULL : 0ULL) +
    TypeListSum<>::VAL + TypeListSum<u32>::VAL + TypeListSum<u8, u16, u32>::VAL +
    static_cast<u64>(PackMath<2, 3, 5>::COUNT) +
    static_cast<u64>(PackMath<2, 3, 5>::SUM) +
    static_cast<u64>(PackMath<2, 3, 5>::PROD) +
    sum_rec(10u, 20ULL, static_cast<u8>(5u));

  // E. All 4 C++17 fold expressions (left/right associativity) + empty &&/|| + comma fold
  i32 fl = fold_sub_unary_left(10, 3, 2);        // (10 - 3) - 2 = 5
  i32 fr = fold_sub_unary_right(10, 3, 2);       // 10 - (3 - 2) = 9
  i32 bl = fold_sub_binary_left(100, 10, 3, 2);  // ((100 - 10) - 3) - 2 = 85
  i32 br = fold_sub_binary_right(1, 10, 3, 2);   // 10 - (3 - (2 - 1)) = 8
  u64 emptyFolds = (fold_all_true() ? 1ULL : 0ULL) + (fold_any_true() ? 10ULL : 0ULL) +
    (fold_all_true(true, false) ? 100ULL : 0ULL) + (fold_any_true(false, true) ? 2ULL : 0ULL);
  u64 fwdScore = forward_inc_sum(seed, seed + 1u, seed + 2u);

  auto upBuf = MakeUnique<SpecBuf<u32, 8>>(heap);
  SpecBuf<u32, 8>::init(upBuf.get());
  push_all(*upBuf, 4u, 6u, 8u);
  auto accPtr = MakeUnique<AccFunctor>(heap);
  AccFunctor::init(accPtr.get());
  apply_all(*accPtr, upBuf->get(0ULL), upBuf->get(1ULL), upBuf->get(2ULL));
  apply_all(*accPtr); // empty comma fold -> no-op!
  u64 foldScore = static_cast<u64>(fl + fr + bl + br) + emptyFolds + fwdScore +
    accPtr->sum + static_cast<u64>(accPtr->count);

  // F. Higher-order functor composition + variadic pipeline + BoringSSL SpanChecksum + dyn_vec
  u32 piped = pipe_val(seed, AddConst(3u), MulConst(2u), XorMix(5u));
  dyn_vec<u32> dv(heap, 4ULL);
  dv.push(seed);
  dv.push(seed + 1u);
  dv.push(seed + 2u);
  u32 mappedSum = wp_composed_span_sum(dv.data(), dv.size(), 2u, 3u);
  auto upComp = MakeUnique<Compose<AddConst, MulConst>>(heap);
  Compose<AddConst, MulConst>::init(upComp.get(), AddConst(2u), MulConst(3u));
  u32 compSum = map_sum_span(dv.as_span(), *upComp);

  dyn_vec<u8> bytes(heap, 4ULL);
  bytes.push(static_cast<u8>(1u));
  bytes.push(static_cast<u8>(2u));
  bytes.push(static_cast<u8>(3u));
  u64 cksum = SpanChecksum<const u8 *>::run(bytes.data(), bytes.size());

  return specScore + lazyScore + traitScore + packScore + foldScore +
    static_cast<u64>(piped) + static_cast<u64>(mappedSum) +
    static_cast<u64>(compSum) + cksum;
}
"

/-! ## 2. Fail-Closed Negative Diagnostic Tests (>= 24 tests) -/

section NegativeSpecPackTests

-- 2.1 Ambiguous partial specialization: Pair<T*, U> vs Pair<T, U*> on Pair<u32*, u64*>
#guard errHas (compileCpp0ToC0 "
template<typename T, typename U> struct P { static constexpr u32 V = 0u; };
template<typename T, typename U> struct P<T *, U> { static constexpr u32 V = 1u; };
template<typename T, typename U> struct P<T, U *> { static constexpr u32 V = 2u; };
u32 f() { return P<u32 *, u64 *>::V; }
") "ambiguous partial specialization"

-- 2.2 Ambiguous partial specialization with NTTP: Buf<T*, N> vs Buf<T, 0> on Buf<u32*, 0>
#guard errHas (compileCpp0ToC0 "
template<typename T, size_t N> struct B { static constexpr u32 V = 0u; };
template<typename T, size_t N> struct B<T *, N> { static constexpr u32 V = 1u; };
template<typename T> struct B<T, 0> { static constexpr u32 V = 2u; };
u32 f() { return B<u32 *, 0>::V; }
") "ambiguous partial specialization"

-- 2.3 Duplicate explicit class template specialization rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> struct H { static constexpr u32 V = 0u; };
template<> struct H<u64> { static constexpr u32 V = 1u; };
template<> struct H<u64> { static constexpr u32 V = 2u; };
u32 f() { return H<u64>::V; }
") "duplicate explicit specialization"

-- 2.4 Duplicate explicit class specialization via type alias equivalence rejected
#guard errHas (compileCpp0ToC0 "
using U64Alias = u64;
template<typename T> struct H { static constexpr u32 V = 0u; };
template<> struct H<u64> { static constexpr u32 V = 1u; };
template<> struct H<U64Alias> { static constexpr u32 V = 2u; };
u32 f() { return H<u64>::V; }
") "duplicate explicit specialization"

-- 2.5 Duplicate explicit function template specialization rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> u64 h(T x) { return static_cast<u64>(x); }
template<> u64 h<u64>(u64 x) { return x + 1ULL; }
template<> u64 h<u64>(u64 x) { return x + 2ULL; }
u64 f() { return h(10ULL); }
") "duplicate explicit specialization"

-- 2.6 Partial specialization of function template rejected per ISO C++
#guard errHas (compileCpp0ToC0 "
template<typename T> u32 g(T x) { return 0u; }
template<typename T> u32 g<T *>(T * p) { return 1u; }
") "partial specialization of function template"

-- 2.7 Specialization of undeclared primary class template rejected
#guard errHas (compileCpp0ToC0 "
template<> struct Ghost<u32> { u32 x; };
") "undeclared class template"

-- 2.8 Explicit specialization of undeclared function template rejected
#guard errHas (compileCpp0ToC0 "
template<> u32 ghost_fn<u32>(u32 x) { return x; }
") "undeclared function template"

-- 2.9 Default template argument inside partial specialization rejected
#guard errHas (compileCpp0ToC0 "
template<typename T> struct S { u32 x; };
template<typename T = u32> struct S<T *> { u32 x; };
") "default template arguments are not allowed in partial specialization"

-- 2.10 Non-trailing template parameter pack in primary class template rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts, typename U> struct BadPack { u32 x; };
") "template parameter pack must be the last parameter"

-- 2.11 Multiple template parameter packs in same template rejected
#guard errHas (compileCpp0ToC0 "
template<typename... As, typename... Bs> struct TwoPacks { u32 x; };
") "at most one template parameter pack"

-- 2.12 Default argument on template type parameter pack rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts = u32> struct BadDefPack { u32 x; };
") "cannot have a default argument"

-- 2.13 Default argument on function parameter pack rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts> void bad_fn(Ts... args = 0) {}
") "function parameter pack cannot have a default argument"

-- 2.14 Unary `+` fold on empty pack rejected per ISO C++17
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 sum_empty(Ts... args) {
  return (args + ...);
}
u64 f() { return sum_empty(); }
") "cannot be applied to an empty parameter pack"

-- 2.15 Unary `*` fold on empty pack rejected per ISO C++17
#guard errHas (compileCpp0ToC0 "
template<size_t... Ns>
struct BadProd {
  static constexpr size_t V = (... * Ns);
};
size_t f() { return BadProd<>::V; }
") "cannot be applied to an empty parameter pack"

-- 2.16 Mismatched operators in binary fold expression rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 bad_bin_fold(Ts... args) {
  return (0ULL + ... * args);
}
") "must use the same operator"

-- 2.17 Binary fold expression with parameter packs on both sides rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 both_packs(Ts... args) {
  return (args + ... + args);
}
u64 f() { return both_packs(1ULL, 2ULL); }
") "cannot contain unexpanded parameter packs on both sides"

-- 2.18 Fold expression containing no parameter pack rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 no_pack_fold(Ts... args) {
  return (1ULL + ... + 2ULL);
}
u64 f() { return no_pack_fold(3ULL); }
") "does not contain an unexpanded parameter pack"

-- 2.19 Unexpanded function parameter pack variable rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 unexpanded_var(Ts... args) {
  return args;
}
u64 f() { return unexpanded_var(1ULL); }
") "unexpanded parameter pack"

-- 2.20 Unexpanded type parameter pack rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
struct BadField {
  Ts x;
};
u32 f(BadField<u32> * p) { return p != nullptr ? 1u : 0u; }
") "unexpanded type parameter pack"

-- 2.21 `sizeof...(x)` on non-pack rejected
#guard errHas (compileCpp0ToC0 "
template<typename T>
size_t bad_sz(T x) {
  return sizeof...(x);
}
size_t f() { return bad_sz(1u); }
") "is not a parameter pack"

-- 2.22 Pack expansion outside argument list rejected
#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u64 bad_exp(Ts... args) {
  u64 x = args...;
  return x;
}
") "expected"

-- 2.23 Calling an invalid lazy method on non-addable struct DOES fail closed
#guard errHas (compileCpp0ToC0 "
struct Opaque { u32 a; };
template<typename T>
struct Lazy {
  T v;
  inline Lazy(T x) : v(x) {}
  inline T doubled() const { return v + v; }
};
Opaque f(Opaque o) {
  Lazy<Opaque> b(o);
  return b.doubled();
}
") "operator"

-- 2.24 Explicit instantiation forces lazy methods and catches invalid bodies
#guard errHas (compileCpp0ToC0 "
struct Opaque { u32 a; };
template<typename T>
struct Lazy {
  T v;
  inline T doubled() const { return v + v; }
};
template struct Lazy<Opaque>;
") "operator"

-- 2.25 CPP-LAM-1 concrete lambdas succeed; generic `auto` / pack-capture lambdas remain gated
#guard (compileCpp0ToC0 "
u32 f() {
  auto g = [](u32 x) { return x + 1u; };
  return g(5u);
}
").isOk

#guard errHas (compileCpp0ToC0 "
template<typename... Ts>
u32 f(Ts... xs) {
  auto g = [xs...]() { return 0u; };
  return g();
}
") "variadic pack captures"

end NegativeSpecPackTests

/-! ## 3. 3-Way Execution Parity: `FlatInterp`, `FastInterp` (Unfused/Fused) & `PrintC` C99 ASan -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allSpecPackFns : List Fn := c0AllocMod.fns ++ tmpl_spec_pack_mod_fns

private def specPackFullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allSpecPackFns.length [] allSpecPackFns
    externs := []
    exits := ["c0_abort"] }

#guard specPackFullMod.checkAcyclic == true
#guard specPackFullMod.externs.isEmpty
#guard specPackFullMod.exits == ["c0_abort"]
#guard (PrintC.ppTModule specPackFullMod).isOk
#guard (PrintC.ppTHeader specPackFullMod).isOk

/-- Pure Lean specification of `run_spec_pack_stress(heap, seed)`. -/
private def expectedSpecPackStress (seed : Nat) : BitVec 64 :=
  -- A. specScore
  let h64Mix := ((5 ^^^ 10) * 3) + 7
  let h32Mix := 5 + 4 * 5
  let h8Mix := 5 ^^^ 2
  let specScore :=
    1 + 10 + 20 + 30 + 40 +
    h64Mix + h32Mix + h8Mix +
    1 + 2 + 3 + 4 +
    1 + 2 +
    1 + 2 + 3 +
    (4 + 1) + (10 * 11 + 2) + (6 * 7 + 3)
  -- B. lazyScore
  let lazyScore := 42 + 22 + 18
  -- C. traitScore
  let traitScore := 100 + 200 + 300 + 400 + 500 + 600 + 700
  -- D. packScore
  let packScore := 3 + (1 + 4 + 8) + 1 + 1 + 1 + 0 + 0 + (4 * 10) + (1 + 2 + 4 * 10) +
    3 + (2 + 3 + 5) + (2 * 3 * 5) + (10 + 20 + 5)
  -- E. foldScore
  let fwdScore := 3 + (seed + 1) + (seed + 2) + (seed + 3)
  let foldScore := (5 + 9 + 85 + 8) + (1 + 0 + 0 + 2) + fwdScore + (4 + 6 + 8) + 3
  -- F. functor pipeline + composed span + SpanChecksum
  let piped := (((seed + 3) * 2) ^^^ 5) % (2 ^ 32)
  let mappedSum := (((seed + 2) * 3) + ((seed + 3) * 3) + ((seed + 4) * 3)) % (2 ^ 32)
  let cksum := ((0 * 31 + 1) * 31 + 2) * 31 + 3
  BitVec.ofNat 64 (specScore + lazyScore + traitScore + packScore + foldScore +
    piped + mappedSum + mappedSum + cksum)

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
  let ((hAddr, ()), mh0) ← runFlatCall specPackFullMod "c0_heap_init"
    [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEq (hAddr != 0#64) true "c0_heap_init succeeded"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)

  let ((r1, ()), mh1) ← runFlatCall specPackFullMod "run_spec_pack_stress"
    [i64, i32] [i64] (hAddr, 7#32, ()) mh0
  assertEq r1 (expectedSpecPackStress 7) "FlatInterp run_spec_pack_stress(7)"
  assertEq (loadVal mh1 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 (seed=7)"
  assertEq (loadVal mh1 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 (seed=7)"
  assertEq (loadVal mh1 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored (seed=7)"

  let ((r2, ()), mh2) ← runFlatCall specPackFullMod "run_spec_pack_stress"
    [i64, i32] [i64] (hAddr, 25#32, ()) mh1
  assertEq r2 (expectedSpecPackStress 25) "FlatInterp run_spec_pack_stress(25)"
  assertEq (loadVal mh2 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 (seed=25)"
  assertEq (loadVal mh2 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 (seed=25)"
  assertEq (loadVal mh2 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored (seed=25)"

-- 3.2 Unfused & Fused `FastInterp` VM parity + 0-leak `C0Heap` check
private def leToU32 (m : Mem 64) (addr : Nat) : BitVec 32 :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def leToU64 (m : Mem 64) (addr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def runFastInterpSpecPack (fused : Bool) : Option (Bool × BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile specPackFullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let poolCap : Nat := 65536
  let m0 : Mem 64 := (List.replicate (poolCap + 256) (0 : UInt8)).At 0#64
  let stInit := FastInterp.AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0
  let (hU64, m1) ← match FastInterp.AVM.run prog 500000 stInit with
    | .done [h] m' => some (h, m')
    | _ => none
  let hNat := hU64.toNat
  let free0 := leToU32 m1 (hNat + 76)
  let st1 := FastInterp.AVM.init prog "run_spec_pack_stress" [hU64, 7] m1
  let (r1, m2) ← match FastInterp.AVM.run prog 500000 st1 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let st2 := FastInterp.AVM.init prog "run_spec_pack_stress" [hU64, 25] m2
  let (r2, m3) ← match FastInterp.AVM.run prog 500000 st2 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let cleanHeap :=
    leToU64 m3 (hNat + 56) == 0#64 &&
    leToU64 m3 (hNat + 64) == 0#64 &&
    leToU32 m3 (hNat + 76) == free0
  some (cleanHeap, r1, r2)

#guard runFastInterpSpecPack false ==
  some (true, expectedSpecPackStress 7, expectedSpecPackStress 25)

#guard runFastInterpSpecPack true ==
  some (true, expectedSpecPackStress 7, expectedSpecPackStress 25)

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

private def c99AsanDriver (exp7 exp25 : Nat) : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdbool.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"tmpl_spec_pack_c0.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  static uint8_t pool[65536];\n" ++
  "  memset(pool, 0, sizeof(pool));\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)sizeof(pool));\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  s!"  uint64_t r7 = run_spec_pack_stress(h, 7u);\n" ++
  s!"  ASSERT(r7 == {exp7}ULL);\n" ++
  s!"  uint64_t r25 = run_spec_pack_stress(h, 25u);\n" ++
  s!"  ASSERT(r25 == {exp25}ULL);\n" ++
  "  uint64_t live_allocs = *(uint64_t *)(uintptr_t)(h + 56ULL);\n" ++
  "  uint64_t live_bytes = *(uint64_t *)(uintptr_t)(h + 64ULL);\n" ++
  "  ASSERT(live_allocs == 0ULL);\n" ++
  "  ASSERT(live_bytes == 0ULL);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_cpp0_tmpl_spec_pack_asan_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "tmpl_spec_pack_c0.h"
    let cPath := tmpDir / "tmpl_spec_pack_c0.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "test_bin"
    let hSrc ← expectOk (PrintC.ppTHeader specPackFullMod)
    let cSrc ← expectOk (PrintC.ppTModule specPackFullMod)
    IO.FS.writeFile hPath hSrc
    IO.FS.writeFile cPath cSrc
    IO.FS.writeFile dPath (c99AsanDriver
      (expectedSpecPackStress 7).toNat (expectedSpecPackStress 25).toNat)
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
       , cPath.toString, dPath.toString, "-o", binPath.toString ]
    let _ ← runCmdChecked binPath.toString #[]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 4. Formal `FrameCalc` WP Proofs (`<= std3`) -/

theorem tmpl_spec_pack_mod_all_wf : ∀ f ∈ tmpl_spec_pack_mod_fns, f.Wf :=
  tmpl_spec_pack_mod_fns_wf

private theorem spec_buf_u32_8_bij (b : SpecBuf__t2_Tu32_Vu64_8) :
    SpecBuf__t2_Tu32_Vu64_8.fromBytes (SpecBuf__t2_Tu32_Vu64_8.toBytes b) = b :=
  SpecBuf__t2_Tu32_Vu64_8.fromBytes_toBytes b

private theorem hash_u64_spec_bij (h : Hash__t1_Tu64) :
    Hash__t1_Tu64.fromBytes (Hash__t1_Tu64.toBytes h) = h :=
  Hash__t1_Tu64.fromBytes_toBytes h

/-- Formal `FrameCalc` WP proof of C++17 variadic binary left-fold `wp_fold_weighted4(a, b, c, d)`
proving exact bitvector semantics `(((0 + a*2) + b*2) + c*2) + d*2` (`<= std3`)! -/
theorem wp_fold_weighted4_wp (Γ : Env) (X : XPost) (a b c d : BitVec 32) (m : Mem 64) :
    Func.wp Γ wp_fold_weighted4_body (a, b, c, d, ()) m
      (fun r m' =>
        r.1 = (((0#32 + a * 2#32) + b * 2#32) + c * 2#32) + d * 2#32 ∧ m' = m) X := by
  dsimp only [Func.wp, wp_fold_weighted4_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨by bv_omega, rfl⟩

/-- Pure prefix sum specification for `Compose<AddConst, MulConst>` over `List (BitVec 32)`. -/
def composedPrefixSum32 (xs : List (BitVec 32)) (k mMul : BitVec 32) (n : Nat) : BitVec 32 :=
  (xs.take n).foldl (fun acc x => acc + (x + k) * mMul) 0#32

private theorem composedPrefixSum32_succ {xs : List (BitVec 32)} {k mMul : BitVec 32} {n : Nat}
    (hn : n < xs.length) :
    composedPrefixSum32 xs k mMul (n + 1) =
      composedPrefixSum32 xs k mMul n + (xs[n]'hn + k) * mMul := by
  simp only [composedPrefixSum32, List.take_succ_eq_append_getElem hn, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Formal `FrameCalc` + `fwhile` WP proof of higher-order functor composition
`Compose`/`map_compose_span` (`AddConst`, `MulConst`) mapped over `span<const u32>`
(`wp_composed_span_sum`), proving exact sum `∑ (xs[i] + k) * m` with read-only array framing
(`<= std3`)! -/
theorem wp_composed_span_sum_wp (Γ : Env) (X : XPost) (pData len : BitVec 64)
    (k mMul : BitVec 32) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : len.toNat = xs.length) (hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) pData xs ⋆ R) m) :
    Func.wp Γ wp_composed_span_sum_body (pData, len, k, mMul, ()) m
      (fun r m' =>
        r.1 = composedPrefixSum32 xs k mMul xs.length ∧
        (array (t := i32) pData xs ⋆ R) m') X := by
  dsimp only [Func.wp, wp_composed_span_sum_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun st : BitVec 64 × BitVec 32 => (st.2, st.1, ()))
        (μ := fun st => len.toNat - st.1.toNat)
        (inv := fun st =>
          st.1.toNat ≤ len.toNat ∧ st.2 = composedPrefixSum32 xs k mMul st.1.toNat)
      · rename_i J hJ
        exact hJ (0#64, 0#32) ⟨Nat.zero_le _, rfl⟩
      · rename_i J st _ _ hacc
        sym =>
          fsteps
          · tactic =>
              fjump
              · c0_grind
              · have hsucc := composedPrefixSum32_succ (xs := xs) (k := k) (mMul := mMul)
                  (n := st.1.toNat) (by omega)
                have hidx : (st.1 * 4#64).toNat / 4 = st.1.toNat := by bv_omega
                c0_grind
          · tactic =>
              have heq : st.1.toNat = xs.length := by omega
              have hfin : st.2 = composedPrefixSum32 xs k mMul xs.length :=
                hacc.trans (congrArg (composedPrefixSum32 xs k mMul) heq)
              rw [hfin]
              refine ⟨rfl, ?_⟩
              framecalc

#assert_std3 tmpl_spec_pack_mod_all_wf
#assert_std3 spec_buf_u32_8_bij
#assert_std3 hash_u64_spec_bij
#assert_std3 wp_fold_weighted4_wp
#assert_std3 wp_composed_span_sum_wp

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``tmpl_spec_pack_mod_all_wf
    , ``spec_buf_u32_8_bij
    , ``hash_u64_spec_bij
    , ``wp_fold_weighted4_wp
    , ``wp_composed_span_sum_wp
    ]

end

end LeanQbeTest.T.Cpp0TemplatesSpecPackTest
