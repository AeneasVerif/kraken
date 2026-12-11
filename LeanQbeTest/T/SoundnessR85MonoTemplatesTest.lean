/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Hourly Audit R85 C++0 `MonoTemplates` Soundness Regression Suite (`SoundnessR85MonoTemplatesTest`)

Comprehensive positive 3-way runtime parity (`FlatInterp`, unfused & fused `FastInterp`, and
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`), direct
unit `#guard`s, and fail-closed compile-time negative tests proving ALL 8 P0 + 3 P1 (+ P2-12)
Audit R85 `MonoTemplates`/`TemplateSubst`/`TemplateDeduce`/`TemplateMangle`/`ConstEval` findings
are closed:
1. `[P0-14]` Scoped `constEnv` & `toConstEvalScope`: zero cross-namespace constant/enum/alias/
   constexpr-fn/class-const pollution.
2. `[P0-15]` Class-scoped, nested (`remove_const<const u32>::type`, `Wrap<T>::inner::value_type`,
   concrete & inherited member aliases), and block-scoped `using` aliases in `normalizeQualType`
   and `if constexpr`.
3. `[P0-16]` Exact `sizeof` / `alignof` / `offsetof` inside templates for derived, tail-padded,
   `using Base::Base;` flattened, and polymorphic (`u32 __vtag`) classes.
4. `[P0-17]` `MangleRegistry.checkCollision` BEFORE cache/inProgress hits + injective mangling for
   `a::b` vs `a__b`, `T[]` vs `T[0]`, distinct `.anonAggregate`s, and member template collisions.
5. `[P0-18]` Typed `clsConstLocs`/`constLocs` (unsigned `(~Z) >> 1` direct & alias-typed, `u8`
   width wrap, no global `constTys` leakage onto locals, param/field shadowing).
6. `[P0-19]` Conversion-rank concrete-vs-template & template-vs-template overload selection,
   concrete-type mismatch rejection, `inferMiniExprTy` binary/ternary conversions,
   `.structBindDecl`/failed-`.autoDecl` shadowing, and out-of-band `.skolemVal` NTTP partial
   ordering (`bool`/`u8` ambiguity rejection).
7. `[P0-20]` Capture-avoiding `substClassDecl` (`baseClass`/`bases`/`inheritBaseCtors` + ctor
   base-init), `shadowedVals` local functor `T(x)` protection, nested `struct`/`enum` shadowing,
   semantic out-of-line partial-spec attachment with renamed params, and signature-aware
   out-of-line method merging.
8. `[P0-21]` Enum NTTP substitution preserving enum type, width (`sizeof`), and unsignedness
   (`(~M) >> 1`) for explicit, deduced, and scoped `enum class` NTTPs.
9. `[P1-6]` Full `monoNestedDecl` normalization (template base, alias-typed unsigned `constexpr`,
   ctors/methods/member templates/nested enums).
10. `[P1-7]` `attachLateMemberMethods` preserving overloaded lazy methods (`ov(u32)`, `ov(u64)`,
    `ov(u32) const`) and late nested-class member templates.
11. `[P1-8]` Out-of-line concrete class methods with `enclosingClass?`, fields, class constants,
    and class `using` aliases shadowing globals.
12. `[P2-12]` `if constexpr` inside lambdas, multi-return `.callStmt` function template calls,
    and top-level `.enumDecl` triggering monomorphization.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR85MonoTemplatesTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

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
    throwError "SoundnessR85MonoTemplatesTest leaked arch imports: {arch.toList}"

/-! ## 1. Direct Unit `#guard`s for `[P0-17]` Mangling Injectivity & `constQualEq` -/

#guard mangleCanonType (QualType.plain (.array (QualType.plain CppType.u8) none)) !=
       mangleCanonType (QualType.plain (.array (QualType.plain CppType.u8) (some 0)))
#guard mangleCanonType (QualType.plain (.structTag ["a", "b"] true)) !=
       mangleCanonType (QualType.plain (.structTag ["a__b"] false))
private def anonU32 : QualType :=
  QualType.plain (.anonAggregate false [{ name := some "a", ty := QualType.plain CppType.u32 }])
private def anonU64 : QualType :=
  QualType.plain (.anonAggregate false [{ name := some "b", ty := QualType.plain CppType.u64 }])

#guard mangleCanonType anonU32 != mangleCanonType anonU64
#guard mangleCanonType anonU32 != mangleCanonType (QualType.plain (.structTag ["anon"] false))
#guard constQualEq {} (QualType.plain (.structTag ["a", "b"] true))
                      (QualType.plain (.structTag ["a__b"] false)) == false
#guard mangleCanonArg (.valArg (QualType.plain (.enumTag ["a", "E"] true)) 1) !=
       mangleCanonArg (.valArg (QualType.plain (.enumTag ["a__E"] false)) 1)

/-! ## 2. Positive Runtime Regression Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) r85_monotmpl_mod "
// =========================================================================
// [P0-14] Scoped constEnv & toConstEvalScope (no cross-namespace pollution)
// =========================================================================
namespace alpha {
  constexpr size_t K = 4;
  enum E { EK = 3 };
  using W = u16;
  constexpr u32 calc(u32 x) { return x + 10u; }
  struct C { static constexpr size_t CK = 2; };
  template<typename T, size_t N = K>
  struct Buf {
    T data[N];
    static constexpr size_t LEN = N + EK + C::CK + calc(1u) + sizeof(W);
  };
}

namespace beta {
  constexpr size_t K = 32;
  enum E { EK = 99 };
  using W = u64;
  constexpr u32 calc(u32 x) { return x + 900u; }
  struct C { static constexpr size_t CK = 50; };
  template<typename T, size_t N = K>
  struct Buf {
    T data[N];
    static constexpr size_t LEN = N + EK + C::CK + calc(1u) + sizeof(W);
  };
}

namespace gamma {
  using alpha::K;
  template<typename T, size_t N = K>
  struct UseAlpha {
    T data[N];
  };
}

static_assert(sizeof(alpha::Buf<u8>) == 4, \"alpha::Buf<u8> must use alpha::K == 4\");
static_assert(alpha::Buf<u8>::LEN == 22, \"alpha::Buf<u8>::LEN must use alpha scope\");
static_assert(sizeof(beta::Buf<u8>) == 32, \"beta::Buf<u8> must use beta::K == 32\");
static_assert(beta::Buf<u8>::LEN == 1090, \"beta::Buf<u8>::LEN must use beta scope\");
static_assert(sizeof(gamma::UseAlpha<u8>) == 4, \"gamma::UseAlpha must see alpha::K\");

extern \"C\" u64 test_p0_14_ns_constenv(void) {
  return static_cast<u64>(alpha::Buf<u8>::LEN) +
         static_cast<u64>(beta::Buf<u8>::LEN) +
         static_cast<u64>(sizeof(alpha::Buf<u8>)) +
         static_cast<u64>(sizeof(beta::Buf<u8>)) +
         static_cast<u64>(sizeof(gamma::UseAlpha<u8>)); // 1152
}

// =========================================================================
// [P0-15] Class-scoped, nested & block-scoped `using` aliases
// =========================================================================
template<typename T> struct remove_const { using type = T; };
template<typename T> struct remove_const<const T> { using type = T; };

template<typename T> struct Tag { static constexpr u64 VAL = 1ULL; };
template<> struct Tag<u32> { static constexpr u64 VAL = 77ULL; };
template<> struct Tag<u64> { static constexpr u64 VAL = 88ULL; };

template<typename T> struct InnerBox { using value_type = T; T x; };
template<typename T> struct WrapBox { using inner = InnerBox<T>; };

struct ConcreteAlias { using value_type = u32; u32 a; };
struct DerivedAlias : public ConcreteAlias { u32 b; };

static_assert(std::is_same_v<typename remove_const<const u32>::type, u32>,
              \"remove_const<const u32>::type must equal u32\");
static_assert(Tag<typename remove_const<const u32>::type>::VAL == 77ULL,
              \"Tag<remove_const<const u32>::type> must pick Tag<u32>\");
static_assert(std::is_same_v<typename WrapBox<u32>::inner::value_type, u32>,
              \"nested alias chain WrapBox<u32>::inner::value_type must resolve\");
static_assert(std::is_same_v<DerivedAlias::value_type, u32>,
              \"inherited class alias DerivedAlias::value_type must resolve\");

extern \"C\" u64 test_p0_15_aliases(void) {
  u64 acc = 0ULL;
  if constexpr (std::is_same_v<typename remove_const<const u32>::type, u32>) {
    acc += 100ULL;
  }
  acc += Tag<typename remove_const<const u32>::type>::VAL;
  if constexpr (std::is_same_v<typename WrapBox<u32>::inner::value_type, u32>) {
    acc += 200ULL;
  }
  acc += Tag<typename WrapBox<u32>::inner::value_type>::VAL;
  if constexpr (std::is_same_v<DerivedAlias::value_type, u32>) {
    acc += 300ULL;
  }
  typename remove_const<const u32>::type v = 13u;
  acc += static_cast<u64>(v);
  using LocalT = u32;
  if constexpr (std::is_same_v<LocalT, u32>) {
    acc += 10ULL;
  }
  acc += Tag<LocalT>::VAL;
  {
    using LocalT = u64;
    if constexpr (std::is_same_v<LocalT, u64>) {
      acc += 20ULL;
    }
    acc += Tag<LocalT>::VAL;
  }
  if constexpr (std::is_same_v<LocalT, u32>) {
    acc += 30ULL;
  }
  return acc; // 992
}

// =========================================================================
// [P0-16] Exact sizeof / alignof / offsetof for derived & polymorphic classes
// =========================================================================
struct PolyBase {
  u64 a;
  inline PolyBase() : a(0ULL) {}
  virtual u32 tag(void) const { return 1u; }
};

struct PolyDerived : public PolyBase {
  u32 b;
  inline PolyDerived() : PolyBase(), b(0u) {}
  virtual u32 tag(void) const override { return 2u; }
};

struct EmptyPoly {
  virtual u32 f(void) const { return 3u; }
};

struct BasePad {
  u64 a;
  u8 b;
  inline BasePad() : a(0ULL), b(0) {}
};

struct DerPad : public BasePad {
  u8 c;
};

struct DerFlat : public BasePad {
  using BasePad::BasePad;
  u8 c;
};

template<typename T>
struct PolyTmpl {
  T x;
  virtual u64 eval(void) const { return 5ULL; }
};

template<typename T>
struct SizeBuf {
  static constexpr size_t SZ = sizeof(T);
  static constexpr size_t AL = alignof(T);
  u8 raw[sizeof(T)];
};

template<typename T>
struct OffsetOfA {
  static constexpr size_t OFF = offsetof(T, a);
};

template<typename T>
struct OffsetOfB {
  static constexpr size_t OFF = offsetof(T, b);
};

template<typename T>
static size_t check_if_ce_sz(void) {
  if constexpr (sizeof(T) == 24) {
    return 100ULL;
  } else {
    return 1ULL;
  }
}

static_assert(SizeBuf<PolyDerived>::SZ == 24, \"sizeof(PolyDerived) must be 24\");
static_assert(sizeof(SizeBuf<PolyDerived>) == 24, \"u8 raw[sizeof(PolyDerived)] must be 24B\");
static_assert(SizeBuf<PolyDerived>::AL == 8, \"alignof(PolyDerived) must be 8\");
static_assert(OffsetOfA<PolyDerived>::OFF == 8, \"offsetof(PolyDerived, a) must be 8\");
static_assert(OffsetOfB<PolyDerived>::OFF == 16, \"offsetof(PolyDerived, b) must be 16\");
static_assert(SizeBuf<EmptyPoly>::SZ == 4, \"sizeof(EmptyPoly) must be 4 (u32 __vtag)\");
static_assert(SizeBuf<DerPad>::SZ == 24, \"sizeof(DerPad) must be 24\");
static_assert(SizeBuf<DerFlat>::SZ == 16, \"sizeof(DerFlat) must be 16\");
static_assert(SizeBuf<PolyTmpl<u64>>::SZ == 16, \"sizeof(PolyTmpl<u64>) must be 16\");

extern \"C\" u64 test_p0_16_layout(void) {
  if (sizeof(PolyDerived) != SizeBuf<PolyDerived>::SZ) { return 0ULL; }
  if (sizeof(DerPad) != SizeBuf<DerPad>::SZ) { return 0ULL; }
  if (sizeof(DerFlat) != SizeBuf<DerFlat>::SZ) { return 0ULL; }
  return static_cast<u64>(SizeBuf<PolyDerived>::SZ) +
         static_cast<u64>(SizeBuf<PolyDerived>::AL) +
         static_cast<u64>(OffsetOfB<PolyDerived>::OFF) +
         static_cast<u64>(OffsetOfA<PolyDerived>::OFF) +
         static_cast<u64>(SizeBuf<EmptyPoly>::SZ) +
         static_cast<u64>(SizeBuf<DerPad>::SZ) +
         static_cast<u64>(SizeBuf<DerFlat>::SZ) +
         static_cast<u64>(SizeBuf<PolyTmpl<u64>>::SZ) +
         static_cast<u64>(check_if_ce_sz<PolyDerived>()); // 216
}

// =========================================================================
// [P0-17] Injective mangling: distinct anon structs vs `struct anon` + namespaced types
// =========================================================================
namespace m_a {
  struct b { u32 x; };
}
struct anon { u8 b; };

template<typename T>
struct MBox {
  T v;
  static constexpr size_t SZ = sizeof(T);
};

static_assert(!std::is_same_v<m_a::b, anon>, \"m_a::b and anon must be distinct types\");
static_assert(MBox<anon>::SZ == 1, \"MBox<anon> must hold 1B anon\");
static_assert(MBox<m_a::b>::SZ == 4, \"MBox<m_a::b> must hold 4B m_a::b\");

extern \"C\" u64 test_p0_17_mangle(void) {
  return static_cast<u64>(MBox<anon>::SZ) +
         static_cast<u64>(MBox<m_a::b>::SZ) +
         static_cast<u64>(sizeof(MBox<anon>)) +
         static_cast<u64>(sizeof(MBox<m_a::b>)); // 10
}

// =========================================================================
// [P0-18] Typed clsConstLocs & constLocs (unsigned, alias-typed, width wrap)
// =========================================================================
constexpr u32 g_shad = 0u;

template<typename T>
struct BitMask {
  using word_t = u32;
  static constexpr u32 Z = 0u;
  static constexpr u32 HALF = (~Z) >> 1;
  static constexpr word_t Z2 = 0u;
  static constexpr word_t HALF2 = (~Z2) >> 1;

  static inline u64 test_locals(void) {
    u64 r = 0ULL;
    if constexpr (HALF == 0x7FFFFFFFu) { r += 1ULL; }
    if constexpr (HALF2 == 0x7FFFFFFFu) { r += 2ULL; }
    const u8 wrap_x = 256;
    if constexpr (wrap_x == 0) { r += 10ULL; }
    const i32 g_shad = -1;
    if constexpr (g_shad < 0) { r += 20ULL; }
    const auto big_sum = 0xFFFFFFFFu + 2ULL;
    if constexpr (big_sum == 0x100000001ULL) { r += 30ULL; }
    return r;
  }
};

static_assert(BitMask<u8>::HALF == 0x7FFFFFFFu, \"(~Z) >> 1 must be unsigned 0x7FFFFFFFu\");
static_assert(BitMask<u8>::HALF2 == 0x7FFFFFFFu, \"alias-typed (~Z2) >> 1 must be 0x7FFFFFFFu\");

extern \"C\" u64 test_p0_18_typed_constlocs(void) {
  return BitMask<u8>::test_locals(); // 63
}

// =========================================================================
// [P0-19] Overload ranking, inferMiniExprTy, shadowing & bool NTTP skolem
// =========================================================================
static u64 ov_proc(u32 x) { return static_cast<u64>(x) + 100ULL; }
template<typename T>
static u64 ov_proc(T x) { return static_cast<u64>(x) + 5000ULL; }

struct OvObj {
  inline u64 proc(u32 x) const { return static_cast<u64>(x) + 10ULL; }
  template<typename T>
  inline u64 proc(T x) const { return static_cast<u64>(x) + 200ULL; }
};

template<typename T>
static u64 pick2(T * p, u32 tag) {
  (void)p; (void)tag;
  return 1ULL;
}
template<typename T>
static u64 pick2(T x, u64 tag) {
  (void)x;
  return tag == 0x100000001ULL ? 2ULL : 999ULL;
}

struct FooTag { u32 f; };
struct BarTag { u32 b; };

template<typename T>
static u64 pick_cls(T x, FooTag f) { (void)x; (void)f; return 11ULL; }
template<typename T>
static u64 pick_cls(T x, BarTag b) { (void)x; (void)b; return 22ULL; }

template<typename T>
static size_t deduced_sz(T x) {
  (void)x;
  return sizeof(T);
}

static (u32, u32) split_u32(u32 x) {
  return (x, x + 1u);
}

template<typename T, bool B> struct BoolSpec { static constexpr u64 V = 1ULL; };
template<typename T, bool B> struct BoolSpec<T *, B> { static constexpr u64 V = 20ULL; };
template<typename T> struct BoolSpec<T *, true> { static constexpr u64 V = 30ULL; };

template<bool B1, bool B2> struct BoolPair { static constexpr u64 V = 10ULL; };
template<bool B> struct BoolPair<B, B> { static constexpr u64 V = 40ULL; };

extern \"C\" u64 test_p0_19_deduce_overload(u32 * scratch) {
  u64 r = 0ULL;
  r += ov_proc(42u); // 142 (exact concrete)
  if (ov_proc(0x100000001ULL) == 0x100001389ULL) { r += 1000ULL; }
  OvObj obj;
  r += obj.proc(5u); // 15 (exact concrete method)
  if (obj.proc(0x100000001ULL) == 0x1000000C9ULL) { r += 2000ULL; }
  scratch[0] = 7u;
  r += pick2(scratch, 0x100000001ULL); // 2 (exact u64 wins over T*+narrowing u32)
  r += pick2(scratch, 5u);             // 1 (both exact, T* more specialized than T)
  BarTag bt;
  bt.b = 1u;
  r += pick_cls(3u, bt);           // 22 (concrete BarTag rejects FooTag)
  u32 a32 = 1u;
  u64 b64 = 2ULL;
  bool flg = true;
  r += static_cast<u64>(deduced_sz(a32 + b64));         // 8
  r += static_cast<u64>(deduced_sz(flg ? a32 : b64));   // 8
  u64 sx = 9ULL;
  (void)sx;
  {
    auto [sx, sy] = split_u32(10u);
    (void)sy;
    r += static_cast<u64>(deduced_sz(sx));              // 4 (shadows outer u64 sx)
  }
  r += BoolSpec<u32 *, true>::V;   // 30
  r += BoolSpec<u32 *, false>::V;  // 20
  r += BoolPair<true, true>::V;    // 40
  r += BoolPair<true, false>::V;   // 10
  return r; // 3302
}

// =========================================================================
// [P0-20] Base-class subst, local functor T(x) shadow, nested shadow & OOL
// =========================================================================
struct Base {
  u32 wrong;
  inline Base() : wrong(999u) {}
};

struct RealBase {
  u64 val;
  inline RealBase(u32 v) : val(static_cast<u64>(v) + 100ULL) {}
};

template<typename Base>
struct Wrapper : public Base {
  using Base::Base;
  inline Wrapper(u32 v) : Base(v) {}
};

struct AddTen {
  inline u32 operator()(u32 x) const { return x + 10u; }
};

template<typename T, typename F>
static u32 call_shadow_t(F T, u32 x) {
  return T(x);
}

template<typename T>
struct ShadNested {
  struct T { u32 k; };
  T inner;
  static constexpr size_t SZ = sizeof(T);
};

template<typename T>
struct OolBox {
  using value_type = T;
  T v;
  inline OolBox(T x) : v(x) {}
  void set(value_type x);
  void set(const value_type * p);
  u64 read(void) const;
  u64 read(void);
};

template<typename T>
void OolBox<T>::set(T x) {
  v = x;
}

template<typename T>
void OolBox<T>::set(const T * p) {
  v = *p;
}

template<typename T>
u64 OolBox<T>::read(void) const {
  return static_cast<u64>(v) + 2ULL;
}

template<typename T>
u64 OolBox<T>::read(void) {
  return static_cast<u64>(v) + 1ULL;
}

template<typename T>
struct OolBox<T *> {
  T * p;
  inline OolBox(T * q) : p(q) {}
  u64 read(void) const;
};

// Renamed template param `U` MUST attach to partial spec `OolBox<T *>`!
template<typename U>
u64 OolBox<U *>::read(void) const {
  return static_cast<u64>(*p) + 500ULL;
}

extern \"C\" u64 test_p0_20_subst_ool(u32 * scratch) {
  Wrapper<RealBase> w(23u);
  AddTen f;
  u32 fRes = call_shadow_t<u64>(f, 7u);
  OolBox<u32> ob(1u);
  ob.set(9u);
  u64 rMut = ob.read();
  u64 rConst = 0ULL;
  {
    const OolBox<u32> & cob = ob;
    rConst = cob.read();
  }
  scratch[0] = 8u;
  ob.set(scratch);
  OolBox<u32 *> pb(scratch);
  u64 rPtr = pb.read();
  return w.val + static_cast<u64>(fRes) + static_cast<u64>(ShadNested<u64>::SZ) +
         rMut + rConst + static_cast<u64>(ob.v) + rPtr; // 681
}

// =========================================================================
// [P0-21] Enum NTTP preserves type, width & unsignedness
// =========================================================================
enum Mask : u32 { MASK_Z = 0u };
enum Small : u8 { SM_A = 1 };
enum class Mode : u8 { Fast = 3, Slow = 4 };

template<Mask M>
struct MaskEval {
  static constexpr u32 CT = (~M) >> 1;
  static inline u32 rt(void) { return (~M) >> 1; }
};

template<Small S>
struct SmallEval {
  static constexpr size_t CT = sizeof(S);
  static inline size_t rt(void) { return sizeof(S); }
};

template<Mask M>
static u32 deduced_mask_rt(MaskEval<M> me) {
  (void)me;
  return (~M) >> 1;
}

template<Mode M>
static u64 mode_check(void) {
  if constexpr (sizeof(M) == 1 && M == Mode::Fast) {
    return 77ULL;
  } else {
    return 0ULL;
  }
}

static_assert(MaskEval<MASK_Z>::CT == 0x7FFFFFFFu, \"enum Mask : u32 (~M) >> 1 unsigned\");
static_assert(SmallEval<SM_A>::CT == 1, \"enum Small : u8 sizeof(S) == 1\");

extern \"C\" u64 test_p0_21_enum_nttp(void) {
  u64 r = 0ULL;
  if (MaskEval<MASK_Z>::CT == 0x7FFFFFFFu) { r += 10ULL; }
  if (MaskEval<MASK_Z>::rt() == 0x7FFFFFFFu) { r += 20ULL; }
  r += static_cast<u64>(SmallEval<SM_A>::CT);
  r += static_cast<u64>(SmallEval<SM_A>::rt());
  MaskEval<MASK_Z> me;
  if (deduced_mask_rt(me) == 0x7FFFFFFFu) { r += 30ULL; }
  r += mode_check<Mode::Fast>();
  return r; // 139
}

// =========================================================================
// [P1-6], [P1-7], [P1-8], [P2-12]
// =========================================================================
template<typename T>
struct NBase {
  T base_v;
  inline NBase(T x) : base_v(x) {}
};

template<typename T>
struct OuterTmpl {
  struct Inner : public NBase<T> {
    using word_t = u32;
    enum Kind : u8 { K1 = 5 };
    static constexpr word_t Z = 0u;
    static constexpr word_t H = (~Z) >> 1;
    T extra;
    inline Inner(T a, T b) : NBase<T>(a), extra(b) {}
    inline u64 sum(void) const {
      return static_cast<u64>(this->base_v) + static_cast<u64>(extra) +
             static_cast<u64>(Inner::Kind::K1);
    }
    template<typename F>
    inline u64 apply(F fn) const { return static_cast<u64>(fn(extra)); }
  };

  // [P1-7] Overloaded lazy methods differing in param type and constness
  inline u64 ov(u32 x) { return static_cast<u64>(x) + 10ULL; }
  inline u64 ov(u64 x) { return x + 20ULL; }
  inline u64 ov(u32 x) const { return static_cast<u64>(x) + 30ULL; }
};

// [P1-8] Global constants shadowed by concrete class field/const/alias in OOL method
constexpr u32 ool_fld = 1u;
constexpr u32 ool_k = 2u;

struct ConcreteHost {
  using Word = u64;
  u64 ool_fld;
  static constexpr u64 ool_k = 0x100000005ULL;
  inline ConcreteHost(u64 v) : ool_fld(v) {}
  u64 run_ool(void) const;
};

u64 ConcreteHost::run_ool(void) const {
  Word w = ool_fld;
  (void)w;
  return static_cast<u64>(deduced_sz(ool_fld)) +
         static_cast<u64>(deduced_sz(ool_k)) +
         static_cast<u64>(sizeof(Word)); // 8 + 8 + 8 = 24
}

// [P2-12] `if constexpr` inside a lambda body inside a function template
template<typename T>
static u64 lam_if_ce(T x) {
  auto f = [x]() -> u64 {
    if constexpr (sizeof(T) == 8) {
      return static_cast<u64>(x) + 40ULL;
    } else {
      return static_cast<u64>(x) + 1ULL;
    }
  };
  return f();
}

// [P2-12] Multi-return callStmt calling a function template
template<typename T>
static (T, T) dup_pair(T x) {
  return (x, x + 2u);
}

extern \"C\" u64 test_p1_678_and_p2_12(void) {
  OuterTmpl<u32>::Inner inn(40u, 30u);
  AddTen add10;
  u64 r16 = 0ULL;
  if (OuterTmpl<u32>::Inner::H == 0x7FFFFFFFu) {
    r16 = inn.sum() + inn.apply(add10) - 15ULL; // (40+30+5) + 40 - 15 = 100
  }
  OuterTmpl<u32> ot;
  u64 r17_mut = ot.ov(1u) + ot.ov(2ULL);
  const OuterTmpl<u32> & cot = ot;
  u64 r17 = r17_mut + cot.ov(3u) + inn.apply(add10) + 4ULL; // 11+22+33+40+4 = 110
  ConcreteHost ch(99ULL);
  u64 r18 = ch.run_ool(); // 24
  u64 r212_lam = lam_if_ce(10ULL); // 50
  (u32 p0, u32 p1) = dup_pair(7u);
  u64 r212_cs = static_cast<u64>(p0) + static_cast<u64>(p1); // 7 + 9 = 16
  return r16 + r17 + r18 + r212_lam + r212_cs; // 300
}
"

/-! ## 3. 3-Way Runtime Verification (`FlatInterp`, `FastInterp` Unfused/Fused, `PrintC` ASan) -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def r85Mod : LeanQbe.T.Module :=
  { fns := topoSortFns r85_monotmpl_mod_fns.length [] r85_monotmpl_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r85Mod.checkAcyclic == true
#guard (PrintC.ppTModule r85Mod).isOk
#guard (PrintC.ppTHeader r85Mod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatU64 (fn : Sym) (hasScratch : Bool := false) (fuel : Nat := 400000) :
    IO (BitVec 64) :=
  let m0 := zeroMemRegion 4096#64 64
  if hasScratch then
    match interpModule r85Mod fuel fn [i64] [i64] (4096#64, ()) m0 with
    | .ok (res, ()) _ => pure res
    | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")
  else
    match interpModule r85Mod fuel fn [] [i64] () m0 with
    | .ok (res, ()) _ => pure res
    | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def expectedResults : List (Sym × Bool × UInt64) := [
  ("test_p0_14_ns_constenv", false, 1152),
  ("test_p0_15_aliases", false, 992),
  ("test_p0_16_layout", false, 216),
  ("test_p0_17_mangle", false, 10),
  ("test_p0_18_typed_constlocs", false, 63),
  ("test_p0_19_deduce_overload", true, 3302),
  ("test_p0_20_subst_ool", true, 681),
  ("test_p0_21_enum_nttp", false, 139),
  ("test_p1_678_and_p2_12", false, 300)
]

-- 3.1 `FlatInterp` verification
#eval show IO Unit from do
  for (fn, hasSc, exp) in expectedResults do
    let got ← runFlatU64 fn hasSc
    assertEqIO got (BitVec.ofNat 64 exp.toNat) s!"FlatInterp {fn}"

-- 3.2 Unfused & Fused `FastInterp` verification
private def runFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt r85Mod fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp compile failed (fused={fused}): {repr e}")
  let m0 := zeroMemRegion 4096#64 64
  for (fn, hasSc, exp) in expectedResults do
    let args : List UInt64 := if hasSc then [4096] else []
    match FastInterp.AVM.run prog 400000 (FastInterp.AVM.init prog fn args m0) with
    | .done [r] _ => assertEqIO r exp s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")

#eval runFastSuite false
#eval runFastSuite true

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r85_mono.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint32_t scratch[4] = {0u, 0u, 0u, 0u};\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  ASSERT(test_p0_14_ns_constenv() == 1152ULL);\n" ++
  "  ASSERT(test_p0_15_aliases() == 992ULL);\n" ++
  "  ASSERT(test_p0_16_layout() == 216ULL);\n" ++
  "  ASSERT(test_p0_17_mangle() == 10ULL);\n" ++
  "  ASSERT(test_p0_18_typed_constlocs() == 63ULL);\n" ++
  "  ASSERT(test_p0_19_deduce_overload(sc) == 3302ULL);\n" ++
  "  ASSERT(test_p0_20_subst_ool(sc) == 681ULL);\n" ++
  "  ASSERT(test_p0_21_enum_nttp() == 139ULL);\n" ++
  "  ASSERT(test_p1_678_and_p2_12() == 300ULL);\n" ++
  "  printf(\"R85_MONOTEMPLATES_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule r85Mod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader r85Mod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r85_monotmpl_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "r85_mono.h"
    let cFile := dir / "r85_mono.c"
    let drvFile := dir / "driver.c"
    let binFile := dir / "r85_mono_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile c99AsanDriver
    let _ ← runCmdChecked "/usr/bin/gcc"
      #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
        cFile.toString, drvFile.toString, "-o", binFile.toString]
    let out ← runCmdChecked binFile.toString #[]
    if !strHas out "R85_MONOTEMPLATES_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan output: {out}")
  finally
    IO.FS.removeDirAll dir

/-! ## 4. Fail-Closed Negative & Bonus Positive Compile-Time Tests -/

section NegativeAndCompileTimeTests

-- [P2-12] Top-level enum using template/trait triggers monomorphization cleanly
#guard (compileCpp0ToC0 "
enum E : u8 { A = std::is_same_v<u32, u32> ? 7 : 0 };
extern \"C\" u32 f(void) { return static_cast<u32>(A); }
").isOk

-- [P0-14] Unqualified namespace constant MUST NOT leak into global scope!
#guard errHas (compileCpp0ToC0 "
namespace alpha { constexpr size_t SECRET_K = 4; }
namespace beta { constexpr size_t SECRET_K = 32; }
template<size_t N> struct S { u8 buf[N]; };
extern \"C\" u64 bad(void) { return sizeof(S<SECRET_K>); }
") "not a compile-time constant"

-- [P0-14] Unqualified constexpr function in namespace MUST NOT leak globally!
#guard errHas (compileCpp0ToC0 "
namespace alpha { constexpr u32 secret_fn(u32 x) { return x + 1u; } }
template<u32 N> struct S { static constexpr u32 V = N; };
extern \"C\" u32 bad(void) { return S<secret_fn(2u)>::V; }
") "non-constexpr"

-- [P0-14] Unscoped enum in namespace MUST NOT leak into global constEnv!
#guard errHas (compileCpp0ToC0 "
namespace alpha { enum E { HIDDEN_EV = 5 }; }
template<u32 N> struct S { static constexpr u32 V = N; };
extern \"C\" u32 bad(void) { return S<HIDDEN_EV>::V; }
") "not a compile-time constant"

-- [P0-17] Concrete class mangling collision `m_a::b` vs `m_a__b` fails closed!
#guard errHas (compileCpp0ToC0 "
namespace m_a { struct b { u32 x; }; }
struct m_a__b { u64 y; u64 z; };
template<typename T> struct Box { T v; };
extern \"C\" u64 bad(void) { return sizeof(Box<m_a::b>) + sizeof(Box<m_a__b>); }
") "mangling collision"

-- [P0-17] Mangling collision `a::b<u32>` vs `a__b<u32>` caught even on cache hit!
#guard errHas (compileCpp0ToC0 "
namespace a { template<typename T> struct b { T x; }; }
template<typename T> struct a__b { u64 y; u64 z; };
extern \"C\" u64 bad(void) {
  a::b<u32> v1;
  a__b<u32> v2;
  return sizeof(v1) + sizeof(v2);
}
") "mangling collision"

-- [P0-17] Function template mangling collision `a::f<u32>` vs `a__f<u32>` caught!
#guard errHas (compileCpp0ToC0 "
namespace a { template<typename T> u32 f(T x) { return static_cast<u32>(x); } }
template<typename T> u32 a__f(T x) { return static_cast<u32>(x) + 1u; }
extern \"C\" u32 bad(void) {
  return a::f<u32>(1u) + a__f<u32>(2u);
}
") "mangling collision"

-- [P0-17] Class template colliding with user-defined struct `Box__t1_Tu32` rejected!
#guard errHas (compileCpp0ToC0 "
struct Box__t1_Tu32 { u8 x; };
template<typename T> struct Box { T v; };
extern \"C\" u64 bad(void) { return sizeof(Box<u32>); }
") "mangling collision"

-- [P0-17] Member template colliding with user-defined method `act__t1_Tu32` rejected!
#guard errHas (compileCpp0ToC0 "
struct Host {
  inline u32 act__t1_Tu32(u32 x) const { return x; }
  template<typename T> inline u32 act(T x) const { return static_cast<u32>(x); }
};
extern \"C\" u32 bad(void) {
  Host h;
  return h.act<u32>(5u);
}
") "mangling collision"

-- [P0-18] Method parameter shadows class `static constexpr` in `if constexpr`!
#guard errHas (compileCpp0ToC0 "
template<typename T>
struct ShadowParam {
  static constexpr u32 Z = 0u;
  static inline u32 f(u32 Z) {
    if constexpr (Z == 0u) { return 1u; } else { return 2u; }
  }
};
extern \"C\" u32 bad(void) { return ShadowParam<u8>::f(5u); }
") "not a compile-time constant"

-- [P0-19] `bool` NTTP ambiguous partial specialization (`S<T, true>` vs `S<u32, B>`) REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T, bool B> struct BoolAmb { static constexpr u32 V = 0u; };
template<typename T> struct BoolAmb<T, true> { static constexpr u32 V = 1u; };
template<bool B> struct BoolAmb<u32, B> { static constexpr u32 V = 2u; };
extern \"C\" u32 bad(void) { return BoolAmb<u32, true>::V; }
") "ambiguous partial specialization"

-- [P0-19] `u8` NTTP ambiguous partial specialization (`S<T, 177>` vs `S<u32, N>`) REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T, u8 N> struct U8Amb { static constexpr u32 V = 0u; };
template<typename T> struct U8Amb<T, 177> { static constexpr u32 V = 1u; };
template<u8 N> struct U8Amb<u32, N> { static constexpr u32 V = 2u; };
extern \"C\" u32 bad(void) { return U8Amb<u32, 177>::V; }
") "ambiguous partial specialization"

-- [P0-19] Concrete parameter type mismatch in function template deduction REJECTED!
#guard errHas (compileCpp0ToC0 "
struct Alpha { u32 a; };
struct Beta { u32 b; };
template<typename T> u32 take_alpha(T x, Alpha a) { (void)x; return a.a; }
extern \"C\" u32 bad(void) {
  Beta b; b.b = 1u;
  return take_alpha(1u, b);
}
") "type mismatch"

-- [P0-19] Incomparable conversion ranks `(0, 2)` vs `(2, 0)` REJECTED as ambiguous!
#guard errHas (compileCpp0ToC0 "
template<typename T> u32 cross_ov(T x, u32 a, u64 b) { (void)x; return a + static_cast<u32>(b); }
template<typename T> u32 cross_ov(T x, u64 a, u32 b) { (void)x; return static_cast<u32>(a) + b; }
extern \"C\" u32 bad(void) {
  return cross_ov(1u, 2u, 3u);
}
") "ambiguous"

-- [P0-20] Inheriting from non-class template parameter `Wrapper<u32>` REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename Base> struct WrapBad : public Base { u32 x; };
extern \"C\" u64 bad(void) { return sizeof(WrapBad<u32>); }
") "cannot inherit from non-class"

-- [P0-20] Duplicate out-of-line definition of template class method REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T>
struct DupOol {
  T v;
  u32 get(void) const { return static_cast<u32>(v); }
};
template<typename T>
u32 DupOol<T>::get(void) const { return 99u; }
extern \"C\" u32 bad(void) {
  DupOol<u32> d; d.v = 1u;
  return d.get();
}
") "duplicate definition"

-- [P0-21] Enum NTTP width & signedness fail-closed check (proves NOT signed i32!)
#guard errHas (compileCpp0ToC0 "
enum Small : u8 { SM_A = 1 };
template<Small S> struct BadSz {
  static_assert(sizeof(S) == 4, \"must fail because sizeof(Small) is 1, not 4\");
};
extern \"C\" u64 bad(void) { return sizeof(BadSz<SM_A>); }
") "static assertion failed"

end NegativeAndCompileTimeTests

end LeanQbeTest.T.SoundnessR85MonoTemplatesTest
