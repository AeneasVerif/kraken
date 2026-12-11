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
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R88 C++0 `MonoTemplates` / `ConstEval` Soundness Regression Suite

Comprehensive 3-way runtime parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, and
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`), direct
unit `#guard`s, `<= std3` theorems (`#assert_std3`), and fail-closed compile-time negative guards
closing ALL Audit R88 `MonoTemplates` / `ConstEval` findings:
* **P0-1..P0-11**: scoped class lookup before global fallback, `instFullPath` global qualification,
  `monoNestedDecl .enumDecl` delta folding, Phase-1/3 `.enumDecl` no-`0`-poisoning,
  `rankInstantiatedFnParams` returning `none` for uninferable args + `.fnPtr`/`function_ref`
  inference, `.arrayExpr`/`.inplaceVectorExpr` out-of-band skolem dimensions, `ConstEval` signed
  overflow / `INT_MIN / -1` / ternary static common type / `reinterpret_cast` rejection,
  `inferMiniExprTy .call` enclosing-class & namespace priority, Pareto frontier overload
  arbitration, `ConstEvalScope` `shadowedConsts`/`localTys` + deferred-const shadowing, and
  removal of `p.getLast?` layout fallback.
* **P1-1..P1-14** & **P2-2..P2-10**: strict pointee/span `const` & `isDirectTParam` subsumption,
  scoped `enum class` implicit-conversion rejection, nested `selfClass?` & early `subUsingsSelf`,
  `.callStmt` `fn` substitution, multi-seg tag substitution & field-shadowed `fieldDefaults`,
  nested class/enum `mangleReg.userNames` collision guards, `.fnPtr` top-level `const` mangling,
  post-spec cache/inProgress re-check & fresh `constEnv`, `if constexpr` inside lambdas passed to
  template calls, fresh `constEnv` & enum cast preservation in `mkTypedConstExprCore`, 2-pass
  class `consts` deferral, cross-namespace A/B partial ordering scopes, `fnNs?`/`isGlobal` in
  `toConstEvalScope`, `skolemPackBinds` pack-ID preservation, alpha-equivalent fn-template
  redecl merging, OOL `defUsings`, `(Derived*, Base*)` ternary, default-param `enclosingClass?`,
  sequential `substParamList` shadowing, `switchStmt` local popping & overloaded `constexpr` fns,
  and Phase-3 `constexprDecl` recording.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR88MonoTemplatesTest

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
    throwError "SoundnessR88MonoTemplatesTest leaked arch imports: {arch.toList}"

/-! ## 1. Direct Unit `#guard`s & `<= std3` Theorems -/

-- [P0-2] Root symbols carry `isGlobal = true`
#guard (instFullPath [] "S") == (["S"], true)
#guard (instFullPath ["ns"] "S") == (["ns", "S"], true)

-- [P0-5] `rankInstantiatedFnParams` returns `none` (ineligible) on `none` arg type
#guard (rankInstantiatedFnParams id (fun _ => none) (fun _ _ => false)
  [{ ty := QualType.plain CppType.i32 }] [none] [false]).isNone

-- [P0-6] Direct `.arrayExpr` skolem subsumption guards (`bool` & `u8` must NOT collapse!)
private def arrSpecTParams (nttpTy : CppType) (nm : String) : List TemplateParam :=
  [.typeParam "T" none, .nonTypeParam (QualType.plain nttpTy) nm none]
private def arrSpecN1 : List TemplateArg :=
  [.typeArg (QualType.plain (.arrayExpr (QualType.plain (.named ["T"] false)) (.var "N"))),
   .typeArg (QualType.plain (.array (QualType.plain (.named ["T"] false)) (some 1)))]
private def arrSpecMM : List TemplateArg :=
  [.typeArg (QualType.plain (.arrayExpr (QualType.plain (.named ["T"] false)) (.var "M"))),
   .typeArg (QualType.plain (.arrayExpr (QualType.plain (.named ["T"] false)) (.var "M")))]
private def arrSpecN194 : List TemplateArg :=
  [.typeArg (QualType.plain (.arrayExpr (QualType.plain (.named ["T"] false)) (.var "N"))),
   .typeArg (QualType.plain (.array (QualType.plain (.named ["T"] false)) (some 194)))]
#guard !isMoreSpecializedClassSpec {} {} {} (arrSpecTParams .bool "N") arrSpecN1
  {} (arrSpecTParams .bool "M") arrSpecMM
#guard !isMoreSpecializedClassSpec {} {} {} (arrSpecTParams .bool "M") arrSpecMM
  {} (arrSpecTParams .bool "N") arrSpecN1
#guard !isMoreSpecializedClassSpec {} {} {} (arrSpecTParams CppType.u8 "N") arrSpecN194
  {} (arrSpecTParams CppType.u8 "M") arrSpecMM
#guard !isMoreSpecializedClassSpec {} {} {} (arrSpecTParams CppType.u8 "M") arrSpecMM
  {} (arrSpecTParams CppType.u8 "N") arrSpecN194

-- [P0-7] Signed overflow & INT_MIN / -1 rejected in `C0.Syntax`
private def ciI32Min : ConstInt := constIntOfSignedBits true 32 (-(2 ^ 31 : Int))
private def ciI32Max : ConstInt := constIntOfSignedBits true 32 (2 ^ 31 - 1 : Int)
private def ciI32Neg1 : ConstInt := constIntOfSignedBits true 32 (-1)
private def ciI32One : ConstInt := constIntOfSignedBits true 32 1
#guard errHas (evalConstIntUnary .neg ciI32Min) "signed integer overflow"
#guard errHas (evalConstIntBinary .add ciI32Max ciI32One) "signed integer overflow"
#guard errHas (evalConstIntBinary .sub ciI32Min ciI32One) "signed integer overflow"
#guard errHas (evalConstIntBinary .mul ciI32Max (constIntOfSignedBits true 32 2))
  "signed integer overflow"
#guard errHas (evalConstIntBinary .div ciI32Min ciI32Neg1) "signed integer overflow"
#guard errHas (evalConstIntBinary .mod ciI32Min ciI32Neg1) "signed integer overflow"

-- [P0-9] Pareto frontier preserves incomparable ranks and drops dominated ranks
#guard paretoFrontierRanks [[2, 0], [0, 2], [2, 2], [1, 2]] == [[2, 0], [0, 2]]

-- [P0-11] `constQualTypeToC0TypeCore` never falls back to `p.getLast?`
private def rootOnlyLayoutEnv : LayoutEnv :=
  { structs := ({} : Std.HashMap String AggregateLayout).insert "S"
      { isUnion := false, size := 1, align := 1, fields := [] }
    unions := ({} : Std.HashMap String AggregateLayout).insert "U"
      { isUnion := true, size := 1, align := 1, fields := [] } }
#guard (constQualTypeToC0TypeCore rootOnlyLayoutEnv id (fun _ => none)
  (QualType.plain (.structTag ["ns", "S"] false))).toOption == some (.structRef "ns__S")
#guard (constQualTypeToC0TypeCore rootOnlyLayoutEnv id (fun _ => none)
  (QualType.plain (.unionTag ["ns", "U"] false))).toOption == some (.unionRef "ns__U")

-- [P1-7] `.fnPtr` mangling strips top-level `const` on params & return (matching `constQualEq`)
private def fpPlain : QualType :=
  QualType.plain (.fnPtr (QualType.plain CppType.i32) [QualType.plain CppType.i32])
private def fpConstParam : QualType :=
  QualType.plain (.fnPtr (QualType.mkConst CppType.i32) [QualType.mkConst CppType.i32])
private def fpConstPtr : QualType :=
  QualType.plain (.fnPtr (QualType.plain CppType.i32)
    [QualType.plain (.ptr (QualType.mkConst CppType.i32))])
private def fpMutPtr : QualType :=
  QualType.plain (.fnPtr (QualType.plain CppType.i32)
    [QualType.plain (.ptr (QualType.plain CppType.i32))])
#guard mangleCanonType fpPlain == mangleCanonType fpConstParam
#guard mangleCanonType fpConstPtr != mangleCanonType fpMutPtr

theorem checkConstIntRange_signed_ok_bounds {bits : Nat} {v : Int} {op : String} {c : ConstInt}
    (hbits : bits ≠ 0) (hok : checkConstIntRange true bits v op = .ok c) :
    -(Int.ofNat (2 ^ (bits - 1))) ≤ c.val ∧ c.val ≤ Int.ofNat (2 ^ (bits - 1)) - 1 := by
  unfold checkConstIntRange at hok
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq, hbits, ↓reduceIte] at hok
  split at hok
  · cases hok
  · rename_i hnot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hnot
    cases hok
    exact hnot

#assert_std3 checkConstIntRange_signed_ok_bounds

/-! ## 2. Positive 3-Way Runtime Parity Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) r88_monotmpl_mod "
// =========================================================================
// [P0-1] Scoped class lookup before global fallback + derived alias inherit
// =========================================================================
struct Base {
  u8 x;
};

namespace p1ns {
  struct Base {
    u64 a;
    u64 b;
    using value_type = u64;
    static constexpr u64 VAL = 77ULL;
    inline Base(u64 x, u64 y) : a(x), b(y) {}
    u64 sum(void) const;
  };

  u64 Base::sum(void) const {
    return a + b;
  }

  struct Derived : public Base {
    u64 c;
    using own_t = value_type;
    static constexpr size_t OWN_SZ = sizeof(own_t);
    inline Derived(u64 x, u64 y, u64 z) : Base(x, y), c(z) {}
  };
}

template<typename T>
struct SzBox {
  static constexpr size_t SZ = sizeof(T);
  u8 raw[sizeof(T)];
};

static_assert(SzBox<p1ns::Derived>::SZ == 24, \"P0-1: sizeof(p1ns::Derived) must be 24\");
static_assert(sizeof(SzBox<p1ns::Derived>) == 24, \"P0-1: SzBox<p1ns::Derived> must be 24B\");
static_assert(std::is_same_v<p1ns::Derived::own_t, u64>, \"R85 P0-15: derived alias inherit\");
static_assert(p1ns::Derived::OWN_SZ == 8, \"R85 P0-15: sizeof(own_t) == 8\");
static_assert(p1ns::Derived::VAL == 77ULL, \"P0-1: inherited p1ns::Base::VAL == 77\");

extern \"C\" u64 test_p0_1_scoped_class_lookup(void) {
  p1ns::Derived d(10ULL, 20ULL, 30ULL);
  if (sizeof(p1ns::Derived) != SzBox<p1ns::Derived>::SZ) { return 0ULL; }
  return static_cast<u64>(SzBox<p1ns::Derived>::SZ) + d.sum() + d.c +
         p1ns::Derived::VAL + static_cast<u64>(p1ns::Derived::OWN_SZ); // 169
}

// =========================================================================
// [P0-2] Root symbols carry global qualification inside namespaces
// =========================================================================
struct RootS { u8 x; };
enum class RootE : u8 { A = 3 };

namespace p2ns {
  struct RootS { u64 a; u64 b; };
  enum class RootE : u64 { A = 9 };

  template<typename T>
  struct Box {
    T v;
    static constexpr size_t SZ = sizeof(T);
    static inline size_t rt_sz(void) { return sizeof(T); }
  };

  template<::RootE E>
  struct EBox {
    static constexpr size_t SZ = sizeof(E);
    static inline size_t rt_sz(void) { return sizeof(E); }
  };
}

static_assert(p2ns::Box<::RootS>::SZ == 1, \"P0-2: p2ns::Box<::RootS>::SZ must be 1\");
static_assert(sizeof(p2ns::Box<::RootS>) == 1, \"P0-2: sizeof(p2ns::Box<::RootS>) must be 1\");
static_assert(p2ns::Box<p2ns::RootS>::SZ == 16, \"P0-2: p2ns::Box<p2ns::RootS>::SZ must be 16\");
static_assert(sizeof(p2ns::Box<p2ns::RootS>) == 16, \"P0-2: sizeof(p2ns::Box<p2ns::RootS>) == 16\");
static_assert(p2ns::EBox<::RootE::A>::SZ == 1, \"P0-2: p2ns::EBox<::RootE::A>::SZ must be 1\");

extern \"C\" u64 test_p0_2_root_global_qual(void) {
  return static_cast<u64>(p2ns::Box<::RootS>::SZ) +
         static_cast<u64>(p2ns::Box<::RootS>::rt_sz()) +
         static_cast<u64>(sizeof(p2ns::Box<::RootS>)) +
         static_cast<u64>(p2ns::Box<p2ns::RootS>::SZ) +
         static_cast<u64>(p2ns::Box<p2ns::RootS>::rt_sz()) +
         static_cast<u64>(p2ns::EBox<::RootE::A>::SZ) +
         static_cast<u64>(p2ns::EBox<::RootE::A>::rt_sz()); // 37
}

// =========================================================================
// [P0-3] monoNestedDecl (.enumDecl) delta fold preserves instantiated consts
// =========================================================================
template<typename T>
struct EnumHelper {
  static constexpr u32 VAL = 40u;
  static constexpr u32 OTHER = 99u;
};

template<typename T>
struct EnumHolder {
  enum Kind : u32 {
    K_A = EnumHelper<T>::VAL,
    K_B
  };
  static constexpr u32 SUM = K_A + K_B + EnumHelper<T>::OTHER;
};

static_assert(EnumHolder<u32>::SUM == 180u,
              \"P0-3: EnumHelper<u32>::OTHER must survive enum fold\");

extern \"C\" u64 test_p0_3_nested_enum_delta(void) {
  return static_cast<u64>(EnumHolder<u32>::SUM); // 180
}

// =========================================================================
// [P0-4] & [P2-9] Top-level enum & constexpr depending on templates
// =========================================================================
template<typename T>
struct Val42 {
  static constexpr u32 V = 42u;
};

enum TopE : u32 {
  TE_A = Val42<u32>::V,
  TE_B
};

constexpr u32 TOP_C = Val42<u32>::V + 8u;

template<u32 N>
struct CheckN {
  static constexpr u32 OUT = N;
  u8 buf[N];
};

static_assert(CheckN<TE_A>::OUT == 42u, \"P0-4: TE_A must be 42, not poisoned 0\");
static_assert(CheckN<TE_B>::OUT == 43u, \"P0-4: TE_B must be 43, not poisoned 1\");
static_assert(sizeof(CheckN<TE_B>) == 43, \"P0-4: u8 buf[CheckN<TE_B>::OUT] == 43\");
static_assert(CheckN<TOP_C>::OUT == 50u, \"P2-9: TOP_C must be 50\");
static_assert(sizeof(CheckN<TOP_C>) == 50, \"P2-9: sizeof(CheckN<TOP_C>) == 50\");

extern \"C\" u64 test_p0_4_and_p2_9_top_enum_constexpr(void) {
  return static_cast<u64>(CheckN<TE_A>::OUT) +
         static_cast<u64>(CheckN<TE_B>::OUT) +
         static_cast<u64>(sizeof(CheckN<TE_B>)) +
         static_cast<u64>(CheckN<TOP_C>::OUT) +
         static_cast<u64>(sizeof(CheckN<TOP_C>)); // 228
}

// =========================================================================
// [P0-5] & [P0-9] Lambda/fnPtr/function_ref inference + Pareto positive
// =========================================================================
static i32 apply_fn(i32 x) { return x + 1000; }

template<typename F>
static i32 apply_fn(F f) { return f(10); }

struct Applier {
  inline i32 run(i32 x) const { return x + 2000; }
  template<typename F>
  inline i32 run(F f) const { return f(20); }
};

static i32 inc_five(i32 x) { return x + 5; }

static inline u64 pick_fp(f64 x) { (void)x; return 999ULL; }

template<typename T>
static u64 pick_fp(T x) { return static_cast<u64>(x) + 100ULL; }

static u64 par_ok(const void * p, u32 tag) { (void)p; (void)tag; return 1000ULL; }
static u64 par_ok(u32 * p, u64 tag) { (void)p; (void)tag; return 2000ULL; }
template<typename T>
static u64 par_ok(T * p, u32 tag) { return static_cast<u64>(*p) + static_cast<u64>(tag); }

extern \"C\" u64 test_p0_5_and_p0_9_lambda_fnptr_pareto(u32 * scratch) {
  i32 r1 = apply_fn([](i32 x) -> i32 { return x + 5; }); // 15
  Applier ap;
  i32 r2 = ap.run([](i32 x) -> i32 { return x + 7; }); // 27
  i32 (*fp)(i32) = inc_five;
  u64 r3 = pick_fp(fp(8)); // 113
  cpp0::function_ref<i32(i32)> fref(inc_five);
  u64 r4 = pick_fp(fref(9)); // 114
  scratch[0] = 30u;
  u64 r5 = par_ok(scratch, 4u); // 34 (template [0, 0] beats both [2, 0] and [0, 2])
  return static_cast<u64>(r1) + static_cast<u64>(r2) + r3 + r4 + r5; // 303
}

// =========================================================================
// [P1-14] Pack skolem positive partial specialization ordering
// =========================================================================
template<size_t... Ns>
struct VPack {
  static constexpr size_t CNT = sizeof...(Ns);
};

template<typename A, typename B>
struct PackPair {
  static constexpr u64 V = 1ULL;
};

template<size_t... Ns>
struct PackPair<VPack<Ns...>, VPack<Ns...>> {
  static constexpr u64 V = 50ULL;
};

template<size_t... Ns>
struct PackPair<VPack<Ns...>, VPack<1, 2>> {
  static constexpr u64 V = 60ULL;
};

extern \"C\" u64 test_p1_14_pack_skolem_positive(void) {
  return PackPair<VPack<3, 4>, VPack<3, 4>>::V +
         PackPair<VPack<3, 4>, VPack<1, 2>>::V +
         PackPair<VPack<3, 4>, VPack<5, 6>>::V; // 111
}

// =========================================================================
// [P0-7] & [P2-8] Ternary static common type, switch local pop, constexpr ov
// =========================================================================
static_assert(!((true ? -1 : (1ULL / 0ULL)) < 0),
              \"P0-7: untaken 1ULL/0ULL still promotes ternary to u64\");
static_assert(((false ? (1ULL / 0ULL) : -1) > 0),
              \"P0-7: untaken 1ULL/0ULL on taken-false branch still promotes to u64\");
static_assert((0u - 1u) == 0xFFFFFFFFu, \"P0-7: unsigned wraparound remains well-defined\");

constexpr u32 ce_switch(u32 k) {
  u32 r = 10u;
  switch (k) {
    case 1u:
      u32 r = 99u;
      r = r + 1u;
      break;
    case 2u:
      r = 20u;
      break;
    default:
      break;
  }
  return r;
}

constexpr u32 ce_ov(u32 x) { return x + 10u; }
constexpr u64 ce_ov(u64 x) { return x + 200ULL; }

template<typename T>
struct CeP28Check {
  static constexpr u32 SW1 = ce_switch(1u);
  static constexpr u32 SW2 = ce_switch(2u);
  static constexpr u32 OV32 = ce_ov(5u);
  static constexpr u64 OV64 = ce_ov(5ULL);
};

static_assert(CeP28Check<u32>::SW1 == 10u, \"P2-8: switch arm local must not clobber outer local\");
static_assert(CeP28Check<u32>::SW2 == 20u, \"P2-8: switch arm assignment to outer local persists\");
static_assert(CeP28Check<u32>::OV32 == 15u, \"P2-8: constexpr overload u32\");
static_assert(CeP28Check<u32>::OV64 == 205ULL, \"P2-8: constexpr overload u64\");

extern \"C\" u64 test_p0_7_and_p2_8_consteval(void) {
  return static_cast<u64>(CeP28Check<u32>::SW1) + static_cast<u64>(CeP28Check<u32>::SW2) +
         static_cast<u64>(CeP28Check<u32>::OV32) + CeP28Check<u32>::OV64; // 250
}

// =========================================================================
// [P0-8] inferMiniExprTy (.call) checks enclosing class & namespace first
// =========================================================================
static u32 p8_get(void) { return 7u; }

namespace p8ns {
  static u64 p8_get(void) { return 0x100000005ULL; }
  template<typename T>
  static u64 id_p8(T x) { return static_cast<u64>(x); }
  static u64 run(void) { return id_p8(p8_get()); }
}

struct P8Host {
  inline u64 p8_get(void) const { return 0x200000003ULL; }
  inline u64 run(void) const { return p8ns::id_p8(p8_get()); }
};

extern \"C\" u64 test_p0_8_infer_call_scope(void) {
  u64 r = 0ULL;
  if (p8ns::run() == 0x100000005ULL) { r += 100ULL; }
  P8Host h;
  if (h.run() == 0x200000003ULL) { r += 200ULL; }
  (void)p8_get();
  return r; // 300
}

// =========================================================================
// [P0-10], [P1-11], [P2-7] Shadowed global consts, sizeof(param), deferral
// =========================================================================
constexpr u8 Z_SHAD = 0;
constexpr size_t A_DEF = 999;

template<typename T>
static size_t shad_param_sz(u64 Z_SHAD) {
  (void)Z_SHAD;
  if constexpr (sizeof(Z_SHAD) == 8) {
    return 10ULL;
  } else {
    return 1ULL;
  }
}

template<typename T>
struct DeferTmpl {
  static constexpr size_t A_DEF = sizeof(Inner);
  static constexpr size_t B_DEF = A_DEF + 5;
  struct Inner {
    u64 x;
    u64 y;
  };
};

template<typename T>
struct NestedDefer {
  struct Mid {
    static constexpr size_t A_DEF = sizeof(Deep);
    static constexpr size_t B_DEF = A_DEF + 3;
    struct Deep {
      u64 a;
      u64 b;
      u64 c;
    };
  };
};

struct ConcreteDefer {
  static constexpr size_t A_DEF = sizeof(Sub);
  static constexpr size_t B_DEF = A_DEF + 1;
  struct Sub {
    u64 a;
    u32 b;
  };
};

static_assert(DeferTmpl<u32>::A_DEF == 16 && DeferTmpl<u32>::B_DEF == 21,
              \"P0-10: deferred class const must not leak global A_DEF\");
static_assert(NestedDefer<u32>::Mid::A_DEF == 24 && NestedDefer<u32>::Mid::B_DEF == 27,
              \"P1-11: nested class const deferral before nestedDecls\");
static_assert(ConcreteDefer::A_DEF == 16 && ConcreteDefer::B_DEF == 17,
              \"P1-11: concrete root class const deferral before nestedDecls\");

extern \"C\" u64 test_p0_10_p1_11_shadow_defer(void) {
  return static_cast<u64>(shad_param_sz<u32>(0ULL)) +
         static_cast<u64>(DeferTmpl<u32>::A_DEF) +
         static_cast<u64>(DeferTmpl<u32>::B_DEF) +
         static_cast<u64>(NestedDefer<u32>::Mid::A_DEF) +
         static_cast<u64>(NestedDefer<u32>::Mid::B_DEF) +
         static_cast<u64>(ConcreteDefer::A_DEF) +
         static_cast<u64>(ConcreteDefer::B_DEF); // 131
}

// =========================================================================
// [P1-3..5,7..10,12..13] & [P2-2,3,5,6] Positive coverage
// =========================================================================
// [P1-3] Nested self-reference `Inner::Deep` inside class template
template<typename T>
struct OuterSelf {
  struct Inner {
    struct Deep { T v; };
    static inline u64 mk(T x) {
      Inner::Deep d;
      d.v = x;
      return static_cast<u64>(d.v);
    }
  };
};

// [P1-4] `.callStmt` `fn` substitution for `T::split` and `Self::split`
struct PairMaker {
  static inline C0_RET2(u32, u32) split(u32 x) { return (x, x + 2u); }
};

template<typename T>
struct SplitCall {
  static inline C0_RET2(u32, u32) split(u32 x) { return (x + 1u, x + 3u); }
  static inline u64 run(u32 x) {
    (u32 a, u32 b) = T::split(x);
    (u32 c, u32 d) = SplitCall::split(x);
    return static_cast<u64>(a + b + c + d);
  }
};

// [P1-5] Field-name shadowing in `fieldDefaults` + multi-seg `struct`/`enum` tag subst
struct MultiTagHost {
  struct Inner { u32 v; };
  enum Kind : u32 { K = 4u };
};

template<typename T, u32 N>
struct FldShadowDef {
  u32 N = 7u;
  u32 y = N;
  inline FldShadowDef() {}
  static inline u32 multi_tag(void) {
    struct T::Inner ins;
    ins.v = 3u;
    enum T::Kind k = T::Kind::K;
    return ins.v + static_cast<u32>(k); // 7
  }
};

// [P1-8] Explicit specialization re-check (no duplicate emission on recursive/multi-use)
template<typename T>
struct RecSpec {
  static constexpr u64 V = 1ULL;
};
template<>
struct RecSpec<u32> {
  static constexpr u64 V = 5ULL;
};
template<typename T>
static u64 rec_fn_spec(T x) { return static_cast<u64>(x) + 1ULL; }
template<>
static u64 rec_fn_spec<u32>(u32 x) { return static_cast<u64>(x) + RecSpec<u32>::V; }

// [P1-7] `.fnPtr` top-level `const` mangling matches `constQualEq`
template<typename T>
struct FnBox {
  static constexpr u64 V = 13ULL;
};
static_assert(std::is_same_v<FnBox<i32 (*)(const i32)>, FnBox<i32 (*)(i32)>>,
              \"P1-7: FnBox<i32(*)(const i32)> == FnBox<i32(*)(i32)>\");

// [P1-9] Dead `if constexpr` inside lambdas passed to `.templateCall` / `.methodTemplateCall`
template<typename T, typename F>
static u64 run_lam_t(F f) { return f(); }

struct LamHost {
  template<typename T, typename F>
  inline u64 run_lam_m(F f) const { return f(); }
};

template<typename T>
static u64 dead_lam_caller(void) {
  LamHost lh;
  u64 a = run_lam_t<T>([](void) -> u64 {
    if constexpr (sizeof(T) == 8) {
      return 15ULL;
    } else {
      static_assert(sizeof(T) == 8, \"dead branch must be pruned\");
      return 0ULL;
    }
  });
  u64 b = lh.run_lam_m<T>([](void) -> u64 {
    if constexpr (sizeof(T) == 8) {
      return 15ULL;
    } else {
      static_assert(sizeof(T) == 8, \"dead branch must be pruned\");
      return 0ULL;
    }
  });
  return a + b;
}

// [P1-10] `static constexpr EnumClass` preserves `.enumTag` type
enum class P10Mode : u8 { Fast = 3, Slow = 4 };

template<P10Mode M = P10Mode::Fast>
struct ModeHolder {
  static constexpr P10Mode CUR = M;
  static inline u64 check(void) {
    auto x = CUR;
    return (x == P10Mode::Fast && sizeof(x) == 1) ? 17ULL : 0ULL;
  }
};

// [P1-12] Cross-scope partial ordering: distinct `defUsings` for Spec A vs Spec B
template<typename T> struct P12Box { T x; };
template<typename T> struct P12Spec { static constexpr u64 V = 1ULL; };
namespace p12_u1 { template<typename T> using MyW = P12Box<T>; }
namespace p12_u2 { template<typename T> using MyW = P12Box<T *>; }
using p12_u1::MyW;
template<typename T> struct P12Spec<MyW<T>> { static constexpr u64 V = 10ULL; };
using p12_u2::MyW;
template<typename T> struct P12Spec<MyW<T>> { static constexpr u64 V = 20ULL; };
static_assert(P12Spec<P12Box<u32 *>>::V == 20ULL,
              \"P1-12: Spec 2 (P12Box<T*>) must beat Spec 1 (P12Box<T>) across defUsings\");

// [P1-13] `fnNs?` & `isGlobal` in `toConstEvalScope`
namespace p13a {
  enum class E : u8 { V = 1 };
  struct S { u8 x; };
  using W = u8;
  constexpr size_t own_sz(void) { return sizeof(E) + sizeof(S) + sizeof(W); }
}

namespace p13b {
  namespace p13a {
    enum class E : u64 { V = 1 };
    struct S { u64 a; u64 b; };
    using W = u64;
  }
  constexpr size_t check_both(void) {
    return sizeof(::p13a::E) + sizeof(p13a::E) + ::p13a::own_sz();
  }
}
template<typename T>
struct P13Check {
  static constexpr size_t V = p13b::check_both();
};
static_assert(P13Check<u32>::V == 12,
              \"P1-13: ::p13a::E (1) + p13a::E (8) + own_sz (3) == 12\");

// [P2-2] Forward decl + def with renamed template params
template<typename T>
static u64 fwd_ren_fn(T x);
template<typename U>
static u64 fwd_ren_fn(U x) { return static_cast<u64>(x) + 19ULL; }

// [P2-3] Out-of-line template method retains `om.defUsings`
namespace p23_helper {
  constexpr u64 HVAL = 23ULL;
}
template<typename T>
struct OolUsingBox {
  T v;
  u64 get(void) const;
};
using namespace p23_helper;
template<typename T>
u64 OolUsingBox<T>::get(void) const {
  return static_cast<u64>(v) + HVAL;
}

// [P2-5] Ternary `(Derived*, Base*)` deduces `Base*`
struct TBase { u32 b; };
struct TDer : public TBase { u32 d; };
template<typename T>
static u64 ptr_is_base(T * p) {
  (void)p;
  if constexpr (std::is_same_v<T, TBase>) {
    return 29ULL;
  } else {
    return 0ULL;
  }
}

// [P2-6] Default param calling static lazy method & member template inside class template
template<typename T>
struct DefArgCls {
  static inline u32 def_k(void) { return 11u; }
  template<typename U>
  static inline u32 tmpl_k(U v) { return static_cast<u32>(v); }
  inline u64 add(u32 x = def_k(), u32 y = tmpl_k(20u)) const {
    return static_cast<u64>(x) + static_cast<u64>(y);
  }
  inline u64 self_add(void) const { return add(); }
};

extern \"C\" u64 test_p1_and_p2_positive(u32 * scratch) {
  (void)scratch;
  u64 r13 = OuterSelf<u32>::Inner::mk(11u); // 11
  u64 r14 = SplitCall<PairMaker>::run(5u);  // 26
  FldShadowDef<MultiTagHost, 99u> fs;
  u64 r15 = static_cast<u64>(fs.y) +
            static_cast<u64>(FldShadowDef<MultiTagHost, 99u>::multi_tag()) - 7ULL; // 7
  u64 r17 = FnBox<i32 (*)(const i32)>::V;   // 13
  u64 r18 = rec_fn_spec<u32>(2u);           // 7
  u64 r19 = dead_lam_caller<u64>();         // 30
  u64 r110 = ModeHolder<>::check();         // 17
  u64 r112 = P12Spec<P12Box<u32 *>>::V;     // 20
  u64 r113 = static_cast<u64>(p13b::check_both()); // 12
  u64 r22 = fwd_ren_fn(2u);                 // 21
  OolUsingBox<u32> oolb;
  oolb.v = 4u;
  u64 r23 = oolb.get();                     // 27
  TDer * tdp = nullptr;
  TBase * tbp = nullptr;
  bool fl = true;
  u64 r25 = ptr_is_base(fl ? tdp : tbp);    // 29
  DefArgCls<u32> dac;
  u64 r26 = dac.self_add();                 // 31
  return r13 + r14 + r15 + r17 + r18 + r19 + r110 + r112 + r113 + r22 + r23 + r25 + r26; // 251
}
"

/-! ## 2b. Positive `InplaceVector` Skolem & `P2-7` Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) r88_ivec_mod "
template<typename T, bool N>
static u64 ivec_pick(const bssl::InplaceVector<T, N> * v) { (void)v; return 10ULL; }

template<typename T, bool N>
static u64 ivec_pick(const bssl::InplaceVector<T *, N> * v) { (void)v; return 20ULL; }

template<typename T, u8 N>
static u64 ivec_pick8(const bssl::InplaceVector<T, N> * v) { (void)v; return 30ULL; }

template<typename T, u8 N>
static u64 ivec_pick8(const bssl::InplaceVector<T *, N> * v) { (void)v; return 40ULL; }

template<u32 N>
static size_t param_sz_shad(u64 N, const bssl::InplaceVector<u8, sizeof(N)> * v) {
  (void)N;
  (void)v;
  return sizeof(N);
}

extern \"C\" u64 test_p0_6_and_p2_7_ivec(void) {
  const bssl::InplaceVector<u32, 1> * iv1 = nullptr;
  const bssl::InplaceVector<u32 *, 1> * iv2 = nullptr;
  const bssl::InplaceVector<u8, 4> * iv3 = nullptr;
  const bssl::InplaceVector<u8 *, 4> * iv4 = nullptr;
  const bssl::InplaceVector<u8, 8> * iv8 = nullptr;
  return ivec_pick(iv1) + ivec_pick(iv2) + ivec_pick8(iv3) + ivec_pick8(iv4) +
         static_cast<u64>(param_sz_shad<4u>(0ULL, iv8)); // 108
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

private def r88Mod : LeanQbe.T.Module :=
  { fns := topoSortFns r88_monotmpl_mod_fns.length [] r88_monotmpl_mod_fns
    externs := []
    exits := ["c0_abort"] }

private def r88IvecMod : LeanQbe.T.Module :=
  { fns := topoSortFns r88_ivec_mod_fns.length [] r88_ivec_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r88Mod.checkAcyclic == true
#guard (PrintC.ppTModule r88Mod).isOk
#guard (PrintC.ppTHeader r88Mod).isOk
#guard r88IvecMod.checkAcyclic == true
#guard (PrintC.ppTModule r88IvecMod).isOk
#guard (PrintC.ppTHeader r88IvecMod).isOk

theorem r88_monotmpl_wf_std3 :
    (∀ f ∈ r88_monotmpl_mod_fns, f.Wf) ∧ (∀ f ∈ r88_ivec_mod_fns, f.Wf) :=
  ⟨r88_monotmpl_mod_fns_wf, r88_ivec_mod_fns_wf⟩

#assert_std3 r88_monotmpl_wf_std3

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatU64 (m : LeanQbe.T.Module) (fn : Sym) (hasScratch : Bool := false)
    (fuel : Nat := 400000) : IO (BitVec 64) :=
  let m0 := zeroMemRegion 4096#64 64
  if hasScratch then
    match interpModule m fuel fn [i64] [i64] (4096#64, ()) m0 with
    | .ok (res, ()) _ => pure res
    | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")
  else
    match interpModule m fuel fn [] [i64] () m0 with
    | .ok (res, ()) _ => pure res
    | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def expectedResults : List (Sym × Bool × UInt64) := [
  ("test_p0_1_scoped_class_lookup", false, 169),
  ("test_p0_2_root_global_qual", false, 37),
  ("test_p0_3_nested_enum_delta", false, 180),
  ("test_p0_4_and_p2_9_top_enum_constexpr", false, 228),
  ("test_p0_5_and_p0_9_lambda_fnptr_pareto", true, 303),
  ("test_p1_14_pack_skolem_positive", false, 111),
  ("test_p0_7_and_p2_8_consteval", false, 250),
  ("test_p0_8_infer_call_scope", false, 300),
  ("test_p0_10_p1_11_shadow_defer", false, 131),
  ("test_p1_and_p2_positive", true, 251)
]

private def expectedIvecResults : List (Sym × Bool × UInt64) := [
  ("test_p0_6_and_p2_7_ivec", false, 108)
]

-- 3.1 `FlatInterp` verification
#eval show IO Unit from do
  for (fn, hasSc, exp) in expectedResults do
    let got ← runFlatU64 r88Mod fn hasSc
    assertEqIO got (BitVec.ofNat 64 exp.toNat) s!"FlatInterp {fn}"
  for (fn, hasSc, exp) in expectedIvecResults do
    let got ← runFlatU64 r88IvecMod fn hasSc
    assertEqIO got (BitVec.ofNat 64 exp.toNat) s!"FlatInterp {fn}"

-- 3.2 Unfused & Fused `FastInterp.RB64` verification
private def runFastSuiteOn (m : LeanQbe.T.Module) (expList : List (Sym × Bool × UInt64))
    (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt m fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp compile failed (fused={fused}): {repr e}")
  let m0 := zeroMemRegion 4096#64 64
  for (fn, hasSc, exp) in expList do
    let args : List UInt64 := if hasSc then [4096] else []
    match FastInterp.AVM.run prog 400000 (FastInterp.AVM.init prog fn args m0) with
    | .done [r] _ => assertEqIO r exp s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")

#eval runFastSuiteOn r88Mod expectedResults false
#eval runFastSuiteOn r88Mod expectedResults true
#eval runFastSuiteOn r88IvecMod expectedIvecResults false
#eval runFastSuiteOn r88IvecMod expectedIvecResults true

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r88_mono.h\"\n" ++
  "#include \"r88_ivec.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint32_t scratch[4] = {0u, 0u, 0u, 0u};\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  ASSERT(test_p0_1_scoped_class_lookup() == 169ULL);\n" ++
  "  ASSERT(test_p0_2_root_global_qual() == 37ULL);\n" ++
  "  ASSERT(test_p0_3_nested_enum_delta() == 180ULL);\n" ++
  "  ASSERT(test_p0_4_and_p2_9_top_enum_constexpr() == 228ULL);\n" ++
  "  ASSERT(test_p0_5_and_p0_9_lambda_fnptr_pareto(sc) == 303ULL);\n" ++
  "  ASSERT(test_p1_14_pack_skolem_positive() == 111ULL);\n" ++
  "  ASSERT(test_p0_7_and_p2_8_consteval() == 250ULL);\n" ++
  "  ASSERT(test_p0_8_infer_call_scope() == 300ULL);\n" ++
  "  ASSERT(test_p0_10_p1_11_shadow_defer() == 131ULL);\n" ++
  "  ASSERT(test_p1_and_p2_positive(sc) == 251ULL);\n" ++
  "  ASSERT(test_p0_6_and_p2_7_ivec() == 108ULL);\n" ++
  "  printf(\"R88_MONOTEMPLATES_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule r88Mod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader r88Mod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let cIvecSrc ← match PrintC.ppTModule r88IvecMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let hIvecSrc ← match PrintC.ppTHeader r88IvecMod with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r88_monotmpl_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "r88_mono.h"
    let cFile := dir / "r88_mono.c"
    let hIvecFile := dir / "r88_ivec.h"
    let cIvecFile := dir / "r88_ivec.c"
    let drvFile := dir / "driver.c"
    let binFile := dir / "r88_mono_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile hIvecFile hIvecSrc
    IO.FS.writeFile cIvecFile cIvecSrc
    IO.FS.writeFile drvFile c99AsanDriver
    let _ ← runCmdChecked "/usr/bin/gcc"
      #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
        cFile.toString, cIvecFile.toString, drvFile.toString, "-o", binFile.toString]
    let out ← runCmdChecked binFile.toString #[]
    if !strHas out "R88_MONOTEMPLATES_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan output: {out}")
  finally
    IO.FS.removeDirAll dir

/-! ## 4. Fail-Closed Negative Compile-Time Guards (`P0-1..P0-11`, `P1-1..P1-14`) -/

section NegativeGuards

-- [P0-1] `::Base` must NOT hijack `ns::Derived : public Base` layout (real size 24, not 16!)
#guard errHas (compileCpp0ToC0 "
struct Base { u8 x; };
namespace ns {
  struct Base { u64 a; u64 b; };
  struct Derived : public Base { u64 c; };
}
template<typename T> struct Check {
  static_assert(sizeof(T) == 16, \"must fail because sizeof(ns::Derived) == 24\");
};
extern \"C\" u64 bad(void) { return sizeof(Check<ns::Derived>); }
") "static assertion failed"

-- [P0-2] Root `::S` inside `ns::Box<::S>` must NOT be captured by `ns::S` (size 1, not 16!)
#guard errHas (compileCpp0ToC0 "
struct S { u8 x; };
namespace ns {
  struct S { u64 a; u64 b; };
  template<typename T> struct Box {
    static_assert(sizeof(T) == 16, \"must fail because T is ::S (size 1)\");
  };
}
extern \"C\" u64 bad(void) { return sizeof(ns::Box<::S>); }
") "static assertion failed"

-- [P0-6] `InplaceVector<T, bool N>` ambiguity (`N` vs `1` vs `M, M`) REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T, bool N>
u32 f(bssl::InplaceVector<T, N> a, bssl::InplaceVector<T, 1> b) { (void)a; (void)b; return 1u; }
template<typename T, bool M>
u32 f(bssl::InplaceVector<T, M> a, bssl::InplaceVector<T, M> b) { (void)a; (void)b; return 2u; }
extern \"C\" u32 bad(void) {
  bssl::InplaceVector<u32, 1> v;
  return f(v, v);
}
") "ambiguous"

-- [P0-6] `InplaceVector<T, u8 N>` (`194`) ambiguity REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T, u8 N>
u32 f(bssl::InplaceVector<T, N> a, bssl::InplaceVector<T, 194> b) { (void)a; (void)b; return 1u; }
template<typename T, u8 M>
u32 f(bssl::InplaceVector<T, M> a, bssl::InplaceVector<T, M> b) { (void)a; (void)b; return 2u; }
extern \"C\" u32 bad(void) {
  bssl::InplaceVector<u8, 194> v;
  return f(v, v);
}
") "ambiguous"

-- [P0-6] `InplaceVector<T, bool N>` class partial specialization ambiguity REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename A, typename B> struct IVPair { static constexpr u32 V = 0u; };
template<typename T, bool N>
struct IVPair<bssl::InplaceVector<T, N>, bssl::InplaceVector<T, 1>> {
  static constexpr u32 V = 1u;
};
template<typename T, bool M>
struct IVPair<bssl::InplaceVector<T, M>, bssl::InplaceVector<T, M>> {
  static constexpr u32 V = 2u;
};
extern \"C\" u32 bad(void) {
  return IVPair<bssl::InplaceVector<u32, 1>, bssl::InplaceVector<u32, 1>>::V;
}
") "ambiguous partial specialization"

-- [P0-7] `ConstEval` signed overflow (`INT_MIN / -1`, `INT_MIN % -1`, `-INT_MIN`, `+1`, `++`)
#guard errHas (compileCpp0ToC0 "
static_assert(((-2147483647 - 1) / -1) != 0, \"INT_MIN / -1 UB\");
extern \"C\" u32 bad(void) { return 0u; }
") "signed integer overflow"

#guard errHas (compileCpp0ToC0 "
static_assert(((-2147483647 - 1) % -1) == 0, \"INT_MIN % -1 UB\");
extern \"C\" u32 bad(void) { return 0u; }
") "signed integer overflow"

#guard errHas (compileCpp0ToC0 "
static_assert((-(-2147483647 - 1)) != 0, \"-INT_MIN UB\");
extern \"C\" u32 bad(void) { return 0u; }
") "signed integer overflow"

#guard errHas (compileCpp0ToC0 "
static_assert((2147483647 + 1) != 0, \"INT_MAX + 1 UB\");
extern \"C\" u32 bad(void) { return 0u; }
") "signed integer overflow"

#guard errHas (compileCpp0ToC0 "
constexpr i32 bad_inc(void) { i32 x = 2147483647; ++x; return x; }
template<typename T> struct BadInc { static constexpr i32 V = bad_inc(); };
extern \"C\" i32 bad(void) { return BadInc<u32>::V; }
") "signed integer overflow"

-- [P0-7] `reinterpret_cast` in `constexpr` REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T> struct R { static constexpr u64 V = reinterpret_cast<u64>(0); };
extern \"C\" u64 bad(void) { return R<u32>::V; }
") "reinterpret_cast"

-- [P0-7] Non-integral cast `static_cast<f64>` in `constexpr` REJECTED!
#guard errHas (compileCpp0ToC0 "
template<typename T> struct F { static constexpr u64 V = static_cast<f64>(1); };
extern \"C\" u64 bad(void) { return F<u32>::V; }
") "non-integral cast"

-- [P0-9] Pareto frontier concrete-vs-template ambiguity REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 f(const void * p, u32 tag) { (void)p; return tag + 1u; }
u32 f(u32 * p, u64 tag) { (void)p; return static_cast<u32>(tag) + 2u; }
template<typename T>
u32 f(const T * p, u32 tag) { (void)p; return tag + 3u; }
extern \"C\" u32 bad(void) {
  u32 v = 0u;
  return f(&v, 1u);
}
") "ambiguous"

-- [P0-9] Pareto frontier concrete-method-vs-member-template ambiguity REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S {
  inline u32 f(const void * p, u32 tag) const { (void)p; return tag + 1u; }
  inline u32 f(u32 * p, u64 tag) const { (void)p; return static_cast<u32>(tag) + 2u; }
  template<typename T>
  inline u32 f(const T * p, u32 tag) const { (void)p; return tag + 3u; }
};
extern \"C\" u32 bad(void) {
  S s;
  u32 v = 0u;
  return s.f(&v, 1u);
}
") "ambiguous"

-- [P0-10] Non-const param / local / field shadowing global `constexpr` in `if constexpr` REJECTED!
#guard errHas (compileCpp0ToC0 "
constexpr u32 K = 0u;
template<typename T>
u32 f(u32 K) {
  if constexpr (K == 0u) { return 1u; } else { return 2u; }
}
extern \"C\" u32 bad(void) { return f<u8>(5u); }
") "not a compile-time constant"

#guard errHas (compileCpp0ToC0 "
constexpr u32 K = 0u;
template<typename T>
u32 f(void) {
  u32 K = 5u;
  if constexpr (K == 0u) { return 1u; } else { return 2u; }
}
extern \"C\" u32 bad(void) { return f<u8>(); }
") "not a compile-time constant"

#guard errHas (compileCpp0ToC0 "
constexpr u32 K = 0u;
template<typename T>
struct FldShad {
  u32 K;
  inline u32 f(void) const {
    if constexpr (K == 0u) { return 1u; } else { return 2u; }
  }
};
extern \"C\" u32 bad(void) { FldShad<u8> x; x.K = 5u; return x.f(); }
") "not a compile-time constant"

-- [P0-4] Top-level enum depending on template MUST NOT poison `constEnv` with `0`!
#guard errHas (compileCpp0ToC0 "
template<typename T> struct Val { static constexpr u32 V = 42u; };
enum E : u32 { A = Val<u32>::V, B };
template<u32 N> struct Check {
  static_assert(N == 0u, \"must fail because E::A is 42, not poisoned 0\");
};
extern \"C\" u64 bad(void) { return sizeof(Check<E::A>); }
") "static assertion failed"

-- [P0-11] Unregistered `ns::S` & `ns::U` must NOT fall back to root `::S` / `::U` layout!
#guard errHas (compileCpp0ToC0 "
struct S { u8 x; };
namespace ns { struct S; }
template<typename T> struct Sz { static constexpr size_t V = sizeof(T); };
extern \"C\" u64 bad(void) { return Sz<ns::S>::V; }
") "unknown struct"

#guard errHas (compileCpp0ToC0 "
union U { u8 x; };
namespace ns { union U; }
template<typename T> struct SzU { static constexpr size_t V = sizeof(T); };
extern \"C\" u64 bad(void) { return SzU<union ns::U>::V; }
") "unknown union"

#guard errHas (compileCpp0ToC0 "
union U { u8 x; };
namespace ns { union U; }
template<typename T> struct SzU { static constexpr size_t V = sizeof(T); };
extern \"C\" u64 bad(void) { return SzU<ns::U>::V; }
") "unknown"

-- [P1-1] `f(u32*, T)` does NOT subsume `f(const u32*, T*)` on `(nullptr, &v)`!
#guard errHas (compileCpp0ToC0 "
template<typename T> u32 f(u32 * p, T x) { (void)p; (void)x; return 1u; }
template<typename T> u32 f(const u32 * p, T * x) { (void)p; (void)x; return 2u; }
extern \"C\" u32 bad(void) {
  u32 v = 0u;
  return f(nullptr, &v);
}
") "ambiguous"

-- [P1-1] Non-dependent concrete `Foo*` must NOT be treated as a template parameter `T*`!
#guard errHas (compileCpp0ToC0 "
struct Foo { u32 x; };
template<typename T> u32 f(Foo * p, T x) { (void)p; (void)x; return 1u; }
template<typename T> u32 f(const Foo * p, T * x) { (void)p; (void)x; return 2u; }
extern \"C\" u32 bad(void) {
  u32 v = 0u;
  return f(nullptr, &v);
}
") "ambiguous"

-- [P1-2] Scoped `enum class` MUST NOT implicitly convert from/to `u32` or another `enum class`!
#guard errHas (compileCpp0ToC0 "
enum class EA : u32 { X = 1 };
template<typename T> u32 take_ea(T x, EA e) { (void)x; return static_cast<u32>(e); }
extern \"C\" u32 bad(void) { return take_ea(1u, 2u); }
") "type mismatch"

#guard errHas (compileCpp0ToC0 "
enum class EA : u32 { X = 1 };
enum class EB : u32 { Y = 2 };
template<typename T> u32 take_ea(T x, EA e) { (void)x; return static_cast<u32>(e); }
extern \"C\" u32 bad(void) { return take_ea(1u, EB::Y); }
") "type mismatch"

#guard errHas (compileCpp0ToC0 "
enum class EA : u32 { X = 1 };
template<typename T> u32 take_u32(T x, u32 n) { (void)x; return n; }
extern \"C\" u32 bad(void) { return take_u32(1u, EA::X); }
") "type mismatch"

-- [P1-6] Nested class & nested enum registered in `mangleReg.userNames` block collisions!
#guard errHas (compileCpp0ToC0 "
struct a {
  struct b__t1_Tu32 { u8 x; };
};
template<typename T> struct a__b { T v; };
extern \"C\" u64 bad(void) { return sizeof(a__b<u32>); }
") "mangling collision"

#guard errHas (compileCpp0ToC0 "
struct a {
  enum class b__t1_Tu32 : u8 { V = 1 };
};
template<typename T> struct a__b { T v; };
extern \"C\" u64 bad(void) { return sizeof(a__b<u32>); }
") "mangling collision"

-- [P1-14] Pack skolem IDs preserved: `Pair<VPack<Ns...>, VPack<Ns...>>` vs `<Ms..., <1, 2>>`!
#guard errHas (compileCpp0ToC0 "
template<size_t... Ns> struct VPack {};
template<typename A, typename B> struct Pair { static constexpr u32 V = 0u; };
template<size_t... Ns> struct Pair<VPack<Ns...>, VPack<Ns...>> { static constexpr u32 V = 1u; };
template<size_t... Ms> struct Pair<VPack<Ms...>, VPack<1, 2>> { static constexpr u32 V = 2u; };
extern \"C\" u32 bad(void) { return Pair<VPack<1, 2>, VPack<1, 2>>::V; }
") "ambiguous partial specialization"

end NegativeGuards

end LeanQbeTest.T.SoundnessR88MonoTemplatesTest
