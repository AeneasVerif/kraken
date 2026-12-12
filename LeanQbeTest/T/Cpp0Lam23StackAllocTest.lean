/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.InlineSitePlan
import LeanQbe.T.PrintC
import LeanQbe.T.Frontend.C0.CompileSound
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Cell
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainLinkGen
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.Flat
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.InlineSitePlan
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainLinkGen
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# C++0 `CPP-LAM-2/3`, `SA-4` StackAlloc RAII, Surface Inline Attributes & R84 `P1-1` Suite

Arch-free (`0` `Amd64` / `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
1. **Audit R84 `P1-1` Regression (`ConstRef.collectDirectCallStemsLVal`):** verifies
   `.dot (.index a i) f` preserves `"#op"` so overloaded `operator[]` with mutable
   `reinterpret_cast` promotes aliased `const T &` parameters to `.memPtr`.
2. **`CPP-LAM-2`:** stateless lambda -> `fnPtr` `CallTable`, generic `auto` lambda parameters
   (`auto`, `const auto &`, `auto *`, polymorphic multi-signature calls, immediate invocation,
   stateless generic lambda decay to multiple `fnPtr` signatures), nested lambda Bugs A & B
   (outer captures inside nested init-capture, nested `[this]` accessing private enclosing fields),
   and mutable captures including `>7`-capture `.memOnly` closures on `Expr.stackalloc`.
3. **`CPP-LAM-3`:** `[&local]` / `[&]` / `[&r = loc]` / `[&param]` / `[&const_v]` / `[&sroa_cls]`
   by-reference captures lowered safely via `Expr.stackalloc`, and type-erased capturing callbacks
   `cpp0::function_ref<Ret(Args...)>` backed by `CallTable` + erased `void *` env pointer (Lean 4
   kernel visitor traversal with inline temp lambda, named capturing lambda, `mutable` lambda,
   user functor `operator()`, stateless lambda, free fn, static method, generic lambda, `nullptr`).
4. **`SA-4` StackAlloc + Deterministic RAII + Cryptographic Zeroization:** Lean kernel `SmallBuf`
   inline fixed-array storage, BoringSSL `ScopedKeyBuf` deterministic zeroization destructor across
   ALL 6 exit paths (`}`, early `return`, `TRY`, `break`, `continue`, forward `goto`) BEFORE
   `stackalloc` reclamation, plus taking `&local` on `.regHandle` and `.sroa` classes.
5. **`INL-2` Surface Inline Attributes:** `[[gnu::always_inline]]`,
   `__attribute__((always_inline))`, `[[gnu::noinline]]`, `__attribute__((noinline, cold))`,
   `[[gnu::cold]]` on free functions and methods verified on `Expr.call` `InlineHint`s,
   `<pfx>_fn_attrs`, and `Module.optInlineSiteFor`.
6. **Fail-Closed Negative Guards:** dangling `[&local]` closure return/store, dangling `&local`
   pointer return/store, temporary capturing `function_ref` var bind, returning local
   `function_ref`, `function_ref` >6 GPR ceiling, mutating `const` `[&local]`, conflicting attrs.
7. **Formal `FrameCalc` WP Proofs (`<= std3`):** `scoped_zeroize_wp` (proving exact 32B zeroization
   before `stackalloc` reclamation on normal & early-return paths!), `ref_capture_lambda_wp`, and
   `fnref_stack_dispatch_wp` (`Expr.callTable` + `Expr.stackalloc` + `ModuleOk`).
8. **3-Way Live Differential Parity:** `FlatInterp` (`interpFnStack`) vs `PrintC` C99 ASan+UBSan
   vs host `clang++ -std=c++17` (`cpp0.h`) ASan+UBSan!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0Lam23StackAllocTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.FC
open _root_.FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbeTest.T.Common.StrUtil (strContains errContains runCmdIO)

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "Cpp0Lam23StackAllocTest leaked ISA imports: {archMods.toList}"

/-! ## 1. Audit R84 `P1-1` & R87 `P0-11` Regressions (Non-Tautological Aliasing Suite) -/

namespace R84P11Suite

-- 1.1 Overloaded `operator[]` via `.incDec (.dot (.index vec i) val)` with NO `u32` field
-- on `MutSlots` (only `u64` fields, so `typesMayAlias` alone does NOT promote `const u32 &`)!
cpp0_decl! (wf := true, prune_inline := true) r84Mod "
struct Slot {
  u32 val;
  u32 pad;
};

struct MutSlots {
  u64 raw_addr;
  u64 pad;

  inline Slot & operator[](u32 i) {
    Slot * base = reinterpret_cast<Slot *>(raw_addr);
    return base[i];
  }
};

u32 r84_p11_alias_inc(MutSlots & vec, const u32 & probe, u32 idx) {
  u32 before = probe;
  vec[idx].val++;
  u32 after = probe;
  return before * 100u + after;
}
"

-- `probe` MUST be lowered as `i64` pointer (`.memPtr`), NOT `i32` register (`.valueReg`)!
#guard r84_p11_alias_inc.as == [i64, i64, i32]
#guard r84_p11_alias_inc.rs == [i32]

private def runR84Alias : Option (BitVec 32) :=
  let vecAddr : BitVec 64 := 0x2000_0000#64
  let arrAddr : BitVec 64 := 0x3000_0000#64
  -- `vec = { raw_addr = arrAddr, pad = 2 }`, `arr[1].val = 7` at `arrAddr + 8`
  let m0 : Mem 64 :=
    (Int.toBytes 8 arrAddr.toInt).At vecAddr ∪
    (Int.toBytes 8 2).At (vecAddr + 8#64) ∪
    (Int.toBytes 4 7).At (arrAddr + 8#64)
  match interpFnStack r84Mod_module 400 r84_p11_alias_inc
      (vecAddr, arrAddr + 8#64, 1#32, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

-- Before increment: 7; after increment via `vec[1].val++`: 8 -> `7 * 100 + 8 = 708`!
#guard runR84Alias == some 708#32

-- 1.2 Overloaded `operator*` via `(*it)++` (`CppLVal.deref`) with NO `u32` fields on `MutDeref`!
cpp0_decl! (wf := true, prune_inline := true) r84DerefMod "
struct MutDeref {
  u64 raw_addr;
  u64 pad;

  inline u32 & operator*(void) {
    return *reinterpret_cast<u32 *>(raw_addr);
  }
};

u32 r84_p11_deref_inc(MutDeref & it, const u32 & probe) {
  u32 before = probe;
  (*it)++;
  u32 after = probe;
  return before * 100u + after;
}
"

#guard r84_p11_deref_inc.as == [i64, i64]
#guard r84_p11_deref_inc.rs == [i32]

private def runR84Deref : Option (BitVec 32) :=
  let itAddr : BitVec 64 := 0x2000_0000#64
  let cellAddr : BitVec 64 := 0x3000_0000#64
  let m0 : Mem 64 :=
    (Int.toBytes 8 cellAddr.toInt).At itAddr ∪
    (Int.toBytes 8 0).At (itAddr + 8#64) ∪
    (Int.toBytes 4 7).At cellAddr
  match interpFnStack r84DerefMod_module 400 r84_p11_deref_inc
      (itAddr, cellAddr, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runR84Deref == some 708#32

-- 1.3 Named lambda `evil()` & IIFE `operator()` (`__op_call`) mutating via `reinterpret_cast`!
cpp0_decl! (wf := true, prune_inline := true) r84LamMod "
u32 r84_p11_lambda_mut(u64 raw, const u32 & probe) {
  auto evil = [raw](void) {
    *reinterpret_cast<u32 *>(raw) = 99u;
  };
  u32 before = probe;
  evil();
  u32 after = probe;
  return before * 100u + after;
}

u32 r84_p11_iife_mut(u64 raw, const u32 & probe) {
  u32 before = probe;
  ([raw](void) {
    *reinterpret_cast<u32 *>(raw) = 99u;
  })();
  u32 after = probe;
  return before * 100u + after;
}
"

#guard r84_p11_lambda_mut.as == [i64, i64]
#guard r84_p11_iife_mut.as == [i64, i64]

private def runR84LamNamed : Option (BitVec 32) :=
  let cellAddr : BitVec 64 := 0x3000_0000#64
  let m0 : Mem 64 := (Int.toBytes 4 7).At cellAddr
  match interpFnStack r84LamMod_module 400 r84_p11_lambda_mut (cellAddr, cellAddr, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

private def runR84LamIife : Option (BitVec 32) :=
  let cellAddr : BitVec 64 := 0x3000_0000#64
  let m0 : Mem 64 := (Int.toBytes 4 7).At cellAddr
  match interpFnStack r84LamMod_module 400 r84_p11_iife_mut (cellAddr, cellAddr, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runR84LamNamed == some 799#32
#guard runR84LamIife == some 799#32

-- 1.4 Function pointer `fp(raw)` mutating through `reinterpret_cast`!
cpp0_decl! (wf := true, prune_inline := true) r84FnPtrMod "
static void mut_raw_u32(u64 raw) {
  *reinterpret_cast<u32 *>(raw) = 99u;
}

u32 r84_p11_fnptr_mut(void (*fp)(u64), u64 raw, const u32 & probe) {
  u32 before = probe;
  fp(raw);
  u32 after = probe;
  return before * 100u + after;
}

u32 r84_p11_fnptr_driver(u64 raw, const u32 & probe) {
  return r84_p11_fnptr_mut(mut_raw_u32, raw, probe);
}
"

#guard r84_p11_fnptr_mut.as == [i64, i64, i64]
#guard r84_p11_fnptr_driver.as == [i64, i64]

private def runR84FnPtr : Option (BitVec 32) :=
  let cellAddr : BitVec 64 := 0x3000_0000#64
  let m0 : Mem 64 := (Int.toBytes 4 7).At cellAddr
  match interpModuleRoFullAuto r84FnPtrMod_module 400 "r84_p11_fnptr_driver"
      [i64, i64] [i32] (cellAddr, cellAddr, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runR84FnPtr == some 799#32

end R84P11Suite

/-! ## 2. `INL-2` Surface Inline Attributes (`[[gnu::...]]` & `__attribute__((...))`) -/

namespace Inl2Suite

cpp0_decl! (wf := true) inlMod "
[[gnu::always_inline]] u64 hot_cxx_add(u64 x) {
  return x * 3ULL + 1ULL;
}

__attribute__((always_inline)) u64 hot_gnu_add(u64 x) {
  return x * 5ULL + 2ULL;
}

[[gnu::noinline]] u64 slow_cxx_err(u64 x) {
  return x + 100ULL;
}

__attribute__((noinline, cold)) u64 slow_gnu_cold(u64 x) {
  return x + 200ULL;
}

[[gnu::cold]] u64 cold_cxx_path(u64 x) {
  return x + 300ULL;
}

class InlBox {
  u64 m_v;
public:
  inline InlBox(u64 v) : m_v(v) {}
  [[gnu::always_inline]] u64 fast_get(void) const { return m_v + 7ULL; }
  [[gnu::noinline]] u64 slow_get(void) const { return m_v + 9ULL; }
};

extern \"C\" u64 inl_driver(u64 x) {
  u64 a = hot_cxx_add(x);
  u64 b = hot_gnu_add(x);
  u64 c = slow_cxx_err(x);
  u64 d = slow_gnu_cold(x);
  u64 e = cold_cxx_path(x);
  InlBox bx(x);
  u64 f = bx.fast_get();
  u64 g = bx.slow_get();
  return a + b + c + d + e + f + g;
}
"

-- Verify callee-level `FnInlineAttrs` extracted from C++0 surface attributes!
#guard lookupFnInlineAttr inlMod_fn_attrs "hot_cxx_add" == .alwaysInline
#guard lookupFnInlineAttr inlMod_fn_attrs "hot_gnu_add" == .alwaysInline
#guard lookupFnInlineAttr inlMod_fn_attrs "slow_cxx_err" == .noinline
#guard lookupFnInlineAttr inlMod_fn_attrs "slow_gnu_cold" == .cold
#guard lookupFnInlineAttr inlMod_fn_attrs "cold_cxx_path" == .cold
#guard lookupFnInlineAttr inlMod_fn_attrs "InlBox__fast_get" == .alwaysInline
#guard lookupFnInlineAttr inlMod_fn_attrs "InlBox__slow_get" == .noinline

private def collectTFlatCallHints {rs : List Ty} : TFlat rs → List (Sym × InlineHint)
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    collectTFlatCallHints k
  | .call f _ _ k h => (f, h) :: collectTFlatCallHints k
  | .stackalloc _ _ _ b k => collectTFlatCallHints b ++ collectTFlatCallHints k
  | .jnz _ t e => collectTFlatCallHints t ++ collectTFlatCallHints e
  | .group bs k => collectTBlocksCallHints bs ++ collectTFlatCallHints k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
where
  collectTBlocksCallHints {sig : List (List Ty)} : TBlocks rs sig → List (Sym × InlineHint)
    | .nil => []
    | .cons b bs => collectTFlatCallHints b ++ collectTBlocksCallHints bs

private def driverCallHints : List (Sym × InlineHint) :=
  collectTFlatCallHints (toTFlat (inl_driver_body K KL (Tup.levels inl_driver.as 0))
    inl_driver.as.length 0)

-- Verify elaborated `Expr.call` carries explicit `InlineHint` (NOT hardcoded `InlineHint.auto`!)
#guard driverCallHints.contains ("hot_cxx_add", .alwaysInline)
#guard driverCallHints.contains ("hot_gnu_add", .alwaysInline)
#guard driverCallHints.contains ("slow_cxx_err", .noinline)
#guard driverCallHints.contains ("slow_gnu_cold", .noinline)
#guard driverCallHints.contains ("cold_cxx_path", .noinline)
#guard driverCallHints.contains ("InlBox__fast_get", .alwaysInline)
#guard driverCallHints.contains ("InlBox__slow_get", .noinline)

-- Verify `Module.optInlineSiteFor` obeys surface hints:
-- 1. Under tight cap (`maxCandEffSize := 1`), `always_inline` helpers ARE still inlined!
-- 2. Under huge cap (`maxCandEffSize := 10000`), `noinline` & `cold` helpers are NEVER inlined!
private def tightProfile : InlineTargetProfile :=
  { InlineTargetProfile.x64 with maxCandEffSize := 1, maxCallerEffSize := 400 }

private def hugeProfile : InlineTargetProfile :=
  { InlineTargetProfile.x64 with maxCandEffSize := 10000, maxCallerEffSize := 10000 }

private def driverCallsAfter (prof : InlineTargetProfile) : List Sym :=
  let optM := inlMod_module.optInlineSiteFor prof inlMod_fn_attrs
  match optM.fns.find? (·.name == "inl_driver") with
  | some fn =>
    (collectTFlatCallHints (toTFlat (fn.body K KL (Tup.levels fn.as 0)) fn.as.length 0)).map (·.1)
  | none => []

#guard !((driverCallsAfter tightProfile).contains "hot_cxx_add")
#guard !((driverCallsAfter tightProfile).contains "hot_gnu_add")
#guard !((driverCallsAfter tightProfile).contains "InlBox__fast_get")
#guard (driverCallsAfter hugeProfile).contains "slow_cxx_err"
#guard (driverCallsAfter hugeProfile).contains "slow_gnu_cold"
#guard (driverCallsAfter hugeProfile).contains "cold_cxx_path"
#guard (driverCallsAfter hugeProfile).contains "InlBox__slow_get"

end Inl2Suite

/-! ## 3. Full Parity Suite (`CPP-LAM-2`, `CPP-LAM-3`, `SA-4` StackAlloc RAII & Zeroization) -/

private def parityCpp0Src : String := "
#include \"cpp0.h\"

namespace lam23 {

// 3.1 Generic `auto` lambda params (CPP-LAM-2): polymorphic calls, const auto &, auto *, IIFE,
// and stateless generic lambda decay to multiple function-pointer signatures!
extern \"C\" u64 test_generic_lambdas(u32 a, u64 b) {
  u32 bias = 5u;
  auto add_any = [bias](auto x, auto y) {
    return x + y + bias;
  };
  auto triple_ref = [](const auto & v) {
    return v * 3u;
  };
  auto deref_inc = [](auto * p) {
    return *p + 1ULL;
  };
  u32 r32 = add_any(a, 10u);
  u64 r64 = add_any(b, 20ULL);
  u32 t32 = triple_ref(a);
  u64 box[1] = {0};
  box[0] = b;
  u64 dp = deref_inc(&box[0]);
  u32 iife = ([](auto z) { return z * 2u + 1u; })(a);
  auto id_fn = [](auto z) { return z; };
  u32 (*fp32)(u32) = id_fn;
  u64 (*fp64)(u64) = id_fn;
  return static_cast<u64>(r32) + r64 + static_cast<u64>(t32) + dp +
         static_cast<u64>(iife) + static_cast<u64>(fp32(a + 2u)) + fp64(b + 3ULL);
}

// 3.2 Nested lambdas (Bug A: outer capture in nested init-capture; Bug B: nested [this] private!)
class Vault {
  u64 m_secret;
  u64 m_salt;
public:
  inline Vault(u64 s, u64 salt) : m_secret(s), m_salt(salt) {}
  inline u64 compute(u64 delta) const {
    auto outer = [this, delta](u64 scale) {
      auto inner_this = [this, scale, y = delta + scale](u64 extra) {
        return m_secret * scale + m_salt + y + extra;
      };
      return inner_this(7ULL);
    };
    return outer(3ULL);
  }
};

extern \"C\" u64 test_nested_lambdas(u64 s, u64 salt, u64 delta) {
  Vault v(s, salt);
  const Vault * vp = &v;
  u64 a = 11ULL;
  u64 b = 13ULL;
  auto outer_init = [a, b](u64 k) {
    auto inner = [y = a + b + k](u64 m) {
      return y * m;
    };
    return inner(2ULL);
  };
  return vp->compute(delta) + outer_init(delta);
}

// 3.3 Mutable captures including >7-capture `.memOnly` closure on `Expr.stackalloc`!
extern \"C\" u64 test_mutable_memonly_lambda(u64 seed) {
  u64 c0 = seed + 1ULL; u64 c1 = seed + 2ULL; u64 c2 = seed + 3ULL; u64 c3 = seed + 4ULL;
  u64 c4 = seed + 5ULL; u64 c5 = seed + 6ULL; u64 c6 = seed + 7ULL; u64 c7 = seed + 8ULL;
  auto big_lam = [c0, c1, c2, c3, c4, c5, c6, c7](u64 d) mutable {
    c0 += d;
    c7 += d * 2ULL;
    return c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7;
  };
  u64 first = big_lam(5ULL);
  u64 second = big_lam(10ULL);
  return first + second;
}

// 3.4 `[&local]` by-reference captures via `Expr.stackalloc` (scalar, implicit `[&]`,
// init-ref `[&r = loc]`, function parameter `[&param]`, const local `[&cv]`, and `.sroa` struct!)
struct PairAcc {
  u64 sum;
  u64 cnt;
};

extern \"C\" u64 test_byref_local_captures(u64 param_v) {
  u64 acc = 10ULL;
  const u64 cv = 7ULL;
  PairAcc pa = {0};
  pa.sum = 3ULL;
  pa.cnt = 1ULL;
  auto add_explicit = [&acc, &cv](u64 x) { acc += x + cv; };
  auto add_implicit = [&](u64 x) {
    acc += x;
    param_v += 2ULL;
    pa.sum += x * 2ULL;
    pa.cnt += 1ULL;
  };
  u64 loc = 4ULL;
  auto bump_init_ref = [&r = loc](u64 d) { r += d; return r; };
  add_explicit(5ULL);
  add_implicit(6ULL);
  u64 lr = bump_init_ref(9ULL);
  return acc + param_v + pa.sum + pa.cnt + lr + loc;
}

// 3.5 `cpp0::function_ref<Ret(Args...)>` (CPP-LAM-3): Lean 4 kernel visitor traversal pattern!
static u64 free_double(u64 x) { return x * 2ULL; }

struct StaticOps {
  static u64 plus_nine(u64 x) { return x + 9ULL; }
};

struct WeightedFun {
  u64 * out;
  u64 weight;
  inline void operator()(u64 v) const {
    *out += v * weight;
  }
};

static void visit_arr(const u64 * data, u64 len, cpp0::function_ref<void(u64)> on_elem) {
  if (!on_elem) {
    return;
  }
  for (u64 i = 0ULL; i < len; i++) {
    on_elem(data[i]);
  }
}

static u64 apply_u64(u64 x, cpp0::function_ref<u64(u64)> f) {
  if (f == nullptr) {
    return 0ULL;
  }
  if (f != nullptr) {
    return f(x);
  }
  return 0ULL;
}

extern \"C\" u64 test_function_ref_visitor(u64 base) {
  u64 xs[4] = {0};
  xs[0] = base + 1ULL;
  xs[1] = base + 2ULL;
  xs[2] = base + 3ULL;
  xs[3] = base + 4ULL;
  u64 sum = 0ULL;
  u64 cnt = 0ULL;
  // Inline temporary capturing lambda (full-expression stackalloc lifetime!)
  visit_arr(xs, 4ULL, [&](u64 v) {
    sum += v;
    cnt += 1ULL;
  });
  // Named local capturing lambda
  u64 scale = 3ULL;
  auto scaled_acc = [&sum, scale](u64 v) { sum += v * scale; };
  cpp0::function_ref<void(u64)> ref_named = scaled_acc;
  visit_arr(xs, 4ULL, ref_named);
  // Named mutable capturing lambda (in-place state mutation via function_ref!)
  auto mut_counter = [tot = 0ULL](u64 v) mutable {
    tot += v;
    return tot;
  };
  cpp0::function_ref<u64(u64)> ref_mut = mut_counter;
  u64 m1 = apply_u64(10ULL, ref_mut);
  u64 m2 = apply_u64(25ULL, ref_mut);
  // User functor object with `operator()`
  u64 fun_out[1] = {0};
  WeightedFun wf = {0};
  wf.out = &fun_out[0];
  wf.weight = 5ULL;
  visit_arr(xs, 4ULL, wf);
  // Free function, static method, stateless lambda, generic lambda, and nullptr!
  u64 r_free = apply_u64(base, free_double);
  u64 r_stat = apply_u64(base, StaticOps::plus_nine);
  u64 r_sl = apply_u64(base, [](u64 v) -> u64 { return v + 4ULL; });
  auto gen_inc = [](auto v) { return v + 11ULL; };
  u64 r_gen = apply_u64(base, gen_inc);
  u64 r_null = apply_u64(base, nullptr);
  cpp0::function_ref<void(u64)> empty_cb = nullptr;
  visit_arr(xs, 4ULL, empty_cb);
  return sum + cnt + m1 + m2 + fun_out[0] + r_free + r_stat + r_sl + r_gen + r_null;
}

// 3.6 SA-4: Lean kernel `SmallBuf<8>` + BoringSSL `ScopedKeyBuf` RAII zeroization across
// ALL 6 exit paths (`}`, early `return`, `TRY`, `break`, `continue`, forward `goto`) + `&local`
// on `.regHandle` & `.sroa` classes!
class SmallBuf8 {
  u64 m_data[8];
  u64 m_len;
public:
  inline SmallBuf8() : m_len(0ULL) {}
  inline void push(u64 v) {
    if (m_len < 8ULL) {
      m_data[m_len] = v;
      m_len += 1ULL;
    }
  }
  inline u64 sum(void) const {
    u64 s = 0ULL;
    for (u64 i = 0ULL; i < m_len; i++) {
      s += m_data[i];
    }
    return s;
  }
};

class ScopedKeyBuf {
  u64 m_key[4];
  u64 * m_audit;
  u64 m_tag;
public:
  inline ScopedKeyBuf(u64 * audit, u64 tag, u64 seed) : m_audit(audit), m_tag(tag) {
    m_key[0] = seed;
    m_key[1] = seed + 1ULL;
    m_key[2] = seed + 2ULL;
    m_key[3] = seed + 3ULL;
  }
  inline ~ScopedKeyBuf() {
    u64 nz = 0ULL;
    for (u64 i = 0ULL; i < 4ULL; i++) {
      m_key[i] = 0ULL;
      nz += m_key[i];
    }
    if (nz == 0ULL && m_audit != nullptr) {
      *m_audit = (*m_audit) * 10ULL + m_tag;
    }
  }
  inline u64 mix(void) const {
    return m_key[0] + m_key[1] + m_key[2] + m_key[3];
  }
};

static inline expected<u64, u32> check_nonzero_u64(u64 x) {
  if (x == 0ULL) {
    return expected<u64, u32>::err(7u);
  }
  return expected<u64, u32>::ok(x * 2ULL);
}

static inline expected<u64, u32> try_path_helper(u64 * audit, u64 x) {
  ScopedKeyBuf kb(audit, 3ULL, x);
  TRY(auto v, check_nonzero_u64(x));
  return expected<u64, u32>::ok(v + kb.mix());
}

// Address-taken `.regHandle` (8B) and `.sroa` (16B) local classes promoted onto `Expr.stackalloc`!
class WordBox {
  u64 m_w;
public:
  inline WordBox(u64 w) : m_w(w) {}
  inline u64 get(void) const { return m_w; }
  inline void add(u64 d) { m_w += d; }
};

class ScopedCBB {
  u64 * m_sink;
  u64 m_acc;
public:
  inline ScopedCBB(u64 * sink, u64 init) : m_sink(sink), m_acc(init) {}
  inline ~ScopedCBB() {
    if (m_sink != nullptr) {
      *m_sink += m_acc;
    }
  }
  inline void write(u64 v) { m_acc += v; }
};

static inline void bump_word_ptr(WordBox * w, u64 d) {
  w->add(d);
}

static inline void write_cbb_ptr(ScopedCBB * cbb, u64 v) {
  cbb->write(v);
}

extern \"C\" u64 test_sa4_raii_all_exits(u64 mode, u64 x) {
  u64 audit[1] = {0};
  u64 sink[1] = {0};
  SmallBuf8 buf;
  buf.push(x);
  buf.push(x + 10ULL);
  buf.push(x + 20ULL);

  // Path 1: normal block exit `}` + `&local` on `.regHandle` & `.sroa` RAII classes!
  u64 wb_val = 0ULL;
  {
    ScopedKeyBuf g1(audit, 1ULL, x);
    WordBox wb(x + 1ULL);
    bump_word_ptr(&wb, 4ULL);
    wb_val = wb.get() + g1.mix();
    ScopedCBB cbb(&sink[0], 10ULL);
    write_cbb_ptr(&cbb, 5ULL);
  }

  // Path 2: early `return` with eval-before-dtor
  if (mode == 1ULL) {
    ScopedKeyBuf g2(audit, 2ULL, x);
    return g2.mix() + audit[0] + sink[0];
  }

  // Path 3: `TRY` error exit (mode == 2 passes 0ULL -> err, triggering ~ScopedKeyBuf!)
  auto tres = try_path_helper(&audit[0], mode == 2ULL ? 0ULL : x + 1ULL);
  u64 tval = tres.is_ok() ? tres.value_unchecked() : static_cast<u64>(tres.error_unchecked());

  // Path 4 & 5: loop `continue` and `break` inside stackalloc RAII scope
  u64 lsum = 0ULL;
  for (u64 i = 0ULL; i < 4ULL; i++) {
    ScopedKeyBuf gl(audit, 4ULL, i);
    if (i == 1ULL) {
      continue;
    }
    if (i == 3ULL) {
      break;
    }
    lsum += gl.mix();
  }

  // Path 6: forward `goto` leaving nested `.memOnly` RAII scope
  {
    ScopedKeyBuf gg(audit, 5ULL, x);
    if (mode == 3ULL) {
      goto after_goto;
    }
    lsum += gg.mix();
  }
after_goto:
  return buf.sum() + wb_val + tval + lsum + audit[0] + sink[0];
}

} // namespace lam23
"

namespace ParitySuite
  run_cmd elabCpp0Module (some `parMod) (emitWf := true) (pruneInline := true) parityCpp0Src
end ParitySuite

/-! ## 4. Fail-Closed Negative Diagnostic Guards (`CPP-LAM-2/3`, `SA-4`, `INL-2`) -/

section NegativeGuards

-- 4.1 Returning closure capturing `[&local]` by reference REJECTED
#guard errContains (compileCpp0ToC0 "
auto bad_ret_ref_lam(void) {
  u32 acc = 0u;
  auto f = [&acc](u32 x) { return acc + x; };
  return f;
}
") "dangling stack capture"

-- 4.2 Returning implicit `[&]` closure capturing stack local REJECTED
#guard errContains (compileCpp0ToC0 "
auto bad_ret_def_ref_lam(void) {
  u32 acc = 1u;
  return [&](u32 x) { return acc + x; };
}
") "dangling stack capture"

-- 4.3 Returning promoted `[&local]` reference variable as `u32 &` REJECTED
#guard errContains (compileCpp0ToC0 "
u32 & bad_ret_promoted_ref(void) {
  u32 acc = 1u;
  auto f = [&acc](u32 x) { acc += x; };
  f(2u);
  return acc;
}
") "dangling reference"

-- 4.4 Returning stack-derived pointer `&local` or local array REJECTED
#guard errContains (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad_ret_ptr(void) {
  S s = {0};
  return &s;
}
") "dangling stack pointer"

#guard errContains (compileCpp0ToC0 "
u64 * bad_ret_arr(void) {
  u64 arr[4] = {0};
  return arr;
}
") "dangling stack pointer"

-- 4.5 Storing `&local` through non-local pointer parameter REJECTED
#guard errContains (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
void bad_store_ptr(S ** out) {
  S s = {0};
  *out = &s;
}
") "dangling pointer"

-- 4.6 Binding `cpp0::function_ref` variable directly to temporary capturing lambda REJECTED
#guard errContains (compileCpp0ToC0 "
u32 bad_temp_fnref(u32 a) {
  cpp0::function_ref<u32(u32)> r = [a](u32 x) { return a + x; };
  return r(1u);
}
") "temporary capturing callable"

-- 4.7 Returning `cpp0::function_ref` bound to a local capturing lambda REJECTED
#guard errContains (compileCpp0ToC0 "
cpp0::function_ref<u32(u32)> bad_ret_fnref(u32 a) {
  auto f = [a](u32 x) { return a + x; };
  cpp0::function_ref<u32(u32)> r = f;
  return r;
}
") "dangling stack reference"

-- 4.8 `cpp0::function_ref` exceeding 6 GPRs (6 explicit args + 1 void* env = 7 GPRs) REJECTED
#guard errContains (compileCpp0ToC0 "
u32 bad_fnref_7gpr(cpp0::function_ref<u32(u32, u32, u32, u32, u32, u32)> cb) {
  return cb(1u, 2u, 3u, 4u, 5u, 6u);
}
") "6-register call_table ABI ceiling"

-- 4.9 Mutating `const` local variable captured via `[&c]` REJECTED
#guard errContains (compileCpp0ToC0 "
u32 bad_const_byref(void) {
  const u32 c = 5u;
  auto f = [&c](void) { c = 6u; };
  f();
  return c;
}
") "pointer to const"

-- 4.10 Binding `const` `mutable` lambda to `cpp0::function_ref` REJECTED
#guard errContains (compileCpp0ToC0 "
u32 apply_r(cpp0::function_ref<u32(u32)> f) { return f(1u); }
u32 bad_const_mut_fnref(void) {
  const auto f = [n = 0u](u32 d) mutable { n += d; return n; };
  return apply_r(f);
}
") "cannot bind const callable"

-- 4.11 Conflicting inline attributes REJECTED
#guard errContains (compileCpp0ToC0 "
[[gnu::always_inline, gnu::noinline]] u32 bad_inl1(u32 x) { return x; }
") "conflicting inline attributes"

#guard errContains (compileCpp0ToC0 "
__attribute__((always_inline, cold)) u32 bad_inl2(u32 x) { return x; }
") "conflicting inline attributes"

-- 4.12 Forwarding reference `auto &&` lambda param REJECTED
#guard errContains (compileCpp0ToC0 "
void bad_fwd(void) { auto f = [](auto && x) { return x; }; }
") "forwarding reference 'auto &&'"

end NegativeGuards

/-! ## 5. Formal `FrameCalc` Separation-Logic WP Proofs (`<= std3`) -/

namespace WpSuite

cpp0_decl! (wf := true, prune_inline := true) wpMod "
class ScopedZeroize {
  u64 m_key[4];
public:
  inline ScopedZeroize(u64 seed) {
    m_key[0] = seed;
    m_key[1] = seed + 1ULL;
    m_key[2] = seed + 2ULL;
    m_key[3] = seed + 3ULL;
  }
  inline ~ScopedZeroize() {
    m_key[0] = 0ULL;
    m_key[1] = 0ULL;
    m_key[2] = 0ULL;
    m_key[3] = 0ULL;
  }
  inline u64 digest(void) const {
    return m_key[0] + m_key[1] + m_key[2] + m_key[3];
  }
};

// 5.1 `.memOnly` stack-allocated cryptographic zeroization across early & normal return!
extern \"C\" u64 wp_scoped_zeroize(u64 seed, u64 early) {
  ScopedZeroize sz(seed);
  if (early != 0ULL) {
    return seed + 10ULL;
  }
  return sz.digest();
}

// 5.2 `[&acc]` stack-allocated capturing lambda via `Expr.stackalloc`!
extern \"C\" u64 wp_ref_capture_lambda(u64 init, u64 x) {
  u64 acc = init;
  auto add = [&acc](u64 d) { acc += d; };
  add(x);
  add(5ULL);
  return acc;
}

// 5.3 `cpp0::function_ref<u64(u64)>` `call_table` dispatch over stack-allocated capturing lambda!
static inline u64 call_fnref_once(u64 x, cpp0::function_ref<u64(u64)> cb) {
  return cb(x);
}

extern \"C\" u64 wp_fnref_stack_dispatch(u64 bias, u64 x) {
  auto add_b = [bias](u64 v) -> u64 { return v + bias; };
  return call_fnref_once(x, add_b);
}
"

private def Cells64 : (k : Nat) → BitVec 64 →
    Tup (fun _ => BitVec 64) (List.replicate k ()) → Mem 64 → Prop
  | 0, p, () => bytes p []
  | 1, p, (v, ()) => cell64 p v
  | k + 2, p, (v, vs) => cell64 p v ⋆ Cells64 (k + 1) (p + 8#64) vs

private theorem bytes_to_cells64 :
    ∀ (k : Nat) {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64},
      k ≤ 8 → bs.length = 8 * k → (R ⋆ bytes p bs) m →
      ∃ vs : Tup (fun _ => BitVec 64) (List.replicate k ()), (R ⋆ Cells64 k p vs) m
  | 0, _, bs, _, _, _, hlen, hm => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    exact ⟨(), hm⟩
  | 1, p, bs, R, m, _, hlen, hm =>
    ⟨(BitVec.ofInt 64 (Int.ofBytes bs), ()),
      Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ hb => FC.cell64_of_bytes p bs hlen _ hb) hm⟩
  | k + 2, p, bs, R, m, _, hlen, hm => by
    have hsplit := FC.bytes_prefix p bs 8 (by omega) (by omega)
    have ht : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
    have hd : (bs.drop 8).length = 8 * (k + 1) := by rw [List.length_drop]; omega
    have hm1 : ((R ⋆ cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8)))) ⋆
        bytes (p + 8#64) (bs.drop 8)) m := by
      have h0 : (R ⋆ (bytes p (bs.take 8) ⋆ bytes (p + 8#64) (bs.drop 8))) m := by
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
        rwa [hsplit] at hb
      have h1 : (R ⋆ (cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))) ⋆
          bytes (p + 8#64) (bs.drop 8))) m :=
        Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ => Std.ExtHashMap.sep_mono
            (fun _ hb => FC.cell64_of_bytes p (bs.take 8) ht _ hb) (fun _ h => h)) h0
      exact sep_cast h1 (by ac_rfl)
    obtain ⟨vs, hm2⟩ := bytes_to_cells64 (k + 1) (by omega) hd hm1
    refine ⟨(BitVec.ofInt 64 (Int.ofBytes (bs.take 8)), vs), ?_⟩
    show (R ⋆ (cell64 p _ ⋆ Cells64 (k + 1) (p + 8#64) vs)) m
    exact sep_cast hm2 (by ac_rfl)

private theorem cells64_to_bytes :
    ∀ (k : Nat) {p : BitVec 64}
      (vs : Tup (fun _ => BitVec 64) (List.replicate k ()))
      {R : Mem 64 → Prop} {m : Mem 64},
      k ≤ 8 → (R ⋆ Cells64 k p vs) m →
      ∃ bs : List UInt8, bs.length = 8 * k ∧ (R ⋆ bytes p bs) m
  | 0, _, (), _, _, _, hm => ⟨[], rfl, hm⟩
  | 1, _, (v, ()), _, _, _, hm =>
    ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hm⟩
  | k + 2, p, (v, vs), R, m, _, hm => by
    have hm0 : (R ⋆ (cell64 p v ⋆ Cells64 (k + 1) (p + 8#64) vs)) m := hm
    have hm1 : ((R ⋆ bytes p (Int.toBytes 8 v.toInt)) ⋆ Cells64 (k + 1) (p + 8#64) vs) m :=
      sep_cast hm0 (by unfold cell64; ac_rfl)
    obtain ⟨bsRest, hlenR, hm2⟩ := cells64_to_bytes (k + 1) vs (by omega) hm1
    refine ⟨Int.toBytes 8 v.toInt ++ bsRest,
      by simp [Int.toBytes_length, hlenR]; omega, ?_⟩
    have hm3 : (R ⋆ (bytes p (Int.toBytes 8 v.toInt) ⋆ bytes (p + 8#64) bsRest)) m :=
      sep_cast hm2 (by ac_rfl)
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm3
    exact FC.bytes_append_imp_len p (Int.toBytes 8 v.toInt) bsRest 8
      (Int.toBytes_length 8 v.toInt)
      (by simp [Int.toBytes_length, hlenR]; omega) m' hb

private theorem zero_cells64_to_zero_bytes (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (R ⋆ Cells64 4 p (0#64, 0#64, 0#64, 0#64, ())) m) :
    (R ⋆ bytes p (List.replicate 32 0)) m := by
  have hz8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
  have hm1 : (R ⋆ (bytes p (List.replicate 8 0) ⋆
      (bytes (p + 8#64) (List.replicate 8 0) ⋆
        (bytes (p + 8#64 + 8#64) (List.replicate 8 0) ⋆
          bytes (p + 8#64 + 8#64 + 8#64) (List.replicate 8 0))))) m := by
    simpa only [Cells64, cell64, bytes, hz8] using hm
  have h16 : List.replicate 8 (0 : UInt8) ++ List.replicate 8 (0 : UInt8) =
      List.replicate 16 (0 : UInt8) := rfl
  have h24 : List.replicate 8 (0 : UInt8) ++ List.replicate 16 (0 : UInt8) =
      List.replicate 24 (0 : UInt8) := rfl
  have h32 : List.replicate 8 (0 : UInt8) ++ List.replicate 24 (0 : UInt8) =
      List.replicate 32 (0 : UInt8) := rfl
  have hjoin1 : ∀ m', (bytes (p + 8#64 + 8#64) (List.replicate 8 0) ⋆
      bytes (p + 8#64 + 8#64 + 8#64) (List.replicate 8 0)) m' →
      bytes (p + 8#64 + 8#64) (List.replicate 16 0) m' := fun m' hb => by
    have h := FC.bytes_append_imp_len (p + 8#64 + 8#64) (List.replicate 8 0)
      (List.replicate 8 0) 8 (by decide) (by decide) m' hb
    rwa [h16] at h
  have hjoin2 : ∀ m', (bytes (p + 8#64) (List.replicate 8 0) ⋆
      bytes (p + 8#64 + 8#64) (List.replicate 16 0)) m' →
      bytes (p + 8#64) (List.replicate 24 0) m' := fun m' hb => by
    have h := FC.bytes_append_imp_len (p + 8#64) (List.replicate 8 0)
      (List.replicate 16 0) 8 (by decide) (by decide) m' hb
    rwa [h24] at h
  have hjoin3 : ∀ m', (bytes p (List.replicate 8 0) ⋆
      bytes (p + 8#64) (List.replicate 24 0)) m' →
      bytes p (List.replicate 32 0) m' := fun m' hb => by
    have h := FC.bytes_append_imp_len p (List.replicate 8 0)
      (List.replicate 24 0) 8 (by decide) (by decide) m' hb
    rwa [h32] at h
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb =>
    hjoin3 m' (Std.ExtHashMap.sep_mono (fun _ h => h) (fun m'' hb2 =>
      hjoin2 m'' (Std.ExtHashMap.sep_mono (fun _ h => h) hjoin1 hb2)) hb)) hm1

private theorem reclaim_cells64 (k : Nat) {p : BitVec 64}
    (vs : Tup (fun _ => BitVec 64) (List.replicate k ()))
    {H' Goal : Mem 64 → Prop} {m_out : Mem 64}
    (hle : k ≤ 8) (hm : (H' ⋆ Cells64 k p vs) m_out)
    (hcont : ∀ m', H' m' → Goal m') :
    ∃ m', (Eq m' ⋆ region p (8 * k)) m_out ∧ Goal m' := by
  obtain ⟨bs, hlen, hmb⟩ := cells64_to_bytes k vs hle hm
  exact reclaim_memOnly_frame hmb hlen hcont

def zeroizeExpected (seed early : BitVec 64) : BitVec 64 :=
  if early ≠ 0#64 then seed + 10#64 else 4#64 * seed + 6#64

-- Theorem 5.1: Proves `ScopedZeroize` computes `zeroizeExpected` AND writes exact
-- `List.replicate 32 0` across all 32 stack bytes before `Expr.stackalloc` reclamation on
-- BOTH the early-return branch AND the normal-return branch!
theorem wp_scoped_zeroize_spec (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (seed early : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (zeroizeExpected seed early, ()) m) :
    Func.wpRoInd ro Γ Ψ wp_scoped_zeroize_body (seed, early, ()) m Q X := by
  dsimp only [Func.wpRoInd, wp_scoped_zeroize_body]
  refine head_wpRoInd_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro p bs _ hlen _hdisjRo m1 hm1 done hdone
  obtain ⟨⟨k0, k1, k2, k3, ⟨⟩⟩, hmCells⟩ := bytes_to_cells64 4 (by decide) hlen hm1
  clear hm1
  dsimp only [Cells64] at hmCells
  sym =>
    fsteps
    · tactic =>
        -- Early return branch: `early ≠ 0`, `~ScopedZeroize()` wiped all 32 stack bytes to 0!
        have hzero : (Eq m ⋆ bytes p (List.replicate 32 0)) _ :=
          zero_cells64_to_zero_bytes p
            (by dsimp only [Cells64]; exact sep_cast (by assumption) (by ac_rfl))
        refine reclaim_memOnly_frame hzero (by decide) ?_
        intro m' hm'
        subst hm'
        dsimp only [wpRoInd, vals, Arg.val]
        have hne : early ≠ 0#64 := hc
        have hev : zeroizeExpected seed early = seed + 10#64 := by
          unfold zeroizeExpected
          exact ite_eq_left_iff.mpr fun h => absurd hne h
        change Q (seed + 10#64, ()) m
        rw [← hev]
        exact hQ
    · tactic =>
        -- Normal return branch: `early = 0`, `~ScopedZeroize()` wiped all 32 stack bytes to 0!
        have hzero : (Eq m ⋆ bytes p (List.replicate 32 0)) _ :=
          zero_cells64_to_zero_bytes p
            (by dsimp only [Cells64]; exact sep_cast (by assumption) (by ac_rfl))
        refine reclaim_memOnly_frame hzero (by decide) ?_
        intro m' hm'
        subst hm'
        dsimp only [wpRoInd, vals, Arg.val]
        have heq0 : early = 0#64 := Classical.not_not.mp hc
        have hsum : seed + (seed + 1#64) + (seed + 2#64) + (seed + 3#64) =
            zeroizeExpected seed early := by
          simp only [zeroizeExpected, heq0, ne_eq, not_true_eq_false, ↓reduceIte]
          bv_omega
        rw [hsum]
        exact hQ

-- Theorem 5.2: Proves `[&acc]` capturing lambda on `Expr.stackalloc` computes `init + x + 5`
-- and cleanly reclaims its 8-byte stack slot (`m' = m`)!
theorem wp_ref_capture_lambda_spec (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (init x : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (init + x + 5#64, ()) m) :
    Func.wpRoInd ro Γ Ψ wp_ref_capture_lambda_body (init, x, ()) m Q X := by
  dsimp only [Func.wpRoInd, wp_ref_capture_lambda_body]
  refine head_wpRoInd_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro p bs _ hlen _hdisjRo m1 hm1 done hdone
  obtain ⟨⟨a0, ⟨⟩⟩, hmCell⟩ := bytes_to_cells64 1 (by decide) hlen hm1
  clear hm1
  dsimp only [Cells64] at hmCell
  sym =>
    fsteps
    tactic =>
      refine reclaim_cells64 1 (init + x + 5#64, ()) (H' := Eq m) (by decide) ?_ ?_
      · dsimp only [Cells64]; exact sep_cast (by assumption) (by ac_rfl)
      · intro m' hm'
        subst hm'
        dsimp only [wpRoInd, vals, Arg.val]
        exact hQ

-- Theorem 5.3: Proves `cpp0::function_ref<u64(u64)>` (`Expr.callInd` + `Expr.stackalloc`
-- capturing lambda) dispatches through the erased `void *` thunk and reclaims the closure slot!
def fnRefSlotSpec : Nat → Spec [i64, i64] [i64]
  | 0 => fun (envPtr, v, ()) m Q _ =>
      ∃ (bias : BitVec 64) (R : Mem 64 → Prop),
        (cell64 envPtr bias ⋆ R) m ∧
        Q (v + bias, ()) m
  | _ => fun _ _ _ _ => False

theorem fnref_thunk0_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (envPtr v : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : fnRefSlotSpec 0 (envPtr, v, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ __cpp0_fnref_th_tu0_u64__1_u64_0_body (envPtr, v, ()) m Q X := by
  rcases h with ⟨bias, R, hm, hQ⟩
  dsimp only [Func.wpRoInd, __cpp0_fnref_th_tu0_u64__1_u64_0_body]
  sym =>
    fsteps

theorem wp_fnref_stack_dispatch_spec (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTh : ∃ thPc, ro.codeAddr "__cpp0_fnref_th_tu0_u64__1_u64_0" = some thPc ∧
      ∀ xs m' Q' X', fnRefSlotSpec 0 xs m' Q' X' → Ψ thPc [i64, i64] [i64] xs m' Q' X')
    (bias x : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (x + bias, ()) m) :
    Func.wpRoInd ro Γ Ψ wp_fnref_stack_dispatch_body (bias, x, ()) m Q X := by
  rcases hTh with ⟨thPc, hThAddr, hΨ⟩
  dsimp only [Func.wpRoInd, wp_fnref_stack_dispatch_body]
  refine head_wpRoInd_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro p bs _ hlen _hdisjRo m1 hm1 done hdone
  obtain ⟨⟨c0, ⟨⟩⟩, hmCell⟩ := bytes_to_cells64 1 (by decide) hlen hm1
  clear hm1
  dsimp only [Cells64] at hmCell
  sym =>
    fsteps
    fcall_ind hΨ
    · tactic =>
        refine ⟨bias, Eq m, sep_cast (by assumption) (by ac_rfl), ?_⟩
        sym =>
          fsteps
          tactic =>
            refine reclaim_cells64 1 (bias, ()) (H' := Eq m) (by decide) ?_ ?_
            · dsimp only [Cells64]; exact sep_cast (by assumption) (by ac_rfl)
            · intro m' hm'
              subst hm'
              dsimp only [wpRoInd, vals, Arg.val]
              exact hQ

def wpSuiteEnv (ro : RoState) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "__cpp0_fnref_th_tu0_u64__1_u64_0", [.bits 64, .bits 64], [.bits 64] =>
      fnRefSlotSpec 0 xs m Q X
  | "wp_scoped_zeroize", [.bits 64, .bits 64], [.bits 64] =>
      Q (zeroizeExpected xs.1 xs.2.1, ()) m
  | "wp_ref_capture_lambda", [.bits 64, .bits 64], [.bits 64] =>
      Q (xs.1 + xs.2.1 + 5#64, ()) m
  | "wp_fnref_stack_dispatch", [.bits 64, .bits 64], [.bits 64] =>
      (∃ thPc, ro.codeAddr "__cpp0_fnref_th_tu0_u64__1_u64_0" = some thPc) ∧
      Q (xs.2.1 + xs.1, ()) m
  | _, _, _ => False

def wpSuiteΨ (ro : RoState) : CodeSpecEnv := fun p as bs xs m Q X =>
  ∃ f, ro.codeAddr f = some p ∧ wpSuiteEnv ro f as bs xs m Q X

theorem wpSuite_conforms (ro : RoState) : CodeSpec.Conforms ro (wpSuiteEnv ro) (wpSuiteΨ ro) :=
  fun f _p hp _as _bs _xs _m _Q _X hspec => ⟨f, hp, hspec⟩

theorem wpMod_acyclic : wpMod_module.checkAcyclic = true := by decide

theorem wpMod_ok : ModuleOkRoInd wpSuiteEnv wpSuiteΨ wpMod_module := by
  refine ⟨Module.allNamesNodup_of_checkAllNamesNodup (by decide),
    Module.rodataWf_of_checkRodataWf (by decide),
    fun ro _hro hConf pre fn post hsplit => ?_⟩
  have hwfAll := wpMod_fns_wf
  have hroOk : ∀ f ∈ wpMod_module.fns, f.roOk wpMod_module.roNames := fun f hf => by
    simp only [wpMod_module, wpMod_fns, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      exact Fn.roOk_of_checkRoOk (roNames := wpMod_module.roNames) (fn := _) (by decide)
  have hpre : pre = [] ∨ pre = [wp_scoped_zeroize] ∨
      pre = [wp_scoped_zeroize, wp_ref_capture_lambda] ∨
      pre = [wp_scoped_zeroize, wp_ref_capture_lambda, wp_fnref_stack_dispatch] := by
    have hlen : pre.length + (fn :: post).length = wpMod_module.fns.length := by
      simpa [List.length_append] using (congrArg List.length hsplit).symm
    have hlt : pre.length ≤ 3 := by simp [wpMod_module, wpMod_fns] at hlen; omega
    rcases pre with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | fRest⟩⟩⟩
    · exact .inl rfl
    · have := congrArg (·[0]?) hsplit
      simp only [wpMod_module, wpMod_fns, List.getElem?_cons_zero] at this
      cases this; exact .inr (.inl rfl)
    · have h0 := congrArg (·[0]?) hsplit; have h1 := congrArg (·[1]?) hsplit
      simp only [wpMod_module, wpMod_fns, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h0 h1
      cases h0; cases h1; exact .inr (.inr (.inl rfl))
    · have h0 := congrArg (·[0]?) hsplit; have h1 := congrArg (·[1]?) hsplit
      have h2 := congrArg (·[2]?) hsplit
      simp only [wpMod_module, wpMod_fns, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h0 h1 h2
      cases h0; cases h1; cases h2; exact .inr (.inr (.inr rfl))
    · simp at hlt
  rcases hpre with rfl | rfl | rfl | rfl
  · obtain ⟨rfl, _⟩ : wp_scoped_zeroize = fn ∧ _ := by
      simpa [wpMod_module, wpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [wpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [wpMod_module, wpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨s, er, ⟨⟩⟩
    exact wp_scoped_zeroize_spec ro (wpSuiteEnv ro) (wpSuiteΨ ro) s er m Q X hspec
  · obtain ⟨rfl, _⟩ : wp_ref_capture_lambda = fn ∧ _ := by
      simpa [wpMod_module, wpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [wpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [wpMod_module, wpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨i, x, ⟨⟩⟩
    exact wp_ref_capture_lambda_spec ro (wpSuiteEnv ro) (wpSuiteΨ ro) i x m Q X hspec
  · obtain ⟨rfl, _⟩ : wp_fnref_stack_dispatch = fn ∧ _ := by
      simpa [wpMod_module, wpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [wpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [wpMod_module, wpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨b, x, ⟨⟩⟩
    rcases hspec with ⟨⟨thPc, hThAddr⟩, hQ⟩
    exact wp_fnref_stack_dispatch_spec ro (wpSuiteEnv ro) (wpSuiteΨ ro)
      ⟨thPc, hThAddr, fun xs' m' Q' X' hs =>
        hConf "__cpp0_fnref_th_tu0_u64__1_u64_0" thPc hThAddr [i64, i64] [i64] xs' m' Q' X' hs⟩
      b x m Q X hQ
  · obtain ⟨rfl, _⟩ : __cpp0_fnref_th_tu0_u64__1_u64_0 = fn ∧ _ := by
      simpa [wpMod_module, wpMod_fns] using hsplit
    refine ⟨hwfAll _ (by simp [wpMod_fns]), Fn.callsOk_of_checkCallsOk (by decide),
      hroOk _ (by simp [wpMod_module, wpMod_fns]), fun xs m Q X hspec => ?_⟩
    rcases xs with ⟨e, v, ⟨⟩⟩
    exact fnref_thunk0_wp ro (wpSuiteEnv ro) (wpSuiteΨ ro) e v m Q X hspec

end WpSuite

/-! ## 6. 3-Way Live Differential Parity: `FlatInterp` vs `PrintC` ASan+UBSan vs Host `clang++` -/

section ParityEval

private def runParGen (a : BitVec 32) (b : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_generic_lambdas.name [i32, i64] [i64] (a, b, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runParNested (s salt d : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_nested_lambdas.name [i64, i64, i64] [i64] (s, salt, d, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runParMutMem (seed : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_mutable_memonly_lambda.name [i64] [i64] (seed, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runParByRef (v : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_byref_local_captures.name [i64] [i64] (v, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runParFnRef (base : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_function_ref_visitor.name [i64] [i64] (base, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runParSa4 (mode x : BitVec 64) : Option (BitVec 64) :=
  match interpModuleRoFullAuto ParitySuite.parMod_module 20000
      ParitySuite.test_sa4_raii_all_exits.name [i64, i64] [i64] (mode, x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def parityExpectedVec : List (Option Nat) :=
  [ (runParGen 4#32 100#64).map (·.toNat)
  , (runParNested 7#64 3#64 5#64).map (·.toNat)
  , (runParMutMem 10#64).map (·.toNat)
  , (runParByRef 20#64).map (·.toNat)
  , (runParFnRef 5#64).map (·.toNat)
  , (runParSa4 0#64 6#64).map (·.toNat)
  , (runParSa4 1#64 6#64).map (·.toNat)
  , (runParSa4 2#64 6#64).map (·.toNat)
  , (runParSa4 3#64 6#64).map (·.toNat)
  ]

#guard parityExpectedVec.all (·.isSome)

private def parityDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "void c0_abort(uint32_t ln) { (void)ln; abort(); }\n" ++
  "extern uint64_t test_generic_lambdas(uint32_t, uint64_t);\n" ++
  "extern uint64_t test_nested_lambdas(uint64_t, uint64_t, uint64_t);\n" ++
  "extern uint64_t test_mutable_memonly_lambda(uint64_t);\n" ++
  "extern uint64_t test_byref_local_captures(uint64_t);\n" ++
  "extern uint64_t test_function_ref_visitor(uint64_t);\n" ++
  "extern uint64_t test_sa4_raii_all_exits(uint64_t, uint64_t);\n" ++
  "int main(void) {\n" ++
  "  printf(\"%llu %llu %llu %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)test_generic_lambdas(4u, 100ULL),\n" ++
  "    (unsigned long long)test_nested_lambdas(7ULL, 3ULL, 5ULL),\n" ++
  "    (unsigned long long)test_mutable_memonly_lambda(10ULL),\n" ++
  "    (unsigned long long)test_byref_local_captures(20ULL),\n" ++
  "    (unsigned long long)test_function_ref_visitor(5ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(0ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(1ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(2ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(3ULL, 6ULL));\n" ++
  "  return 0;\n" ++
  "}\n"

private def parityDriverCpp : String :=
  parityCpp0Src ++ "\n" ++
  "#include <stdio.h>\n" ++
  "using namespace lam23;\n" ++
  "int main(void) {\n" ++
  "  printf(\"%llu %llu %llu %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)test_generic_lambdas(4u, 100ULL),\n" ++
  "    (unsigned long long)test_nested_lambdas(7ULL, 3ULL, 5ULL),\n" ++
  "    (unsigned long long)test_mutable_memonly_lambda(10ULL),\n" ++
  "    (unsigned long long)test_byref_local_captures(20ULL),\n" ++
  "    (unsigned long long)test_function_ref_visitor(5ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(0ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(1ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(2ULL, 6ULL),\n" ++
  "    (unsigned long long)test_sa4_raii_all_exits(3ULL, 6ULL));\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.MetaM Unit from do
  let cSrc ← match PrintC.ppTModule ParitySuite.parMod_module with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule failed on parMod_module: {e}"
  let want := String.intercalate " " (parityExpectedVec.map fun o => toString (o.getD 0))
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_lam23_sa4_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "par_mod.c"
    let drvC := dir / "par_drv.c"
    let binC := dir / "par_c_asan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvC parityDriverC
    let _ ← runCmdIO "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-Wno-unused-function", "-Wno-unused-label", "-Wno-unused-variable"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvC.toString, "-o", binC.toString ]
    let gotC := (← runCmdIO binC.toString #[]).trimAscii.toString
    unless gotC == want do
      throwError "PrintC ASan+UBSan mismatch:\n  PrintC: {gotC}\n  FlatInterp: {want}"
    -- Host C++17 parity check with `cpp0.h` under ASan + UBSan!
    let cppFile := dir / "par_host.cpp"
    let binCpp := dir / "par_cpp_asan"
    IO.FS.writeFile cppFile parityDriverCpp
    let _ ← runCmdIO "/usr/bin/g++"
      #[ "-std=c++17", "-O2", "-Wall", "-Wextra", "-Wno-unused-function"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Frontend/C0/Cpp", "-I", "LeanQbe/T/Frontend/C0"
       , cppFile.toString, "-o", binCpp.toString ]
    let gotCpp := (← runCmdIO binCpp.toString #[]).trimAscii.toString
    unless gotCpp == want do
      throwError "Host C++17 mismatch vs FlatInterp:\n  Host C++17: {gotCpp}\n  FlatInterp: {want}"
  finally
    IO.FS.removeDirAll dir

end ParityEval

/-! ## 7. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 R84P11Suite.r84Mod_fns_wf
#assert_std3 R84P11Suite.r84DerefMod_fns_wf
#assert_std3 R84P11Suite.r84LamMod_fns_wf
#assert_std3 R84P11Suite.r84FnPtrMod_fns_wf
#assert_std3 Inl2Suite.inlMod_fns_wf
#assert_std3 ParitySuite.parMod_fns_wf
#assert_std3 WpSuite.wpMod_fns_wf
#assert_std3 WpSuite.wp_scoped_zeroize_spec
#assert_std3 WpSuite.wp_ref_capture_lambda_spec
#assert_std3 WpSuite.fnref_thunk0_wp
#assert_std3 WpSuite.wp_fnref_stack_dispatch_spec
#assert_std3 WpSuite.wpSuite_conforms
#assert_std3 WpSuite.wpMod_acyclic
#assert_std3 WpSuite.wpMod_ok
#assert_std3 LeanQbe.T.Frontend.C0.Cpp.wfCheck_applyInlineHintsTFlat
#assert_std3 LeanQbe.T.Frontend.C0.Cpp.wfCheck_applyInlineHintsTBlocks

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``R84P11Suite.r84Mod_fns_wf
    , ``R84P11Suite.r84DerefMod_fns_wf
    , ``R84P11Suite.r84LamMod_fns_wf
    , ``R84P11Suite.r84FnPtrMod_fns_wf
    , ``Inl2Suite.inlMod_fns_wf
    , ``ParitySuite.parMod_fns_wf
    , ``WpSuite.wpMod_fns_wf
    , ``WpSuite.wp_scoped_zeroize_spec
    , ``WpSuite.wp_ref_capture_lambda_spec
    , ``WpSuite.fnref_thunk0_wp
    , ``WpSuite.wp_fnref_stack_dispatch_spec
    , ``WpSuite.wpSuite_conforms
    , ``WpSuite.wpMod_acyclic
    , ``WpSuite.wpMod_ok
    , ``LeanQbe.T.Frontend.C0.Cpp.wfCheck_applyInlineHintsTFlat
    , ``LeanQbe.T.Frontend.C0.Cpp.wfCheck_applyInlineHintsTBlocks
    ]
end

end LeanQbeTest.T.Cpp0Lam23StackAllocTest
