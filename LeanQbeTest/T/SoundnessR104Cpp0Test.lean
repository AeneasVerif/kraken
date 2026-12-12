/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R104 C++0 Soundness Regression & Adversarial Suite (`SoundnessR104Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
`C0Heap` zero-leak / zero-double-free verification, IR parameter ABI guards, fail-closed
semantic `errHas` negative guards, `0` X64/Arm64 imports, and `#assert_std3` axiom audit
closing 100% of Audit R104's C++0 findings (`P0-6..P0-11`, `P1-8..P1-10`):
- `[R104 P0-6]`: `ConstRefAlias.methodRetTempTags` & `StackAllocPrepInfer` namespace shadowing
  and `localAliases` resolution.
- `[R104 P0-7]`: `std::span` subscript, increment, `at()`, `subspan()`, `first()`, `last()`
  blocking `fromConstPtrInt` laundering.
- `[R104 P0-8]`: By-value `.regHandle` struct casts (`(MutHolder)(ch)` / `(u64)(ch)`) rejected.
- `[R104 P0-9]`: Constructor `T &` parameter escape checks resolving bare `ctor.mangledName`.
- `[R104 P0-10]`: Direct `pb.p` deref, arrow, method call, `std::move(*pb.p)`, `r.p`,
  `outer.pb.p`, and `pbp->p` alias checking.
- `[R104 P0-11]`: Stale `"pb.p"` invalidation across `PtrBox **`, ternary, decayed
  `PtrBox * arr[2]`, and fail-closed `mayAliasUnknown` UAM reads.
- `[R104 P1-8]`: Unchecked `Base * -> const DerivedMut *` / `DerivedInt *` downcast rejection.
- `[R104 P1-9]`: Constructor nested `this->sub.box = out1` escape summary propagation.
- `[R104 P1-10]`: `OverloadRank` routing for class method overloads alongside `std::span` /
  `std::optional` siblings.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR104Cpp0Test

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
    throwError "SoundnessR104Cpp0Test leaked arch imports: {arch.toList}"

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
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def fnLastParamIs (fns : List Fn) (nm : String) (ty : Ty) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as.getLast? == some ty
  | none => false

private def fnLastParamIsI64 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i64

private def fnLastParamIsI32 (fns : List Fn) (nm : String) : Bool :=
  fnLastParamIs fns nm i32

/-! ## 1. Positive Runtime Parity Module (`P0-6..P0-10`, `P1-8..P1-10`) -/

cpp0_decl! (wf := true, prune_inline := true) r104_cpp_mod "
// =========================================================================
// [R104 P0-6] Namespace shadowing & localAliases in `methodRetTempTags`
// =========================================================================
struct UnrelatedVal104 {
  u32 value() const { return 0u; }
};

struct Box {
  u64 raw;
  inline Box(u64 r) : raw(r) {}
  inline std::optional<u32> get() const { return std::optional<u32>(5u); }
};

static inline std::optional<u32> get_box(u64 raw) {
  (void)raw;
  return std::optional<u32>(5u);
}

using LocalOpt = std::optional<u32>;

u32 p06_pure_global_control(const std::optional<u32> & opt, const u32 & h) {
  u32 a = h;
  u32 v = opt.value();
  return a * 100u + h + v - v; // 707 (MUST stay i32 valueReg!)
}

namespace ns_r104 {
  struct DirtyRaii {
    u64 raw;
    inline DirtyRaii(u64 r) : raw(r) {}
    inline DirtyRaii(const DirtyRaii & o) : raw(o.raw) {}
    inline ~DirtyRaii() {
      if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
    }
  };

  struct Box {
    u64 raw;
    inline Box(u64 r) : raw(r) {}
    inline std::optional<DirtyRaii> get() const {
      return std::optional<DirtyRaii>(DirtyRaii(raw));
    }
  };

  static inline std::optional<DirtyRaii> get_box(u64 raw) {
    return std::optional<DirtyRaii>(DirtyRaii(raw));
  }

  u32 p06_shadow_member_opt(const Box * bp, const u32 & h) {
    u32 a = h;
    (void)bp->get().value();
    return a * 100u + h; // MUST be 799 (i64 memPtr!)
  }

  u32 p06_shadow_fn_opt(u64 raw, const u32 & h) {
    u32 a = h;
    (void)get_box(raw).value();
    return a * 100u + h; // MUST be 799 (i64 memPtr!)
  }

  u32 p06_local_using_opt(u64 raw, const u32 & h) {
    using LocalOpt = std::optional<DirtyRaii>;
    u32 a = h;
    {
      LocalOpt o = std::optional<DirtyRaii>(DirtyRaii(raw));
      (void)o.value();
    }
    return a * 100u + h; // MUST be 799 (i64 memPtr!)
  }

  u32 p06_shadow_auto_opt(u64 raw, const u32 & h) {
    u32 a = h;
    {
      auto o = get_box(raw);
      (void)o.value();
    }
    return a * 100u + h; // MUST be 799 (i64 memPtr!)
  }
}

// =========================================================================
// [R104 P0-8 / P0-9 / P0-10 / P1-8 / P1-9] Safe positive controls
// =========================================================================
struct ConstHolder104 {
  const u8 * p;
};

struct RefCap104 {
  u32 tag;
  inline RefCap104(u32 ** out, u32 & x) : tag(1u) { *out = &x; }
};

struct PtrBox104 {
  UniquePtr<u32> * p;
};

struct Base104 {
  u32 tag;
};

struct DerivedConst104 : public Base104 {
  const u8 * ca;
};

struct PolyBase104 {
  virtual u32 kind() const { return 0u; }
};

struct DerivedConstPoly104 : public PolyBase104 {
  const u8 * ca;
  inline DerivedConstPoly104(const u8 * p) : ca(p) {}
  virtual u32 kind() const override { return 1u; }
};

struct DerivedMutPoly104 : public PolyBase104 {
  u8 * ma;
  inline DerivedMutPoly104(u8 * p) : ma(p) {}
  virtual u32 kind() const override { return 2u; }
};

struct Box104 {
  u32 * p;
};

struct SubBox104 {
  Box104 * box;
};

struct NestedCtor104 {
  SubBox104 sub;
  inline NestedCtor104(Box104 * out1, u32 ** out2, u32 * v) {
    this->sub.box = out1;
    *out2 = v;
    this->sub.box->p = v;
  }
};

// =========================================================================
// [R104 P1-10] `OverloadRank` on class methods alongside `span` / `optional`
// =========================================================================
struct BaseOv104 { u32 x; };
struct MidOv104 : public BaseOv104 {};
struct GrandOv104 : public MidOv104 {};

struct StdOvCls104 {
  u32 dummy;
  inline StdOvCls104() : dummy(0u) {}
  inline u32 pick(std::span<u32> sp) const { return sp[0] + sp[1]; }
  inline u32 pick(MidOv104 * p) const { return p->x * 10u + 2u; }
  inline u32 pick(BaseOv104 * p) const { return p->x * 10u + 1u; }

  inline u32 promo(std::optional<u32> o) const { return o.value() + 300u; }
  inline u32 promo(i32 x) const { return static_cast<u32>(x) + 100u; }
  inline u32 promo(u64 x) const { return static_cast<u32>(x) + 200u; }

  inline u32 vptr(std::span<u32> sp) const { return sp[0]; }
  inline u32 vptr(const u32 * p) const { return *p + 10u; }
  inline u32 vptr(const void * p) const { return (p != nullptr) ? 20u : 0u; }

  inline u32 dflt(std::span<u32> sp, u32 k = 10u) { return sp[0] + k + 1000u; }
  inline u32 dflt(std::span<u32> sp) const { return sp[0] + 2000u; }
};

extern \"C\" u32 test_r104_p06_shadow_alias(void) {
  u32 cell = 7u;
  ns_r104::Box nb(reinterpret_cast<u64>(&cell));
  u32 r1 = ns_r104::p06_shadow_member_opt(&nb, cell); // 799

  cell = 7u;
  u32 r2 = ns_r104::p06_shadow_fn_opt(reinterpret_cast<u64>(&cell), cell); // 799

  cell = 7u;
  u32 r3 = ns_r104::p06_local_using_opt(reinterpret_cast<u64>(&cell), cell); // 799

  cell = 7u;
  u32 r4 = ns_r104::p06_shadow_auto_opt(reinterpret_cast<u64>(&cell), cell); // 799

  std::optional<u32> gopt = std::optional<u32>(5u);
  u32 c0 = 7u;
  u32 r5 = p06_pure_global_control(gopt, c0); // 707

  // 4 * 799 + 707 = 3903
  return r1 + r2 + r3 + r4 + r5;
}

extern \"C\" u32 test_r104_controls_and_p110(void * heap) {
  // [P0-7] Positive valid std::span operations
  u8 arr[4] = {0};
  arr[0] = 1u; arr[1] = 2u; arr[2] = 3u; arr[3] = 4u;
  std::span<u8> sp(arr, 4ULL);
  sp[1ULL] = 55u;
  ++sp[1ULL];
  u8 & at2 = sp.at(2ULL);
  at2 = 10u;
  sp.subspan(2ULL, 1ULL)[0] = 20u;
  sp.first(1ULL)[0] = 7u;
  sp.last(1ULL)[0] = 17u;
  u32 t07 = static_cast<u32>(arr[0]) + static_cast<u32>(arr[1]) +
            static_cast<u32>(arr[2]) + static_cast<u32>(arr[3]); // 100

  // [P0-8] Positive identity cast on ConstHolder104
  u8 byte = 41u;
  ConstHolder104 ch;
  ch.p = &byte;
  ConstHolder104 ch2 = static_cast<ConstHolder104>(ch);
  u32 t08 = static_cast<u32>(*ch2.p); // 41

  // [P0-9] Positive same-scope RefCap104 ctor
  u32 * slot9 = nullptr;
  u32 local9 = 42u;
  RefCap104 rc(&slot9, local9);
  (void)rc;
  u32 t09 = *slot9; // 42

  // [P0-10] Positive safe direct pb.p deref & std::move(*pb.p)
  u32 t10 = 0u;
  {
    UniquePtr<u32> a = MakeUnique<u32>(heap, 11u);
    UniquePtr<u32> b = MakeUnique<u32>(heap, 22u);
    PtrBox104 pb;
    pb.p = &a;
    u32 v1 = *(*pb.p);
    pb.p = &b;
    UniquePtr<u32> s = std::move(*pb.p);
    t10 = v1 + *s + *a; // 11 + 22 + 11 = 44
  }

  // [P1-8] Positive const-only DerivedConst104 downcast & polymorphic dyn_cast
  u8 val8 = 19u;
  DerivedConst104 dc;
  dc.tag = 3u;
  dc.ca = &val8;
  const Base104 * bp = &dc;
  const DerivedConst104 * dc2 = static_cast<const DerivedConst104 *>(bp);
  u32 t18a = dc2->tag + static_cast<u32>(*dc2->ca); // 22
  DerivedConstPoly104 dcp(&val8);
  const PolyBase104 * pbp = &dcp;
  const DerivedMutPoly104 * dmp = cpp0::dyn_cast<DerivedMutPoly104>(pbp);
  DerivedMutPoly104 dmObj(&val8);
  PolyBase104 * pbp2 = &dmObj;
  DerivedMutPoly104 * dmp2 = cpp0::dyn_cast<DerivedMutPoly104>(pbp2);
  if (dmp2 != nullptr) { *dmp2->ma = 25u; }
  u32 t18 = t18a + ((dmp == nullptr) ? 10u : 0u) + static_cast<u32>(val8); // 57

  // [P1-9] Positive same-scope nested this->sub.box = out1 ctor
  Box104 b1;
  b1.p = nullptr;
  u32 * slot19 = nullptr;
  u32 local19 = 77u;
  NestedCtor104 nc(&b1, &slot19, &local19);
  (void)nc;
  u32 t19 = *b1.p + *slot19; // 154

  // [P1-10] Positive OverloadRank class method resolution alongside span/optional
  StdOvCls104 ov;
  u32 arr10[2] = {0};
  arr10[0] = 4u; arr10[1] = 6u;
  std::span<u32> sp10(arr10, 2ULL);
  GrandOv104 g;
  g.x = 5u;
  u32 p1 = ov.pick(&g); // 52 (MidOv104 *)
  u32 p2 = ov.pick(sp10); // 10 (span<u32>)
  u16 small16 = 3u;
  u32 p3 = ov.promo(small16); // 103 (i32 promotion)
  u32 p4 = ov.promo(std::optional<u32>(9u)); // 309 (optional<u32>)
  u32 vx = 8u;
  u32 p5 = ov.vptr(&vx); // 18 (const u32 *)
  u32 p6 = ov.dflt(sp10); // 1014 (non-const with default param)
  const StdOvCls104 & cov = ov;
  u32 p7 = cov.dflt(sp10); // 2004 (const overload)
  UniquePtr<StdOvCls104> upov = MakeUnique<StdOvCls104>(heap);
  u32 p8 = upov->pick(&g) + upov->promo(small16); // 52 + 103 = 155
  u32 t110 = p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8; // 3665

  // 100 + 41 + 42 + 44 + 57 + 154 + 3665 = 4103
  return t07 + t08 + t09 + t10 + t18 + t19 + t110;
}

// Stackalloc-free entry point for `FastInterp.RB64` (unfused + fused) parity!
extern \"C\" u32 test_r104_fast_parity(u64 buf) {
  u32 * cell = reinterpret_cast<u32 *>(buf);
  *cell = 7u;
  u32 a = ns_r104::p06_shadow_fn_opt(buf, *cell); // 799

  *cell = 7u;
  u32 b = ns_r104::p06_local_using_opt(buf, *cell); // 799

  u32 * arr = reinterpret_cast<u32 *>(buf + 16ULL);
  arr[0] = 4u;
  arr[1] = 6u;
  std::span<u32> sp(arr, 2ULL);
  StdOvCls104 * ov = reinterpret_cast<StdOvCls104 *>(buf + 32ULL);
  GrandOv104 * gp = reinterpret_cast<GrandOv104 *>(buf + 48ULL);
  gp->x = 5u;
  u16 u16v = 3u;
  u32 c = ov->pick(gp) + ov->pick(sp) + ov->promo(u16v) +
          ov->vptr(arr) + ov->dflt(sp); // 52 + 10 + 103 + 14 + 1014 = 1193
  const StdOvCls104 * cov = ov;
  u32 d = cov->dflt(sp); // 2004

  // 799 + 799 + 1193 + 2004 = 4795
  return a + b + c + d;
}
"

-- IR ABI checks: shadowed `ns_r104` functions promote `const u32 & h` to `i64` (`.memPtr`),
-- while global pure `p06_pure_global_control` preserves `i32` (`.valueReg`)!
#guard fnLastParamIsI64 r104_cpp_mod_fns "ns_r104__p06_shadow_member_opt" == true
#guard fnLastParamIsI64 r104_cpp_mod_fns "ns_r104__p06_shadow_fn_opt" == true
#guard fnLastParamIsI64 r104_cpp_mod_fns "ns_r104__p06_local_using_opt" == true
#guard fnLastParamIsI64 r104_cpp_mod_fns "ns_r104__p06_shadow_auto_opt" == true
#guard fnLastParamIsI32 r104_cpp_mod_fns "p06_pure_global_control" == true

private def r104FullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r104_cpp_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r104FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r104FullMod).isOk
#guard (PrintC.ppTHeader r104FullMod).isOk
#guard (PrintCpp.ppTModule r104FullMod).isOk

/-! ## 2. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 2.1 `FlatInterp` parity + `C0Heap` 0-leak check
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)

  let ((h, ()), mh0) ← runFlatOn r104FullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r104 c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r06, ()), m1) ← runFlatOn r104FullMod "test_r104_p06_shadow_alias" [] [i32] () mh0
  assertEqIO r06 3903#32 "FlatInterp R104 P0-6 shadow alias"

  let ((rCtrl, ()), m2) ← runFlatOn r104FullMod "test_r104_controls_and_p110"
    [i64] [i32] (h, ()) m1
  assertEqIO rCtrl 4103#32 "FlatInterp R104 controls & P1-10"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "r104 live_allocs == 0"
  assertEqIO (loadVal m2 i64 (h + 64#64)) (some 0#64) "r104 live_bytes == 0"
  assertEqIO (loadVal m2 i32 (h + 76#64)) free0 "r104 free_pages restored"

  let ((rFast, ()), _) ← runFlatOn r104FullMod "test_r104_fast_parity" [i64] [i32] (sc, ()) m2
  assertEqIO rFast 4795#32 "FlatInterp R104 fast_parity"

-- 2.2 Unfused & Fused `FastInterp.RB64` parity on stackalloc-free entry
private def filterNoStackAllocMod (m : LeanQbe.T.Module) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && f.checkCallsOk sigs m.exits then acc ++ [f] else acc) []
  { m with fns := kept }

private def runFastMod (m : LeanQbe.T.Module) (fused : Bool)
    (calls : List (Sym × List UInt64 × UInt32)) : IO Unit := do
  let sub := filterNoStackAllocMod m
  let keptNames := sub.fns.map (·.name)
  let prog ← match FastInterp.RB64.compileModuleOpt sub fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
  let mut mem := zeroMemRegion 0#64 2048
  let mut ran := 0
  for (fn, args, exp) in calls do
    if keptNames.contains fn then
      match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args mem) with
      | .done [r] m' =>
        assertEqIO r.toUInt32 exp s!"RB64(fused={fused}) {fn}"
        mem := m'
        ran := ran + 1
      | .done _ _ => throw (IO.userError s!"RB64 {fn}: bad arity")
      | .outOfFuel => throw (IO.userError s!"RB64 {fn}: outOfFuel")
      | .trap => throw (IO.userError s!"RB64 {fn}: trap")
    else
      throw (IO.userError s!"RB64(fused={fused}): {fn} unexpectedly uses stackalloc")
  if ran == 0 then
    throw (IO.userError s!"RB64(fused={fused}): expected at least 1 stackalloc-free entry")

#eval show IO Unit from do
  for fused in [false, true] do
    runFastMod r104FullMod fused
      [ ("test_r104_fast_parity", [64], 4795) ]

-- 2.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r104AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r104_cpp.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  size_t pool_cap = 65536;\n" ++
  "  uint8_t * pool = (uint8_t *)calloc(1, pool_cap + 2048);\n" ++
  "  ASSERT(pool != NULL);\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)pool;\n" ++
  "  uint64_t sc = base + (uint64_t)pool_cap;\n" ++
  "  uint64_t h = c0_heap_init(base, (uint64_t)pool_cap);\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  "  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r104_p06_shadow_alias() == 3903u);\n" ++
  "    ASSERT(test_r104_controls_and_p110(h) == 4103u);\n" ++
  "    ASSERT(test_r104_fast_parity(sc) == 4795u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R104_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let c ← match PrintC.ppTModule r104FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let h ← match PrintC.ppTHeader r104FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r104_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r104_cpp.h") h
    IO.FS.writeFile (dir / "r104_cpp.c") c
    IO.FS.writeFile (dir / "driver.c") r104AsanDriver
    let bin := dir / "r104_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r104_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R104_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Semantic `errHas` Negative Guards (`P0-7..P0-11`, `P1-8..P1-10`) -/

section NegativeGuards

-- =========================================================================
-- [R104 P0-7 neg] `std::span` subscript, increment, `at()`, `subspan()`, `first()`, `last()`
-- =========================================================================

-- [R104 P0-7 (a)] `sp[off] = 99u` with `fromConstPtrInt` index REJECTED
#guard errHas (compileCpp0ToC0 "
void span_idx_write(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  sp[off] = 99u;
}
") "const"

-- [R104 P0-7 (b)] `++sp[off]` with `fromConstPtrInt` index REJECTED
#guard errHas (compileCpp0ToC0 "
void span_idx_inc(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  ++sp[off];
}
") "const"

-- [R104 P0-7 (c)] `sp.at(off)` with `fromConstPtrInt` index REJECTED
#guard errHas (compileCpp0ToC0 "
void span_at_write(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  u8 & r = sp.at(off);
  r = 99u;
}
") "const"

-- [R104 P0-7 (d)] `sp.subspan(off, 1ULL)[0] = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
void span_subspan2_write(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  sp.subspan(off, 1ULL)[0] = 99u;
}
") "const"

-- [R104 P0-7 (e)] `sp.subspan(off)[0] = 99u` (1-arg subspan) REJECTED
#guard errHas (compileCpp0ToC0 "
void span_subspan1_write(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  sp.subspan(off)[0] = 99u;
}
") "const"

-- [R104 P0-7 (f)] `sp.first(off)` with `fromConstPtrInt` count REJECTED
#guard errHas (compileCpp0ToC0 "
void span_first_taint(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  std::span<u8> sl = sp.first(off);
  (void)sl;
}
") "const"

-- [R104 P0-7 (g)] `sp.last(off)` with `fromConstPtrInt` count REJECTED
#guard errHas (compileCpp0ToC0 "
void span_last_taint(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  std::span<u8> sl = sp.last(off);
  (void)sl;
}
") "const"

-- [R104 P0-7 (h)] `u8 v = sp[off]` read with `fromConstPtrInt` index REJECTED
#guard errHas (compileCpp0ToC0 "
u8 span_idx_read(u8 * base, const u8 * cp) {
  u64 off = reinterpret_cast<u64>(cp) - reinterpret_cast<u64>(base);
  std::span<u8> sp(base, 0xffffffffffffffffULL);
  return sp[off];
}
") "const"

-- =========================================================================
-- [R104 P0-8 neg] By-value `.regHandle` struct casts stripping `const`
-- =========================================================================

-- [R104 P0-8 (a)] C-style `(MutHolder)(ch)` by-value cast REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
struct MutHolder   { u8 * p; };
void strip_c_val(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  MutHolder mh = (MutHolder)(ch);
  *mh.p = 99u;
}
") "cannot convert"

-- [R104 P0-8 (b)] `static_cast<MutHolder>(ch)` by-value cast REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
struct MutHolder   { u8 * p; };
void strip_static_val(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  MutHolder mh = static_cast<MutHolder>(ch);
  *mh.p = 99u;
}
") "cannot convert"

-- [R104 P0-8 (c)] C-style `(u64)(ch)` extracting pointer bits from regHandle REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
void strip_c_u64(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  u64 raw = (u64)(ch);
  u8 * mp = reinterpret_cast<u8 *>(raw);
  *mp = 99u;
}
") "cannot convert"

-- [R104 P0-8 (d)] `static_cast<u64>(ch)` extracting pointer bits REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
void strip_static_u64(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  u64 raw = static_cast<u64>(ch);
  (void)raw;
}
") "cannot convert"

-- [R104 P0-8 (e)] `reinterpret_cast<u64>(ch)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
void strip_reinterp_u64(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  u64 raw = reinterpret_cast<u64>(ch);
  (void)raw;
}
") "reinterpret_cast unsupported"

-- [R104 P0-8 (f)] C-style `(u8 *)(ch)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct ConstHolder { const u8 * p; };
void strip_c_ptr(const u8 * cp) {
  ConstHolder ch; ch.p = cp;
  u8 * mp = (u8 *)(ch);
  *mp = 99u;
}
") "cannot convert"

-- [R104 P0-8 (g)] Rodata-rooted `(MutHolder)(ch)` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
struct ConstHolder { const u8 * p; };
struct MutHolder   { u8 * p; };
void strip_rodata_val(void) {
  ConstHolder ch; ch.p = kRaw;
  MutHolder mh = (MutHolder)(ch);
  *mh.p = 99u;
}
") "cannot convert"

-- =========================================================================
-- [R104 P0-9 neg] Constructor `T &` param escape bypasses
-- =========================================================================

-- [R104 P0-9 (a)] `RefCap(u32 ** out, u32 & x) { *out = &x; }` leaking `&local` REJECTED
#guard errHas (compileCpp0ToC0 "
struct RefCap {
  inline RefCap(u32 ** out, u32 & x) { *out = &x; }
};
void leak_ctor_ref(u32 ** caller_out) {
  u32 local = 42u;
  RefCap r(caller_out, local);
  (void)r;
}
") "stack"

-- [R104 P0-9 (b)] Inner-scope `u32 inner` escaping via `RefCap(&slot, inner)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct RefCap {
  inline RefCap(u32 ** out, u32 & x) { *out = &x; }
};
void leak_ctor_ref_inner(void) {
  u32 * slot = nullptr;
  {
    u32 inner = 42u;
    RefCap r(&slot, inner);
    (void)r;
  }
}
") "stack"

-- [R104 P0-9 (c)] `.memOnly` ctor with `T &` param leaking `&local` REJECTED
#guard errHas (compileCpp0ToC0 "
struct BigRefCap {
  u64 pad0;
  u64 pad1;
  u64 pad2;
  inline BigRefCap(u32 ** out, u32 & x) : pad0(0ULL), pad1(0ULL), pad2(0ULL) { *out = &x; }
};
void leak_big_ctor_ref(u32 ** caller_out) {
  u32 local = 42u;
  BigRefCap r(caller_out, local);
  (void)r;
}
") "stack"

-- [R104 P0-9 (d)] Interprocedural `helper(out, y) { RefCap r(out, y); }` leaking `&local` REJECTED
#guard errHas (compileCpp0ToC0 "
struct RefCap {
  inline RefCap(u32 ** out, u32 & x) { *out = &x; }
};
void helper_ref(u32 ** out, u32 & y) {
  RefCap r(out, y);
  (void)r;
}
void leak_via_helper(u32 ** caller_out) {
  u32 local = 42u;
  helper_ref(caller_out, local);
}
") "stack"

-- [R104 P0-9 (e)] Ctor storing `out` into `this->pp` then `*this->pp = &x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct RefCapThis {
  u32 ** pp;
  inline RefCapThis(u32 ** out, u32 & x) : pp(out) { *this->pp = &x; }
};
void leak_ctor_ref_this(u32 ** caller_out) {
  u32 local = 42u;
  RefCapThis r(caller_out, local);
  (void)r;
}
") "stack"

-- =========================================================================
-- [R104 P0-10 neg] Direct `pb.p` deref, arrow, method, `std::move(*pb.p)`
-- =========================================================================

-- [R104 P0-10 (a)] Direct `pb.p->v` UAM read after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct R10 {
  u32 v;
  inline R10(u32 x) : v(x) {}
  R10(const R10 &) = delete;
  inline R10(R10 && o) : v(o.v) { o.v = 0u; }
  inline ~R10() {}
};
struct PtrBox { R10 * p; };
u32 uam_direct_arrow(void) {
  R10 a(11u);
  PtrBox pb;
  pb.p = &a;
  R10 s = std::move(a);
  return s.v + pb.p->v;
}
") "moved-from"

-- [R104 P0-10 (b)] Direct `pb.p->get()` arrow method UAM after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct R10 {
  u32 v;
  inline R10(u32 x) : v(x) {}
  R10(const R10 &) = delete;
  inline R10(R10 && o) : v(o.v) { o.v = 0u; }
  inline ~R10() {}
  inline u32 get() const { return v; }
};
struct PtrBox { R10 * p; };
u32 uam_direct_arrow_meth(void) {
  R10 a(11u);
  PtrBox pb;
  pb.p = &a;
  R10 s = std::move(a);
  return s.v + pb.p->get();
}
") "moved-from"

-- [R104 P0-10 (c)] Double-move `std::move(*pb.p); std::move(*pb.p);` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 double_move_pb_p(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  UniquePtr<u32> s1 = std::move(*pb.p);
  UniquePtr<u32> s2 = std::move(*pb.p);
  return *s1 + *s2;
}
") "moved-from"

-- [R104 P0-10 (d)] `std::move(a)` followed by `std::move(*pb.p)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 move_a_then_pb_p(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  UniquePtr<u32> s1 = std::move(a);
  UniquePtr<u32> s2 = std::move(*pb.p);
  return *s1 + *s2;
}
") "moved-from"

-- [R104 P0-10 (e)] `std::move(*pb.p)` followed by direct read of `a` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 move_pb_p_then_a(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  UniquePtr<u32> s1 = std::move(*pb.p);
  return *s1 + *a;
}
") "moved-from"

-- [R104 P0-10 (f)] Same-expression read `pb.p->v` and `std::move(a)` conflict REJECTED
#guard errHas (compileCpp0ToC0 "
struct R10 {
  u32 v;
  inline R10(u32 x) : v(x) {}
  R10(const R10 &) = delete;
  inline R10(R10 && o) : v(o.v) { o.v = 0u; }
  inline ~R10() {}
};
struct PtrBox { R10 * p; };
u32 combine(u32 x, R10 r) { return x + r.v; }
u32 seq_conflict_pb_p(void) {
  R10 a(11u);
  PtrBox pb;
  pb.p = &a;
  return combine(pb.p->v, std::move(a));
}
") "same expression"

-- [R104 P0-10 (g)] Subobject `std::move(pb.p->sub)` followed by `a.sub` read REJECTED
#guard errHas (compileCpp0ToC0 "
struct Wrap10 {
  UniquePtr<u32> sub;
  inline Wrap10(void * h, u32 v) : sub(MakeUnique<u32>(h, v)) {}
};
struct PtrBox { Wrap10 * p; };
u32 move_pb_p_sub(void * h) {
  Wrap10 a(h, 11u);
  PtrBox pb;
  pb.p = &a;
  UniquePtr<u32> s = std::move(pb.p->sub);
  return *s + *(a.sub);
}
") "moved-from"

-- [R104 P0-10 (h)] Reference `PtrBox & r = pb; std::move(*r.p);` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 move_ref_pb_p(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  PtrBox & r = pb;
  UniquePtr<u32> s = std::move(*r.p);
  return *s + *a;
}
") "moved-from"

-- [R104 P0-10 (i)] Nested `outer.pb.p` `std::move(*outer.pb.p)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
struct OuterBox { PtrBox pb; };
u32 move_outer_pb_p(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  OuterBox outer;
  outer.pb.p = &a;
  UniquePtr<u32> s = std::move(*outer.pb.p);
  return *s + *a;
}
") "moved-from"

-- [R104 P0-10 (j)] Arrow-field `std::move(*pbp->p)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 move_pbp_arrow_p(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  PtrBox * pbp = &pb;
  UniquePtr<u32> s = std::move(*pbp->p);
  return *s + *a;
}
") "moved-from"

-- [R104 P0-10 (k)] Arrow-field UAM read `pbp->p->v` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct R10 {
  u32 v;
  inline R10(u32 x) : v(x) {}
  R10(const R10 &) = delete;
  inline R10(R10 && o) : v(o.v) { o.v = 0u; }
  inline ~R10() {}
};
struct PtrBox { R10 * p; };
u32 uam_pbp_arrow_p_v(void) {
  R10 a(11u);
  PtrBox pb;
  pb.p = &a;
  PtrBox * pbp = &pb;
  R10 s = std::move(a);
  return s.v + pbp->p->v;
}
") "moved-from"

-- =========================================================================
-- [R104 P0-11 neg] Stale `"pb.p"` after `PtrBox **`, ternary, `arr[2]`, & `mayAliasUnknown`
-- =========================================================================

-- [R104 P0-11 (a)] `rebind_pp(&pbp, &b)` invalidates `"pb.p"` -> UAM REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_pp(PtrBox ** pp, UniquePtr<u32> * np) { (*pp)->p = np; }
u32 uam_rebind_pp(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox * pbp = &pb;
  rebind_pp(&pbp, &b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R104 P0-11 (b)] Ternary `rebind_pb(cond ? pbp : pbp2, &b)` invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_pb(PtrBox * x, UniquePtr<u32> * np) { x->p = np; }
u32 uam_rebind_ternary(void * h, bool cond) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox pb2; pb2.p = &a;
  PtrBox * pbp = &pb;
  PtrBox * pbp2 = &pb2;
  rebind_pb(cond ? pbp : pbp2, &b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R104 P0-11 (c)] Decayed `PtrBox * arr[2]` call arg invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_arr(PtrBox ** arr, UniquePtr<u32> * np) { arr[0]->p = np; }
u32 uam_rebind_arr(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox * arr[2];
  arr[0] = &pb;
  arr[1] = &pb;
  rebind_arr(arr, &b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R104 P0-11 (d)] Direct `std::move(*pb.p)` after `rebind_pp(&pbp, &b)` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_pp(PtrBox ** pp, UniquePtr<u32> * np) { (*pp)->p = np; }
u32 uam_rebind_pp_direct(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox * pbp = &pb;
  rebind_pp(&pbp, &b);
  UniquePtr<u32> s = std::move(*pb.p);
  return *s + *b;
}
") "moved-from"

-- [R104 P0-11 (e)] `mayAliasUnknown` UAM read via opaque `copy_box(&pb2p, &pb1)` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void hide_box(PtrBox * dst, UniquePtr<u32> * x) { dst->p = x; }
void copy_box(PtrBox ** dst, PtrBox * src) { (*dst)->p = src->p; }
u32 uam_unk_alias_read(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb1; pb1.p = &a;
  PtrBox pb2; pb2.p = &a;
  PtrBox * pb2p = &pb2;
  hide_box(&pb1, &b);
  copy_box(&pb2p, &pb1);
  UniquePtr<u32> s = std::move(b);
  return *s + *(*pb2.p);
}
") "moved-from"

-- =========================================================================
-- [R104 P1-8 neg] Unchecked `Base * -> const DerivedMut *` / `DerivedInt *` downcasts
-- =========================================================================

-- [R104 P1-8 (a)] `const Base *` -> `const DerivedMut *` downcast REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base { u32 tag; };
struct DerivedConst : public Base { const u8 * ca; };
struct DerivedMut   : public Base { u8 * ma; };
void bad_downcast_const_base(const u8 * cp) {
  DerivedConst dc; dc.tag = 0u; dc.ca = cp;
  const Base * bp = &dc;
  const DerivedMut * dm = static_cast<const DerivedMut *>(bp);
  *dm->ma = 99u;
}
") "writable"

-- [R104 P1-8 (b)] Non-const `Base *` -> `const DerivedMut *` downcast REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base { u32 tag; };
struct DerivedConst : public Base { const u8 * ca; };
struct DerivedMut   : public Base { u8 * ma; };
void bad_downcast_mut_base(const u8 * cp) {
  DerivedConst dc; dc.tag = 0u; dc.ca = cp;
  Base * bp = &dc;
  const DerivedMut * dm = static_cast<const DerivedMut *>(bp);
  *dm->ma = 99u;
}
") "writable"

-- [R104 P1-8 (c)] `const Base *` -> `const DerivedInt *` (u64 field) downcast REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base { u32 tag; };
struct DerivedConst : public Base { const u8 * ca; };
struct DerivedInt   : public Base { u64 raw; };
void bad_downcast_int(const u8 * cp) {
  DerivedConst dc; dc.tag = 0u; dc.ca = cp;
  const Base * bp = &dc;
  const DerivedInt * di = static_cast<const DerivedInt *>(bp);
  u8 * mp = reinterpret_cast<u8 *>(di->raw);
  *mp = 99u;
}
") "writable"

-- [R104 P1-8 (d)] Reference downcast `const Base &` -> `const DerivedMut &` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base { u32 tag; };
struct DerivedConst : public Base { const u8 * ca; };
struct DerivedMut   : public Base { u8 * ma; };
void bad_downcast_ref(const u8 * cp) {
  DerivedConst dc; dc.tag = 0u; dc.ca = cp;
  const Base & br = dc;
  const DerivedMut & dm = static_cast<const DerivedMut &>(br);
  *dm.ma = 99u;
}
") "writable"

-- =========================================================================
-- [R104 P1-9 neg] Constructor nested `this->sub.box = out1` escape vectors
-- =========================================================================

-- [R104 P1-9 (a)] Nested `this->sub.box = out1; *out2 = v; this->sub.box->p = v;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
struct C {
  Sub sub;
  inline C(Box * out1, u32 ** out2, u32 * v) {
    this->sub.box = out1;
    *out2 = v;
    this->sub.box->p = v;
  }
};
void leak_nested_this(Box * caller_out) {
  u32 * tmp = nullptr;
  u32 local = 42u;
  C c(caller_out, &tmp, &local);
  (void)c;
}
") "stack"

-- [R104 P1-9 (b)] Unqualified `sub.box = out1; *out2 = v; sub.box->p = v;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
struct C {
  Sub sub;
  inline C(Box * out1, u32 ** out2, u32 * v) {
    sub.box = out1;
    *out2 = v;
    sub.box->p = v;
  }
};
void leak_nested_bare(Box * caller_out) {
  u32 * tmp = nullptr;
  u32 local = 42u;
  C c(caller_out, &tmp, &local);
  (void)c;
}
") "stack"

-- [R104 P1-9 (c)] Non-param nested `this->sub.box = get_box(holder);` escape REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Holder { Box * b; };
static inline Box * get_box(Holder * h) { return h->b; }
struct Sub { Box * box; };
struct C {
  Sub sub;
  inline C(Holder * h, u32 ** out2, u32 * v) {
    this->sub.box = get_box(h);
    *out2 = v;
    this->sub.box->p = v;
  }
};
void leak_nested_nonparam(Holder * h) {
  u32 * tmp = nullptr;
  u32 local = 42u;
  C c(h, &tmp, &local);
  (void)c;
}
") "stack"

-- [R104 P1-9 (d)] Inner-scope `&inner` escaping into outer `Box b1` via nested ctor REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
struct C {
  Sub sub;
  inline C(Box * out1, u32 ** out2, u32 * v) {
    this->sub.box = out1;
    *out2 = v;
    this->sub.box->p = v;
  }
};
void leak_nested_inner(void) {
  Box b1; b1.p = nullptr;
  {
    u32 * tmp = nullptr;
    u32 inner = 42u;
    C c(&b1, &tmp, &inner);
    (void)c;
  }
}
") "stack"

-- =========================================================================
-- [R104 P1-10 neg] ISO ambiguity checks alongside `std::optional` / `std::span` siblings
-- =========================================================================

-- [R104 P1-10 (a)] `f(nullptr)` ambiguous between `u32 *` & `u64 *` alongside `optional<u32>`
#guard errHas (compileCpp0ToC0 "
struct C {
  inline u32 f(std::optional<u32> o) const { return o.value(); }
  inline u32 f(u32 * p) const { return (p == nullptr) ? 1u : 2u; }
  inline u32 f(u64 * p) const { return (p == nullptr) ? 3u : 4u; }
};
u32 bad(void) {
  C c;
  return c.f(nullptr);
}
") "ambiguous"

-- [R104 P1-10 (b)] Multi-arg trade-off ambiguous alongside `std::span<u32>` sibling
#guard errHas (compileCpp0ToC0 "
struct C {
  inline u32 g(std::span<u32> sp, u32 k) const { return sp[0] + k; }
  inline u32 g(i32 a, u64 b) const { return static_cast<u32>(a) + static_cast<u32>(b); }
  inline u32 g(u64 a, i32 b) const { return static_cast<u32>(a) + static_cast<u32>(b); }
};
u32 bad(void) {
  C c;
  u16 a = 1u;
  u16 b = 2u;
  return c.g(a, b);
}
") "ambiguous"

end NegativeGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r104_soundness_wf_std3 : ∀ f ∈ r104_cpp_mod_fns, f.Wf :=
  r104_cpp_mod_fns_wf

#assert_std3 r104_soundness_wf_std3

end LeanQbeTest.T.SoundnessR104Cpp0Test
