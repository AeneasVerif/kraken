/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Logic.Rep.RecordElab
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
meta import LeanQbe.T.Logic.Rep.RecordElab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R95 C++0 Soundness Regression & Adversarial Suite (`SoundnessR95Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`,
and `interpModuleRo`), `Logic/Rep` deep-record fail-closed ABI theorem, `P1-4` extern ABI
checks, 21 fail-closed adversarial negative guards (all `errHas` with exact semantic
substrings), and `#assert_std3` axiom audit closing Audit R95 C++0 findings
(`P0-1..P0-9`, `P1-2`, `P1-4`, `P2-4..P2-6`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR95Cpp0Test

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Rep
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
    throwError "SoundnessR95Cpp0Test leaked arch imports: {arch.toList}"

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

/-! ## 1. Stackalloc-Free Alias Module (`FlatInterp`, `FastInterp.RB64`, `PrintC`, `PrintCpp`) -/

cpp0_decl! (wf := true, prune_inline := true) r95_alias_mod "
// =========================================================================
// [P0-4 (A1)] Synthesized subobject destructor mutates aliased `const u32 &`
// =========================================================================
struct Inner {
  u64 raw;
  inline Inner(u64 r) : raw(r) {}
  inline ~Inner() { *reinterpret_cast<u32 *>(raw) = 99u; }
};

struct Outer {
  Inner m;
  inline Outer(u64 r) : m(r) {}
};

u32 probe_subobj_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  { Outer o(raw); }
  return a * 100u + probe; // 799 (NOT stale 707)
}

// =========================================================================
// [P0-4 (A2)] Synthesized base-class destructor mutates aliased `const u32 &`
// =========================================================================
struct BaseD {
  u64 raw;
  inline BaseD(u64 r) : raw(r) {}
  inline ~BaseD() { *reinterpret_cast<u32 *>(raw) = 99u; }
};

struct DerivedD : BaseD {
  inline DerivedD(u64 r) : BaseD(r) {}
};

u32 probe_base_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  { DerivedD d(raw); }
  return a * 100u + probe; // 799 (NOT stale 707)
}

// =========================================================================
// [P0-5 (A, B, C)] Parameter default arg & in-class `fieldDefaults` (incl.
// synthesized default ctor) mutate/taint aliased `const u32 &`
// =========================================================================
u32 sneak_default(u64 raw) {
  if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  return 1u;
}

u32 helper_def_pure_body(u32 d = sneak_default(0ULL)) {
  return d;
}

u32 helper_def_fn(u64 raw, u32 (*fn)(u64) = sneak_default) {
  return fn(raw);
}

u32 probe_default_arg_abi(const u32 & probe) {
  u32 k = helper_def_pure_body();
  return probe + k - k;
}

u32 probe_default_arg(u64 raw, const u32 & probe) {
  u32 a = probe;
  u32 k = helper_def_fn(raw);
  return a * 100u + probe + k - k; // 799 (NOT stale 707)
}

struct SynthFieldDef {
  u32 k = sneak_default(0ULL);
};

u32 probe_synth_field_default(const u32 & probe) {
  SynthFieldDef s;
  return probe + s.k - s.k;
}

u32 sneak_field_def(u64 raw) {
  *reinterpret_cast<u32 *>(raw) = 99u;
  return 2u;
}

struct FieldDefWrap {
  u64 r;
  u32 k = sneak_field_def(r);
  inline FieldDefWrap(u64 x) : r(x) {}
};

u32 probe_field_default(u64 raw, const u32 & probe) {
  u32 a = probe;
  FieldDefWrap w(raw);
  return a * 100u + probe + w.k - w.k; // 799 (NOT stale 707)
}

// =========================================================================
// [P2-6] `bssl_` free fn & static method called via FnPtr mark dirty
// =========================================================================
void bssl_sneak(u64 raw) {
  *reinterpret_cast<u32 *>(raw) = 99u;
}

struct bssl_Helper {
  static void sneak(u64 raw) {
    *reinterpret_cast<u32 *>(raw) = 99u;
  }
};

u32 probe_bssl_fp(u64 raw, const u32 & probe) {
  u32 a = probe;
  void (*fp)(u64) = bssl_sneak;
  fp(raw);
  return a * 100u + probe; // 799 (NOT stale 707)
}

u32 probe_bssl_static_fp(u64 raw, const u32 & probe) {
  u32 a = probe;
  void (*fp)(u64) = bssl_Helper::sneak;
  fp(raw);
  return a * 100u + probe; // 799 (NOT stale 707)
}

// =========================================================================
// [P1-2] Whole-TU fixpoint convergence across 20 chained methods in 1 class
// =========================================================================
struct Chain20 {
  u64 raw;
  inline Chain20(u64 r) : raw(r) {}
  inline u32 m19(void) const { *reinterpret_cast<u32 *>(raw) = 99u; return 1u; }
  inline u32 m18(void) const { return m19(); }
  inline u32 m17(void) const { return m18(); }
  inline u32 m16(void) const { return m17(); }
  inline u32 m15(void) const { return m16(); }
  inline u32 m14(void) const { return m15(); }
  inline u32 m13(void) const { return m14(); }
  inline u32 m12(void) const { return m13(); }
  inline u32 m11(void) const { return m12(); }
  inline u32 m10(void) const { return m11(); }
  inline u32 m9(void) const { return m10(); }
  inline u32 m8(void) const { return m9(); }
  inline u32 m7(void) const { return m8(); }
  inline u32 m6(void) const { return m7(); }
  inline u32 m5(void) const { return m6(); }
  inline u32 m4(void) const { return m5(); }
  inline u32 m3(void) const { return m4(); }
  inline u32 m2(void) const { return m3(); }
  inline u32 m1(void) const { return m2(); }
  inline u32 m0(void) const { return m1(); }
};

u32 probe_chain20(u64 raw, const u32 & probe) {
  u32 a = probe;
  Chain20 c(raw);
  u32 k = c.m0();
  return a * 100u + probe + k - k; // 799 (NOT stale 707)
}

// =========================================================================
// [P2-4] `ConstPtrWrap` keeps `probe` in `.valueReg` (`i32`); `MutPtrWrap`
// promotes `probe` to `.memPtr` (`i64`) consistently with `StackAllocPrep`
// =========================================================================
struct ConstPtrWrap {
  const u32 * p;
};

struct MutPtrWrap {
  u32 * p;
};

u32 probe_const_ptr_wrap(ConstPtrWrap w, const u32 & probe) {
  return *w.p + probe;
}

u32 probe_mut_ptr_wrap(MutPtrWrap w, const u32 & probe) {
  u32 a = probe;
  *w.p = 99u;
  return a * 100u + probe; // 799
}

// =========================================================================
// Entrypoints for 4-way differential testing
// =========================================================================
extern \"C\" u32 test_r95_p0_4_subobj_and_base(u32 * cell) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  u32 r1 = probe_subobj_dtor(raw, *cell);
  if (r1 != 799u) { return 401u; }
  *cell = 7u;
  u32 r2 = probe_base_dtor(raw, *cell);
  if (r2 != 799u) { return 402u; }
  return r1 + r2; // 1598
}

extern \"C\" u32 test_r95_p0_5_defaults(u32 * cell) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  u32 r0 = probe_default_arg_abi(*cell);
  if (r0 != 7u) { return 500u; }
  u32 r0b = probe_synth_field_default(*cell);
  if (r0b != 7u) { return 503u; }
  u32 r1 = probe_default_arg(raw, *cell);
  if (r1 != 799u) { return 501u; }
  *cell = 7u;
  u32 r2 = probe_field_default(raw, *cell);
  if (r2 != 799u) { return 502u; }
  return r1 + r2; // 1598
}

extern \"C\" u32 test_r95_p2_6_bssl_fp(u32 * cell) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  u32 r1 = probe_bssl_fp(raw, *cell);
  if (r1 != 799u) { return 2601u; }
  *cell = 7u;
  u32 r2 = probe_bssl_static_fp(raw, *cell);
  if (r2 != 799u) { return 2602u; }
  return r1 + r2; // 1598
}

extern \"C\" u32 test_r95_p1_2_chain20(u32 * cell) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  return probe_chain20(raw, *cell); // 799
}

extern \"C\" u32 test_r95_p2_4_ptr_wraps(u32 * cell) {
  *cell = 7u;
  ConstPtrWrap cw;
  cw.p = cell;
  u32 r1 = probe_const_ptr_wrap(cw, *cell);
  if (r1 != 14u) { return 2401u; }
  MutPtrWrap mw;
  mw.p = cell;
  u32 r2 = probe_mut_ptr_wrap(mw, *cell);
  if (r2 != 799u) { return 2402u; }
  return r1 + r2; // 813
}
"

private def r95AliasMod : LeanQbe.T.Module :=
  { fns := topoSortFns r95_alias_mod_fns.length [] r95_alias_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r95AliasMod.checkAcyclic == true
#guard (PrintC.ppTModule r95AliasMod).isOk
#guard (PrintC.ppTHeader r95AliasMod).isOk
#guard (PrintCpp.ppTModule r95AliasMod).isOk

-- Verify `const u32 & probe` ABI promotion (`.memPtr` = `i64`) vs pure `.valueReg` (`i32`)
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_subobj_dtor"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_base_dtor"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_default_arg_abi"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_default_arg"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_synth_field_default"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_field_default"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_bssl_fp"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_bssl_static_fp"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_chain20"
#guard fnLastParamIsI64 r95_alias_mod_fns "probe_mut_ptr_wrap"
#guard fnLastParamIsI32 r95_alias_mod_fns "probe_const_ptr_wrap"

-- 1.1 `FlatInterp` verification of `r95AliasMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 256
  let ((r4, ()), m1) ← runFlatOn r95AliasMod "test_r95_p0_4_subobj_and_base"
    [i64] [i32] (16#64, ()) m0
  assertEqIO r4 1598#32 "FlatInterp P0-4 subobj_and_base"
  let ((r5, ()), m2) ← runFlatOn r95AliasMod "test_r95_p0_5_defaults"
    [i64] [i32] (32#64, ()) m1
  assertEqIO r5 1598#32 "FlatInterp P0-5 defaults"
  let ((r26, ()), m3) ← runFlatOn r95AliasMod "test_r95_p2_6_bssl_fp"
    [i64] [i32] (48#64, ()) m2
  assertEqIO r26 1598#32 "FlatInterp P2-6 bssl_fp"
  let ((r12, ()), m4) ← runFlatOn r95AliasMod "test_r95_p1_2_chain20"
    [i64] [i32] (64#64, ()) m3
  assertEqIO r12 799#32 "FlatInterp P1-2 chain20"
  let ((r24, ()), _) ← runFlatOn r95AliasMod "test_r95_p2_4_ptr_wraps"
    [i64] [i32] (80#64, ()) m4
  assertEqIO r24 813#32 "FlatInterp P2-4 ptr_wraps"

-- 1.2 Unfused & Fused `FastInterp.RB64` runtime parity on `r95AliasMod`
private def runFastR95 (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt r95AliasMod fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.RB64 failed (fused={fused}): {repr e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let m0 := zeroMemRegion 0#64 256
  let (r4, m1) ← run1 "test_r95_p0_4_subobj_and_base" [16] m0
  assertEqIO r4.toUInt32 1598 s!"RB64(fused={fused}) P0-4 subobj_and_base"
  let (r5, m2) ← run1 "test_r95_p0_5_defaults" [32] m1
  assertEqIO r5.toUInt32 1598 s!"RB64(fused={fused}) P0-5 defaults"
  let (r26, m3) ← run1 "test_r95_p2_6_bssl_fp" [48] m2
  assertEqIO r26.toUInt32 1598 s!"RB64(fused={fused}) P2-6 bssl_fp"
  let (r12, m4) ← run1 "test_r95_p1_2_chain20" [64] m3
  assertEqIO r12.toUInt32 799 s!"RB64(fused={fused}) P1-2 chain20"
  let (r24, _) ← run1 "test_r95_p2_4_ptr_wraps" [80] m4
  assertEqIO r24.toUInt32 813 s!"RB64(fused={fused}) P2-4 ptr_wraps"

#eval runFastR95 false
#eval runFastR95 true

/-! ## 2. StackAlloc & `C0Alloc` Positive Module (`FlatInterp`, `PrintC` ASan+UBSan, `PrintCpp`) -/

cpp0_decl! (wf := true, prune_inline := true) r95_stack_mod "
// =========================================================================
// [P0-4 (B1, B2)] Local RAII array & struct-with-array-field destructors
// =========================================================================
struct InnerArr {
  u64 raw;
  inline InnerArr() : raw(0ULL) {}
  inline ~InnerArr() {
    if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  }
};

struct ArrHolder {
  InnerArr a[2];
};

u32 probe_arr_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  {
    InnerArr arr[1];
    arr[0].raw = raw;
  }
  return a * 100u + probe; // 799 (NOT stale 707)
}

u32 probe_arr_holder_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  {
    ArrHolder h;
    h.a[1].raw = raw;
  }
  return a * 100u + probe; // 799 (NOT stale 707)
}

extern \"C\" u32 test_r95_p0_4_arr_dtors(u32 * cell) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  u32 r1 = probe_arr_dtor(raw, *cell);
  if (r1 != 799u) { return 411u; }
  *cell = 7u;
  u32 r2 = probe_arr_holder_dtor(raw, *cell);
  if (r2 != 799u) { return 412u; }
  return r1 + r2; // 1598
}

// =========================================================================
// [P2-4] Local scalar passed alongside `MutPtrWrapS` compiles & observes write
// =========================================================================
struct MutPtrWrapS {
  u32 * p;
};

u32 probe_mut_ptr_wrap_s(MutPtrWrapS w, const u32 & probe) {
  u32 a = probe;
  *w.p = 99u;
  return a * 100u + probe;
}

extern \"C\" u32 test_r95_p2_4_local_mut_wrap(void) {
  u32 x = 7u;
  MutPtrWrapS w;
  w.p = &x;
  return probe_mut_ptr_wrap_s(w, x); // 799
}

// =========================================================================
// [P0-8] Positive companion: move `*p`, revive via `*p = MakeUnique(...)`, read `*x`
// =========================================================================
extern \"C\" u32 test_r95_p0_8_ptr_move_revive(void * heap) {
  UniquePtr<u32> x = MakeUnique<u32>(heap, 7u);
  UniquePtr<u32> * p = &x;
  UniquePtr<u32> y = std::move(*p);
  *p = MakeUnique<u32>(heap, 42u);
  return *x + *y - 7u; // 42
}

// =========================================================================
// [P0-7] Positive companion: assign through ref `r`, then read `*p` (separate stmt)
// =========================================================================
extern \"C\" u32 test_r95_p0_7_ref_assign_sep_stmt(void * heap) {
  UniquePtr<u32> p = MakeUnique<u32>(heap, 9u);
  UniquePtr<u32> & r = p;
  r = MakeUnique<u32>(heap, 42u);
  return *p; // 42
}
"

private def r95StackFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r95_stack_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r95StackFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r95StackFullMod).isOk
#guard (PrintC.ppTHeader r95StackFullMod).isOk
#guard (PrintCpp.ppTModule r95StackFullMod).isOk

#guard fnLastParamIsI64 r95_stack_mod_fns "probe_arr_dtor"
#guard fnLastParamIsI64 r95_stack_mod_fns "probe_arr_holder_dtor"
#guard fnLastParamIsI64 r95_stack_mod_fns "probe_mut_ptr_wrap_s"

-- 2.1 `FlatInterp` parity on `r95StackFullMod` + C0Heap 0-leak checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r95StackFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r95Stack c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r4b, ()), m1) ← runFlatOn r95StackFullMod "test_r95_p0_4_arr_dtors"
    [i64] [i32] (sc + 16#64, ()) mh0
  assertEqIO r4b 1598#32 "FlatInterp P0-4 arr_dtors"

  let ((r24s, ()), m2) ← runFlatOn r95StackFullMod "test_r95_p2_4_local_mut_wrap"
    [] [i32] () m1
  assertEqIO r24s 799#32 "FlatInterp P2-4 local_mut_wrap"

  let ((r8, ()), m3) ← runFlatOn r95StackFullMod "test_r95_p0_8_ptr_move_revive"
    [i64] [i32] (h, ()) m2
  assertEqIO r8 42#32 "FlatInterp P0-8 ptr_move_revive"

  let ((r7, ()), m4) ← runFlatOn r95StackFullMod "test_r95_p0_7_ref_assign_sep_stmt"
    [i64] [i32] (h, ()) m3
  assertEqIO r7 42#32 "FlatInterp P0-7 ref_assign_sep_stmt"

  assertEqIO (loadVal m4 i64 (h + 56#64)) (some 0#64) "r95Stack live_allocs == 0"
  assertEqIO (loadVal m4 i64 (h + 64#64)) (some 0#64) "r95Stack live_bytes == 0"
  assertEqIO (loadVal m4 i32 (h + 76#64)) free0 "r95Stack free_pages restored"

-- 2.2 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r95AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r95_alias.h\"\n" ++
  "#include \"r95_stack.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  size_t pool_sz = 128u * 1024u;\n" ++
  "  uint8_t * pool = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  ASSERT(pool != NULL);\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  "  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);\n" ++
  "  uint8_t scratch[256];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 100u; it++) {\n" ++
  "    ASSERT(test_r95_p0_4_subobj_and_base(sc + 16ULL) == 1598u);\n" ++
  "    ASSERT(test_r95_p0_5_defaults(sc + 32ULL) == 1598u);\n" ++
  "    ASSERT(test_r95_p2_6_bssl_fp(sc + 48ULL) == 1598u);\n" ++
  "    ASSERT(test_r95_p1_2_chain20(sc + 64ULL) == 799u);\n" ++
  "    ASSERT(test_r95_p2_4_ptr_wraps(sc + 80ULL) == 813u);\n" ++
  "    ASSERT(test_r95_p0_4_arr_dtors(sc + 96ULL) == 1598u);\n" ++
  "    ASSERT(test_r95_p2_4_local_mut_wrap() == 799u);\n" ++
  "    ASSERT(test_r95_p0_8_ptr_move_revive(h) == 42u);\n" ++
  "    ASSERT(test_r95_p0_7_ref_assign_sep_stmt(h) == 42u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R95_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let aliasC ← match PrintC.ppTModule r95AliasMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let aliasH ← match PrintC.ppTHeader r95AliasMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackC ← match PrintC.ppTModule r95StackFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackH ← match PrintC.ppTHeader r95StackFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r95_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r95_alias.h") aliasH
    IO.FS.writeFile (dir / "r95_alias.c") aliasC
    IO.FS.writeFile (dir / "r95_stack.h") stackH
    IO.FS.writeFile (dir / "r95_stack.c") stackC
    IO.FS.writeFile (dir / "driver.c") r95AsanDriver
    let bin := dir / "r95_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r95_alias.c").toString, (dir / "r95_stack.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R95_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. `.rodata` `sizeof(::tbl)` Module (`P0-9`, `interpModuleRo`) -/

cpp0_rodata_decl! (wf := true) r95_rodata_mod "
struct Entry {
  u32 a;
  u32 b;
};

static const Entry tbl[4] = { {1u, 2u}, {3u, 4u}, {5u, 6u}, {7u, 8u} };

u64 test_sizeof_global(void) {
  u32 tbl = 0u;
  return sizeof(::tbl);
}

u64 test_sizeof_paren_global(void) {
  u32 tbl = 0u;
  return sizeof((::tbl));
}

u64 test_sizeof_bare_global(void) {
  u32 tbl = 0u;
  return sizeof ::tbl;
}

u64 test_sizeof_local_shadow(void) {
  u32 tbl = 0u;
  return sizeof(tbl);
}

u64 test_sizeof_elem_global(void) {
  u32 tbl = 0u;
  return sizeof(::tbl[0]);
}

u64 test_rodata_sum(void) {
  u32 tbl = 0u;
  return (u64)(::tbl[0].a + ::tbl[3].b);
}
"

#guard (PrintC.ppTModule r95_rodata_mod_module).isOk
#guard (PrintCpp.ppTModule r95_rodata_mod_module).isOk

#eval show IO Unit from do
  let roSt ← match RoState.ofModule 0x4000_0000#64 r95_rodata_mod_module with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"RoState.ofModule failed: {e}")
  let runRo (fn : Sym) (as rs : List Ty) (args : Tup Val as) : IO (Tup Val rs) :=
    match interpModuleRo r95_rodata_mod_module roSt 200000 fn as rs args ∅ with
    | .ok r _ => pure r
    | .ub => throw (IO.userError s!"r95_rodata_mod {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"r95_rodata_mod {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"r95_rodata_mod {fn}: exit {f}")
  let (r1, ()) ← runRo "test_sizeof_global" [] [i64] ()
  assertEqIO r1 32#64 "P0-9 test_sizeof_global"
  let (r2, ()) ← runRo "test_sizeof_paren_global" [] [i64] ()
  assertEqIO r2 32#64 "P0-9 test_sizeof_paren_global"
  let (r3, ()) ← runRo "test_sizeof_bare_global" [] [i64] ()
  assertEqIO r3 32#64 "P0-9 test_sizeof_bare_global"
  let (r4, ()) ← runRo "test_sizeof_local_shadow" [] [i64] ()
  assertEqIO r4 4#64 "P0-9 test_sizeof_local_shadow"
  let (r5, ()) ← runRo "test_sizeof_elem_global" [] [i64] ()
  assertEqIO r5 8#64 "P0-9 test_sizeof_elem_global"
  let (r6, ()) ← runRo "test_rodata_sum" [] [i64] ()
  assertEqIO r6 9#64 "P0-9 test_rodata_sum"

/-! ## 4. `P1-4` Bodyless Extern/Method ABI & `P2-5` Deep Record `hasF64` Fail-Closed -/

-- [P1-4 (A)] Bodyless `extern "C"` taking `u64` forces sibling `const u32 & probe` to ptr
#guard match compileCpp0ToC0Str "
extern \"C\" void ext_write_raw(u64 addr);
u32 f(u64 a, const u32 & probe) {
  ext_write_raw(a);
  return probe;
}
" with
  | .ok s => strHas s "* probe" || strHas s "*probe"
  | .error _ => false

#guard match lowerCpp0ToLModule "
extern \"C\" void ext_write_raw(u64 addr);
u32 f(u64 a, const u32 & probe) {
  ext_write_raw(a);
  return probe;
}
" with
  | .ok lm =>
    match lm.fns.find? (·.name == "f") with
    | some f => f.params.getLast?.map (·.ty) == some i64
    | none => false
  | .error _ => false

-- [P1-4 (B)] Bodyless `const` method forces sibling `const u32 & probe` to ptr
#guard match compileCpp0ToC0Str "
struct ExtS {
  u32 tag;
  void touch(void) const;
};
u32 g(const ExtS * s, const u32 & probe) {
  s->touch();
  return probe;
}
" with
  | .ok s => strHas s "* probe" || strHas s "*probe"
  | .error _ => false

#guard match lowerCpp0ToLModule "
struct ExtS {
  u32 tag;
  void touch(void) const;
};
u32 g(const ExtS * s, const u32 & probe) {
  s->touch();
  return probe;
}
" with
  | .ok lm =>
    match lm.fns.find? (·.name == "g") with
    | some f => f.params.getLast?.map (·.ty) == some i64
    | none => false
  | .error _ => false

-- [P1-4 (C)] Forward-declared AND defined pure helper keeps `probe` as value `u32` (`i32`)
#guard match compileCpp0ToC0Str "
u32 pure_add(u32 x);
u32 h(u32 x, const u32 & probe) {
  return probe + pure_add(x);
}
u32 pure_add(u32 x) {
  return x + 1u;
}
" with
  | .ok s => !(strHas s "* probe" || strHas s "*probe")
  | .error _ => false

#guard match lowerCpp0ToLModule "
u32 pure_add(u32 x);
u32 h(u32 x, const u32 & probe) {
  return probe + pure_add(x);
}
u32 pure_add(u32 x) {
  return x + 1u;
}
" with
  | .ok lm =>
    match lm.fns.find? (·.name == "h") with
    | some f => f.params.getLast?.map (·.ty) == some i32
    | none => false
  | .error _ => false

-- [P2-5] `c0TypeContainsF64` fails closed (`true` / `AbiClass.memOnly`) on >32-deep nesting
namespace R95RepCheck
  cpp0_record_bytes! [DeepU64_34, DeepF64_34] "
  struct DeepU64_0  { u64 v; };
  struct DeepU64_1  { DeepU64_0  v; };
  struct DeepU64_2  { DeepU64_1  v; };
  struct DeepU64_3  { DeepU64_2  v; };
  struct DeepU64_4  { DeepU64_3  v; };
  struct DeepU64_5  { DeepU64_4  v; };
  struct DeepU64_6  { DeepU64_5  v; };
  struct DeepU64_7  { DeepU64_6  v; };
  struct DeepU64_8  { DeepU64_7  v; };
  struct DeepU64_9  { DeepU64_8  v; };
  struct DeepU64_10 { DeepU64_9  v; };
  struct DeepU64_11 { DeepU64_10 v; };
  struct DeepU64_12 { DeepU64_11 v; };
  struct DeepU64_13 { DeepU64_12 v; };
  struct DeepU64_14 { DeepU64_13 v; };
  struct DeepU64_15 { DeepU64_14 v; };
  struct DeepU64_16 { DeepU64_15 v; };
  struct DeepU64_17 { DeepU64_16 v; };
  struct DeepU64_18 { DeepU64_17 v; };
  struct DeepU64_19 { DeepU64_18 v; };
  struct DeepU64_20 { DeepU64_19 v; };
  struct DeepU64_21 { DeepU64_20 v; };
  struct DeepU64_22 { DeepU64_21 v; };
  struct DeepU64_23 { DeepU64_22 v; };
  struct DeepU64_24 { DeepU64_23 v; };
  struct DeepU64_25 { DeepU64_24 v; };
  struct DeepU64_26 { DeepU64_25 v; };
  struct DeepU64_27 { DeepU64_26 v; };
  struct DeepU64_28 { DeepU64_27 v; };
  struct DeepU64_29 { DeepU64_28 v; };
  struct DeepU64_30 { DeepU64_29 v; };
  struct DeepU64_31 { DeepU64_30 v; };
  struct DeepU64_32 { DeepU64_31 v; };
  struct DeepU64_33 { DeepU64_32 v; };
  struct DeepU64_34 { DeepU64_33 v; };

  struct DeepF64_0  { f64 v; };
  struct DeepF64_1  { DeepF64_0  v; };
  struct DeepF64_2  { DeepF64_1  v; };
  struct DeepF64_3  { DeepF64_2  v; };
  struct DeepF64_4  { DeepF64_3  v; };
  struct DeepF64_5  { DeepF64_4  v; };
  struct DeepF64_6  { DeepF64_5  v; };
  struct DeepF64_7  { DeepF64_6  v; };
  struct DeepF64_8  { DeepF64_7  v; };
  struct DeepF64_9  { DeepF64_8  v; };
  struct DeepF64_10 { DeepF64_9  v; };
  struct DeepF64_11 { DeepF64_10 v; };
  struct DeepF64_12 { DeepF64_11 v; };
  struct DeepF64_13 { DeepF64_12 v; };
  struct DeepF64_14 { DeepF64_13 v; };
  struct DeepF64_15 { DeepF64_14 v; };
  struct DeepF64_16 { DeepF64_15 v; };
  struct DeepF64_17 { DeepF64_16 v; };
  struct DeepF64_18 { DeepF64_17 v; };
  struct DeepF64_19 { DeepF64_18 v; };
  struct DeepF64_20 { DeepF64_19 v; };
  struct DeepF64_21 { DeepF64_20 v; };
  struct DeepF64_22 { DeepF64_21 v; };
  struct DeepF64_23 { DeepF64_22 v; };
  struct DeepF64_24 { DeepF64_23 v; };
  struct DeepF64_25 { DeepF64_24 v; };
  struct DeepF64_26 { DeepF64_25 v; };
  struct DeepF64_27 { DeepF64_26 v; };
  struct DeepF64_28 { DeepF64_27 v; };
  struct DeepF64_29 { DeepF64_28 v; };
  struct DeepF64_30 { DeepF64_29 v; };
  struct DeepF64_31 { DeepF64_30 v; };
  struct DeepF64_32 { DeepF64_31 v; };
  struct DeepF64_33 { DeepF64_32 v; };
  struct DeepF64_34 { DeepF64_33 v; };
  "
end R95RepCheck

theorem r95_p2_5_deep_rep_abi_check :
    R95RepCheck.DeepU64_34.hasF64 = true ∧
    R95RepCheck.DeepF64_34.hasF64 = true :=
  ⟨rfl, rfl⟩

/-! ## 5. Adversarial Fail-Closed Negative Guards (ALL `errHas`, ZERO bare `isErr`) -/

section NegativeGuards

-- [P0-1 (A)] FnPtr wrapper stashes `&local` into `caller_out` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
void real_stash(S ** dst, S * p) { *dst = p; }
void wrap_fp(void (*fp)(S **, S *), S ** dst, S * p) { fp(dst, p); }
void bad_fp_stash(S ** caller_out) {
  S local = {0};
  wrap_fp(real_stash, caller_out, &local);
}
") "dangling pointer"

-- [P0-1 (B)] FnPtr wrapper returns dangling `&local` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * id_s(S * p) { return p; }
S * wrap_ret(S * (*fp)(S *), S * p) { return fp(p); }
S * bad_fp_ret(void) {
  S local = {0};
  return wrap_ret(id_s, &local);
}
") "dangling stack pointer"

-- [P0-1 (C1)] Virtual method wrapper (`Base::stash`) REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Base {
  virtual void stash(S ** dst, S * p) { *dst = p; }
};
void wrap_virt(Base * b, S ** dst, S * p) { b->stash(dst, p); }
void bad_virt(Base * b, S ** caller_out) {
  S local = {0};
  wrap_virt(b, caller_out, &local);
}
") "dangling pointer"

-- [P0-1 (C2)] Virtual method wrapper where `Base::stash` is empty & `Derived::stash` stashes!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Base {
  virtual void stash(S ** dst, S * p) {}
};
struct Derived : Base {
  void stash(S ** dst, S * p) override { *dst = p; }
};
void wrap_virt(Base * b, S ** dst, S * p) { b->stash(dst, p); }
void bad_virt_override(Base * b, S ** caller_out) {
  S local = {0};
  wrap_virt(b, caller_out, &local);
}
") "dangling pointer"

-- [P0-1 (D)] Direct FnPtr call bypassing `paramDeepStore` (`copy2(&p_out, &p_in)`) REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
void copy2(Box ** dst, Box ** src) { (*dst)->p = (*src)->p; }
void bad_deep_fp(Box * ext_box) {
  S local = {0};
  Box in_b = {0};
  in_b.p = &local;
  Box * p_out = ext_box;
  Box * p_in = &in_b;
  void (*fp)(Box **, Box **) = copy2;
  fp(&p_out, &p_in);
}
") "dangling pointer"

-- [P0-2 (A1)] 2-iteration `for` shift register in helper REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_loop(S * p) {
  S * a = nullptr;
  S * b = nullptr;
  for (u32 i = 0u; i < 2u; ++i) {
    a = b;
    b = p;
  }
  return a;
}
S * bad_loop(void) {
  S local = {0};
  return sneak_loop(&local);
}
") "dangling stack pointer"

-- [P0-2 (A2)] Backward `goto` shift register in helper REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_goto(S * p) {
  S * a = nullptr;
  S * b = nullptr;
  u32 i = 0u;
again:
  a = b;
  b = p;
  i = i + 1u;
  if (i < 2u) { goto again; }
  return a;
}
S * bad_goto_helper(void) {
  S local = {0};
  return sneak_goto(&local);
}
") "dangling stack pointer"

-- [P0-2 (B1)] Local pointer-to-local store `S ** pp = &tmp; *pp = p; return tmp;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_ptr(S * p) {
  S * tmp = nullptr;
  S ** pp = &tmp;
  *pp = p;
  return tmp;
}
S * bad_ptr(void) {
  S local = {0};
  return sneak_ptr(&local);
}
") "dangling stack pointer"

-- [P0-2 (B2)] Local ref-to-pointer store `S * & r = tmp; r = p; return tmp;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_ref_ptr(S * p) {
  S * tmp = nullptr;
  S * & r = tmp;
  r = p;
  return tmp;
}
S * bad_ref_to_local_ptr(void) {
  S local = {0};
  return sneak_ref_ptr(&local);
}
") "dangling stack pointer"

-- [P0-3 (A)] Local reference `S & r = *p; return &r;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * id_via_ref(S * p) {
  S & r = *p;
  return &r;
}
S * bad_ref_addr(void) {
  S local = {0};
  return id_via_ref(&local);
}
") "dangling stack pointer"

-- [P0-3 (B)] `S & id_ref(S * p) { S & r = *p; return r; }` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S & id_ref(S * p) {
  S & r = *p;
  return r;
}
S & bad_ret_ref(void) {
  S local = {0};
  return id_ref(&local);
}
") "dangling reference"

-- [P0-3 (C)] `S & deref_ref(S * p) { return *p; }` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S & deref_ref(S * p) {
  return *p;
}
S & bad_ret_deref_ref(void) {
  S local = {0};
  return deref_ref(&local);
}
") "dangling reference"

-- [P0-6 (A)] `goto enter;` into `while (*p > 0u)` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_goto_into_loop(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 7u);
  goto enter;
  while (*p > 0u) {
    u32 v = *p;
  enter: {
    UniquePtr<u32> q = std::move(p);
  }
  }
  return 0u;
}
") "moved-from"

-- [P0-6 (B)] `goto enter;` into `while (flag)` where pre-label moves `p` on iter 2 & 3!
#guard errHas (compileCpp0ToC0 "
u32 bad_goto_into_loop_pre_move(void * h, u32 flag) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 7u);
  goto enter;
  while (flag != 0u) {
    UniquePtr<u32> q = std::move(p);
  enter:
    flag = flag - 1u;
  }
  return 0u;
}
") "moved-from"

-- [P0-7 (A)] Assigning through ref `r = MakeUnique(...)` preserves `refAliases[r]`!
#guard errHas (compileCpp0ToC0 "
u32 take_two(u32 v, UniquePtr<u32> p) { return v + *p; }
u32 bad_ref_assign_erase(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  UniquePtr<u32> & r = p;
  r = MakeUnique<u32>(h, 42u);
  return take_two(*r, std::move(p));
}
") "same expression"

-- [P0-7 (B)] Multi-return `callStmt` `(r, d) = make_pair(&p)` preserves `refAliases[r]`!
#guard errHas (compileCpp0ToC0 "
(UniquePtr<u32> *, u32) make_pair(UniquePtr<u32> * xp) {
  return (xp, 1u);
}
u32 take_two(u32 v, UniquePtr<u32> p) { return v + *p; }
u32 bad_ref_callstmt_erase(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  UniquePtr<u32> * pp = &p;
  UniquePtr<u32> * & r = pp;
  u32 d = 0u;
  (r, d) = make_pair(&p);
  return take_two(**r, std::move(p)) + d;
}
") "same expression"

-- [P0-8 (A1)] Cross-stmt UAM via pointer alias: move `*p`, then read `*x` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_uam(void * h) {
  UniquePtr<u32> x = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &x;
  UniquePtr<u32> y = std::move(*p);
  return *x;
}
") "moved-from"

-- [P0-8 (A2)] Cross-stmt UAM via pointer alias: move `x`, then read `**p` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_read_uam(void * h) {
  UniquePtr<u32> x = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &x;
  UniquePtr<u32> y = std::move(x);
  return **p;
}
") "moved-from"

-- [P0-8 (B1)] Cross-stmt UAM via block-scoped ref alias: move `r`, then read `*x` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_ref_uam(void * h) {
  UniquePtr<u32> x = MakeUnique<u32>(h, 7u);
  {
    UniquePtr<u32> & r = x;
    UniquePtr<u32> y = std::move(r);
  }
  return *x;
}
") "moved-from"

-- [P0-8 (B2)] Cross-stmt UAM via ref alias: move `x`, then read `*r` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_ref_read_uam(void * h) {
  UniquePtr<u32> x = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> & r = x;
  UniquePtr<u32> y = std::move(x);
  return *r;
}
") "moved-from"

-- [P1-2] 20-method chain in single class converges & rejects escaping `&local`!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Chain20Esc {
  u32 dummy;
  inline S * m19(S * p) const { return p; }
  inline S * m18(S * p) const { return m19(p); }
  inline S * m17(S * p) const { return m18(p); }
  inline S * m16(S * p) const { return m17(p); }
  inline S * m15(S * p) const { return m16(p); }
  inline S * m14(S * p) const { return m15(p); }
  inline S * m13(S * p) const { return m14(p); }
  inline S * m12(S * p) const { return m13(p); }
  inline S * m11(S * p) const { return m12(p); }
  inline S * m10(S * p) const { return m11(p); }
  inline S * m9(S * p) const { return m10(p); }
  inline S * m8(S * p) const { return m9(p); }
  inline S * m7(S * p) const { return m8(p); }
  inline S * m6(S * p) const { return m7(p); }
  inline S * m5(S * p) const { return m6(p); }
  inline S * m4(S * p) const { return m5(p); }
  inline S * m3(S * p) const { return m4(p); }
  inline S * m2(S * p) const { return m3(p); }
  inline S * m1(S * p) const { return m2(p); }
  inline S * m0(S * p) const { return m1(p); }
};
S * bad_chain20_escape(void) {
  Chain20Esc c = {0};
  S local = {0};
  return c.m0(&local);
}
") "dangling stack pointer"

end NegativeGuards

/-! ## 6. `<= std3` Axiom Audit Gate -/

theorem r95_soundness_wf_std3 :
    (∀ f ∈ r95_alias_mod_fns, f.Wf) ∧
    (∀ f ∈ r95_stack_mod_fns, f.Wf) ∧
    (∀ f ∈ r95_rodata_mod_fns, f.Wf) :=
  ⟨r95_alias_mod_fns_wf, r95_stack_mod_fns_wf, r95_rodata_mod_fns_wf⟩

#assert_std3 r95_soundness_wf_std3
#assert_std3 r95_p2_5_deep_rep_abi_check

end LeanQbeTest.T.SoundnessR95Cpp0Test
