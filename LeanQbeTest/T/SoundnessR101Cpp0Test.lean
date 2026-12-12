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
# Audit R101 + R102 C++0 Soundness Regression & Adversarial Suite (`SoundnessR101Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
multi-TU isolation parity, `C0Heap` zero-leak / zero-double-free verification, IR parameter ABI
guards, fail-closed semantic `errHas` negative guards, `0` X64/Arm64 imports, and `#assert_std3`
axiom audit closing 100% of Audit R101 (`P0-3..P0-9`, `P1-4..P1-7`, `P2-9`) and Audit R102
(`P0-4..P0-6`, `P1-6..P1-7`) C++0 findings:
- `[R101 P0-3]`: Polymorphic `BasePoly` virtual `const` dispatch & `cpp0::dyn_cast` alias + rodata.
- `[R101 P0-4]`: `clsTagsOfQualPrep` namespace/typedef shadowing, relative path, fuel, & alias.
- `[R101 P0-5]`: `PtrBox { u8 * p; }` struct-field `const`-stripping & rodata write rejection.
- `[R101 P0-6]`: Pointer arithmetic (`z + a`, `z[a]`, `&kRaw[0] - base`, `ro_p - cbase`) rejection.
- `[R101 P0-7]`: `std::move(a)` `fromConstPtrInt` propagation & scoped `enum class : u64` check.
- `[R101 P0-8]`: Nested `const u8 **`, `ConstHolder -> MutHolder`, `void *` laundering, & `union`
  punning rejection.
- `[R101 P0-9]`: `isolateTuPrivateStatics` preserving global multi-TU `call_table` targets.
- `[R101 P1-4]`: Elaborated `.structTag`/`.unionTag`/`.enumTag` namespace shadowing in `Mangle`.
- `[R101 P1-5]`: Lowered `__val`/`__sroa`/`__mem`/`__cval` & Pass-4 dtor tainting in multi-TU.
- `[R101 P1-6]`: `FnPtrLower` preserving `isInline` on non-address-taken overloaded static siblings.
- `[R101 P1-7]`: Shared ISO `[over.ics.rank]`/`[over.match.best]` in `OverloadStd` & `ClassRaii`.
- `[R102 P0-4]`: `methodRetTempTags` fail-closed on `optional<Evil>::value()` with unrelated method.
- `[R102 P0-5]`: Constructor `sNoThis` preserving `paramDeepStore`/`paramDerefDeepStore` on `this`.
- `[R102 P0-6]`: Synthetic `s.fld` (`PtrBox`) alias invalidation across arrow/ref/copy/call/method.
- `[R102 P1-6]`: Constructor `hasMutableReinterpret` ABI parity across Pass 2.5 / 3 / 5a / 6.
- `[R102 P1-7]`: `applyAliasResultsToSym` updating `sym.freeOperators` & `ci.operators`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR101Cpp0Test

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
    throwError "SoundnessR101Cpp0Test leaked arch imports: {arch.toList}"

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

/-! ## 1. `[R101 P0-9, P1-5, P1-6]` Multi-TU Isolation & Dispatch Parity Module -/

private def r101MultiHdr : String := "
typedef u32 (*NullaryFn)(void);
typedef u32 (*UnaryFn)(u32);
typedef u32 (*PtrOutFn)(u32 *);

// [P0-9] TU 1 exports external `f`, TU 0 has private `static f` + sole indirect call site
NullaryFn tu1_get_f(void);

// [P1-5] Transitive inline ctor (`__val`/`__sroa`) & Pass-4 inline dtor referencing `kTab`
UnaryFn tu1_get_leaf_fn(void);
PtrOutFn tu1_get_guard_fn(void);

// [P1-6] Overloaded `static inline` sibling methods across TUs
struct OvStatic {
  static inline u32 f(u32 x) { return x + 1u; }
  static inline u32 f(u32 x, u32 y) { return x + y + 2u; }
};
u32 tu1_call_ov2(u32 a, u32 b);
"

private def r101MultiSharedBody : String := "
struct LeafR101 {
  u32 val;
  inline LeafR101(u32 idx) : val(kTab[idx]) {}
};

struct GuardR101 {
  u32 * out;
  inline GuardR101(u32 * p) : out(p) {}
  inline ~GuardR101() { *out = *out + kTab[0]; }
};

static inline u32 make_leaf_val(u32 idx) {
  LeafR101 lf(idx);
  return lf.val;
}

static inline u32 run_guard_dtor(u32 * out) {
  {
    GuardR101 g(out);
    (void)g;
  }
  return *out;
}
"

private def r101MultiTu0 : String :=
  "#include \"r101_multi.hpp\"\n" ++
  "static const u32 kTab[2] = { 10u, 20u };\n" ++
  "static u32 f(void) { return 10u; }\n" ++
  r101MultiSharedBody ++
  "static u32 run_nullary(NullaryFn cb) { return cb(); }\n" ++
  "static u32 run_unary(UnaryFn cb, u32 x) { return cb(x); }\n" ++
  "static u32 run_ptrout(PtrOutFn cb, u32 * p) { return cb(p); }\n" ++
  "extern \"C\" u32 test_r101_p0_9_static_vs_extern(void) {\n" ++
  "  return run_nullary(&f) * 100u + run_nullary(tu1_get_f());\n" ++
  "}\n" ++
  "extern \"C\" u32 test_r101_p1_5_ctor_dtor_multi_tu(u32 * scratch) {\n" ++
  "  u32 l0 = run_unary(&make_leaf_val, 1u);\n" ++
  "  u32 l1 = run_unary(tu1_get_leaf_fn(), 1u);\n" ++
  "  *scratch = 1u;\n" ++
  "  u32 g0 = run_ptrout(&run_guard_dtor, scratch);\n" ++
  "  *scratch = 2u;\n" ++
  "  u32 g1 = run_ptrout(tu1_get_guard_fn(), scratch);\n" ++
  "  // l0=20, l1=40, g0=11, g1=32 -> 20*1000000 + 40*10000 + 11*100 + 32 = 20401132\n" ++
  "  return l0 * 1000000u + l1 * 10000u + g0 * 100u + g1;\n" ++
  "}\n" ++
  "extern \"C\" u32 test_r101_p1_6_static_ov_sibling(void) {\n" ++
  "  UnaryFn fp = &OvStatic::f;\n" ++
  "  u32 a = run_unary(fp, 5u);\n" ++
  "  u32 b = OvStatic::f(3u, 4u);\n" ++
  "  u32 c = tu1_call_ov2(7u, 8u);\n" ++
  "  // 6 * 10000 + 9 * 100 + 17 = 60917\n" ++
  "  return a * 10000u + b * 100u + c;\n" ++
  "}\n"

private def r101MultiTu1 : String :=
  "#include \"r101_multi.hpp\"\n" ++
  "static const u32 kTab[2] = { 30u, 40u };\n" ++
  "u32 f(void) { return 20u; }\n" ++
  "NullaryFn tu1_get_f(void) { return &f; }\n" ++
  r101MultiSharedBody ++
  "UnaryFn tu1_get_leaf_fn(void) { return &make_leaf_val; }\n" ++
  "PtrOutFn tu1_get_guard_fn(void) { return &run_guard_dtor; }\n" ++
  "u32 tu1_call_ov2(u32 a, u32 b) { return OvStatic::f(a, b); }\n"

run_cmd do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/r101_multitu_elab_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "r101_multi.hpp"
  let tu0Path := tmpDir / "tu0.cpp"
  let tu1Path := tmpDir / "tu1.cpp"
  IO.FS.writeFile hdrPath r101MultiHdr
  IO.FS.writeFile tu0Path r101MultiTu0
  IO.FS.writeFile tu1Path r101MultiTu1
  try
    elabCpp0Files (some `r101_multi_mod) [tu0Path.toString, tu1Path.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tu0Path catch _ => pure ()
    try IO.FS.removeFile tu1Path catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def r101MultiMod : LeanQbe.T.Module :=
  { fns := topoSortFns r101_multi_mod_fns.length [] r101_multi_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r101MultiMod.checkAcyclic == true
#guard (PrintC.ppTModule r101MultiMod).isOk
#guard (PrintC.ppTHeader r101MultiMod).isOk
#guard (PrintCpp.ppTModule r101MultiMod).isOk

/-! ## 2. Single-TU Runtime Parity Module (`R101 P0-3, P0-4, P1-4, P1-7` + `R102 P0-4..P1-7`) -/

cpp0_decl! (wf := true, prune_inline := true) r101_cpp_mod "
// =========================================================================
// [R101 P0-3] Polymorphic `BasePoly` virtual `const` dispatch & `dyn_cast`
// =========================================================================
struct BasePoly {
  virtual void touch() const {}
};

struct DerivedWithPtr : public BasePoly {
  u32 * p;
  inline DerivedWithPtr(u32 * q) : p(q) {}
  virtual void touch() const override { *p = 99u; }
};

struct DerivedMut : public BasePoly {
  mutable u32 hits;
  inline DerivedMut(u32 h) : hits(h) {}
  virtual void touch() const override { hits = 99u; }
};

struct PureBasePoly {
  virtual u32 read() const { return 1u; }
};

struct PureDerivedPoly : public PureBasePoly {
  u32 val;
  inline PureDerivedPoly(u32 v) : val(v) {}
  virtual u32 read() const override { return val; }
};

u32 p03_virt_ptr(const BasePoly * bp, const u32 & h) {
  u32 before = h;
  bp->touch();
  return before * 100u + h; // MUST be 799 (NOT stale 707!)
}

u32 p03_virt_mut(const BasePoly * bp, const u32 & h) {
  u32 before = h;
  bp->touch();
  return before * 100u + h; // MUST be 799!
}

u32 p03_dyncast_ptr(const BasePoly * bp, const u32 & h) {
  const DerivedWithPtr * dp = cpp0::dyn_cast<DerivedWithPtr>(bp);
  u32 before = h;
  if (dp != nullptr) { *dp->p = 99u; }
  return before * 100u + h; // MUST be 799!
}

u32 p03_dyncast_mut(const BasePoly * bp, const u32 & h) {
  const DerivedMut * dp = cpp0::dyn_cast<DerivedMut>(bp);
  u32 before = h;
  if (dp != nullptr) { dp->hits = 99u; }
  return before * 100u + h; // MUST be 799!
}

// Precision control: pure immutable polymorphic hierarchy keeps `.valueReg` (`i32`)!
u32 p03_pure_poly_control(const PureBasePoly * bp, const u32 & h) {
  return (bp->read() * 100u) | h;
}

// =========================================================================
// [R101 P0-4] `clsTagsOfQualPrep` shadowing, relative path, fuel, & aliases
// =========================================================================
struct DirtyRaii {
  u64 raw;
  inline DirtyRaii(u64 r) : raw(r) {}
  inline ~DirtyRaii() {
    if (raw != 0ULL) {
      *reinterpret_cast<u32 *>(raw) = 99u;
    }
  }
};

struct Val { u32 x; }; // global immutable struct shadowing `ns_p04::Val`!

namespace ns_p04 {
  typedef DirtyRaii Val;

  namespace sub {
    typedef DirtyRaii RelVal;
  }

  typedef DirtyRaii D0;
  typedef D0 D1; typedef D1 D2; typedef D2 D3; typedef D3 D4;
  typedef D4 D5; typedef D5 D6; typedef D6 D7; typedef D7 D8;
  typedef D8 D9; typedef D9 D10; typedef D10 D11; typedef D11 D12;
  typedef D12 D13; typedef D13 D14; typedef D14 D15; typedef D15 D16;
  typedef D16 D17;

  u32 p04_shadow_dtor(u64 raw, const u32 & h) {
    u32 before = h;
    { Val v(raw); (void)v; }
    return before * 100u + h; // 799!
  }

  u32 p04_relpath_dtor(u64 raw, const u32 & h) {
    u32 before = h;
    { sub::RelVal v(raw); (void)v; }
    return before * 100u + h; // 799!
  }

  u32 p04_deep_td_dtor(u64 raw, const u32 & h) {
    u32 before = h;
    { D17 v(raw); (void)v; }
    return before * 100u + h; // 799!
  }

  u32 p04_local_using_dtor(u64 raw, const u32 & h) {
    using LocalVal = DirtyRaii;
    u32 before = h;
    { LocalVal v(raw); (void)v; }
    return before * 100u + h; // 799!
  }
}

struct ClsUsingP04 {
  using InnerVal = DirtyRaii;
  static u32 run(u64 raw, const u32 & h) {
    u32 before = h;
    { InnerVal v(raw); (void)v; }
    return before * 100u + h; // 799!
  }
};

// =========================================================================
// [R101 P1-4] Elaborated `.structTag`/`.unionTag`/`.enumTag` shadowing
// =========================================================================
struct Box { u32 x; u32 y; };
union UTag { u32 a; u64 b; };
enum ETag { E_VAL = 11u };

namespace ns_p14 {
  struct Box { u32 y; u32 x; }; // swapped offsets: y@0, x@4!
  union UTag { u64 b; u32 a; };
  enum ETag { E_VAL = 22u };

  u32 read_shadowed_tags(u64 raw) {
    const struct Box * b = reinterpret_cast<const struct Box *>(raw);
    const union UTag * u = reinterpret_cast<const union UTag *>(raw);
    enum ETag e = E_VAL;
    return b->x * 1000u + (u->a & 0xffu) * 10u + static_cast<u32>(e);
  }
}

// =========================================================================
// [R101 P1-7] ISO C++ `[over.ics.rank]`/`[over.match.best]` (free + class)
// =========================================================================
struct OvBase101 { u32 v; };
struct OvDer101 : public OvBase101 {};
struct OvS101 { u32 v; };
static inline const OvS101 make_const_ovs101(u32 v) { OvS101 s; s.v = v; return s; }

u32 ov_ref_ptr(const u32 & a, u32 * p) { return a + *p + 10u; }
u32 ov_ref_ptr(u32 a, const u32 * p) { return a + *p + 20u; }

u32 ov_rval_cv(OvS101 && s) { return s.v + 1u; }
u32 ov_rval_cv(const OvS101 && s) { return s.v + 2u; }

u32 ov_rval_vs_cref(const OvS101 && s) { return s.v + 3u; }
u32 ov_rval_vs_cref(const OvS101 & s) { return s.v + 4u; }

u32 ov_void_cv(void * p) { return (p != nullptr) ? 11u : 0u; }
u32 ov_void_cv(const void * p) { return (p != nullptr) ? 22u : 0u; }

u32 ov_base_ptr_ref(OvBase101 * const & p) { return p->v * 7u; }
u32 ov_base_ptr_ref(const OvBase101 * const & p) { return p->v * 9u; }

struct OvClass101 {
  u32 tag;
  inline OvClass101(void * p) : tag((p != nullptr) ? 5u : 0u) {}
  inline OvClass101(const void * p) : tag((p != nullptr) ? 6u : 0u) {}
  inline u32 pick(void * p) const { return (p != nullptr) ? (tag + 10u) : 0u; }
  inline u32 pick(const void * p) const { return (p != nullptr) ? (tag + 20u) : 0u; }
  inline u32 mcv(u32 x) { return x + 1u; }
  inline u32 mcv(u32 x) const { return x + 2u; }
  inline u32 mrv(OvS101 && s) const { return s.v + 7u; }
  inline u32 mrv(const OvS101 && s) const { return s.v + 8u; }
};

// =========================================================================
// [R102 P0-4] `methodRetTempTags` fail-closed on `optional<Evil>::value()`
// =========================================================================
struct UnrelatedVal {
  u32 value() const { return 0u; }
};

struct EvilOpt {
  u64 raw;
  inline EvilOpt(u64 r) : raw(r) {}
  EvilOpt(const EvilOpt &) = delete;
  inline EvilOpt(EvilOpt && o) : raw(o.raw) { o.raw = 0ULL; }
  inline ~EvilOpt() {
    if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  }
};

struct EvilOptCopy {
  u64 raw;
  inline EvilOptCopy(u64 r) : raw(r) {}
  inline EvilOptCopy(const EvilOptCopy & o) : raw(o.raw) {}
  inline ~EvilOptCopy() {
    if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  }
};

u32 r102_p04_opt_cref_value(const std::optional<EvilOptCopy> & opt, const u32 & probe) {
  u32 a = probe;
  opt.value(); // Exact R102 P0-4 exploit: sig has const&, UnrelatedVal::value() exists!
  return a * 100u + probe; // MUST promote `probe` to `i64` and return 799 (NOT 707)!
}

u32 r102_p04_opt_value(std::optional<EvilOpt> opt, const u32 & probe) {
  u32 a = probe;
  std::move(opt).value();
  return a * 100u + probe; // MUST be 799 (NOT stale 707!)
}

// =========================================================================
// [R102 P0-5] Safe same-scope constructor deep-store control
// =========================================================================
struct Setter102 {
  u32 ** pp;
  inline Setter102(u32 ** out, u32 * val) : pp(out) { *this->pp = val; }
};

// =========================================================================
// [R102 P0-6] Safe `PtrBox` rebind control (`UniquePtr` zero-leak/zero-DF)
// =========================================================================
struct PtrBoxU102 {
  UniquePtr<u32> * p;
};

u32 r102_p06_safe_ptrbox(void * heap) {
  UniquePtr<u32> a = MakeUnique<u32>(heap, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(heap, 22u);
  PtrBoxU102 pb;
  pb.p = &a;
  pb.p = &b;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *a; // 22 + 11 = 33
}

// =========================================================================
// [R102 P1-6] Dirty constructor `hasMutableReinterpret` ABI parity
// =========================================================================
static inline void dirty_poke_cell(u64 raw) {
  if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 88u; }
}

struct Small102 {
  u32 x;
};

struct DirtyHolder102 {
  u32 v;
  inline DirtyHolder102(const Small102 & s, u64 raw) {
    u32 before = s.x;
    dirty_poke_cell(raw);
    v = before * 100u + s.x; // 588 when raw == &s.x, 505 when raw == 0!
  }
};

// =========================================================================
// [R102 P1-7] Dirty free operator `sym.freeOperators` ABI parity
// =========================================================================
struct OpVal102 {
  u32 x;
};

static inline OpVal102 operator+(const OpVal102 & a, u64 raw) {
  u32 before = a.x;
  dirty_poke_cell(raw);
  OpVal102 r;
  r.x = before * 100u + a.x; // 688 when raw == &a.x!
  return r;
}

extern \"C\" u32 test_r101_p03_p04_alias(void) {
  u32 cell = 7u;
  DerivedWithPtr dp(&cell);
  u32 r1 = p03_virt_ptr(&dp, cell); // 799

  DerivedMut dm(7u);
  u32 r2 = p03_virt_mut(&dm, dm.hits); // 799

  cell = 7u;
  u32 r3 = p03_dyncast_ptr(&dp, cell); // 799

  dm.hits = 7u;
  u32 r4 = p03_dyncast_mut(&dm, dm.hits); // 799

  PureDerivedPoly pp(4u);
  u32 c0 = 5u;
  u32 r5 = p03_pure_poly_control(&pp, c0); // 405

  u32 s1 = 7u;
  u32 r6 = ns_p04::p04_shadow_dtor(reinterpret_cast<u64>(&s1), s1); // 799
  u32 s2 = 7u;
  u32 r7 = ns_p04::p04_relpath_dtor(reinterpret_cast<u64>(&s2), s2); // 799
  u32 s3 = 7u;
  u32 r8 = ns_p04::p04_deep_td_dtor(reinterpret_cast<u64>(&s3), s3); // 799
  u32 s4 = 7u;
  u32 r9 = ns_p04::p04_local_using_dtor(reinterpret_cast<u64>(&s4), s4); // 799
  u32 s5 = 7u;
  u32 r10 = ClsUsingP04::run(reinterpret_cast<u64>(&s5), s5); // 799

  // 9 * 799 + 405 = 7191 + 405 = 7596
  return r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10;
}

extern \"C\" u32 test_r101_p14_p17_r102_parity(void * heap) {
  // [R101 P1-4] Elaborated struct/union/enum shadowing
  ns_p14::Box nb;
  nb.y = 3u;
  nb.x = 9u;
  u32 t14 = ns_p14::read_shadowed_tags(reinterpret_cast<u64>(&nb)); // 9000 + 30 + 22 = 9052

  // [R101 P1-7] Overload resolution (free + class)
  u32 vx = 3u;
  u32 vy = 4u;
  u32 o1 = ov_ref_ptr(vx, &vy); // 3 + 4 + 10 = 17
  OvS101 os; os.v = 10u;
  u32 o2 = ov_rval_cv(std::move(os)); // 11
  u32 o3 = ov_rval_vs_cref(make_const_ovs101(10u)); // 13
  u32 o4 = ov_void_cv(&vx); // 11
  OvDer101 od; od.v = 5u;
  OvDer101 * odp = &od;
  u32 o5 = ov_base_ptr_ref(odp); // 35
  OvClass101 oc(&vx); // tag = 5
  OvS101 os3; os3.v = 10u;
  u32 o6a = oc.pick(&vx) + oc.mcv(10u) + oc.mrv(std::move(os3)); // 15 + 11 + 17 = 43
  const OvClass101 & coc = oc;
  u32 o6 = o6a + coc.mcv(10u); // 43 + 12 = 55
  u32 t17 = o1 + o2 + o3 + o4 + o5 + o6; // 17 + 11 + 13 + 11 + 35 + 55 = 142

  // [R102 P0-4] `optional<Evil>::value()` temp dtor alias (`const &` + move-only)
  u32 p4cellC = 7u;
  std::optional<EvilOptCopy> optEvC =
      std::optional<EvilOptCopy>(EvilOptCopy(reinterpret_cast<u64>(&p4cellC)));
  u32 t04c = r102_p04_opt_cref_value(optEvC, p4cellC); // 799
  u32 p4cell = 7u;
  std::optional<EvilOpt> optEv = std::optional<EvilOpt>(EvilOpt(reinterpret_cast<u64>(&p4cell)));
  u32 t04 = r102_p04_opt_value(std::move(optEv), p4cell); // 799

  // [R102 P0-5] Safe same-scope ctor deep-store control
  u32 * slot = nullptr;
  u32 local = 42u;
  Setter102 setOk(&slot, &local);
  (void)setOk;
  u32 t05 = *slot; // 42

  // [R102 P0-6] Safe PtrBox control
  u32 t06 = r102_p06_safe_ptrbox(heap); // 33

  // [R102 P1-6] Dirty ctor `hasMutableReinterpret` ABI parity
  Small102 sm; sm.x = 5u;
  DirtyHolder102 dh1(sm, reinterpret_cast<u64>(&sm.x)); // 588
  Small102 sm2; sm2.x = 5u;
  DirtyHolder102 dh2(sm2, 0ULL); // 505
  u32 t16 = dh1.v + dh2.v; // 1093

  // [R102 P1-7] Dirty free operator `sym.freeOperators` ABI parity
  OpVal102 ov; ov.x = 6u;
  OpVal102 res = ov + reinterpret_cast<u64>(&ov.x); // 688
  u32 t17op = res.x; // 688

  // 9052 + 142 + 799 + 799 + 42 + 33 + 1093 + 688 = 12648
  return t14 + t17 + t04c + t04 + t05 + t06 + t16 + t17op;
}

// Stackalloc-free entry point for `FastInterp.RB64` (unfused + fused) parity!
extern \"C\" u32 test_r101_fast_parity(u64 buf) {
  u32 * cell = reinterpret_cast<u32 *>(buf);
  *cell = 7u;
  u32 a = ns_p04::p04_shadow_dtor(buf, *cell); // 799

  ns_p14::Box * nb = reinterpret_cast<ns_p14::Box *>(buf + 16ULL);
  nb->y = 3u;
  nb->x = 9u;
  u32 b = ns_p14::read_shadowed_tags(buf + 16ULL); // 9052

  Small102 * sm = reinterpret_cast<Small102 *>(buf + 32ULL);
  sm->x = 5u;
  DirtyHolder102 dh(*sm, buf + 32ULL); // 588

  OpVal102 * ov = reinterpret_cast<OpVal102 *>(buf + 48ULL);
  ov->x = 6u;
  OpVal102 opr = (*ov) + (buf + 48ULL); // 688

  // 799 + 9052 + 588 + 688 = 11127
  return a + b + dh.v + opr.x;
}
"

-- IR ABI checks: polymorphic / shadowed / `optional<Evil>::value()` exploits promote to `i64`,
-- while pure polymorphic read keeps `.valueReg` (`i32`)!
#guard fnLastParamIsI64 r101_cpp_mod_fns "p03_virt_ptr" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "p03_virt_mut" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "p03_dyncast_ptr" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "p03_dyncast_mut" == true
#guard fnLastParamIsI32 r101_cpp_mod_fns "p03_pure_poly_control" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "ns_p04__p04_shadow_dtor" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "ns_p04__p04_relpath_dtor" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "ns_p04__p04_deep_td_dtor" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "ns_p04__p04_local_using_dtor" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "ClsUsingP04__run" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "r102_p04_opt_cref_value" == true
#guard fnLastParamIsI64 r101_cpp_mod_fns "r102_p04_opt_value" == true

private def r101FullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r101_cpp_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r101FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r101FullMod).isOk
#guard (PrintC.ppTHeader r101FullMod).isOk
#guard (PrintCpp.ppTModule r101FullMod).isOk

/-! ## 3. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 3.1 `FlatInterp` parity on multi-TU & single-TU modules + `C0Heap` 0-leak check
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)

  let ((mP09, ()), _) ← runFlatOn r101MultiMod "test_r101_p0_9_static_vs_extern" [] [i32] () m0
  assertEqIO mP09 1020#32 "FlatInterp R101 P0-9 static_vs_extern"

  let ((mP15, ()), _) ← runFlatOn r101MultiMod "test_r101_p1_5_ctor_dtor_multi_tu"
    [i64] [i32] (64#64, ()) m0
  assertEqIO mP15 20401132#32 "FlatInterp R101 P1-5 ctor_dtor_multi_tu"

  let ((mP16, ()), _) ← runFlatOn r101MultiMod "test_r101_p1_6_static_ov_sibling" [] [i32] () m0
  assertEqIO mP16 60917#32 "FlatInterp R101 P1-6 static_ov_sibling"

  let ((h, ()), mh0) ← runFlatOn r101FullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r101 c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((rAlias, ()), m1) ← runFlatOn r101FullMod "test_r101_p03_p04_alias" [] [i32] () mh0
  assertEqIO rAlias 7596#32 "FlatInterp R101 P0-3/P0-4 alias"

  let ((rPar, ()), m2) ← runFlatOn r101FullMod "test_r101_p14_p17_r102_parity"
    [i64] [i32] (h, ()) m1
  assertEqIO rPar 12648#32 "FlatInterp R101 P1-4/P1-7 + R102 parity"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "r101 live_allocs == 0"
  assertEqIO (loadVal m2 i64 (h + 64#64)) (some 0#64) "r101 live_bytes == 0"
  assertEqIO (loadVal m2 i32 (h + 76#64)) free0 "r101 free_pages restored"

  let ((rFast, ()), _) ← runFlatOn r101FullMod "test_r101_fast_parity" [i64] [i32] (sc, ()) m2
  assertEqIO rFast 11127#32 "FlatInterp R101 fast_parity"

-- 3.2 Unfused & Fused `FastInterp.RB64` parity on stackalloc-free entry points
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
    runFastMod r101MultiMod fused
      [ ("test_r101_p0_9_static_vs_extern", [], 1020)
      , ("test_r101_p1_5_ctor_dtor_multi_tu", [64], 20401132)
      , ("test_r101_p1_6_static_ov_sibling", [], 60917) ]
    runFastMod r101FullMod fused
      [ ("test_r101_fast_parity", [64], 11127) ]

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r101AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r101_multi.h\"\n" ++
  "#include \"r101_cpp.h\"\n\n" ++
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
  "  uint32_t scratch = 0u;\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r101_p0_9_static_vs_extern() == 1020u);\n" ++
  "    ASSERT(test_r101_p1_5_ctor_dtor_multi_tu((uint64_t)(uintptr_t)&scratch) == 20401132u);\n" ++
  "    ASSERT(test_r101_p1_6_static_ov_sibling() == 60917u);\n" ++
  "    ASSERT(test_r101_p03_p04_alias() == 7596u);\n" ++
  "    ASSERT(test_r101_p14_p17_r102_parity(h) == 12648u);\n" ++
  "    ASSERT(test_r101_fast_parity(sc) == 11127u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R101_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emitPair (m : LeanQbe.T.Module) : IO (String × String) := do
    let c ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
    let h ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
    pure (c, h)
  let (multiC, multiH) ← emitPair r101MultiMod
  let (cppC, cppH) ← emitPair r101FullMod
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r101_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r101_multi.h") multiH
    IO.FS.writeFile (dir / "r101_multi.c") multiC
    IO.FS.writeFile (dir / "r101_cpp.h") cppH
    IO.FS.writeFile (dir / "r101_cpp.c") cppC
    IO.FS.writeFile (dir / "driver.c") r101AsanDriver
    let bin := dir / "r101_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r101_multi.c").toString, (dir / "r101_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R101_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 4. Fail-Closed Semantic `errHas` Negative Guards (`R101 P0-3..P1-7` + `R102 P0-5..P0-6`) -/

section NegativeGuards

-- =========================================================================
-- [R101 P0-3 neg] Polymorphic `BasePoly` virtual / `cpp0::dyn_cast` rodata bypasses
-- =========================================================================

-- [R101 P0-3 (a)] `reinterpret_cast<const BasePoly *>(&kRaw[0])` REJECTED
#guard errHas (compileCpp0ToC0 "
struct BasePoly { virtual void touch() const {} };
struct DerivedMut : public BasePoly {
  mutable u32 hits;
  virtual void touch() const override { hits = 99u; }
};
static const u32 kRaw[2] = { 1u, 0u };
void poison_rodata_poly(void) {
  const BasePoly * bp = reinterpret_cast<const BasePoly *>(&kRaw[0]);
  bp->touch();
}
") "mutable"

-- [R101 P0-3 (b)] `cpp0::dyn_cast<DerivedMut>` on rodata-rooted `BasePoly *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct BasePoly { virtual void touch() const {} };
struct DerivedWithPtr : public BasePoly {
  u32 * p;
  virtual void touch() const override { *p = 99u; }
};
static const u32 kRaw[4] = { 1u, 0u, 0u, 0u };
void poison_dyncast_ro(void) {
  const BasePoly * bp = reinterpret_cast<const BasePoly *>(&kRaw[0]);
  const DerivedWithPtr * dp = cpp0::dyn_cast<DerivedWithPtr>(bp);
  if (dp != nullptr) { *dp->p = 42u; }
}
") "mutable"

-- =========================================================================
-- [R101 P0-5 neg] `PtrBox { u8 * p; }` struct-field const-stripping & rodata bypass
-- =========================================================================

-- [R101 P0-5 (a)] `const u8 * const kPtrs[1]` -> `const PtrBox *` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kTarget[4] = { 1u, 2u, 3u, 4u };
static const u8 * const kPtrs[1] = { kTarget };
struct PtrBox { u8 * p; };
void poison_rodata_ptrbox(void) {
  const PtrBox * b = reinterpret_cast<const PtrBox *>(&kPtrs[0]);
  b->p[0] = 99u;
}
") "writable"

-- [R101 P0-5 (b)] `const u8 * const & cp` -> `const PtrBox &` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { u8 * p; };
void strip_const_ref(const u8 * const & cp) {
  const PtrBox & b = reinterpret_cast<const PtrBox &>(cp);
  *b.p = 99u;
}
") "writable"

-- =========================================================================
-- [R101 P0-6 neg] Pointer arithmetic (`z + a`, `z[a]`, `&kRaw[0] - base`, `ro_p - cbase`)
-- =========================================================================

-- [R101 P0-6 (a)] `*(z + a) = 99u` laundering `fromConstPtrInt` via null pointer addition REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_null_add(const u8 * p) {
  u64 a = reinterpret_cast<u64>(p);
  u8 * z = nullptr;
  *(z + a) = 99u;
}
") "pointer arithmetic"

-- [R101 P0-6 (b)] `z[a] = 99u` laundering `fromConstPtrInt` via subscript REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_null_idx(const u8 * p) {
  u64 a = reinterpret_cast<u64>(p);
  u8 * z = nullptr;
  z[a] = 99u;
}
") "index"

-- [R101 P0-6 (c)] Zero-cast `&kRaw[0] - base` mixed-constness subtraction REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[8] = { 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u };
void poison_rodata_sub(u8 * base) {
  i64 diff = &kRaw[0] - base;
  *(base + diff) = 99u;
}
") "subtract"

-- [R101 P0-6 (d)] Same-constness `ro_p - cbase` laundered into `*(base + diff)` REJECTED
#guard errHas (compileCpp0ToC0 "
void poison_rodata_sub_same(const u8 * ro_p, u8 * base) {
  const u8 * cbase = base;
  i64 diff = ro_p - cbase;
  *(base + diff) = 99u;
}
") "pointer arithmetic"

-- [R101 P0-6 / P2-9 (e)] `if`-branch `pointsToConstTable` propagation REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
void poison_if_ro(u32 cond) {
  const u8 * p = nullptr;
  if (cond != 0u) { p = kRaw; }
  u64 a = reinterpret_cast<u64>(p);
  (void)a;
}
") "read-only constant table"

-- =========================================================================
-- [R101 P0-7 neg] `std::move(a)` & scoped `enum class Addr : u64` bypasses
-- =========================================================================

-- [R101 P0-7 (a)] `std::move(a)` resetting `fromConstPtrInt` REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_std_move(const u8 * p) {
  u64 a = reinterpret_cast<u64>(p);
  u8 * w = reinterpret_cast<u8 *>(std::move(a));
  *w = 99u;
}
") "derived from 'const' pointer"

-- [R101 P0-7 (b)] C-style cast of `&kRaw[0]` to scoped `enum class Addr : u64` REJECTED
#guard errHas (compileCpp0ToC0 "
enum class Addr : u64 {};
static const u8 kRaw[8] = { 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u };
void poison_scoped_enum(void) {
  Addr a = (Addr)(&kRaw[0]);
  u8 * p = (u8 *)(static_cast<u64>(a));
  *p = 99u;
}
") "scoped enum"

-- [R101 P0-7 (c)] C-style cast of `const u8 *` param to scoped `enum class Addr : u64` REJECTED
#guard errHas (compileCpp0ToC0 "
enum class Addr : u64 {};
void poison_scoped_enum_param(const u8 * cp) {
  Addr a = (Addr)(cp);
  u8 * p = (u8 *)(static_cast<u64>(a));
  *p = 99u;
}
") "scoped enum"

-- =========================================================================
-- [R101 P0-8 neg] Nested `const u8 **`, `ConstHolder`, `void *` & `union` punning
-- =========================================================================

-- [R101 P0-8 (a)] Nested `const u8 **` -> `u64` -> `u8 **` REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_pp(const u8 * p) {
  u64 a = reinterpret_cast<u64>(&p);
  u8 ** wp = reinterpret_cast<u8 **>(a);
  **wp = 99u;
}
") "derived from 'const' pointer"

-- [R101 P0-8 (b)] Nested `const u8 **` -> `void *` -> `u8 **` REJECTED
#guard errHas (compileCpp0ToC0 "
void launder_pp_void(const u8 * p) {
  void * vp = static_cast<void *>(&p);
  u8 ** wp = static_cast<u8 **>(vp);
  **wp = 99u;
}
") "'const' pointee"

-- [R101 P0-8 (c)] Non-const `ConstHolder` -> `MutHolder` cross-struct cast REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
struct ConstHolder { const u8 * p; };
struct MutHolder   { u8 * p; };
void poison_holder(void) {
  ConstHolder h;
  h.p = kRaw;
  MutHolder * m = reinterpret_cast<MutHolder *>(&h);
  *m->p = 99u;
}
") "'const' pointee"

-- [R101 P0-8 (d)] Non-const `ConstHolder` -> `void *` -> `MutHolder` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
struct ConstHolder { const u8 * p; };
struct MutHolder   { u8 * p; };
void poison_holder_void(void) {
  ConstHolder h;
  h.p = kRaw;
  void * vp = static_cast<void *>(&h);
  MutHolder * m = static_cast<MutHolder *>(vp);
  *m->p = 99u;
}
") "'const' pointee"

-- [R101 P0-8 (e)] Zero-cast `union Pun { const u8 * cp; u8 * mp; };` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
union Pun { const u8 * cp; u8 * mp; };
void poison_union(void) {
  Pun u;
  u.cp = kRaw;
  *u.mp = 99u;
}
") "const-pointee"

-- [R101 P0-8 (f)] Local anonymous `union { const u8 * cp; u64 bits; }` REJECTED
#guard errHas (compileCpp0ToC0 "
static const u8 kRaw[4] = { 1u, 2u, 3u, 4u };
void poison_local_union(void) {
  union { const u8 * cp; u64 bits; } u;
  u.cp = kRaw;
  u8 * mp = reinterpret_cast<u8 *>(u.bits);
  *mp = 99u;
}
") "const-pointee"

-- =========================================================================
-- [R101 P1-7 neg] ISO C++ `[over.ics.rank]` / `[over.match.best]` ambiguities
-- =========================================================================

-- [R101 P1-7 (a)] `f(u32)` vs `f(const u32 &)` on `f(x)` MUST be AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
u32 f(u32 x) { return x + 1u; }
u32 f(const u32 & x) { return x + 2u; }
u32 bad(u32 x) { return f(x); }
") "ambiguous"

-- [R101 P1-7 (b)] `f(u64 &&)` vs `f(const f64 &)` on `f(1u)` MUST be AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
u32 f(u64 && x) { return static_cast<u32>(x); }
u32 f(const f64 & x) { return (x > 0.0) ? 1u : 0u; }
u32 bad(void) { return f(1u); }
") "ambiguous"

-- [R101 P1-7 (c)] `f(u32 * const &)` vs `f(const u32 * const &)` on `f(nullptr)` AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
u32 f(u32 * const & p) { return (p == nullptr) ? 1u : 0u; }
u32 f(const u32 * const & p) { return (p == nullptr) ? 2u : 0u; }
u32 bad(void) { return f(nullptr); }
") "ambiguous"

-- [R101 P1-7 (d)] Class method `g(S &&, f64)` vs `g(const S &, i32)` MUST be AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
struct S { u32 v; };
struct C {
  inline u32 g(S && s, f64 x) const { return s.v + ((x > 0.0) ? 1u : 0u); }
  inline u32 g(const S & s, i32 x) const { return s.v + static_cast<u32>(x); }
};
u32 bad(void) {
  C c; S s; s.v = 1u; u16 a = 1u;
  return c.g(std::move(s), a);
}
") "ambiguous"

-- [R101 P1-7 (e)] Class ctor `C(S &&, f64)` vs `C(const S &, i32)` MUST be AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
struct S { u32 v; };
struct C {
  u32 r;
  inline C(S && s, f64 x) : r(s.v + ((x > 0.0) ? 1u : 0u)) {}
  inline C(const S & s, i32 x) : r(s.v + static_cast<u32>(x)) {}
};
u32 bad(void) {
  S s; s.v = 1u; u16 a = 1u;
  C c(std::move(s), a);
  return c.r;
}
") "ambiguous"

-- [R101 P1-7 (f)] Non-const receiver `m(u32) const` vs `m(u64)` on `s.m(1u)` AMBIGUOUS
#guard errHas (compileCpp0ToC0 "
struct C {
  u32 v;
  inline u32 m(u32 x) const { return v + x; }
  inline u32 m(u64 x) { return v + static_cast<u32>(x); }
};
u32 bad(void) {
  C c; c.v = 1u;
  return c.m(1u);
}
") "ambiguous"

-- =========================================================================
-- [R102 P0-5 neg] Constructor `sNoThis` deep-store escape targeting `this`
-- =========================================================================

-- [R102 P0-5 (a)] `: pp(out) { *this->pp = val; }` leaking `&local` into `caller_out` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Setter {
  u32 ** pp;
  inline Setter(u32 ** out, u32 * val) : pp(out) { *this->pp = val; }
};
void leak_ctor_deep(u32 ** caller_out) {
  u32 local = 42u;
  Setter s(caller_out, &local);
  (void)s;
}
") "stack"

-- [R102 P0-5 (b)] Body-assigned `{ this->pp = out; *this->pp = val; }` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Setter2 {
  u32 ** pp;
  inline Setter2(u32 ** out, u32 * val) { this->pp = out; *this->pp = val; }
};
void leak_ctor_deep2(u32 ** caller_out) {
  u32 local = 42u;
  Setter2 s(caller_out, &local);
  (void)s;
}
") "stack"

-- [R102 P0-5 (c)] Bare-field `: pp(out) { *pp = val; }` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Setter3 {
  u32 ** pp;
  inline Setter3(u32 ** out, u32 * val) : pp(out) { *pp = val; }
};
void leak_ctor_deep3(u32 ** caller_out) {
  u32 local = 42u;
  Setter3 s(caller_out, &local);
  (void)s;
}
") "stack"

-- [R102 P0-5 (d)] Inner-scope `&inner` escaping into outer `slot` via ctor REJECTED
#guard errHas (compileCpp0ToC0 "
struct Setter {
  u32 ** pp;
  inline Setter(u32 ** out, u32 * val) : pp(out) { *this->pp = val; }
};
void leak_ctor_inner(void) {
  u32 * slot = nullptr;
  {
    u32 inner = 42u;
    Setter s(&slot, &inner);
    (void)s;
  }
}
") "stack"

-- [R102 P0-5 (e)] `.memOnly` ctor leaking `&local` through `*this->pp = val` REJECTED
#guard errHas (compileCpp0ToC0 "
struct BigSetter {
  u32 ** pp;
  u64 pad0;
  u64 pad1;
  inline BigSetter(u32 ** out, u32 * val) : pp(out), pad0(0ULL), pad1(0ULL) { *this->pp = val; }
};
void leak_big_ctor_deep(u32 ** caller_out) {
  u32 local = 42u;
  BigSetter s(caller_out, &local);
  (void)s;
}
") "stack"

-- =========================================================================
-- [R102 P0-6 neg] Synthetic `s.fld` (`PtrBox`) stale MUST-alias UAM vectors
-- =========================================================================

-- [R102 P0-6 (a)] `pbp->p = &b` indirect `.arrow` write invalidates `"pb.p"` -> UAM REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 uam_pb_arrow_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb;
  pb.p = &a;
  PtrBox * pbp = &pb;
  pbp->p = &b;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (b)] `(*pbp).p = &b` `.dot (.deref ...)` write invalidates `"pb.p"` -> UAM REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 uam_pb_deref_dot_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb;
  pb.p = &a;
  PtrBox * pbp = &pb;
  (*pbp).p = &b;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (c)] `PtrBox & r = pb; r.p = &b;` ref-field write invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 uam_pb_ref_fld_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb;
  pb.p = &a;
  PtrBox & r = pb;
  r.p = &b;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (d)] `pb = pb2;` struct copy invalidates `"pb.p"` -> UAM REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 uam_pb_copy_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox pb2; pb2.p = &b;
  pb = pb2;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (e)] `PtrBox & r = pb; r = pb2;` ref struct copy invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 uam_pb_ref_copy_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox pb2; pb2.p = &b;
  PtrBox & r = pb;
  r = pb2;
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (f)] `rebind_pb(&pb, &b)` call-pointer write invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_pb(PtrBox * x, UniquePtr<u32> * np) { x->p = np; }
u32 uam_pb_call_ptr_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  rebind_pb(&pb, &b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (g)] `rebind_pb_ref(pb, &b)` call-ref write invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
void rebind_pb_ref(PtrBox & x, UniquePtr<u32> * np) { x.p = np; }
u32 uam_pb_call_ref_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  rebind_pb_ref(pb, &b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (h)] `pb.rebind(&b)` method call invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox {
  UniquePtr<u32> * p;
  inline void rebind(UniquePtr<u32> * np) { p = np; }
};
u32 uam_pb_method_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  pb.rebind(&b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

-- [R102 P0-6 (i)] `pbp->rebind(&b)` arrow method call invalidates `"pb.p"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox {
  UniquePtr<u32> * p;
  inline void rebind(UniquePtr<u32> * np) { p = np; }
};
u32 uam_pb_arrow_method_stale(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  PtrBox pb; pb.p = &a;
  PtrBox * pbp = &pb;
  pbp->rebind(&b);
  UniquePtr<u32> * q = pb.p;
  UniquePtr<u32> s = std::move(*q);
  return *s + *b;
}
") "moved-from"

end NegativeGuards

/-! ## 5. `<= std3` Axiom Audit Gate -/

theorem r101_multi_wf_std3 : ∀ f ∈ r101_multi_mod_fns, f.Wf :=
  r101_multi_mod_fns_wf

theorem r101_soundness_wf_std3 : ∀ f ∈ r101_cpp_mod_fns, f.Wf :=
  r101_cpp_mod_fns_wf

#assert_std3 r101_multi_wf_std3
#assert_std3 r101_soundness_wf_std3

end LeanQbeTest.T.SoundnessR101Cpp0Test
