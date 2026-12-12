/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Logic.Rep.RcOwned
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
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R97 C++0 & `RcOwned` Soundness Regression Suite (`SoundnessR97Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
multi-TU linking parity, `Logic/Rep/RcOwned` linear handle lifecycle proofs, fail-closed semantic
`errHas` negative guards, and `#assert_std3` axiom audit closing Audit R97 findings
(`P0-1..P0-3`, `P1-1..P1-4`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR97Cpp0Test

open _root_.Std
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Rep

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
    throwError "SoundnessR97Cpp0Test leaked arch imports: {arch.toList}"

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

private def fnParamAtIs (fns : List Fn) (nm : String) (idx : Nat) (ty : Ty) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as[idx]? == some ty
  | none => false

private def fnLastParamIsI64 (fns : List Fn) (nm : String) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as.getLast? == some i64
  | none => false

/-! ## 1. `[P0-1]` Multi-TU `static inline` fnref & `function_ref` Static Target Isolation -/

private def r97MultiHdr : String := "
typedef u32 (*UnaryFn)(u32);
typedef UnaryFn (*GetterFn)(void);
typedef u32 (*RefCallerFn)(u32);

static u32 priv_fn(u32 x);

static inline UnaryFn get_priv(void) {
  return &priv_fn;
}

static inline u32 call_via_ref(u32 x) {
  cpp0::function_ref<u32(u32)> cb = &priv_fn;
  return cb(x);
}

u32 tu0_run_fnptr(GetterFn g, u32 x);
u32 tu0_run_refcaller(RefCallerFn f, u32 x);
GetterFn tu1_getter(void);
RefCallerFn tu1_refcaller(void);
"

private def r97MultiTu0 : String := "
#include \"r97_multi.hpp\"

static u32 priv_fn(u32 x) { return x + 10u; }

u32 tu0_run_fnptr(GetterFn g, u32 x) { return g()(x); }
u32 tu0_run_refcaller(RefCallerFn f, u32 x) { return f(x); }

extern \"C\" u32 test_r97_p0_1_multi_tu_fnref(void) {
  u32 r0 = tu0_run_fnptr(&get_priv, 1u);
  u32 r1 = tu0_run_fnptr(tu1_getter(), 1u);
  u32 c0 = tu0_run_refcaller(&call_via_ref, 5u);
  u32 c1 = tu0_run_refcaller(tu1_refcaller(), 5u);
  return r0 * 1000000u + r1 * 10000u + c0 * 100u + c1; // 11211525
}
"

private def r97MultiTu1 : String := "
#include \"r97_multi.hpp\"

static u32 priv_fn(u32 x) { return x + 20u; }

GetterFn tu1_getter(void) { return &get_priv; }
RefCallerFn tu1_refcaller(void) { return &call_via_ref; }
"

run_cmd do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/r97_multitu_elab_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "r97_multi.hpp"
  let tu0Path := tmpDir / "tu0.cpp"
  let tu1Path := tmpDir / "tu1.cpp"
  IO.FS.writeFile hdrPath r97MultiHdr
  IO.FS.writeFile tu0Path r97MultiTu0
  IO.FS.writeFile tu1Path r97MultiTu1
  try
    elabCpp0Files (some `r97_multi_mod) [tu0Path.toString, tu1Path.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tu0Path catch _ => pure ()
    try IO.FS.removeFile tu1Path catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def r97MultiMod : LeanQbe.T.Module :=
  { fns := topoSortFns r97_multi_mod_fns.length [] r97_multi_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r97MultiMod.checkAcyclic == true
#guard (PrintC.ppTModule r97MultiMod).isOk
#guard (PrintC.ppTHeader r97MultiMod).isOk
#guard (PrintCpp.ppTModule r97MultiMod).isOk

/-! ## 2. `[P0-2]`, `[P0-3]`, `[P1-2]`, `[P1-3]`, `[P1-4]` Runtime Module -/

cpp0_decl! (wf := true, prune_inline := true) r97_cpp_mod "
// =========================================================================
// [P0-2] `const S *` casts targeting types with `mutable` fields must set
//        `hasMutableReinterpret` so aliasing `const u32 &` uses `.memPtr`.
// =========================================================================
struct Cache {
  mutable u32 hits;
  u32 val;
};

u32 p02_alias_u64_cast(u64 raw, const u32 & h) {
  const Cache * c = reinterpret_cast<const Cache *>(raw);
  u32 before = h;
  c->hits = 42u;
  return before * 100u + h; // 742 (NOT stale 707)
}

struct BaseId {
  u64 id;
};

struct DerivedMut : public BaseId {
  mutable u32 hits;
};

u32 p02_alias_static_cast(BaseId * bp, const u32 & h) {
  const DerivedMut * d = static_cast<const DerivedMut *>(bp);
  u32 before = h;
  d->hits = 55u;
  return before * 100u + h; // 355 (NOT stale 303)
}

namespace p02ns {
  struct NsCache {
    mutable u32 hits;
    u32 val;
  };
  u32 p02_alias_ns(u64 raw, const u32 & h) {
    const NsCache * c = reinterpret_cast<const NsCache *>(raw);
    u32 before = h;
    c->hits = 88u;
    return before * 100u + h; // 288
  }
}

extern \"C\" u32 test_r97_p0_2_mut_cast_alias(void) {
  Cache c;
  c.hits = 7u;
  c.val = 1u;
  u32 a = p02_alias_u64_cast(reinterpret_cast<u64>(&c), c.hits);

  DerivedMut d;
  d.id = 99ULL;
  d.hits = 3u;
  BaseId * bp = &d;
  u32 b = p02_alias_static_cast(bp, d.hits);

  p02ns::NsCache nc;
  nc.hits = 2u;
  nc.val = 5u;
  u32 r = p02ns::p02_alias_ns(reinterpret_cast<u64>(&nc), nc.hits);
  return a * 1000000u + b * 1000u + r; // 742355288
}

// =========================================================================
// [P0-3] `.anonAggregate` in `typesMayAlias` & `writableCapsOfQual`
// =========================================================================
struct AnonPtrWrap {
  union {
    u32 * p;
    u64 raw;
  } u;
};

u32 p03_mutate_anon_ptr(const u32 & r, AnonPtrWrap w) {
  u32 before = r;
  *w.u.p = 77u;
  return before * 100u + r; // 177 (NOT stale 101)
}

struct AnonMutWrap {
  struct {
    mutable u32 hits;
  } sub;
  u32 val;
};

u32 p03_bump_anon_mut(const AnonMutWrap & s, const u32 & h) {
  u32 before = h;
  s.sub.hits = 42u;
  return before * 100u + h; // 542 (NOT stale 505)
}

struct AnonMutField {
  mutable struct {
    u32 hits;
  } sub;
  u32 val;
};

u32 p03_bump_mut_anon_field(const AnonMutField & s, const u32 & h) {
  u32 before = h;
  s.sub.hits = 63u;
  return before * 100u + h; // 463 (NOT stale 404)
}

extern \"C\" u32 test_r97_p0_3_anon_aggregate_alias(void) {
  u32 x = 1u;
  AnonPtrWrap w;
  w.u.p = &x;
  u32 a = p03_mutate_anon_ptr(x, w);

  AnonMutWrap s;
  s.sub.hits = 5u;
  s.val = 1u;
  u32 b = p03_bump_anon_mut(s, s.sub.hits);

  AnonMutField f;
  f.sub.hits = 4u;
  f.val = 2u;
  u32 c = p03_bump_mut_anon_field(f, f.sub.hits);
  return a * 1000000u + b * 1000u + c; // 177542463
}

// =========================================================================
// [P1-2] Positive multi-arg base-specificity overload resolution
// =========================================================================
struct OvBase {
  u32 v;
};

struct OvDerived : public OvBase {};

u32 ov_pick(const OvDerived & d, u32 x) { return d.v + x + 100u; }
u32 ov_pick(const OvBase & b, u32 x) { return b.v + x + 200u; }

u32 ov_pick2(const OvDerived & d, u32 x) { return d.v + x + 300u; }
u32 ov_pick2(const OvBase & b, u64 x) { return b.v + (u32)x + 400u; }

extern \"C\" u32 test_r97_p1_2_overload_positive(void) {
  OvDerived d;
  d.v = 1u;
  u32 n = 2u;
  return ov_pick(d, n) * 1000u + ov_pick2(d, n); // 103303
}

// =========================================================================
// [P1-3] 8-level nested struct wrapping `mutable` fails CLOSED to `.memOnly`
// =========================================================================
struct Nest0 { mutable u32 c; };
struct Nest1 { Nest0 s; };
struct Nest2 { Nest1 s; };
struct Nest3 { Nest2 s; };
struct Nest4 { Nest3 s; };
struct Nest5 { Nest4 s; };
struct Nest6 { Nest5 s; };
struct Nest7 { Nest6 s; };
struct Nest8 {
  Nest7 s;
  inline u32 bump(void) const {
    s.s.s.s.s.s.s.s.c += 10u;
    return s.s.s.s.s.s.s.s.c;
  }
};

extern \"C\" u32 test_r97_p1_3_nested_mutable_fuel(void) {
  Nest8 n;
  n.s.s.s.s.s.s.s.s.c = 5u;
  u32 a = n.bump();
  u32 b = n.bump();
  return a * 100u + b; // 1525 (NOT 1515 from .regHandle copy)
}

// =========================================================================
// [P1-4] Transparent `.regHandle` derived user copy ctor calling non-copy
//        base ctor, implicit default base ctor, and explicit copy base ctor
// =========================================================================
class HandleBase {
  u32 * p;
public:
  inline HandleBase() : p(nullptr) {}
  inline HandleBase(u32 * x) : p(x) {
    if (p != nullptr) { *p += 1u; }
  }
  inline HandleBase(const HandleBase & o) : p(o.p) {
    if (p != nullptr) { *p += 1u; }
  }
  inline ~HandleBase() {
    if (p != nullptr) { *p -= 1u; }
  }
  inline u32 * raw_ptr(void) const { return p; }
};

class DerivedNonCopyInit : public HandleBase {
public:
  inline DerivedNonCopyInit(u32 * x) : HandleBase(x) {}
  inline DerivedNonCopyInit(const DerivedNonCopyInit & o) : HandleBase(o.raw_ptr()) {}
};

class DerivedImplicitDefInit : public HandleBase {
public:
  inline DerivedImplicitDefInit(u32 * x) : HandleBase(x) {}
  inline DerivedImplicitDefInit(const DerivedImplicitDefInit & o) {
    (void)o;
  }
};

class DerivedExplicitCopyInit : public HandleBase {
public:
  inline DerivedExplicitCopyInit(u32 * x) : HandleBase(x) {}
  inline DerivedExplicitCopyInit(const DerivedExplicitCopyInit & o) : HandleBase(o) {}
};

extern \"C\" u32 test_r97_p1_4_derived_copy_ctors(u64 slot_addr) {
  u32 * rc = reinterpret_cast<u32 *>(slot_addr);
  *rc = 0u;
  u32 mid1 = 0u;
  u32 mid2 = 0u;
  u32 mid3 = 0u;
  {
    DerivedNonCopyInit a(rc);
    DerivedNonCopyInit b = a;
    mid1 = *rc; // 2
  }
  u32 after1 = *rc; // 0
  {
    DerivedImplicitDefInit a(rc);
    DerivedImplicitDefInit b = a;
    mid2 = *rc; // 1 (default base ctor left b.p == nullptr)
  }
  u32 after2 = *rc; // 0
  {
    DerivedExplicitCopyInit a(rc);
    DerivedExplicitCopyInit b = a;
    mid3 = *rc; // 2
  }
  u32 after3 = *rc; // 0
  return mid1 * 100000u + after1 * 10000u + mid2 * 1000u +
         after2 * 100u + mid3 * 10u + after3; // 201020
}
"

private def r97CppMod : LeanQbe.T.Module :=
  { fns := topoSortFns r97_cpp_mod_fns.length [] r97_cpp_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r97CppMod.checkAcyclic == true
#guard (PrintC.ppTModule r97CppMod).isOk
#guard (PrintC.ppTHeader r97CppMod).isOk
#guard (PrintCpp.ppTModule r97CppMod).isOk

-- ABI verification guards: aliasing `const u32 &` parameters MUST be promoted to `.memPtr` (`i64`)!
#guard fnLastParamIsI64 r97_cpp_mod_fns "p02_alias_u64_cast"
#guard fnLastParamIsI64 r97_cpp_mod_fns "p02_alias_static_cast"
#guard fnLastParamIsI64 r97_cpp_mod_fns "p02ns__p02_alias_ns"
#guard fnParamAtIs r97_cpp_mod_fns "p03_mutate_anon_ptr" 0 i64
#guard fnLastParamIsI64 r97_cpp_mod_fns "p03_bump_anon_mut"
#guard fnLastParamIsI64 r97_cpp_mod_fns "p03_bump_mut_anon_field"

/-! ## 3. 4-Way Differential Parity (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan/UBSan) -/

-- 3.1 `FlatInterp` parity on both `r97MultiMod` and `r97CppMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 2048
  let ((m1, ()), _) ← runFlatOn r97MultiMod "test_r97_p0_1_multi_tu_fnref" [] [i32] () m0
  assertEqIO m1 11211525#32 "FlatInterp P0-1 multi-TU fnref"

  let ((r02, ()), _) ← runFlatOn r97CppMod "test_r97_p0_2_mut_cast_alias" [] [i32] () m0
  assertEqIO r02 742355288#32 "FlatInterp P0-2 mut_cast_alias"

  let ((r03, ()), _) ← runFlatOn r97CppMod "test_r97_p0_3_anon_aggregate_alias" [] [i32] () m0
  assertEqIO r03 177542463#32 "FlatInterp P0-3 anon_aggregate_alias"

  let ((r12, ()), _) ← runFlatOn r97CppMod "test_r97_p1_2_overload_positive" [] [i32] () m0
  assertEqIO r12 103303#32 "FlatInterp P1-2 overload_positive"

  let ((r13, ()), _) ← runFlatOn r97CppMod "test_r97_p1_3_nested_mutable_fuel" [] [i32] () m0
  assertEqIO r13 1525#32 "FlatInterp P1-3 nested_mutable_fuel"

  let ((r14, ()), _) ← runFlatOn r97CppMod "test_r97_p1_4_derived_copy_ctors"
    [i64] [i32] (64#64, ()) m0
  assertEqIO r14 201020#32 "FlatInterp P1-4 derived_copy_ctors"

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
  if ran == 0 then
    throw (IO.userError s!"RB64(fused={fused}): expected at least 1 stackalloc-free entry")

#eval show IO Unit from do
  for fused in [false, true] do
    runFastMod r97MultiMod fused [("test_r97_p0_1_multi_tu_fnref", [], 11211525)]
    runFastMod r97CppMod fused [
      ("test_r97_p1_2_overload_positive", [], 103303),
      ("test_r97_p1_4_derived_copy_ctors", [64], 201020)
    ]

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r97AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r97_multi.h\"\n" ++
  "#include \"r97_cpp.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint32_t slot[4] = {0};\n" ++
  "  uint64_t sp = (uint64_t)(uintptr_t)slot;\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r97_p0_1_multi_tu_fnref() == 11211525u);\n" ++
  "    ASSERT(test_r97_p0_2_mut_cast_alias() == 742355288u);\n" ++
  "    ASSERT(test_r97_p0_3_anon_aggregate_alias() == 177542463u);\n" ++
  "    ASSERT(test_r97_p1_2_overload_positive() == 103303u);\n" ++
  "    ASSERT(test_r97_p1_3_nested_mutable_fuel() == 1525u);\n" ++
  "    ASSERT(test_r97_p1_4_derived_copy_ctors(sp) == 201020u);\n" ++
  "  }\n" ++
  "  printf(\"R97_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emitPair (m : LeanQbe.T.Module) : IO (String × String) := do
    let c ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
    let h ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
    pure (c, h)
  let (multiC, multiH) ← emitPair r97MultiMod
  let (cppC, cppH) ← emitPair r97CppMod
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r97_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r97_multi.h") multiH
    IO.FS.writeFile (dir / "r97_multi.c") multiC
    IO.FS.writeFile (dir / "r97_cpp.h") cppH
    IO.FS.writeFile (dir / "r97_cpp.c") cppC
    IO.FS.writeFile (dir / "driver.c") r97AsanDriver
    let bin := dir / "r97_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r97_multi.c").toString, (dir / "r97_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R97_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 4. `[P1-1]` `Logic/Rep/RcOwned` Linear Handle Lifecycle Proofs (`<= std3`) -/

/-- Full linear RC handle lifecycle witness (`alloc → lift_inc → share_dup → drop_shared →
drop_excl`): every extra handle requires an explicit physical header increment and consumes budget
1-for-1 back down to the raw `RcObjCellAt`. -/
theorem r97_p1_1_linear_rc_handle_lifecycle (v : BitVec 64) {F : Mem 64 → Prop}
    {m0 m1 m2 : Mem 64}
    (hm0 : (RcObjCellAt BytesRep.u64 16#64
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v } ⋆ F) m0)
    (hIncStep : ∀ (G : Mem 64 → Prop),
      (cell64 16#64
        ({ rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 } : LeanObjHdr).toWord ⋆ G) m0 →
      (cell64 16#64
        ({ rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 } : LeanObjHdr).incRc.toWord ⋆ G)
        m1)
    (hDecStep : ∀ (G : Mem 64 → Prop),
      (cell64 16#64
        ({ rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 } : LeanObjHdr).incRc.toWord ⋆ G)
        m1 →
      (cell64 16#64
        ({ rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 } : LeanObjHdr).incRc.decRc.toWord ⋆
        G) m2) :
    (RcObjCellAt BytesRep.u64 16#64
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v } ⋆ F) m2 := by
  let h0 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }
  let e1 : RcObjEntry (BitVec 64) := { hdr := h0, val := v }
  let e2 : RcObjEntry (BitVec 64) := { hdr := h0.incRc, val := v }
  have hp0 : (16#64 : BitVec 64) ≠ 0#64 := by decide
  have hSc : isTaggedScalar 16#64 = false := by decide
  have hExcl : e1.hdr.isExcl = true := by change h0.isExcl = true; decide
  have hNonPers : e1.hdr.rc ≠ 0#32 := by change h0.rc ≠ 0#32; decide
  have hNoOv : e1.hdr.rc.toNat + 1 < 2 ^ 31 := by change h0.rc.toNat + 1 < 2 ^ 31; decide
  have hBudget : 1 ≤ e1.hdr.rc.toNat := by change 1 ≤ h0.rc.toNat; decide
  have hShared : e2.hdr.isShared = true := by change h0.incRc.isShared = true; decide
  have h1 : (RcTrackedCellAt BytesRep.u64 16#64 e1 1 ⋆
      (rcObjRefArgPred (16#64, ()) 16#64 ⋆ F)) m0 :=
    sep_cast (rcObjRefArgPred_alloc BytesRep.u64 hp0 hSc hExcl hm0) (by ac_rfl)
  have h2 : (RcTrackedCellAt BytesRep.u64 16#64 e2 1 ⋆
      rcObjRefArgPred (16#64, ()) 16#64 ⋆ F) m1 :=
    sep_cast (RcTrackedCellAt.lift_inc BytesRep.u64 hNonPers hNoOv h1 hIncStep) (by ac_rfl)
  have h3 : (RcTrackedCellAt BytesRep.u64 16#64 e2 2 ⋆
      rcObjRefArgPred (16#64, ()) 16#64 ⋆ (rcObjRefArgPred (16#64, ()) 16#64 ⋆ F)) m1 :=
    sep_cast (rcObjRefArgPred_share_dup BytesRep.u64 (e := e1) (e' := e2) rfl hNonPers hNoOv
      hBudget h2) (by ac_rfl)
  have h4 : (RcTrackedCellAt BytesRep.u64 16#64 { e2 with hdr := e2.hdr.decRc } 1 ⋆
      rcObjRefArgPred (16#64, ()) 16#64 ⋆ F) m2 :=
    sep_cast (rcObjRefArgPred_drop_shared BytesRep.u64 hShared h3 hDecStep) (by ac_rfl)
  have hDecEq : ({ e2 with hdr := e2.hdr.decRc } : RcObjEntry (BitVec 64)) = e1 := by
    change ({ hdr := h0.incRc.decRc, val := v } : RcObjEntry (BitVec 64)) = { hdr := h0, val := v }
    congr 1
    exact LeanObjHdr.decRc_incRc h0 (by change h0.rc.toNat + 1 < 2 ^ 31; decide)
  rw [hDecEq] at h4
  exact rcObjRefArgPred_drop_excl BytesRep.u64 hExcl h4

theorem r97_p1_1_single_heap_nonvacuous (v : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (RcObjCellAt BytesRep.u64 16#64
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v } ⋆ F) m)
    (X : XPost) :
    let e : RcObjEntry (BitVec 64) :=
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v }
    let H1 := RcObjHeap.empty.insert 16#64 e
    (rcObjRefOwnedRep (singleRcObjHeapInv BytesRep.u64 16#64)).incValSpec (16#64, ()) m
      (fun () m' => (singleRcObjHeapInv BytesRep.u64 16#64 (H1.incAt 16#64) ⋆
        rcObjRefArgPred (16#64, ()) 16#64 ⋆ F) m') X ∧
    (rcObjRefOwnedRep (singleRcObjHeapInv BytesRep.u64 16#64)).decValSpec (16#64, ()) m
      (fun () m' => (singleRcObjHeapInv BytesRep.u64 16#64 RcObjHeap.empty ⋆ F) m') X :=
  ⟨rcObjRefOwnedRep_incValSpec_nonvacuous_alloc BytesRep.u64 16#64 16#16 0#8 0#8 v
      (by decide) (by decide) hm X,
   rcObjRefOwnedRep_decValSpec_nonvacuous_alloc BytesRep.u64 16#64 16#16 0#8 0#8 v
      (by decide) (by decide) hm X⟩

/-! ## 5. Fail-Closed Semantic `errHas` Negative Guards -/

section NegativeGuards

-- [P0-2 neg (a)] `const u8 *` parameter -> `reinterpret_cast<const Cache *>` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
void poison(const u8 * p) {
  const Cache * c = reinterpret_cast<const Cache *>(p);
  c->hits = 42u;
}
") "mutable"

-- [P0-2 neg (b)] `const void *` parameter -> `static_cast<const Cache *>` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
void poison_void(const void * p) {
  const Cache * c = static_cast<const Cache *>(p);
  c->hits = 42u;
}
") "mutable"

-- [P0-2 neg (c)] `const void *` implicit conversion to `const Cache *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_implicit(void) {
  const void * vp = kRaw;
  const Cache * c = vp;
  c->hits = 42u;
}
") "mutable"

-- [P0-2 neg (d)] Local `const u8 * p = kRaw;` -> C-style `(const Cache *)p` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_local(void) {
  const u8 * p = kRaw;
  const Cache * c = (const Cache *)p;
  c->hits = 42u;
}
") "mutable"

-- [P0-2 neg (e)] Multi-level `const u8 * const *` -> `const Cache * const *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
void poison_pp(const u8 * const * pp) {
  const Cache * const * cpp = reinterpret_cast<const Cache * const *>(pp);
  (*cpp)->hits = 42u;
}
") "mutable"

-- [P0-2 neg (f)] Local `u64 a = reinterpret_cast<u64>(kRaw);` -> `const Cache *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Cache { mutable u32 hits; u32 val; };
static const u8 kRaw[8] = { 0u, 0u, 0u, 0u, 1u, 0u, 0u, 0u };
void poison_u64(void) {
  u64 a = reinterpret_cast<u64>(&kRaw[0]);
  const Cache * c = reinterpret_cast<const Cache *>(a);
  c->hits = 42u;
}
") "mutable"

-- [P1-2 neg (a)] Ambiguous `f(const Derived &, u64)` vs `f(const Base &, u32)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
u32 f(const Derived & d, u64 x) { return d.v + (u32)x + 100u; }
u32 f(const Base & b, u32 x) { return b.v + x + 200u; }
u32 bad(void) {
  Derived d;
  d.v = 1u;
  u32 n = 2u;
  return f(d, n);
}
") "ambiguous"

-- [P1-2 neg (b)] Ambiguous `k(const Derived *, const Derived *)` vs `k(const Base *, Derived *)`
#guard errHas (compileCpp0ToC0 "
struct Base { u32 v; };
struct Derived : public Base {};
u32 k(const Derived * a, const Derived * b) { return a->v + b->v + 1u; }
u32 k(const Base * a, Derived * b) { return a->v + b->v + 2u; }
u32 bad(void) {
  Derived d;
  d.v = 1u;
  return k(&d, &d);
}
") "ambiguous"

-- [P1-2 neg (c)] Ambiguous rvalue-ref + conversion trade-off REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u32 v; };
S mk(void) { S s; s.v = 1u; return s; }
u32 g(S && s, u64 a, u32 b) { return s.v + (u32)a + b; }
u32 g(const S & s, u32 a, u64 b) { return s.v + a + (u32)b; }
u32 bad(void) { return g(mk(), 1u, 2u); }
") "ambiguous"

-- [P1-3 neg] 8-level nested struct wrapping `mutable` rejected in `.constTable`
#guard errHas (preprocessCpp0Rodata "
struct N0 { mutable u32 c; };
struct N1 { N0 s; };
struct N2 { N1 s; };
struct N3 { N2 s; };
struct N4 { N3 s; };
struct N5 { N4 s; };
struct N6 { N5 s; };
struct N7 { N6 s; };
struct N8 { N7 s; };
static const N8 kTbl[1] = { { { { { { { { { { 0u } } } } } } } } } };
u32 bad(void) { return 0u; }
" {}) "mutable"

end NegativeGuards

/-! ## 6. `<= std3` Axiom Audit Gate -/

theorem r97_soundness_wf_std3 :
    (∀ f ∈ r97_multi_mod_fns, f.Wf) ∧
    (∀ f ∈ r97_cpp_mod_fns, f.Wf) :=
  ⟨r97_multi_mod_fns_wf, r97_cpp_mod_fns_wf⟩

#assert_std3 r97_soundness_wf_std3
#assert_std3 r97_p1_1_linear_rc_handle_lifecycle
#assert_std3 r97_p1_1_single_heap_nonvacuous

end LeanQbeTest.T.SoundnessR97Cpp0Test
