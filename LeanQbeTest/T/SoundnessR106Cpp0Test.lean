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
# Audit R106 C++0 Soundness Regression & Adversarial Suite (`SoundnessR106Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
`C0Heap` zero-leak verification, IR parameter ABI checks, fail-closed `errHas` negative guards,
`0` X64/Arm64 imports, and `#assert_std3` axiom audit closing Audit R106 `P0-2`, `P0-3`, `P0-4`,
and `P1-6` (plus dead overload code removal in `Cpp/Lower.lean`):
- `[R106 P0-2]`: `PtrBox` copy/ctor/call-return alias tracking, `arr[0].p = &a` / `pb.arr[0]`,
  plain `.arrow` field write liveness (`pb2.p->v = 99u`, `pbp->p->v = 99u`, `r.p->v = 99u`,
  `boxp->m` after `std::move(box)`), ternary `.arrow`, and `*(*pb.arr[0])` double derefs.
- `[R106 P0-3]`: `BoringContainers.lean` `Array::last(cnt)` rejecting `fromConstPtrInt`
  on count and receiver and propagating `fromConstPtrInt`.
- `[R106 P0-4]`: `Abi16B` non-polymorphic derived writable/int detection (`EmptyBase* -> const
  DerivedMut*` / `DerivedInt*` `rodata` mutation blocked cleanly).
- `[R106 P1-6]`: Multi-hop pointer-indirection escape summaries & caller `checkDeepStoreIntoCallArg`
  points-to/depth propagation, Pass-3 scoped `collectAddrTakenInStmts`, and `ClassRaii`
  `isDeleted` + `checkStdOrBaseCompat` overload alignment.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR106Cpp0Test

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
    throwError "SoundnessR106Cpp0Test leaked arch imports: {arch.toList}"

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

/-! ## 1. Positive Runtime Parity Module (`P0-2`, `P0-3`, `P0-4`, `P1-6`) -/

cpp0_decl! (wf := true, prune_inline := true) r106_cpp_mod "
// =========================================================================
// [R106 P0-2] Positive move/alias/revival controls
// =========================================================================
struct MovBox106 {
  u32 v;
  inline MovBox106(u32 x) : v(x) {}
  MovBox106(const MovBox106 &) = delete;
  inline MovBox106(MovBox106 && o) : v(o.v) { o.v = 0u; }
  inline ~MovBox106() {}
};

struct PtrBox106 {
  MovBox106 * p;
};

struct ArrPtrBox106 {
  MovBox106 ** arr[2];
};

struct LiveReviveHolder106 {
  UniquePtr<u32> m;
  u32 tag;
};

static inline void use_ptrbox_param(PtrBox106 & pb, u32 * out) {
  MovBox106 dead(4u);
  MovBox106 * dp = &dead;
  MovBox106 moved = std::move(dead);
  *out = pb.p->v + moved.v;
}

u32 test_r106_p02_controls(void * h) {
  MovBox106 a(10u);
  MovBox106 b(20u);
  PtrBox106 pb1;
  pb1.p = &a;
  PtrBox106 pb2 = pb1;
  MovBox106 b_mv = std::move(b);
  pb2.p->v = 77u;

  u32 param_acc = 0u;
  use_ptrbox_param(pb2, &param_acc);

  MovBox106 c(3u);
  MovBox106 * pc = &c;
  ArrPtrBox106 apb;
  apb.arr[0] = &pc;
  apb.arr[1] = &pc;
  (*(*apb.arr[0])).v = 11u;

  LiveReviveHolder106 holder;
  holder.m = MakeUnique<u32>(h, 5u);
  holder.tag = 2u;
  LiveReviveHolder106 * hp = &holder;
  UniquePtr<u32> tmp = std::move(holder.m);
  u32 taken = *tmp;
  hp->m = MakeUnique<u32>(h, 29u);
  return pb2.p->v + b_mv.v + param_acc + (*(*apb.arr[1])).v + taken + *holder.m;
}

// =========================================================================
// [R106 P0-3] Positive `Array::last(cnt)` slicing control
// =========================================================================
u32 test_r106_p03_array_last_pos(void * h) {
  u32 seed[4] = {0};
  seed[0] = 10u; seed[1] = 20u; seed[2] = 30u; seed[3] = 40u;
  Array<u32> arr;
  if (!arr.CopyFrom(h, MakeConstSpan(seed, 4ULL))) {
    return 0u;
  }
  auto tail = arr.last(2ULL);
  tail[0] = 35u;
  return static_cast<u32>(tail.size()) * 100u + tail[0] + tail[1];
}

// =========================================================================
// [R106 P0-4] Positive non-polymorphic const-safe EmptyBase control
// =========================================================================
struct SafeEmptyBase106 {};
struct SafeDerivedConst106 : SafeEmptyBase106 {
  const u32 * cp;
};

u32 test_r106_p04_safe_upcast(u64 dummy) {
  (void)dummy;
  u32 v = 17u;
  SafeDerivedConst106 dc;
  dc.cp = &v;
  const SafeEmptyBase106 * eb = static_cast<const SafeEmptyBase106 *>(&dc);
  (void)eb;
  return *dc.cp;
}

// =========================================================================
// [R106 P1-6] Scope-resolved `collectAddrTakenInStmts` & ClassRaii std args
// =========================================================================
struct SmallVal106 {
  u32 x;
  inline SmallVal106(u32 v) : x(v) {}
};

namespace ns_shadow106 {
  struct SmallVal106 {
    u64 a;
    u64 b;
    u64 c;
    inline SmallVal106(u64 v) : a(v), b(v + 1ULL), c(v + 2ULL) {}
  };
}

u32 test_r106_p16_global_ref_abi(u32 bonus, const SmallVal106 & sv) {
  SmallVal106 local_s(10u);
  const SmallVal106 & alias = local_s;
  return alias.x + sv.x + bonus;
}

namespace ns_shadow106 {
  struct SpanHelper106 {
    static inline u32 sum_span(std::span<const u32> sp) {
      return sp.empty() ? 0u : sp[0] + sp[sp.size() - 1ULL];
    }
    inline u32 opt_or(std::optional<u32> o) const {
      return o.value_or(9u);
    }
  };

  struct DerivedSpanHelper106 : SpanHelper106 {
    inline u32 call_qual(std::span<u32> sp) const {
      return SpanHelper106::sum_span(sp) + opt_or(std::nullopt);
    }
  };

  struct SpanOp106 {
    inline u32 operator()(std::span<const u32> sp) const {
      return SpanHelper106::sum_span(sp);
    }
  };

  struct HostFieldCall106 {
    SpanOp106 cb;
    inline u32 run(std::span<u32> sp) const {
      return this->cb(sp);
    }
  };

  u32 test_r106_p16_scoped_using_and_std(const SmallVal106 & big) {
    {
      using namespace ns_shadow106;
      const SmallVal106 & r = big;
      if (r.a == 0ULL) { return 0u; }
    }
    u32 buf[3] = {0};
    buf[0] = 4u; buf[1] = 5u; buf[2] = 6u;
    std::span<u32> sp(buf, 3ULL);
    DerivedSpanHelper106 d;
    HostFieldCall106 hc;
    return static_cast<u32>(big.c) + d.call_qual(sp) + hc.run(sp);
  }
}

struct Sub106 {
  MovBox106 ** box_pp;
};

struct ChainHost106 {
  Sub106 * sub;
  inline u32 link_and_read(Sub106 * s, MovBox106 * out1, MovBox106 * safe_val) {
    this->sub = s;
    this->sub->box_pp = reinterpret_cast<MovBox106 **>(0ULL);
    (void)out1;
    return safe_val->v;
  }
};

u32 test_r106_heap_parity(void * h) {
  u32 r02 = test_r106_p02_controls(h);
  u32 r03 = test_r106_p03_array_last_pos(h);
  return r02 + r03;
}

u32 test_r106_stack_parity(u64 dummy) {
  SmallVal106 sv(12u);
  ns_shadow106::SmallVal106 big(30ULL);
  MovBox106 mb(5u);
  Sub106 s;
  ChainHost106 ch;
  u32 p04 = test_r106_p04_safe_upcast(dummy);
  u32 p16a = test_r106_p16_global_ref_abi(100u, sv);
  u32 p16b = ns_shadow106::test_r106_p16_scoped_using_and_std(big);
  u32 p16c = ch.link_and_read(&s, &mb, &mb);
  return p04 + p16a + p16b + p16c;
}

// Stackalloc-free entry point for `FastInterp.RB64` (unfused + fused) parity!
u32 test_r106_fast_parity(u64 buf) {
  u32 * vp = reinterpret_cast<u32 *>(buf);
  *vp = 17u;
  SafeDerivedConst106 * dc = reinterpret_cast<SafeDerivedConst106 *>(buf + 16ULL);
  dc->cp = vp;
  const SafeEmptyBase106 * eb = static_cast<const SafeEmptyBase106 *>(dc);
  (void)eb;
  SmallVal106 sv(12u);
  u32 p16a = test_r106_p16_global_ref_abi(100u, sv);
  u32 * arr = reinterpret_cast<u32 *>(buf + 64ULL);
  arr[0] = 4u; arr[1] = 5u; arr[2] = 6u;
  std::span<u32> sp(arr, 3ULL);
  ns_shadow106::DerivedSpanHelper106 * dp =
    reinterpret_cast<ns_shadow106::DerivedSpanHelper106 *>(buf + 96ULL);
  ns_shadow106::HostFieldCall106 * hcp =
    reinterpret_cast<ns_shadow106::HostFieldCall106 *>(buf + 112ULL);
  Sub106 * s = reinterpret_cast<Sub106 *>(buf + 128ULL);
  MovBox106 * mb = reinterpret_cast<MovBox106 *>(buf + 192ULL);
  mb->v = 5u;
  ChainHost106 * ch = reinterpret_cast<ChainHost106 *>(buf + 256ULL);
  u32 p16c = ch->link_and_read(s, mb, mb);
  return *dc->cp + p16a + dp->call_qual(sp) + hcp->run(sp) + p16c;
}
"

-- IR parameter ABI check for scoped `const SmallVal106 &`
-- Global `SmallVal106` is `i32` (regHandle value), whereas `ns_shadow106::SmallVal106`
-- is `> 16B` memOnly (`i64` memPtr)!
#guard fnLastParamIsI32 r106_cpp_mod_fns "test_r106_p16_global_ref_abi"
#guard fnLastParamIsI64 r106_cpp_mod_fns "ns_shadow106__test_r106_p16_scoped_using_and_std"

private def r106FullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r106_cpp_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r106FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r106FullMod).isOk
#guard (PrintC.ppTHeader r106FullMod).isOk
#guard (PrintCpp.ppTModule r106FullMod).isOk

/-! ## 2. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 2.1 `FlatInterp` parity + `C0Heap` 0-leak check
-- Expected values:
-- * `test_r106_p02_controls`: 77 + 20 + 81 + 11 + 5 + 29 = 223
-- * `test_r106_p03_array_last_pos`: 2 * 100 + 35 + 40 = 275  => heap_parity = 498
-- * `test_r106_stack_parity`: 17 + 122 + (32 + 10 + 9 + 10) + 5 = 205
-- * `test_r106_fast_parity`: 17 + 122 + (10 + 9) + 10 + 5 = 173
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)

  let ((h, ()), mh0) ← runFlatOn r106FullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r106 c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((rHeap, ()), m1) ← runFlatOn r106FullMod "test_r106_heap_parity" [i64] [i32] (h, ()) mh0
  assertEqIO rHeap 498#32 "FlatInterp R106 heap parity"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "r106 live_allocs == 0"
  assertEqIO (loadVal m1 i64 (h + 64#64)) (some 0#64) "r106 live_bytes == 0"
  assertEqIO (loadVal m1 i32 (h + 76#64)) free0 "r106 free_pages restored"

  let ((rStack, ()), m2) ← runFlatOn r106FullMod "test_r106_stack_parity" [i64] [i32] (sc, ()) m1
  assertEqIO rStack 205#32 "FlatInterp R106 stack parity"

  let ((rFast, ()), _) ← runFlatOn r106FullMod "test_r106_fast_parity" [i64] [i32] (sc, ()) m2
  assertEqIO rFast 173#32 "FlatInterp R106 fast parity"

-- 2.2 Unfused & Fused `FastInterp.RB64` parity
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
    runFastMod r106FullMod fused
      [ ("test_r106_fast_parity", [64], 173) ]

-- 2.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r106AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r106_cpp.h\"\n\n" ++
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
  "    ASSERT(test_r106_heap_parity(h) == 498u);\n" ++
  "    ASSERT(test_r106_stack_parity(sc) == 205u);\n" ++
  "    ASSERT(test_r106_fast_parity(sc) == 173u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R106_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let c ← match PrintC.ppTModule r106FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let h ← match PrintC.ppTHeader r106FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r106_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r106_cpp.h") h
    IO.FS.writeFile (dir / "r106_cpp.c") c
    IO.FS.writeFile (dir / "driver.c") r106AsanDriver
    let bin := dir / "r106_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r106_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R106_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Semantic `errHas` Negative Guards (`P0-2`, `P0-3`, `P0-4`, `P1-6`) -/

section NegativeGuards

-- =========================================================================
-- [R106 P0-2 neg] `MoveSemAlias` / `MoveSemCheck` bypasses REJECTED
-- =========================================================================

-- [R106 P0-2 (a)] `PtrBox pb(&a)` ctor-init marks `"pb.*"` unknown -> `pb.p->v = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox {
  Box * p;
  inline PtrBox(Box * q) : p(q) {}
};
u32 bad(void) {
  Box a(11u);
  PtrBox pb(&a);
  Box s = std::move(a);
  pb.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (b)] `PtrBox pb2 = pb;` struct copy propagates `"pb.p"` -> `pb2.p->v = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void) {
  Box a(11u);
  PtrBox pb;
  pb.p = &a;
  PtrBox pb2 = pb;
  Box s = std::move(a);
  pb2.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (c)] `PtrBox pb2; pb2 = pb;` struct assign propagates -> `pb2.p->v = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void) {
  Box a(11u);
  PtrBox pb; pb.p = &a;
  PtrBox pb2; pb2 = pb;
  Box s = std::move(a);
  pb2.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (d)] `PtrBox pb2 = make_box(&a);` call init marks `"pb2.*"` -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
PtrBox make_box(Box * q) { PtrBox pb; pb.p = q; return pb; }
u32 bad(void) {
  Box a(11u);
  PtrBox pb2 = make_box(&a);
  Box s = std::move(a);
  pb2.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (e)] `PtrBox arr[2]; arr[0].p = &a;` inline array struct field -> REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void) {
  Box a(11u);
  PtrBox arr[2];
  arr[0].p = &a;
  Box s = std::move(a);
  arr[0].p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (f)] Plain `.arrow` write `pbp->p->v = 99u;` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void) {
  Box a(11u);
  PtrBox pb; pb.p = &a;
  PtrBox * pbp = &pb;
  Box s = std::move(a);
  pbp->p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (g)] Plain `.arrow` write through ref `r.p->v = 99u;` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void) {
  Box a(11u);
  PtrBox pb; pb.p = &a;
  PtrBox & r = pb;
  Box s = std::move(a);
  r.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (h)] Ternary `.arrow` write `(c ? &pb1 : &pb2)->p->v = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(bool cond) {
  Box a(11u);
  Box b(22u);
  PtrBox pb1; pb1.p = &a;
  PtrBox pb2; pb2.p = &b;
  Box s = std::move(a);
  (cond ? &pb1 : &pb2)->p->v = 99u;
  return s.v + b.v;
}
") "moved-from"

-- [R106 P0-2 (i)] Inline pointer-array field `*(*pb.arr[0])` read & write after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box ** arr[2]; };
u32 bad(void) {
  Box a(11u);
  Box * p = &a;
  PtrBox pb;
  pb.arr[0] = &p;
  Box s = std::move(a);
  (*(*pb.arr[0])).v = 99u;
  return s.v;
}
") "moved-from"

#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box ** arr[2]; };
u32 bad(void) {
  Box a(11u);
  Box * p = &a;
  PtrBox pb;
  pb.arr[0] = &p;
  Box s = std::move(a);
  return s.v + (*(*pb.arr[0])).v;
}
") "moved-from"

-- [R106 P0-2 (j)] `Outer o2 = o1;` nested struct copy + `std::move(a)` -> `o2.pb.p->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
struct Outer { PtrBox pb; };
u32 bad(void) {
  Box a(11u);
  Outer o1;
  o1.pb.p = &a;
  Outer o2 = o1;
  Box s = std::move(a);
  o2.pb.p->v = 99u;
  return s.v;
}
") "moved-from"

-- [R106 P0-2 (k)] Field write on whole-moved `holder` via `hp->m = ...` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder { UniquePtr<u32> m; u32 tag; };
u32 bad(void * h) {
  Holder box;
  box.m = MakeUnique<u32>(h, 7u);
  box.tag = 1u;
  Holder * hp = &box;
  Holder moved = std::move(box);
  hp->m = MakeUnique<u32>(h, 99u);
  return *moved.m;
}
") "moved-from"

-- =========================================================================
-- [R106 P0-3 neg] `Array::last(cnt)` `fromConstPtrInt` propagation REJECTED
-- =========================================================================

-- [R106 P0-3 (a)] `arr.last((u64)cp)[0] = 99u` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h, const u32 * cp) {
  u32 seed[3] = {0};
  seed[0] = 1u; seed[1] = 2u; seed[2] = 3u;
  Array<u32> arr;
  if (!arr.CopyFrom(h, MakeConstSpan(seed, 3ULL))) { return 0u; }
  arr.last(reinterpret_cast<u64>(cp))[0] = 99u;
  return arr[0];
}
") "const"

-- [R106 P0-3 (b)] `u64 x = arr.last((u64)cp).size()` integer laundering REJECTED
#guard errHas (compileCpp0ToC0 "
u64 bad(void * h, const u32 * cp) {
  u32 seed[3] = {0};
  seed[0] = 1u; seed[1] = 2u; seed[2] = 3u;
  Array<u32> arr;
  if (!arr.CopyFrom(h, MakeConstSpan(seed, 3ULL))) { return 0ULL; }
  u64 x = arr.last(reinterpret_cast<u64>(cp)).size();
  return x;
}
") "const"

-- [R106 P0-3 (c)] `(const Array<u32>) carr.last((u64)cp).empty()` REJECTED
#guard errHas (compileCpp0ToC0 "
bool bad(const Array<u32> & carr, const u32 * cp) {
  return carr.last(reinterpret_cast<u64>(cp)).empty();
}
") "const"

-- =========================================================================
-- [R106 P0-4 neg] Non-polymorphic `EmptyBase` writable/int casts REJECTED
-- =========================================================================

-- [R106 P0-4 (a)] Non-poly `EmptyBase *` from `const ConstHolder *` (mutable subclass) REJECTED
#guard errHas (compileCpp0ToC0 "
struct EmptyBase {};
struct DerivedMut : EmptyBase { u8 * ma; };
struct ConstHolder { const u8 * p; };
void bad(void) {
  const u8 x = 1u;
  ConstHolder ch;
  ch.p = &x;
  const EmptyBase * eb = reinterpret_cast<const EmptyBase *>(&ch);
  (void)eb;
}
") "cast"

-- [R106 P0-4 (b)] Non-poly `EmptyBase * -> const DerivedMut *` downcast REJECTED
#guard errHas (compileCpp0ToC0 "
struct EmptyBase {};
struct DerivedMut : EmptyBase { u8 * ma; };
u8 bad(const EmptyBase * eb) {
  const DerivedMut * dm = reinterpret_cast<const DerivedMut *>(eb);
  return *dm->ma;
}
") "cast"

-- [R106 P0-4 (c)] Non-poly `EmptyBase` with `DerivedInt { u64 v; }` blocks ConstHolder punning
#guard errHas (compileCpp0ToC0 "
struct EmptyBase {};
struct DerivedInt : EmptyBase { u64 v; };
struct ConstHolder { const u8 * p; };
u64 bad(const u8 * ro) {
  ConstHolder ch;
  ch.p = ro;
  const EmptyBase * eb = reinterpret_cast<const EmptyBase *>(&ch);
  (void)eb;
  return 0ULL;
}
") "cast"

-- =========================================================================
-- [R106 P1-6 neg] Multi-hop escape chains & ClassRaii deleted overloads
-- =========================================================================

-- [R106 P1-6 (a)] Callee `s->box = out1; s->box->p = v;` leaks `&local` into `out` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
void store2(Sub * s, Box * out1, u32 * v) {
  s->box = out1;
  s->box->p = v;
}
void bad(Box * outer) {
  Sub s;
  u32 local = 7u;
  store2(&s, outer, &local);
}
") "dangling pointer"

-- [R106 P1-6 (b)] Same-frame nested `this->sub = s; this->sub->box = out1; s->box->p = v;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
struct Host {
  Sub * sub;
  inline void leak(Sub * s, Box * out1, u32 * v) {
    this->sub = s;
    this->sub->box = out1;
    s->box->p = v;
  }
};
void bad(Box * outer) {
  Host h;
  Sub s;
  u32 local = 7u;
  h.leak(&s, outer, &local);
}
") "dangling pointer"

-- [R106 P1-6 (c)] `s->box = get_global_box(); s->box->p = v;` escapes `&local` globally REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
Box * get_global_box(void);
void store_glob(Sub * s, u32 * v) {
  s->box = get_global_box();
  s->box->p = v;
}
void bad(void) {
  Sub s;
  u32 local = 7u;
  store_glob(&s, &local);
}
") "dangling pointer"

-- [R106 P1-6 (d)] Two-call chain + `checkDeepStoreIntoCallArg` inner-scope `&local` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
void link_box(Sub * s, Box * out1) { s->box = out1; }
void write_box(Sub * s, u32 * v) { s->box->p = v; }
void bad(Box * outer) {
  Sub s;
  link_box(&s, outer);
  {
    u32 inner = 9u;
    write_box(&s, &inner);
  }
}
") "dangling pointer"

-- [R106 P1-6 (e)] `checkDeepStoreIntoCallArg` deep taint through unknown/hop1 `Sub *` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
struct Sub { Box * box; };
void set_deep(Sub * s, u32 * v) { s->box->p = v; }
u32 * bad(void) {
  Box b;
  b.p = nullptr;
  Sub s;
  s.box = &b;
  u32 local = 42u;
  set_deep(&s, &local);
  return b.p;
}
") "local stack"

-- [R106 P1-6 (f)] `ClassRaii.lean` deleted overloads at L807, L822, L853, L631 REJECTED
#guard errHas (compileCpp0ToC0 "
struct Base {
  inline u32 f(u32 x) const { return x; }
  u32 f(i32) const = delete;
};
struct Der : Base {
  inline u32 g(void) const { return Base::f(static_cast<i32>(1)); }
};
") "deleted method"

#guard errHas (compileCpp0ToC0 "
struct S {
  static inline u32 f(u32 x) { return x; }
  static u32 f(i32) = delete;
};
u32 bad(void) { return S::f(static_cast<i32>(1)); }
") "deleted method"

#guard errHas (compileCpp0ToC0 "
struct S {
  static inline u32 f(u32 x) { return x; }
  static u32 f(i32) = delete;
  inline u32 g(void) const { return f(static_cast<i32>(1)); }
};
") "deleted method"

#guard errHas (compileCpp0ToC0 "
struct Op {
  inline u32 operator()(u32 x) const { return x; }
  u32 operator()(i32) const = delete;
};
struct Host {
  Op op;
  inline u32 g(void) const { return this->op(static_cast<i32>(1)); }
};
") "deleted method"

end NegativeGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r106_soundness_wf_std3 : ∀ f ∈ r106_cpp_mod_fns, f.Wf :=
  r106_cpp_mod_fns_wf

#assert_std3 r106_soundness_wf_std3

end LeanQbeTest.T.SoundnessR106Cpp0Test
