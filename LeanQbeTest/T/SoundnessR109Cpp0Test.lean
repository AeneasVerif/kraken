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
import LeanQbe.T.FlatInterpRo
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
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R109 C++0 Soundness Regression & Adversarial Suite (`SoundnessR109Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
`C0Heap` zero-leak verification, fail-closed `errHas` negative guards, `0` X64/Arm64 imports,
and `#assert_std3` axiom audit closing Audit R109 `P0-1..4` and `P2-1`:
- `[R109-P0-1]`: `MoveSemCheck` `requireLValEnclosingLive` checks `(*ptr).field = ...` for
  ternary, double-deref, `.arrow`, and `.exprDot` aggregate expressions (`sp[0].v`, `ref().v`).
- `[R109-P0-2]`: `MoveSemAlias` `copyStructAliasMap` and `updateIndirectAliasMapForAssign`
  preserve `"arr.[*].p"` wildcard taint across constant-index struct copies (`PtrBox pb2 = arr[0]`).
- `[R109-P0-3]`: `MoveSemAlias` / `MoveSemCheck` handle `Array<Box *>` / `UniquePtr<PtrBox>`
  in `ptrDerefIsExplicitUnknown` and thread `capAliases` into `expandAliasWholeVarsBfs` for
  capturing lambda and `cpp0::function_ref` calls.
- `[R109-P0-4]`: `StackAllocPrepSummary` `sumExprDerefedParamUnk` & `sumExprMayPointNonParam`
  block escaping local stack pointers into external/global call returns (`get_global_box()->p`).
- `[R109-P2-1]`: `BoringContainersLocal` / `BoringContainers` / `ConstRef` propagate and reject
  `fromConstPtrInt` in `InplaceVector::operator[]` and preserve `isConst` on `Array<const T>` and
  `InplaceVector<const T, N>` elements.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR109Cpp0Test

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
    throwError "SoundnessR109Cpp0Test leaked arch imports: {arch.toList}"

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
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x100000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Positive Runtime Parity Module (`R109-P0-1..4`, `R109-P2-1`) -/

cpp0_decl! (wf := true, prune_inline := true) r109_cpp_mod "
struct MovBox109 {
  u32 v;
  inline MovBox109(u32 x) : v(x) {}
  MovBox109(const MovBox109 &) = delete;
  inline MovBox109(MovBox109 && o) : v(o.v) { o.v = 0u; }
  inline ~MovBox109() {}
};

struct PtrBox109 {
  MovBox109 * p;
};

struct U32Box109 {
  u32 * p;
};

static inline MovBox109 & id_box_ref109(MovBox109 & x) {
  return x;
}

static inline U32Box109 * id_u32box109(U32Box109 * b) {
  return b;
}

static inline void store_via_id109(U32Box109 * b, u32 * v) {
  id_u32box109(b)->p = v;
}

// [R109-P0-1] Positive deref/ternary/exprDot field writes on live objects
u32 test_r109_p01_pos(bool cond) {
  MovBox109 a(11u), b(22u);
  MovBox109 * pa = &a;
  MovBox109 * pb = &b;
  (*(cond ? pa : pb)).v = 99u;
  MovBox109 ** ppa = &pb;
  (*(*ppa)).v = 33u;
  PtrBox109 pbox;
  pbox.p = &a;
  PtrBox109 * pbp = &pbox;
  (*pbp->p).v = 44u;
  MovBox109 dead(4u);
  MovBox109 * dp = &dead;
  MovBox109 mv = std::move(dead);
  (void)dp;
  id_box_ref109(b).v = 55u;
  std::span<MovBox109> sp = MakeSpan(&a, 1ULL);
  sp[0].v = 66u;
  return a.v + b.v + mv.v;
}

// [R109-P0-2] Positive wildcard array write + copy with unrelated move
u32 test_r109_p02_pos(u64 i) {
  MovBox109 a(10u), b(20u);
  PtrBox109 arr[2];
  arr[i % 2ULL].p = &a;
  arr[0].p = &a;
  PtrBox109 pb2 = arr[0];
  MovBox109 s = std::move(b);
  return pb2.p->v + s.v;
}

// [R109-P0-3] Positive capturing lambda, function_ref, InplaceVector<Box*>, UniquePtr
u32 test_r109_p03_pos(void * h) {
  MovBox109 a(15u);
  auto f = [&a]() -> u32 { return a.v + 5u; };
  auto g = f;
  cpp0::function_ref<u32(void)> fr(g);
  u32 lam_res = f() + fr();
  MovBox109 live(7u);
  InplaceVector<MovBox109 *, 2> iv;
  if (!iv.try_push_back(&live)) { return 0u; }
  u32 iv_v = iv[0]->v;
  MovBox109 s = std::move(a);
  UniquePtr<u32> up = MakeUnique<u32>(h, 13u);
  return lam_res + s.v + iv_v + *up;
}

// [R109-P0-4] Positive intra-TU identity call target storing local stack pointer
u32 test_r109_p04_pos(void) {
  U32Box109 b;
  u32 local = 17u;
  store_via_id109(&b, &local);
  return *b.p;
}

// [R109-P2-1] Positive Array<const u32> & InplaceVector<const u32, 4> reads
struct IVecWrap109 {
  InplaceVector<u32, 4> iv;
};

u32 test_r109_p21_pos(void * h) {
  u32 seed[2] = { 0 };
  seed[0] = 10u;
  seed[1] = 20u;
  Array<const u32> ac;
  if (!ac.CopyFrom(h, MakeConstSpan(seed, 2ULL))) { return 0u; }
  InplaceVector<u32, 4> iv;
  if (!iv.try_push_back(ac[0])) { return 0u; }
  iv[0] = iv[0] + ac[1];
  InplaceVector<const u32, 4> ivc;
  if (!ivc.try_push_back(ac.data()[1])) { return 0u; }
  IVecWrap109 w;
  if (!w.iv.try_push_back(iv[0])) { return 0u; }
  const InplaceVector<u32, 4> & civ = w.iv;
  return civ[0] + ivc[0];
}

u32 test_r109_heap_parity(void * h) {
  return test_r109_p03_pos(h) + test_r109_p21_pos(h);
}

struct FnRefHolder113 {
  cpp0::function_ref<u32(void)> fr;
};

struct FnRefCtorHolder113 {
  cpp0::function_ref<u32(void)> fr;
  inline FnRefCtorHolder113(cpp0::function_ref<u32(void)> x) { fr = x; }
};

// [R113-P1-1] Positive struct-field function_ref & nested closure tests
u32 test_r113_p11_ctor_pos(void) {
  MovBox109 a(10u), u(5u);
  auto fa = [&a]() -> u32 { return a.v + 1u; };
  FnRefCtorHolder113 hc(fa);
  MovBox109 su = std::move(u);
  return hc.fr() + su.v;
}

u32 test_r113_p11_arr_pos(u64 i) {
  MovBox109 c(30u), u(5u);
  auto fc = [&c]() -> u32 { return c.v + 3u; };
  FnRefHolder113 arr[2];
  arr[i % 2ULL].fr = fc;
  arr[0].fr = fc;
  FnRefHolder113 h4 = arr[0];
  MovBox109 su = std::move(u);
  return h4.fr() + su.v;
}

u32 test_r113_p11_pos(u64 i) {
  MovBox109 a(10u), b(20u), c(30u);
  auto fa = [&a]() -> u32 { return a.v + 1u; };
  auto fb = [&b]() -> u32 { return b.v + 2u; };
  FnRefHolder113 h;
  h.fr = fa;
  h.fr = fb;
  MovBox109 sa = std::move(a);
  u32 r1 = h.fr();
  auto fc = [&c]() -> u32 { return c.v + 3u; };
  cpp0::function_ref<u32(void)> fr1(fc);
  FnRefHolder113 h2;
  h2.fr = fr1;
  fr1 = fb;
  MovBox109 sb = std::move(b);
  u32 r2 = h2.fr();
  FnRefHolder113 h3 = h2;
  cpp0::function_ref<u32(void)> fr2 = h3.fr;
  auto fc_nest = [fc]() -> u32 { return fc() + 1u; };
  auto g = std::move(fc_nest);
  return sa.v + sb.v + r1 + r2 + fr2() + g() + test_r113_p11_ctor_pos() +
    test_r113_p11_arr_pos(i);
}

struct FnRefMethodHolder114 {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) const { return fr(); }
};

struct FnRefOuter114 {
  FnRefMethodHolder114 arr[2];
};

static inline u32 call_holder114(FnRefMethodHolder114 x) {
  return x.fr();
}

// [R114-P1] Positive nested struct inline-array + whole-struct method/call dispatch
u32 test_r114_p1_pos(u64 i) {
  MovBox109 a(10u), b(20u), dead(4u);
  auto fa = [&a]() -> u32 { return a.v + 1u; };
  auto fb = [&b]() -> u32 { return b.v + 2u; };
  FnRefOuter114 o;
  o.arr[0].fr = fa;
  o.arr[1].fr = fb;
  FnRefMethodHolder114 h;
  h.fr = fa;
  FnRefMethodHolder114 * hp = &h;
  MovBox109 * dp = &dead;
  MovBox109 sd = std::move(dead);
  (void)dp;
  return o.arr[0].fr() + o.arr[i % 2ULL].fr() + h.run() + hp->run() +
    call_holder114(h) + sd.v;
}

struct Mid118 {
  MovBox109 b;
  MovBox109 c;
  inline Mid118(u32 x, u32 y) : b(x), c(y) {}
  Mid118(const Mid118 &) = delete;
  inline Mid118(Mid118 && o) : b(std::move(o.b)), c(std::move(o.c)) {}
  inline ~Mid118() {}
};

struct Outer118 {
  Mid118 f1;
  Mid118 f2;
  Mid118 in;
  inline Outer118(u32 x) : f1(x, x + 1u), f2(x + 2u, x + 3u), in(x + 4u, x + 5u) {}
  Outer118(const Outer118 &) = delete;
  inline Outer118(Outer118 && o)
    : f1(std::move(o.f1)), f2(std::move(o.f2)), in(std::move(o.in)) {}
  inline ~Outer118() {}
};

struct ManyPtrs118 {
  PtrBox109 a;
  PtrBox109 b;
  PtrBox109 h;
};

// [R118-P0-1 / P1-1] Positive multi-branch widened pointer & ref-field chain with unrelated move
u32 test_r118_p01_pos(u64 c1, u64 c2, u64 c3) {
  Outer118 o1(10u), o2(20u);
  Outer118 * p = &o1;
  Mid118 * mp = (c1 != 0ULL) ? &p->f1 : ((c2 != 0ULL) ? &p->f2 : &p->in);
  if (c3 != 0ULL) { p = &o2; }
  MovBox109 live1(7u), live2(8u), unrel(5u);
  ManyPtrs118 m1, m2;
  m1.a.p = &live1; m1.b.p = &live1; m1.h.p = &live1;
  m2.a.p = &live1; m2.b.p = &live1; m2.h.p = &live2;
  ManyPtrs118 & r = (c1 != 0ULL) ? m1 : m2;
  PtrBox109 & pb = (c1 != 0ULL) ? r.a : ((c2 != 0ULL) ? r.b : r.h);
  MovBox109 su = std::move(unrel);
  return mp->b.v + pb.p->v + su.v;
}

// [R119-P0 / P1] Positive ref-to-pointer field binding & unrelated move
u32 test_r119_p01_pos(void) {
  MovBox109 live(10u), dead(20u), tgt(30u);
  PtrBox109 box;
  box.p = &live;
  MovBox109 * & rp = box.p;
  MovBox109 mv = std::move(dead);
  PtrBox109 box2;
  box2.p = &tgt;
  MovBox109 * & rp2 = box2.p;
  MovBox109 mv2 = std::move(*rp2);
  return rp->v + mv.v + mv2.v + live.v;
}

u32 test_r109_stack_parity(u64 i) {
  return test_r109_p01_pos(i != 0ULL) + test_r109_p02_pos(i) + test_r109_p04_pos();
}

u32 test_r109_fast_parity(u64 buf) {
  MovBox109 * pa = reinterpret_cast<MovBox109 *>(buf);
  pa->v = 11u;
  MovBox109 * pb = reinterpret_cast<MovBox109 *>(buf + 16ULL);
  pb->v = 22u;
  (*(buf != 0ULL ? pa : pb)).v = 40u;
  InplaceVector<u32, 4> iv;
  if (!iv.try_push_back(5u)) { return 0u; }
  iv[0] = iv[0] + 7u;
  InplaceVector<const u32, 4> ivc;
  if (!ivc.try_push_back(8u)) { return 0u; }
  U32Box109 * ub = reinterpret_cast<U32Box109 *>(buf + 32ULL);
  u32 * vp = reinterpret_cast<u32 *>(buf + 48ULL);
  *vp = 19u;
  store_via_id109(ub, vp);
  return pa->v + pb->v + iv[0] + ivc[0] + *ub->p;
}
"

private def r109FullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r109_cpp_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r109FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r109FullMod).isOk
#guard (PrintC.ppTHeader r109FullMod).isOk
#guard (PrintCpp.ppTModule r109FullMod).isOk

/-! ## 2. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 2.1 `FlatInterp` parity + `C0Heap` 0-leak check
-- Expected values:
-- * `test_r109_p01_pos(true)`: 66 + 55 + 4 = 125
-- * `test_r109_p02_pos(1)`: 10 + 20 = 30
-- * `test_r109_p03_pos(h)`: 40 + 15 + 7 + 13 = 75
-- * `test_r109_p04_pos()`: 17
-- * `test_r109_p21_pos(h)`: 30 + 20 = 50
-- => `test_r109_heap_parity`: 75 + 50 = 125
-- => `test_r109_stack_parity`: 125 + 30 + 17 = 172
-- => `test_r109_fast_parity`: 40 + 22 + 12 + 8 + 19 = 101
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)

  let ((h, ()), mh0) ← runFlatOn r109FullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r109 c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((rHeap, ()), m1) ← runFlatOn r109FullMod "test_r109_heap_parity" [i64] [i32] (h, ()) mh0
  assertEqIO rHeap 125#32 "FlatInterp R109 heap parity"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "r109 live_allocs == 0"
  assertEqIO (loadVal m1 i64 (h + 64#64)) (some 0#64) "r109 live_bytes == 0"
  assertEqIO (loadVal m1 i32 (h + 76#64)) free0 "r109 free_pages restored"

  let ((rStack, ()), m2) ← runFlatOn r109FullMod "test_r109_stack_parity" [i64] [i32] (1#64, ()) m1
  assertEqIO rStack 172#32 "FlatInterp R109 stack parity"

  let ((r113Pos, ()), m3) ← runFlatOn r109FullMod "test_r113_p11_pos" [i64] [i32] (1#64, ()) m2
  assertEqIO r113Pos 206#32 "FlatInterp R113 P1-1 parity"

  let ((r114Pos, ()), m4) ← runFlatOn r109FullMod "test_r114_p1_pos" [i64] [i32] (1#64, ()) m3
  assertEqIO r114Pos 70#32 "FlatInterp R114 P1 parity"

  let ((r118Pos, ()), m5) ← runFlatOn r109FullMod "test_r118_p01_pos"
    [i64, i64, i64] [i32] (0#64, 0#64, 1#64, ()) m4
  assertEqIO r118Pos 27#32 "FlatInterp R118 P0-1/P1-1 parity"

  let ((rFast, ()), _) ← runFlatOn r109FullMod "test_r109_fast_parity" [i64] [i32] (sc, ()) m5
  assertEqIO rFast 101#32 "FlatInterp R109 fast parity"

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
    runFastMod r109FullMod fused
      [ ("test_r109_fast_parity", [64], 101) ]

-- 2.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r109AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"r109_cpp.h\"\n\n" ++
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
  "    ASSERT(test_r109_heap_parity(h) == 125u);\n" ++
  "    ASSERT(test_r109_stack_parity(1ULL) == 172u);\n" ++
  "    ASSERT(test_r113_p11_pos(1ULL) == 206u);
    ASSERT(test_r114_p1_pos(1ULL) == 70u);
    ASSERT(test_r118_p01_pos(0ULL, 0ULL, 1ULL) == 27u);\n" ++
  "    ASSERT(test_r109_fast_parity(sc) == 101u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R109_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let c ← match PrintC.ppTModule r109FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let h ← match PrintC.ppTHeader r109FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r109_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r109_cpp.h") h
    IO.FS.writeFile (dir / "r109_cpp.c") c
    IO.FS.writeFile (dir / "driver.c") r109AsanDriver
    let bin := dir / "r109_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r109_cpp.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R109_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Semantic `errHas` Negative Guards (`R109-P0-1..4`, `R109-P2-1`) -/

section NegativeGuards

-- =========================================================================
-- [R109-P0-1 neg] `(*ptr).field = ...` non-simple pointer & `.exprDot` REJECTED
-- =========================================================================

-- [R109-P0-1 (a)] `(*(cond ? pa : pb)).v = 99u;` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(bool cond) {
  Box a(11u), b(22u);
  Box * pa = &a;
  Box * pb = &b;
  Box s = std::move(a);
  (*(cond ? pa : pb)).v = 99u;
  return s.v + b.v;
}
") "moved-from"

-- [R109-P0-1 (b)] `(*(*ppa)).v = 99u;` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  Box * pa = &a;
  Box ** ppa = &pa;
  Box s = std::move(a);
  (*(*ppa)).v = 99u;
  return s.v;
}
") "moved-from"

-- [R109-P0-1 (c)] `(*pbp->p).v = 99u;` after `std::move(a)` REJECTED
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
  (*pbp->p).v = 99u;
  return s.v;
}
") "moved-from"

-- [R109-P0-1 (d)] `sp[0].v = 99u;` (`.exprDot` span element) after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  std::span<Box> sp = MakeSpan(&a, 1ULL);
  Box s = std::move(a);
  sp[0].v = 99u;
  return s.v;
}
") "moved-from"

-- [R109-P0-1 (e)] `id_ref(*pa).v = 99u;` (`.exprDot` ref-returning call) after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
Box & id_ref(Box & x) { return x; }
u32 bad(void) {
  Box a(11u);
  Box * pa = &a;
  Box s = std::move(a);
  id_ref(*pa).v = 99u;
  return s.v;
}
") "moved-from"

-- =========================================================================
-- [R109-P0-2 neg] Wildcard `arr[i].p = &a` + `PtrBox pb2 = arr[0]` REJECTED
-- =========================================================================

-- [R109-P0-2 (a)] `arr[i].p = &a; PtrBox pb2 = arr[0];` -> `pb2.p->v` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(u64 i) {
  Box a(11u);
  PtrBox arr[2];
  arr[i].p = &a;
  PtrBox pb2 = arr[0];
  Box s = std::move(a);
  return pb2.p->v + s.v;
}
") "moved-from"

-- [R109-P0-2 (b)] `arr[i] = pb1; PtrBox pb2 = arr[0];` -> `pb2.p->v` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(u64 i) {
  Box a(11u);
  PtrBox pb1; pb1.p = &a;
  PtrBox arr[2];
  arr[i] = pb1;
  PtrBox pb2 = arr[0];
  Box s = std::move(a);
  return pb2.p->v + s.v;
}
") "moved-from"

-- =========================================================================
-- [R109-P0-3 neg] Container-stored pointers & `capAliases` on calls REJECTED
-- =========================================================================

-- [R109-P0-3 (a)] `InplaceVector<Box *, 2>` memory-backed `h.iv[0]->v` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { InplaceVector<Box *, 2> iv; };
u32 bad(void) {
  Box a(11u);
  Holder h;
  if (!h.iv.try_push_back(&a)) { return 0u; }
  Box s = std::move(a);
  return h.iv[0]->v + s.v;
}
") "moved-from"

-- [R109-P0-3 (b)] `UniquePtr<PtrBox> & r = up;` `r->p->v` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct PtrBox { Box * p; };
u32 bad(void * h) {
  Box a(11u);
  PtrBox pb; pb.p = &a;
  UniquePtr<PtrBox> up = MakeUnique<PtrBox>(h, pb);
  UniquePtr<PtrBox> & r = up;
  Box s = std::move(a);
  return r->p->v + s.v;
}
") "moved-from"

-- [R109-P0-3 (c)] Capturing lambda `f()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Box s = std::move(a);
  return f() + s.v;
}
") "moved-from"

-- [R109-P0-3 (d)] `cpp0::function_ref` wrapping capturing lambda `fr()` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  cpp0::function_ref<u32(void)> fr(f);
  Box s = std::move(a);
  return fr() + s.v;
}
") "moved-from"

-- [R109-P0-3 (e)] Capturing lambda over `PtrBox` (`pb.p = &a`) after move REJECTED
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
  auto f = [&pb]() -> u32 { return pb.p->v; };
  Box s = std::move(a);
  return f() + s.v;
}
") "moved-from"

-- [R109-P0-3 (f)] Moved-into closure capturing `[&a]` after `std::move(a)` STILL REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  auto g = std::move(f);
  Box s = std::move(a);
  return g() + s.v;
}
") "moved-from"

-- [R109-P0-3 (g)] Moved-into closure with pointer init-capture `[p = &a]` after move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  auto f = [p = &a]() -> u32 { return p->v; };
  auto g = std::move(f);
  Box s = std::move(a);
  return g() + s.v;
}
") "moved-from"

-- [R109-P0-3 (h)] Moved-into closure capturing `PtrBox` by value after move of `a` REJECTED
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
  auto f = [pb]() -> u32 { return pb.p->v; };
  auto g = std::move(f);
  Box s = std::move(a);
  return g() + s.v;
}
") "moved-from"

-- [R109-P0-3 (i)] `cpp0::function_ref` called after source closure `f` is moved REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  u32 x = 7u;
  auto f = [x]() -> u32 { return x + 1u; };
  cpp0::function_ref<u32(void)> fr(f);
  auto g = std::move(f);
  return fr() + g();
}
") "moved-from"

-- [R109-P0-3 (j)] `cpp0::function_ref` wrapping moved-into closure `g` after `a` moved REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  auto g = std::move(f);
  cpp0::function_ref<u32(void)> fr(g);
  Box s = std::move(a);
  return fr() + s.v;
}
") "moved-from"

-- [R109-P0-3 pos] Positive moved-into closure & function_ref cases (regression guards)
#guard (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
u32 ok_moved_by_val_init(void) {
  Box b(37u);
  auto h1 = [t = std::move(b)](u32 bonus) { return t.v + bonus; };
  auto h2 = std::move(h1);
  return h2(3u);
}
u32 ok_moved_by_ref_live(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  auto g = std::move(f);
  return g() + a.v;
}
u32 ok_moved_fnref_copy(void) {
  u32 x = 7u;
  auto f = [x]() -> u32 { return x + 1u; };
  cpp0::function_ref<u32(void)> fr1(f);
  cpp0::function_ref<u32(void)> fr2 = std::move(fr1);
  return fr2();
}
").isOk

-- =========================================================================
-- [R109-P0-4 neg] Direct store into external call return escapes REJECTED
-- =========================================================================

-- [R109-P0-4 (a)] `get_global_box()->p = v;` in helper REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box * get_global_box(void);
void store_glob_direct(u32 * v) { get_global_box()->p = v; }
void bad(void) { u32 local = 7u; store_glob_direct(&local); }
") "dangling pointer"

-- [R109-P0-4 (b)] `Box * b = get_global_box(); b->p = v;` in helper REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box * get_global_box(void);
void store_glob_var(u32 * v) { Box * b = get_global_box(); b->p = v; }
void bad(void) { u32 local = 7u; store_glob_var(&local); }
") "dangling pointer"

-- [R109-P0-4 (c)] Same-function `get_global_box()->p = &local;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box * get_global_box(void);
void bad(void) { u32 local = 7u; get_global_box()->p = &local; }
") "dangling pointer"

-- =========================================================================
-- [R109-P2-1 neg] `InplaceVector` `fromConstPtrInt` & `const T` stripping REJECTED
-- =========================================================================

-- [R109-P2-1 (a)] Stack-local `iv[reinterpret_cast<u64>(cp)]` read REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad(const u32 * cp) {
  InplaceVector<u32, 4> iv;
  if (!iv.try_push_back(1u)) { return 0u; }
  return iv[reinterpret_cast<u64>(cp)];
}
") "const"

-- [R109-P2-1 (b)] Stack-local `iv[reinterpret_cast<u64>(cp)] = 99u` write REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(const u32 * cp) {
  InplaceVector<u32, 4> iv;
  if (!iv.try_push_back(1u)) { return; }
  iv[reinterpret_cast<u64>(cp)] = 99u;
}
") "const"

-- [R109-P2-1 (c)] Stack-local `InplaceVector<u64, 4>` propagates `fromConstPtrInt` on `iv[0]`
#guard errHas (compileCpp0ToC0 "
u32 bad(const u32 * cp) {
  InplaceVector<u64, 4> iv;
  if (!iv.try_push_back(0ULL)) { return 0u; }
  iv[0] = reinterpret_cast<u64>(cp);
  u64 x = iv[0];
  u32 * p = reinterpret_cast<u32 *>(x);
  return *p;
}
") "const"

-- [R109-P2-1 (d)] `Array<const u32> a; a[0] = 1u;` REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  Array<const u32> a;
  if (!a.Init(h, 2ULL)) { return; }
  a[0] = 1u;
}
") "const"

-- [R109-P2-1 (e)] `Array<const u32> a; a.data()[0] = 1u;` REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  Array<const u32> a;
  if (!a.Init(h, 2ULL)) { return; }
  a.data()[0] = 1u;
}
") "const"

-- [R109-P2-1 (f)] Stack-local `InplaceVector<const u32, 4> iv; iv[0] = 2u;` REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(void) {
  InplaceVector<const u32, 4> iv;
  if (!iv.try_push_back(1u)) { return; }
  iv[0] = 2u;
}
") "const"

-- [R109-P2-1 (g)] Memory-backed `InplaceVector<const u32, 4>` write & `data()` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { InplaceVector<const u32, 4> iv; };
void bad(void) {
  S s;
  if (!s.iv.try_push_back(1u)) { return; }
  s.iv[0] = 2u;
}
") "const"

#guard errHas (compileCpp0ToC0 "
struct S { InplaceVector<const u32, 4> iv; };
void bad(void) {
  S s;
  if (!s.iv.try_push_back(1u)) { return; }
  s.iv.data()[0] = 2u;
}
") "const"

-- =========================================================================
-- [R113-P1-1 neg] Struct-field `cpp0::function_ref` & closure `capAliases`
-- =========================================================================

-- [R113-P1-1 (a)] `Holder h; h.fr = f;` -> `h.fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  Box s = std::move(a);
  return h.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (b)] `Holder h; h.fr = fr1;` -> `h.fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  cpp0::function_ref<u32(void)> fr1(f);
  Holder h;
  h.fr = fr1;
  Box s = std::move(a);
  return h.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (c)] `Holder h(f);` -> `h.fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline Holder(cpp0::function_ref<u32(void)> x) { fr = x; }
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h(f);
  Box s = std::move(a);
  return h.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (d)] `Holder h2 = h1;` -> `h2.fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h1;
  h1.fr = f;
  Holder h2 = h1;
  Box s = std::move(a);
  return h2.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (e)] `auto fr2 = h.fr;` -> `fr2()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  cpp0::function_ref<u32(void)> fr2 = h.fr;
  Box s = std::move(a);
  return fr2() + s.v;
}
") "moved-from"

-- [R113-P1-1 (f)] `Holder h(f); auto fr2 = h.fr;` -> `fr2()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline Holder(cpp0::function_ref<u32(void)> x) { fr = x; }
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h(f);
  cpp0::function_ref<u32(void)> fr2 = h.fr;
  Box s = std::move(a);
  return fr2() + s.v;
}
") "moved-from"

-- [R113-P1-1 (g)] `Holder & r = h;` -> `r.fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  Holder & r = h;
  Box s = std::move(a);
  return r.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (h)] `hp->fr = f;` & `(*hp).fr = f;` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  Holder * hp = &h;
  hp->fr = f;
  Box s = std::move(a);
  return hp->fr() + s.v;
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
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  Holder * hp = &h;
  (*hp).fr = f;
  Box s = std::move(a);
  return (*hp).fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (i)] Wildcard `arr[i].fr = f; Holder h2 = arr[0];` -> `h2.fr()` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(u64 i) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder arr[2];
  arr[i].fr = f;
  Holder h2 = arr[0];
  Box s = std::move(a);
  return h2.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (j)] `cpp0::function_ref & rr = h.fr;` -> `rr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  cpp0::function_ref<u32(void)> & rr = h.fr;
  Box s = std::move(a);
  return rr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (k)] Nested closure in `Holder` (`g = [f](){...}; h.fr = g;`) REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  auto g = [f]() -> u32 { return f(); };
  Holder h;
  h.fr = g;
  Box s = std::move(a);
  return h.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (l)] Sequence conflict: `pair_use(h.fr(), std::move(a))` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 pair_use(u32 x, Box b) { return x + b.v; }
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  return pair_use(h.fr(), std::move(a));
}
") "cannot read and std::move"

-- [R113-P1-1 (m)] `Holder h(f);` with `std::move(arr[0])` via span capture REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box() : v(0u) {}
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline Holder(cpp0::function_ref<u32(void)> x) { fr = x; }
};
u32 bad(void) {
  Box arr[2] = {0};
  arr[0].v = 11u;
  arr[1].v = 22u;
  std::span<Box> sp = MakeSpan(arr, 2ULL);
  auto f = [sp]() -> u32 { return sp[0].v; };
  Holder h(f);
  Box s = std::move(arr[0]);
  return h.fr() + s.v;
}
") "moved-from"

-- [R113-P1-1 (n)] Closure capturing `Holder` (`[h]() { return h.fr(); }`) REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  auto g = [h]() -> u32 { return h.fr(); };
  Box s = std::move(a);
  return g() + s.v;
}
") "moved-from"

-- =========================================================================
-- [R114-P1 neg] Nested struct inline-array & whole-struct `capAliases`
-- =========================================================================

-- [R114-P1 (a)] `o.arr[0].fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Box s = std::move(a);
  return o.arr[0].fr() + s.v;
}
") "moved-from"

-- [R114-P1 (b)] `o.arr[i].fr()` (dynamic index) after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 bad(u64 i) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Box s = std::move(a);
  return o.arr[i].fr() + s.v;
}
") "moved-from"

-- [R114-P1 (c)] `op->arr[0].fr()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Outer * op = &o;
  Box s = std::move(a);
  return op->arr[0].fr() + s.v;
}
") "moved-from"

-- [R114-P1 (d)] `Holder & hr = o.arr[0]; hr.fr()` & `auto fr2 = o.arr[0].fr;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Holder & hr = o.arr[0];
  Box s = std::move(a);
  return hr.fr() + s.v;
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
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  cpp0::function_ref<u32(void)> fr2 = o.arr[0].fr;
  Box s = std::move(a);
  return fr2() + s.v;
}
") "moved-from"

-- [R114-P1 (e)] Sequence conflict `pair_use(o.arr[0].fr(), std::move(a))` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
struct Outer { Holder arr[2]; };
u32 pair_use(u32 x, Box b) { return x + b.v; }
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  return pair_use(o.arr[0].fr(), std::move(a));
}
") "cannot read and std::move"

-- [R114-P1 (f)] Whole-struct method call `h.run()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  Box s = std::move(a);
  return h.run() + s.v;
}
") "moved-from"

-- [R114-P1 (g)] Whole-struct pointer method call `hp->run()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  Holder * hp = &h;
  Box s = std::move(a);
  return hp->run() + s.v;
}
") "moved-from"

-- [R114-P1 (h)] Whole-struct call argument `call_h(h)` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 call_h(Holder x) { return x.fr(); }
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  Box s = std::move(a);
  return call_h(h) + s.v;
}
") "moved-from"

-- [R114-P1 (i)] Nested `Outer::run()` / `o.arr[0].run()` after `std::move(a)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
struct Outer {
  Holder arr[2];
  inline u32 run(void) { return arr[0].run(); }
};
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Box s = std::move(a);
  return o.run() + s.v;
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
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
struct Outer { Holder arr[2]; };
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Outer o;
  o.arr[0].fr = f;
  Box s = std::move(a);
  return o.arr[0].run() + s.v;
}
") "moved-from"

-- [R114-P1 (j)] Unknown-alias `h.*` / `h.fr` fail-closed on `h.run()`, `hp->run()`, `call_h(h)`
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
Holder make_holder(void);
u32 bad(void) {
  Box a(11u);
  Box * ap = &a;
  (void)ap;
  Holder h = make_holder();
  Box s = std::move(a);
  return h.run() + s.v;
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
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
cpp0::function_ref<u32(void)> ext_fnref(void);
u32 bad(void) {
  Box a(11u);
  Box * ap = &a;
  (void)ap;
  Holder h;
  h.fr = ext_fnref();
  Holder * hp = &h;
  Box s = std::move(a);
  return hp->run() + s.v;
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
struct Holder { cpp0::function_ref<u32(void)> fr; };
cpp0::function_ref<u32(void)> ext_fnref(void);
u32 call_h(Holder x) { return x.fr(); }
u32 bad(void) {
  Box a(11u);
  Box * ap = &a;
  (void)ap;
  Holder h;
  h.fr = ext_fnref();
  Box s = std::move(a);
  return call_h(h) + s.v;
}
") "moved-from"

-- [R114-P1 (k)] Sequence conflict `pair_use(h.run(), std::move(a))` & `call_h(h)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder {
  cpp0::function_ref<u32(void)> fr;
  inline u32 run(void) { return fr(); }
};
u32 pair_use(u32 x, Box b) { return x + b.v; }
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  return pair_use(h.run(), std::move(a));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
struct Box {
  u32 v;
  inline Box(u32 x) : v(x) {}
  Box(const Box &) = delete;
  inline Box(Box && o) : v(o.v) { o.v = 0u; }
  inline ~Box() {}
};
struct Holder { cpp0::function_ref<u32(void)> fr; };
u32 call_h(Holder x) { return x.fr(); }
u32 pair_use(u32 x, Box b) { return x + b.v; }
u32 bad(void) {
  Box a(11u);
  auto f = [&a]() -> u32 { return a.v; };
  Holder h;
  h.fr = f;
  return pair_use(call_h(h), std::move(a));
}
") "cannot read and std::move"

-- =========================================================================
-- [R118-P0-1 & R118-P1-1 neg] Widening `.derefElem`/`.fieldPath` preserves conflicts & targets
-- =========================================================================

-- [R118-P0-1 (a)] `resolvePtrDerefTargets`: multi-branch `.derefElem` widening still catches move
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct Mid {
  Leaf b; Leaf c;
  inline Mid(u32 x, u32 y) : b(x), c(y) {}
  Mid(const Mid &) = delete;
  inline Mid(Mid && o) : b(std::move(o.b)), c(std::move(o.c)) {}
  inline ~Mid() {}
};
struct Outer {
  Mid f1; Mid f2; Mid in;
  inline Outer(u32 x) : f1(x, x), f2(x, x), in(x, x) {}
  Outer(const Outer &) = delete;
  inline Outer(Outer && o)
    : f1(std::move(o.f1)), f2(std::move(o.f2)), in(std::move(o.in)) {}
  inline ~Outer() {}
};
u32 bad(bool c1, bool c2, bool c3) {
  Outer o1(1u), o2(2u);
  Outer * p = &o1;
  Mid * mp = c1 ? &p->f1 : (c2 ? &p->f2 : &p->in);
  if (c3) { p = &o2; }
  Leaf mv = std::move(o2.in.b);
  return mp->b.v + mv.v;
}
") "moved-from"

-- [R118-P0-1 (b)] `moveKeyConflict`: `pair_use(mp->b.v, std::move(o2.in.b))` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct Mid {
  Leaf b; Leaf c;
  inline Mid(u32 x, u32 y) : b(x), c(y) {}
  Mid(const Mid &) = delete;
  inline Mid(Mid && o) : b(std::move(o.b)), c(std::move(o.c)) {}
  inline ~Mid() {}
};
struct Outer {
  Mid f1; Mid f2; Mid in;
  inline Outer(u32 x) : f1(x, x), f2(x, x), in(x, x) {}
  Outer(const Outer &) = delete;
  inline Outer(Outer && o)
    : f1(std::move(o.f1)), f2(std::move(o.f2)), in(std::move(o.in)) {}
  inline ~Outer() {}
};
u32 pair_use(u32 x, Leaf l) { return x + l.v; }
u32 bad(bool c1, bool c2, bool c3) {
  Outer o1(1u), o2(2u);
  Outer * p = &o1;
  Mid * mp = c1 ? &p->f1 : (c2 ? &p->f2 : &p->in);
  if (c3) { p = &o2; }
  return pair_use(mp->b.v, std::move(o2.in.b));
}
") "cannot read and std::move"

-- [R118-P0-1 (c)] `expandArrowFieldDerefKeys`: `pair_use((*mp).b.v, std::move(o2.in.b))` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct Mid {
  Leaf b; Leaf c;
  inline Mid(u32 x, u32 y) : b(x), c(y) {}
  Mid(const Mid &) = delete;
  inline Mid(Mid && o) : b(std::move(o.b)), c(std::move(o.c)) {}
  inline ~Mid() {}
};
struct Outer {
  Mid f1; Mid f2; Mid in;
  inline Outer(u32 x) : f1(x, x), f2(x, x), in(x, x) {}
  Outer(const Outer &) = delete;
  inline Outer(Outer && o)
    : f1(std::move(o.f1)), f2(std::move(o.f2)), in(std::move(o.in)) {}
  inline ~Outer() {}
};
u32 pair_use(u32 x, Leaf l) { return x + l.v; }
u32 bad(bool c1, bool c2, bool c3) {
  Outer o1(1u), o2(2u);
  Outer * p = &o1;
  Mid * mp = c1 ? &p->f1 : (c2 ? &p->f2 : &p->in);
  if (c3) { p = &o2; }
  return pair_use((*mp).b.v, std::move(o2.in.b));
}
") "cannot read and std::move"

-- [R118-P0-1 (d)] Deep `fs.length > 6` `.derefElem` widening still rejects use-after-move
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct L0 { Leaf x; inline L0(u32 a) : x(a) {}
  L0(const L0 &) = delete; inline L0(L0 && o) : x(std::move(o.x)) {} inline ~L0() {} };
struct L1 { L0 f; inline L1(u32 a) : f(a) {}
  L1(const L1 &) = delete; inline L1(L1 && o) : f(std::move(o.f)) {} inline ~L1() {} };
struct L2 { L1 f; inline L2(u32 a) : f(a) {}
  L2(const L2 &) = delete; inline L2(L2 && o) : f(std::move(o.f)) {} inline ~L2() {} };
struct L3 { L2 f; inline L3(u32 a) : f(a) {}
  L3(const L3 &) = delete; inline L3(L3 && o) : f(std::move(o.f)) {} inline ~L3() {} };
struct L4 { L3 f; inline L4(u32 a) : f(a) {}
  L4(const L4 &) = delete; inline L4(L4 && o) : f(std::move(o.f)) {} inline ~L4() {} };
struct L5 { L4 f; inline L5(u32 a) : f(a) {}
  L5(const L5 &) = delete; inline L5(L5 && o) : f(std::move(o.f)) {} inline ~L5() {} };
u32 bad(void) {
  L5 s(5u);
  L5 * p = &s;
  Leaf mv = std::move(s.f.f.f.f.f.x);
  return p->f.f.f.f.f.x.v + mv.v;
}
") "moved-from"

-- [R118-P0-1 (e)] Loop-cyclic pointer widening still rejects use-after-move
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct Mid {
  Leaf b; Leaf c;
  inline Mid(u32 x, u32 y) : b(x), c(y) {}
  Mid(const Mid &) = delete;
  inline Mid(Mid && o) : b(std::move(o.b)), c(std::move(o.c)) {}
  inline ~Mid() {}
};
struct Outer {
  Mid f1; Mid f2; Mid in;
  inline Outer(u32 x) : f1(x, x), f2(x, x), in(x, x) {}
  Outer(const Outer &) = delete;
  inline Outer(Outer && o)
    : f1(std::move(o.f1)), f2(std::move(o.f2)), in(std::move(o.in)) {}
  inline ~Outer() {}
};
u32 bad(u32 n) {
  Outer o1(1u), o2(2u);
  Outer * p = &o1;
  Mid * mp = &p->f1;
  u32 i = 0u;
  while (i < n) {
    if (i == 0u) { mp = &p->f2; }
    else if (i == 1u) { mp = &p->in; }
    else { p = &o2; }
    i = i + 1u;
  }
  Leaf mv = std::move(o2.in.b);
  return mp->b.v + mv.v;
}
") "moved-from"

-- [R118-P0-1 (f)] `resolveCapLeafKeys` through widened `.derefElem` still rejects moved capture
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct FrBox { cpp0::function_ref<u32(void)> fr; };
struct OuterFr { FrBox f1; FrBox f2; FrBox in; };
u32 bad(bool c1, bool c2, bool c3) {
  Leaf a(11u), b(22u);
  auto fa = [&a]() -> u32 { return a.v; };
  auto fb = [&b]() -> u32 { return b.v; };
  OuterFr o1, o2;
  o1.f1.fr = fa; o1.f2.fr = fa; o1.in.fr = fa;
  o2.f1.fr = fa; o2.f2.fr = fa;
  OuterFr * p = &o1;
  FrBox * fp = c1 ? &p->f1 : (c2 ? &p->f2 : &p->in);
  if (c3) { o2.in.fr = fb; p = &o2; }
  Leaf mv = std::move(b);
  return fp->fr() + mv.v;
}
") "moved-from"

-- [R118-P1-1 (a)] `derefStoredPtrKey` / `ptrDerefIsExplicitUnknown` on widened `.fieldPath`
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
struct ManyPtrs { PtrBox a; PtrBox b; PtrBox h; };
u32 bad(bool c0, bool c1, bool c2, bool c3) {
  Leaf live(10u), dead(20u);
  ManyPtrs m1, m2;
  m1.a.p = &live; m1.b.p = &live; m1.h.p = &live;
  m2.a.p = &live; m2.b.p = &live; m2.h.p = &live;
  ManyPtrs & r = c0 ? m1 : m2;
  PtrBox & pb = c1 ? r.a : (c2 ? r.b : r.h);
  if (c3) { m2.h.p = &dead; }
  Leaf mv = std::move(dead);
  return pb.p->v + mv.v;
}
") "moved-from"

-- [R118-P1-1 (b)] `resolveCapLeafKeys` on widened `.fieldPath` still rejects moved capture
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct FrBox { cpp0::function_ref<u32(void)> fr; };
struct ManyFrs { FrBox a; FrBox b; FrBox h; };
u32 bad(bool c0, bool c1, bool c2, bool c3) {
  Leaf live(10u), dead(20u);
  auto fl = [&live]() -> u32 { return live.v; };
  auto fd = [&dead]() -> u32 { return dead.v; };
  ManyFrs m1, m2;
  m1.a.fr = fl; m1.b.fr = fl; m1.h.fr = fl;
  m2.a.fr = fl; m2.b.fr = fl; m2.h.fr = fl;
  ManyFrs & r = c0 ? m1 : m2;
  FrBox & fb = c1 ? r.a : (c2 ? r.b : r.h);
  if (c3) { m2.h.fr = fd; }
  Leaf mv = std::move(dead);
  return fb.fr() + mv.v;
}
") "moved-from"

-- =========================================================================
-- [R119-P0, P1, P2] Reference-to-pointer field/elem, compound arith, fuel widening
-- =========================================================================

-- [R119-P0 (a)] `Leaf * & rp = box.p; std::move(dead); rp->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
u32 bad(void) {
  Leaf dead(10u);
  PtrBox box;
  box.p = &dead;
  Leaf * & rp = box.p;
  Leaf mv = std::move(dead);
  return rp->v + mv.v;
}
") "moved-from"

-- [R119-P0 (b)] `Leaf * & rp = box.p; std::move(*rp); std::move(*rp)` double-move REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
u32 bad(void) {
  Leaf dead(10u);
  PtrBox box;
  box.p = &dead;
  Leaf * & rp = box.p;
  Leaf m1 = std::move(*rp);
  Leaf m2 = std::move(*rp);
  return m1.v + m2.v;
}
") "moved-from"

-- [R119-P0 (c)] `Leaf * & rp = arr[0]; std::move(dead); rp->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
u32 bad(void) {
  Leaf dead(10u);
  Leaf * arr[2];
  arr[0] = &dead;
  Leaf * & rp = arr[0];
  Leaf mv = std::move(dead);
  return rp->v + mv.v;
}
") "moved-from"

-- [R119-P0 (d)] `PtrArrWrap & wr = w; Leaf * & rp = wr.arr[0]; std::move(dead); rp->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrArrWrap { Leaf * arr[2]; };
u32 bad(void) {
  Leaf dead(10u);
  PtrArrWrap w;
  w.arr[0] = &dead;
  PtrArrWrap & wr = w;
  Leaf * & rp = wr.arr[0];
  Leaf mv = std::move(dead);
  return rp->v + mv.v;
}
") "moved-from"

-- [R119-P0 (e)] `PtrBox arr[2]; PtrBox & br = arr[1]; Leaf * & rp = br.p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
u32 bad(void) {
  Leaf dead(10u);
  PtrBox arr[2];
  arr[1].p = &dead;
  PtrBox & br = arr[1];
  Leaf * & rp = br.p;
  Leaf mv = std::move(dead);
  return rp->v + mv.v;
}
") "moved-from"

-- [R119-P1 (a)] `Leaf * & rp = box.p; ++rp; std::move(arr[1]); box.p->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf() : v(0u) {}
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
u32 bad(void) {
  Leaf arr[2];
  PtrBox box;
  box.p = &arr[0];
  Leaf * & rp = box.p;
  ++rp;
  Leaf mv = std::move(arr[1]);
  return box.p->v + mv.v;
}
") "moved-from"

-- [R119-P1 (b)] `Leaf * & rp = ptrs[0]; ++rp; std::move(arr[1]); ptrs[0]->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf() : v(0u) {}
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
u32 bad(void) {
  Leaf arr[2];
  Leaf * ptrs[2];
  ptrs[0] = &arr[0];
  Leaf * & rp = ptrs[0];
  ++rp;
  Leaf mv = std::move(arr[1]);
  return ptrs[0]->v + mv.v;
}
") "moved-from"

-- [R119-P1 (c)] `Leaf * & rp = box.p; ++rp; std::move(arr[1]); rp->v` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf() : v(0u) {}
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct PtrBox { Leaf * p; };
u32 bad(void) {
  Leaf arr[2];
  PtrBox box;
  box.p = &arr[0];
  Leaf * & rp = box.p;
  ++rp;
  Leaf mv = std::move(arr[1]);
  return rp->v + mv.v;
}
") "moved-from"

-- [R119-P1 (d)] Direct `checkMoveBody` test for `.assign (.var "rp") (some .add) 1` (`rp += 1`)
private def r119CompoundRefCheck : Except String Unit :=
  let leafTy := QualType.plain (.structTag ["Leaf"] false)
  let ptrLeafTy := QualType.plain (.ptr leafTy)
  let refPtrLeafTy := QualType.plain (.ref ptrLeafTy)
  let boxTy := QualType.plain (.structTag ["PtrBox"] false)
  let sym : SymbolTable := {
    classes := ({} : Std.HashMap String ClassInfo)
      |>.insert "Leaf" {
        canonName := "Leaf", isMoveOnly := true, hasMoveCtor := true, hasUserDtor := true
        fields := [{ name := "v", ty := QualType.plain .u32 }]
      }
      |>.insert "PtrBox" {
        canonName := "PtrBox"
        fields := [{ name := "p", ty := ptrLeafTy }]
      }
  }
  let body : List CppStmt := [
    .decl (QualType.plain (.array leafTy (some 2))) "arr" .zeroInit,
    .decl boxTy "box" .zeroInit,
    .assign (.dot (.var "box") "p") none
      (.unary .addrOf (.index (.var "arr") (.intLit 0 .ll true))),
    .decl refPtrLeafTy "rp" (.expr (.field (.var "box") "p")),
    .assign (.var "rp") (some .add) (.intLit 1 .ll true),
    .decl leafTy "mv" (.expr (.stdMove (.index (.var "arr") (.intLit 1 .ll true)))),
    .retStmt [.binary .add (.arrow (.field (.var "box") "p") "v") (.field (.var "mv") "v")]
  ]
  checkMoveBody sym [] body none (QualType.plain .u32)

#guard errHas r119CompoundRefCheck "moved-from"

-- [R119-P2] `expandConflictKeyWithWidened` sets `widened = true` on fuel exhaustion
private def r119FuelChainAm : MoveAliasMap := {
  refAliases := ({} : Std.HashMap String (List MoveConflictKey))
    |>.insert "r0" [.wholeVar "r1"]
    |>.insert "r1" [.wholeVar "r2"]
    |>.insert "r2" [.wholeVar "r3"]
}

#guard (expandConflictKeyWithWidened r119FuelChainAm (.wholeVar "r0") (fuel := 2)).2 == true
#guard (expandConflictKeyWithWidened r119FuelChainAm (.wholeVar "r0") (fuel := 8)).2 == false

-- [R120-P2-1] >8-field chained-ref truncation sets `widened = true` & catches use-after-move
#guard errHas (compileCpp0ToC0 "
struct Leaf {
  u32 v;
  inline Leaf(u32 x) : v(x) {}
  Leaf(const Leaf &) = delete;
  inline Leaf(Leaf && o) : v(o.v) { o.v = 0u; }
  inline ~Leaf() {}
};
struct S9 { Leaf * p; };
struct S8 { S9 f8; }; struct S7 { S8 f7; }; struct S6 { S7 f6; };
struct S5 { S6 f5; }; struct S4 { S5 f4; }; struct S3 { S4 f3; };
struct S2 { S3 f2; }; struct S1 { S2 f1; };
struct Outer { S1 sub; };

u32 bypass_r120_p2(void) {
  Leaf dead(10u);
  Outer w;
  w.sub.f1.f2.f3.f4.f5.f6.f7.f8.p = &dead;
  S1 & r = w.sub;
  S8 & r8 = r.f1.f2.f3.f4.f5.f6.f7;
  Leaf * & rp = r8.f8.p;
  Leaf mv = std::move(dead);
  return rp->v + mv.v;
}
") "moved-from"

private def r120ArrTruncAm : MoveAliasMap := {
  refAliases := ({} : Std.HashMap String (List MoveConflictKey))
    |>.insert "elemRef" [.derefElem "arr" (some 0) ["f1", "f2", "f3", "f4", "f5", "f6"]]
}

#guard
  let (ks, widened) := expandConflictKeyWithWidened r120ArrTruncAm
    (.derefElem "elemRef.f7.f8.p" (some 0) ["v"])
  widened == true && ks.contains (.wholeVar "arr")

end NegativeGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r109_soundness_wf_std3 : ∀ f ∈ r109_cpp_mod_fns, f.Wf :=
  r109_cpp_mod_fns_wf

#assert_std3 r109_soundness_wf_std3

end LeanQbeTest.T.SoundnessR109Cpp0Test
