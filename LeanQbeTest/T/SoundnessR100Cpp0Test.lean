/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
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
meta import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R100 C++0 Soundness Regression & Adversarial Suite (`SoundnessR100Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
`C0Heap` zero-leak / zero-double-free verification, IR parameter ABI guards, fail-closed semantic
`errHas` negative guards, `pruneBodyDtors` unit checks, and `#assert_std3` axiom audit closing
100% of Audit R100's 11 C++0 P0 findings (`P0-11` through `P0-21`):
- `[P0-11]`: By-value RAII parameter, return-value copy, & materialized call-return temporary
  `#ctor`/`#dtor` edges in `ConstRefAlias`.
- `[P0-12]`: Block-scoped `localTys` in `ConstRefAlias` (`autoDecl`, `structBindDecl`,
  `cpp0::destroy` immune to sibling-block shadowing).
- `[P0-13]`: `__cpp_placement_move` escape summaries in `StackAllocPrepSummary`
  (`InplaceVector<MoveOnly, N>` push/move escape rejection + safe same-scope parity).
- `[P0-14]`: Visited-set transitive BFS in `checkDeepStoreIntoCallArg` & `StackAllocPrepSummary`
  (`>= 3`-hop deep stores & `[&]` `function_ref`).
- `[P0-15]`: `updateTargetPtrs` `anyDerefStackStore` update for known `addrTakenLocals` +
  complete implicit `addrTakenLocals` (`.methodCall` `this`, ref args, array decay, `spanMake`).
- `[P0-16]`: `sp[0].p = x` / `sp.at(0).p = x` / `rows[0].arr[0] = x` / `grid[0][0] = x` summaries
  & single-fn escape checks (plus `P2-17` shallow `out->arr[0] = x` precision control).
- `[P0-17]`: `__ctor` / `.ctorCall` / `ctorArgsStackDepth` ref-param & summary handling.
- `[P0-18]`: Non-top-level call expressions & ref-passed args in `MoveSemAlias` / `MoveSemCheck`.
- `[P0-19]`: `breakAliases` / `contAliases` across `while`/`for`/`do-while`/`switch`.
- `[P0-20]`: Subobject (`box.m`, `p->m`, `arr[0]`), `*pb.p`, `**ppp = &b`, and `q = q + 1 - 1`
  use-after-move detection + safe sibling/revival parity.
- `[P0-21]`: `.callStmt` `.decl` RAII targets in `pruneDtorStmt` & `finalizeAliveMarkers`
  (end-to-end `C0_RET2`/`(UniquePtr<u32> u, u32 tag) = ...` zero-leak/zero-DF + unit guards).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR100Cpp0Test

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
    throwError "SoundnessR100Cpp0Test leaked arch imports: {arch.toList}"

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

/-! ## 1. Positive Runtime Parity Module (`P0-11`, `P0-12`, `P0-13`, `P0-14`, `P0-16`, `P0-17`,
`P0-20`, `P0-21`) -/

cpp0_decl! (wf := true, prune_inline := true) r100_cpp_mod "
// =========================================================================
// [P0-11] By-value RAII parameter, return-value copy & return-temp `#dtor`
// =========================================================================
struct EvilR100 {
  u64 raw;
  inline EvilR100(u64 r) : raw(r) {}
  inline EvilR100(const EvilR100 & o) : raw(o.raw) {}
  inline ~EvilR100() {
    if (raw != 0ULL) {
      *reinterpret_cast<u32 *>(raw) = 99u;
    }
  }
};

struct WrapEvilR100 {
  EvilR100 e;
  inline WrapEvilR100(u64 r) : e(r) {}
  WrapEvilR100(const WrapEvilR100 &) = delete;
  WrapEvilR100 & operator=(const WrapEvilR100 &) = delete;
  inline WrapEvilR100(WrapEvilR100 && o) : e(o.e.raw) { o.e.raw = 0ULL; }
};

struct EvilFactoryR100 {
  u32 tag;
  inline EvilFactoryR100(u32 t) : tag(t) {}
  inline EvilR100 dup(const EvilR100 & ev) const { return ev; }
};

struct DummyR100 {
  u32 x;
  inline DummyR100() : x(0u) {}
  inline ~DummyR100() {}
};

void drop_evil_r100(EvilR100 e) {}
void drop_wrap_r100(WrapEvilR100 w) {}
EvilR100 dup_evil_r100(const EvilR100 & ev) { return ev; }

u32 p11_probe_byval(const EvilR100 & ev, const u32 & probe) {
  u32 a = probe;
  drop_evil_r100(ev);
  return a * 100u + probe; // MUST be 799 (NOT stale 707!)
}

u32 p11_probe_ret_tmp(const EvilR100 & ev, const u32 & probe) {
  u32 a = probe;
  dup_evil_r100(ev);
  return a * 100u + probe; // MUST be 799!
}

u32 p11_probe_ctor_tmp(u64 raw, const u32 & probe) {
  u32 a = probe;
  EvilR100(raw);
  return a * 100u + probe; // MUST be 799!
}

u32 p11_probe_meth_ret_tmp(const EvilFactoryR100 & fac, const EvilR100 & ev, const u32 & probe) {
  u32 a = probe;
  fac.dup(ev);
  return a * 100u + probe; // MUST be 799!
}

u32 p11_probe_byval_subobj(u64 raw, const u32 & probe) {
  u32 a = probe;
  WrapEvilR100 w(raw);
  drop_wrap_r100(std::move(w));
  return a * 100u + probe; // MUST be 799!
}

// Precision control: pure read of `const u32 & probe` MUST stay `.valueReg` (`i32`)!
u32 p11_clean_control(u32 k, const u32 & probe) {
  return probe * 100u + probe + k - k; // 707
}

// =========================================================================
// [P0-12] Block-scoped `localTys` shadowing (`autoDecl`, `destroy`, `structBind`)
// =========================================================================
u32 p12_probe_auto_shadow(const EvilR100 * evp, const u32 & probe) {
  u32 a = probe;
  {
    const EvilR100 * gp = evp;
    auto g = *gp;
    (void)g;
  }
  {
    u32 * gp = nullptr;
    (void)gp;
  }
  return a * 100u + probe; // MUST be 799!
}

u32 p12_probe_destroy_shadow(EvilR100 * evp, const u32 & probe) {
  u32 a = probe;
  {
    EvilR100 * gp = evp;
    cpp0::destroy(gp);
  }
  {
    DummyR100 * gp = nullptr;
    (void)gp;
  }
  return a * 100u + probe; // MUST be 799!
}

static C0_RET2(const EvilR100 *, u32) mk_evil_ptr_pair(const EvilR100 * evp) {
  return (evp, 3u);
}

u32 p12_probe_sbind_shadow(const EvilR100 * evp, const u32 & probe) {
  u32 a = probe;
  {
    auto [gp, t1] = mk_evil_ptr_pair(evp);
    auto g = *gp;
    (void)g;
    (void)t1;
  }
  {
    u32 * gp = nullptr;
    (void)gp;
  }
  return a * 100u + probe; // MUST be 799!
}

// =========================================================================
// [P0-13 / P0-14 / P0-16 / P0-17] Positive safe controls
// =========================================================================
struct MovePtrR100 {
  u32 * p;
  inline MovePtrR100() : p(nullptr) {}
  inline MovePtrR100(u32 * q) : p(q) {}
  MovePtrR100(const MovePtrR100 &) = delete;
  MovePtrR100 & operator=(const MovePtrR100 &) = delete;
  inline MovePtrR100(MovePtrR100 && o) : p(o.p) { o.p = nullptr; }
  inline MovePtrR100 & operator=(MovePtrR100 && o) {
    if (this != &o) { p = o.p; o.p = nullptr; }
    return *this;
  }
  inline ~MovePtrR100() {}
};

struct SlotBox2 {
  u32 ** dst;
};

static void store2_safe(SlotBox2 * bx, u32 * x) {
  *(bx->dst) = x;
}

struct RowArr2 {
  u32 * arr[2];
};

static void fill_row_safe(RowArr2 * out, u32 * x) {
  out->arr[0] = x;
}

struct SafeValCtor {
  u32 * p;
  u32 v;
  inline SafeValCtor(u32 x) : p(nullptr), v(x) {}
};

static SafeValCtor make_safe_val(void) {
  u32 local = 19u;
  return SafeValCtor(local);
}

// =========================================================================
// [P0-20] Safe sibling/revival & pointer-arith read controls
// =========================================================================
struct SafeHolderR100 {
  UniquePtr<u32> m;
  u32 tag;
  inline SafeHolderR100() : m(), tag(0u) {}
  inline SafeHolderR100(void * h, u32 v, u32 t) : m(MakeUnique<u32>(h, v)), tag(t) {}
};

// =========================================================================
// [P0-21] Conditional move + shadowing RAII lifetime parity (0 leak / 0 DF)
// =========================================================================
static u32 consume_uptr_r100(UniquePtr<u32> p) {
  return *p;
}

extern \"C\" u32 test_r100_p21_callstmt_cond_move(void * heap, u32 cond_u) {
  bool cond = (cond_u != 0u);
  u32 acc = 0u;
  {
    UniquePtr<u32> u = MakeUnique<u32>(heap, 37u);
    acc += 47u; // 47
    if (cond) {
      acc += consume_uptr_r100(std::move(u)); // +37 = 84
    } else {
      acc += *u + 1u; // +38 = 85 (u MUST still be destroyed on scope exit -> 0 leak!)
    }
  }
  // Shadowing outer RAII local with inner conditionally moved RAII local
  {
    UniquePtr<u32> u = MakeUnique<u32>(heap, 5u);
    {
      UniquePtr<u32> u = MakeUnique<u32>(heap, 11u);
      u32 t2 = 21u;
      if (cond) {
        acc += consume_uptr_r100(std::move(u)) + t2; // +32
      } else {
        acc += *u + t2; // +32
      }
    }
    acc += *u; // +5 (outer u MUST remain live & be freed!)
  }
  // cond=1: 84 + 32 + 5 = 121; cond=0: 85 + 32 + 5 = 122
  return acc;
}

extern \"C\" u32 test_r100_p11_p12_alias(void) {
  u32 cell = 7u;
  u64 raw = reinterpret_cast<u64>(&cell);
  EvilR100 ev(raw);
  u32 r1 = p11_probe_byval(ev, cell); // 799

  cell = 7u;
  u32 r2 = p11_probe_ret_tmp(ev, cell); // 799

  cell = 7u;
  u32 r3 = p11_probe_ctor_tmp(raw, cell); // 799

  cell = 7u;
  EvilFactoryR100 fac(1u);
  u32 r4 = p11_probe_meth_ret_tmp(fac, ev, cell); // 799

  cell = 7u;
  u32 r5 = p11_probe_byval_subobj(raw, cell); // 799

  cell = 7u;
  u32 r6 = p11_clean_control(1u, cell); // 707

  cell = 7u;
  u32 r7 = p12_probe_auto_shadow(&ev, cell); // 799

  cell = 7u;
  EvilR100 ev_d(raw);
  u32 r8 = p12_probe_destroy_shadow(&ev_d, cell); // 799
  ev_d.raw = 0ULL; // already destroyed via cpp0::destroy

  cell = 7u;
  u32 r9 = p12_probe_sbind_shadow(&ev, cell); // 799

  // Avoid extra dtor writes on outer stack unwind
  ev.raw = 0ULL;

  // 8 * 799 + 707 = 7099
  return r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9;
}

extern \"C\" u32 test_r100_safe_controls(void * heap) {
  u32 acc = 0u;
  // [P0-13] Same-scope local InplaceVector<MovePtrR100, 4> push & move-ctor
  {
    u32 x1 = 11u;
    u32 x2 = 13u;
    InplaceVector<MovePtrR100, 4> iv;
    MovePtrR100 m1(&x1);
    MovePtrR100 m2(&x2);
    if (!iv.TryPushBack(std::move(m1))) { return 9001u; }
    if (!iv.TryPushBack(std::move(m2))) { return 9002u; }
    InplaceVector<MovePtrR100, 4> iv2 = std::move(iv);
    acc += *(iv2[0].p) + *(iv2[1].p); // +24
  }
  // [P0-14] Same-scope 2-hop store into local slot
  {
    u32 local = 17u;
    u32 * slot = nullptr;
    SlotBox2 bx;
    bx.dst = &slot;
    store2_safe(&bx, &local);
    acc += *slot; // +17
  }
  // [P0-16 / P2-17] Shallow out->arr[0] = x on same-scope local RowArr2
  {
    u32 local = 23u;
    RowArr2 row = {0};
    fill_row_safe(&row, &local);
    acc += *(row.arr[0]); // +23
  }
  // [P0-17] Safe value constructor returning struct
  {
    SafeValCtor sv = make_safe_val();
    acc += sv.v; // +19
  }
  // [P0-20] Safe sibling read, field revival, array sibling read, and ptr-arith safe read
  {
    SafeHolderR100 box(heap, 31u, 7u);
    UniquePtr<u32> stolen = std::move(box.m);
    u32 t = box.tag; // sibling tag remains live!
    box.m = MakeUnique<u32>(heap, 29u); // revive box.m!
    acc += *stolen + t + *(box.m); // +67

    UniquePtr<u32> arr[2];
    arr[0] = MakeUnique<u32>(heap, 41u);
    arr[1] = MakeUnique<u32>(heap, 43u);
    UniquePtr<u32> s0 = std::move(arr[0]);
    acc += *s0 + *(arr[1]); // sibling arr[1] remains live! +84
    arr[0] = MakeUnique<u32>(heap, 3u);
    acc += *(arr[0]); // revived arr[0]! +3

    UniquePtr<u32> a = MakeUnique<u32>(heap, 5u);
    UniquePtr<u32> * q = &a;
    q = q + 1;
    q = q - 1;
    acc += *(*q) + *a; // safe non-moving read! +10
  }
  // 24 + 17 + 23 + 19 + 67 + 84 + 3 + 10 = 247
  return acc;
}

// Stackalloc-free entry exercising P0-11, P0-12 & P0-21 on FastInterp.RB64 & FlatInterp!
extern \"C\" u32 test_r100_fast_parity(void * heap, u64 buf) {
  u32 * cell = reinterpret_cast<u32 *>(buf);
  *cell = 7u;
  EvilR100 * ev = reinterpret_cast<EvilR100 *>(buf + 16ULL);
  ev->raw = buf;
  u32 r1 = p11_probe_byval(*ev, *cell); // 799

  *cell = 7u;
  u32 r2 = p11_probe_ret_tmp(*ev, *cell); // 799

  *cell = 7u;
  u32 r3 = p12_probe_auto_shadow(ev, *cell); // 799

  *cell = 7u;
  u32 r4 = p11_clean_control(1u, *cell); // 707

  u32 r5 = test_r100_p21_callstmt_cond_move(heap, 0u); // 122
  u32 r6 = test_r100_p21_callstmt_cond_move(heap, 1u); // 121

  // 799 + 799 + 799 + 707 + 122 + 121 = 3347
  return r1 + r2 + r3 + r4 + r5 + r6;
}
"

-- IR ABI checks: every P0-11 / P0-12 exploit forces `.memPtr` (`i64`), while
-- `p11_clean_control` keeps `.valueReg` (`i32`)!
#guard fnLastParamIsI64 r100_cpp_mod_fns "p11_probe_byval" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p11_probe_ret_tmp" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p11_probe_ctor_tmp" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p11_probe_meth_ret_tmp" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p11_probe_byval_subobj" == true
#guard fnLastParamIsI32 r100_cpp_mod_fns "p11_clean_control" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p12_probe_auto_shadow" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p12_probe_destroy_shadow" == true
#guard fnLastParamIsI64 r100_cpp_mod_fns "p12_probe_sbind_shadow" == true

private def r100FullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r100_cpp_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r100FullMod.checkAcyclic == true
#guard (PrintC.ppTModule r100FullMod).isOk
#guard (PrintC.ppTHeader r100FullMod).isOk
#guard (PrintCpp.ppTModule r100FullMod).isOk

/-! ## 2. 4-Way Differential Execution (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan+UBSan) -/

-- 2.1 `FlatInterp` parity + `C0Heap` 0-leak / 0-double-free checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)
  let ((h, ()), mh0) ← runFlatOn r100FullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r100 c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((rAlias, ()), m1) ← runFlatOn r100FullMod "test_r100_p11_p12_alias" [] [i32] () mh0
  assertEqIO rAlias 7099#32 "FlatInterp P0-11/P0-12 alias"

  let ((rSafe, ()), m2) ← runFlatOn r100FullMod "test_r100_safe_controls" [i64] [i32] (h, ()) m1
  assertEqIO rSafe 247#32 "FlatInterp safe_controls"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "safe_controls live_allocs == 0"

  let ((r21F, ()), m3) ← runFlatOn r100FullMod "test_r100_p21_callstmt_cond_move"
    [i64, i32] [i32] (h, 0#32, ()) m2
  assertEqIO r21F 122#32 "FlatInterp P0-21 cond=0"
  assertEqIO (loadVal m3 i64 (h + 56#64)) (some 0#64) "P0-21 cond=0 live_allocs == 0"

  let ((r21T, ()), m4) ← runFlatOn r100FullMod "test_r100_p21_callstmt_cond_move"
    [i64, i32] [i32] (h, 1#32, ()) m3
  assertEqIO r21T 121#32 "FlatInterp P0-21 cond=1"
  assertEqIO (loadVal m4 i64 (h + 56#64)) (some 0#64) "P0-21 cond=1 live_allocs == 0"

  let ((rFast, ()), m5) ← runFlatOn r100FullMod "test_r100_fast_parity"
    [i64, i64] [i32] (h, sc, ()) m4
  assertEqIO rFast 3347#32 "FlatInterp fast_parity"
  assertEqIO (loadVal m5 i64 (h + 56#64)) (some 0#64) "r100 live_allocs == 0"
  assertEqIO (loadVal m5 i64 (h + 64#64)) (some 0#64) "r100 live_bytes == 0"
  assertEqIO (loadVal m5 i32 (h + 76#64)) free0 "r100 free_pages restored"

-- 2.2 Unfused & Fused `FastInterp.RB64` parity on stackalloc-free entry points
private def filterNoStackAllocMod (m : LeanQbe.T.Module) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && f.checkCallsOk sigs m.exits then acc ++ [f] else acc) []
  { m with fns := kept }

private def runR100FastSuite (fused : Bool) : IO Unit := do
  let sub := filterNoStackAllocMod r100FullMod
  let keptNames := sub.fns.map (·.name)
  if !keptNames.contains "test_r100_fast_parity" then
    throw (IO.userError s!"RB64(fused={fused}): test_r100_fast_parity unexpectedly uses stackalloc")
  let prog ← match FastInterp.RB64.compileModuleOpt sub fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"RB64 {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"RB64 {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"RB64 {fn}: trap")
  let poolCap : Nat := 65536
  let sc : UInt64 := poolCap.toUInt64
  let m0 := zeroMemRegion 0#64 (poolCap + 2048)
  let (h, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (r21F, m2) ← run1 "test_r100_p21_callstmt_cond_move" [h, 0] m1
  assertEqIO r21F.toUInt32 122 s!"RB64(fused={fused}) P0-21 cond=0"
  let (r21T, m3) ← run1 "test_r100_p21_callstmt_cond_move" [h, 1] m2
  assertEqIO r21T.toUInt32 121 s!"RB64(fused={fused}) P0-21 cond=1"
  let (rFast, m4) ← run1 "test_r100_fast_parity" [h, sc] m3
  assertEqIO rFast.toUInt32 3347 s!"RB64(fused={fused}) fast_parity"
  assertEqIO (loadVal m4 i64 (BitVec.ofNat 64 h.toNat + 56#64)) (some 0#64)
    s!"RB64(fused={fused}) live_allocs == 0"

#eval runR100FastSuite false
#eval runR100FastSuite true

-- 2.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r100AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r100_cpp.h\"\n\n" ++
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
  "    ASSERT(test_r100_p11_p12_alias() == 7099u);\n" ++
  "    ASSERT(test_r100_safe_controls(h) == 247u);\n" ++
  "    ASSERT(test_r100_p21_callstmt_cond_move(h, 0u) == 122u);\n" ++
  "    ASSERT(test_r100_p21_callstmt_cond_move(h, 1u) == 121u);\n" ++
  "    ASSERT(test_r100_fast_parity(h, sc) == 3347u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R100_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cppC ← match PrintC.ppTModule r100FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let cppH ← match PrintC.ppTHeader r100FullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r100_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r100_cpp.h") cppH
    IO.FS.writeFile (dir / "r100_cpp.c") cppC
    IO.FS.writeFile (dir / "driver.c") r100AsanDriver
    let bin := dir / "r100_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r100_cpp.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R100_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeFile (dir / "r100_cpp.h") catch _ => pure ()
    try IO.FS.removeFile (dir / "r100_cpp.c") catch _ => pure ()
    try IO.FS.removeFile (dir / "driver.c") catch _ => pure ()
    try IO.FS.removeFile (dir / "r100_asan") catch _ => pure ()
    try IO.FS.removeDir dir catch _ => pure ()

/-! ## 3. Fail-Closed Negative & Unit Guards (`P0-13` through `P0-21`) -/

section NegativeAndUnitGuards

-- =========================================================================
-- [P0-13] `__cpp_placement_move` / `InplaceVector<MoveOnly, N>` escape guards
-- =========================================================================

-- [P0-13 (1)] `out.TryPushBack(std::move(mp))` storing `&local` into caller `InplaceVector &`
#guard errHas (compileCpp0ToC0 "
struct MovePtr {
  u32 * p;
  inline MovePtr() : p(nullptr) {}
  inline MovePtr(u32 * q) : p(q) {}
  MovePtr(const MovePtr &) = delete;
  MovePtr & operator=(const MovePtr &) = delete;
  inline MovePtr(MovePtr && o) : p(o.p) { o.p = nullptr; }
  inline ~MovePtr() {}
};
void leak_ivec_param(InplaceVector<MovePtr, 4> & out) {
  u32 local = 42u;
  MovePtr mp(&local);
  out.TryPushBack(std::move(mp));
}
") "dangling"

-- [P0-13 (2)] Inner-scope `&local` pushed into outer-scope `InplaceVector<MovePtr, 4>` (UAS)
#guard errHas (compileCpp0ToC0 "
struct MovePtr {
  u32 * p;
  inline MovePtr() : p(nullptr) {}
  inline MovePtr(u32 * q) : p(q) {}
  MovePtr(const MovePtr &) = delete;
  MovePtr & operator=(const MovePtr &) = delete;
  inline MovePtr(MovePtr && o) : p(o.p) { o.p = nullptr; }
  inline ~MovePtr() {}
};
u32 leak_ivec_uas(void) {
  InplaceVector<MovePtr, 4> iv;
  {
    u32 local = 42u;
    MovePtr mp(&local);
    iv.TryPushBack(std::move(mp));
  }
  return *(iv[0].p);
}
") "use-after-scope"

-- [P0-13 (3)] Returning element pointer `iv[0].p` pushed via `TryPushBack(std::move(mp))`
#guard errHas (compileCpp0ToC0 "
struct MovePtr {
  u32 * p;
  inline MovePtr() : p(nullptr) {}
  inline MovePtr(u32 * q) : p(q) {}
  MovePtr(const MovePtr &) = delete;
  MovePtr & operator=(const MovePtr &) = delete;
  inline MovePtr(MovePtr && o) : p(o.p) { o.p = nullptr; }
  inline ~MovePtr() {}
};
u32 * leak_ivec_ret_elem(void) {
  u32 local = 42u;
  InplaceVector<MovePtr, 4> iv;
  MovePtr mp(&local);
  iv.TryPushBack(std::move(mp));
  return iv[0].p;
}
") "dangling"

-- [P0-13 (4)] Move-assigning local `InplaceVector<MovePtr, 4>` into caller `out`
#guard errHas (compileCpp0ToC0 "
struct MovePtr {
  u32 * p;
  inline MovePtr() : p(nullptr) {}
  inline MovePtr(u32 * q) : p(q) {}
  MovePtr(const MovePtr &) = delete;
  MovePtr & operator=(const MovePtr &) = delete;
  inline MovePtr(MovePtr && o) : p(o.p) { o.p = nullptr; }
  inline ~MovePtr() {}
};
void leak_ivec_move_param(InplaceVector<MovePtr, 4> & out) {
  u32 local = 42u;
  InplaceVector<MovePtr, 4> tmp;
  MovePtr mp(&local);
  tmp.TryPushBack(std::move(mp));
  out = std::move(tmp);
}
") "dangling"

-- =========================================================================
-- [P0-14] `>= 3`-hop deep store & `[&]` `function_ref` escape guards
-- =========================================================================

-- [P0-14 (1)] 3-hop chain `*(a->b->dst) = x` into `caller_out` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct B { S ** dst; };
struct A { B * b; };
void store3(A * a, S * x) { *(a->b->dst) = x; }
void leak_3hop(S ** caller_out) {
  S local = {0};
  B b = {0}; b.dst = caller_out;
  A a = {0}; a.b = &b;
  store3(&a, &local);
}
") "dangling"

-- [P0-14 (2)] 3-hop inner-scope use-after-scope REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct B { S ** dst; };
struct A { B * b; };
void store3(A * a, S * x) { *(a->b->dst) = x; }
S * leak_3hop_uas(void) {
  S * slot = nullptr;
  B b = {0}; b.dst = &slot;
  A a = {0}; a.b = &b;
  {
    S local = {0};
    store3(&a, &local);
  }
  return slot;
}
") "use-after-scope"

-- [P0-14 (3)] 3-hop store via function pointer REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct B { S ** dst; };
struct A { B * b; };
void store3(A * a, S * x) { *(a->b->dst) = x; }
void leak_3hop_fp(S ** caller_out) {
  S local = {0};
  B b = {0}; b.dst = caller_out;
  A a = {0}; a.b = &b;
  void (*fp)(A *, S *) = store3;
  fp(&a, &local);
}
") "dangling"

-- [P0-14 (4)] 3-hop store via `extern "C"` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct B { S ** dst; };
struct A { B * b; };
extern \"C\" void ext_store3(A * a, S * x);
void leak_3hop_ext(S ** caller_out) {
  S local = {0};
  B b = {0}; b.dst = caller_out;
  A a = {0}; a.b = &b;
  ext_store3(&a, &local);
}
") "dangling"

-- [P0-14 (5)] `[&]` capturing lambda via `cpp0::function_ref` 3-hop escape REJECTED
#guard errHas (compileCpp0ToC0 "
void leak_fnref_3hop(u32 ** caller_out) {
  auto lam = [&](u32 * p) { *caller_out = p; };
  cpp0::function_ref<void(u32 *)> cb = lam;
  u32 local = 42u;
  cb(&local);
}
") "dangling"

-- [P0-14 (6)] Interprocedural wrapper around 3-hop `store3` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct B { S ** dst; };
struct A { B * b; };
void store3(A * a, S * x) { *(a->b->dst) = x; }
void wrap3(A * a, S * x) { store3(a, x); }
void leak_wrap3(S ** caller_out) {
  S local = {0};
  B b = {0}; b.dst = caller_out;
  A a = {0}; a.b = &b;
  wrap3(&a, &local);
}
") "dangling"

-- [P0-14 (7)] 4-hop chain `*(a->b->c->dst) = x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct C { S ** dst; };
struct B { C * c; };
struct A { B * b; };
void store4(A * a, S * x) { *(a->b->c->dst) = x; }
void leak_4hop(S ** caller_out) {
  S local = {0};
  C c = {0}; c.dst = caller_out;
  B b = {0}; b.c = &c;
  A a = {0}; a.b = &b;
  store4(&a, &local);
}
") "dangling"

-- =========================================================================
-- [P0-15] `updateTargetPtrs` `anyDerefStackStore` + implicit `addrTakenLocals`
-- =========================================================================

-- [P0-15 (1)] `bp->p = &local; return id_box(&b)->p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box * id_box(Box * b) { return b; }
u32 * leak_bp_store(void) {
  u32 local = 42u;
  Box b = {0};
  Box * bp = &b;
  bp->p = &local;
  return id_box(&b)->p;
}
") "dangling"

-- [P0-15 (2)] `b.p = &local; return b.self()->p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct SelfBox {
  u32 * p;
  inline SelfBox * self(void) { return this; }
};
u32 * leak_self(void) {
  u32 local = 42u;
  SelfBox b = {0};
  b.p = &local;
  return b.self()->p;
}
") "dangling"

-- [P0-15 (3)] Interprocedural `sneak_self(u32 * x)` via `b.self()->p` REJECTED
#guard errHas (compileCpp0ToC0 "
struct SelfBox {
  u32 * p;
  inline SelfBox * self(void) { return this; }
};
u32 * sneak_self(u32 * x) {
  SelfBox b = {0};
  b.p = x;
  return b.self()->p;
}
u32 * leak_interproc_self(void) {
  u32 local = 42u;
  return sneak_self(&local);
}
") "dangling"

-- [P0-15 (4)] Array decay `id_box(arr)->p` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box * id_box(Box * b) { return b; }
u32 * leak_arr_decay(void) {
  u32 local = 42u;
  Box arr[2] = {0};
  arr[0].p = &local;
  return id_box(arr)->p;
}
") "dangling"

-- [P0-15 (5)] Reference parameter `id_box_ref(b).p` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
Box & id_box_ref(Box & b) { return b; }
u32 * leak_ref_id(void) {
  u32 local = 42u;
  Box b = {0};
  b.p = &local;
  return id_box_ref(b).p;
}
") "dangling"

-- =========================================================================
-- [P0-16] `sp[0].p = x` / `sp.at(0).p = x` / `rows[0].arr[0] = x` / `grid[0][0] = x`
-- =========================================================================

-- [P0-16 (1)] Interprocedural `sp[0].p = x; return sp[0].p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
u32 * sneak_span_field(u32 * x) {
  Box arr[2] = {0};
  span<Box> sp(arr, 2ULL);
  sp[0].p = x;
  return sp[0].p;
}
u32 * leak_span_field(void) {
  u32 local = 42u;
  return sneak_span_field(&local);
}
") "dangling"

-- [P0-16 (2)] Interprocedural `sp.at(0ULL).p = x; return sp.at(0ULL).p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
u32 * sneak_span_at_field(u32 * x) {
  Box arr[2] = {0};
  span<Box> sp(arr, 2ULL);
  sp.at(0ULL).p = x;
  return sp.at(0ULL).p;
}
u32 * leak_span_at_field(void) {
  u32 local = 42u;
  return sneak_span_at_field(&local);
}
") "dangling"

-- [P0-16 (3)] Interprocedural nested inline array `rows[0].arr[0] = x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Row { u32 * arr[2]; };
u32 * sneak_nested_arr(u32 * x) {
  Row rows[2] = {0};
  rows[0].arr[0] = x;
  return rows[0].arr[0];
}
u32 * leak_nested_arr(void) {
  u32 local = 42u;
  return sneak_nested_arr(&local);
}
") "dangling"

-- [P0-16 (4)] Interprocedural 2D array `grid[0][0] = x` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * sneak_2d_grid(u32 * x) {
  u32 * grid[2][2];
  grid[0][0] = x;
  return grid[0][0];
}
u32 * leak_2d_grid(void) {
  u32 local = 42u;
  return sneak_2d_grid(&local);
}
") "dangling"

-- [P0-16 (5)] Single-function `sp[0].p = &local; return sp[0].p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Box { u32 * p; };
u32 * leak_local_span_field(void) {
  u32 local = 42u;
  Box arr[2] = {0};
  span<Box> sp(arr, 2ULL);
  sp[0].p = &local;
  return sp[0].p;
}
") "dangling"

-- [P0-16 (6)] Single-function `rows[0].arr[0] = &local; return rows[0].arr[0];` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Row { u32 * arr[2]; };
u32 * leak_local_nested_arr(void) {
  u32 local = 42u;
  Row rows[2] = {0};
  rows[0].arr[0] = &local;
  return rows[0].arr[0];
}
") "dangling"

-- =========================================================================
-- [P0-17] `__ctor` / `.ctorCall` reference parameter escape guards
-- =========================================================================

-- [P0-17 (1)] Temporary `return Hold(local);` capturing `u32 & r` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Hold {
  u32 * p;
  inline Hold(u32 & r) : p(&r) {}
};
Hold leak_ctor_ref_temp(void) {
  u32 local = 42u;
  return Hold(local);
}
") "dangling"

-- [P0-17 (2)] Local declaration `Hold h(local); return h.p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Hold {
  u32 * p;
  inline Hold(u32 & r) : p(&r) {}
};
u32 * leak_ctor_ref_decl(void) {
  u32 local = 42u;
  Hold h(local);
  return h.p;
}
") "dangling"

-- [P0-17 (3)] `.memOnly` constructor `MemHold h(local); return h.p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct MemHold {
  u64 pad[2];
  u32 * p;
  inline MemHold(u32 & r) : p(&r) { pad[0] = 0ULL; pad[1] = 0ULL; }
};
u32 * leak_ctor_ref_memonly(void) {
  u32 local = 42u;
  MemHold h(local);
  return h.p;
}
") "dangling"

-- [P0-17 (4)] Out-param store `*out = Hold(local);` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Hold {
  u32 * p;
  inline Hold(u32 & r) : p(&r) {}
};
void leak_ctor_ref_out(Hold * out) {
  u32 local = 42u;
  *out = Hold(local);
}
") "dangling"

-- =========================================================================
-- [P0-18] Non-top-level call & ref-arg rebinds in `MoveSemCheck`
-- =========================================================================

-- [P0-18 (1)] Call inside `.decl` initializer `u32 d = rebind_val(&p, &b);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 rebind_val(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; return 1u; }
u32 bad_decl_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  u32 d = rebind_val(&p, &b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y + d - d;
}
") "moved-from"

-- [P0-18 (2)] Call inside `.autoDecl` `auto d = rebind_val(&p, &b);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 rebind_val(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; return 1u; }
u32 bad_auto_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  auto d = rebind_val(&p, &b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y + d - d;
}
") "moved-from"

-- [P0-18 (3)] Call inside cast `(void)rebind_val(&p, &b);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 rebind_val(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; return 1u; }
u32 bad_cast_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  (void)rebind_val(&p, &b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- [P0-18 (4)] Call inside `if` condition `if (rebind_val(&p, &b) != 0u)` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 rebind_val(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; return 1u; }
u32 bad_cond_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  if (rebind_val(&p, &b) != 0u) {
    UniquePtr<u32> y = std::move(*p);
    return *b + *y;
  }
  return 0u;
}
") "moved-from"

-- [P0-18 (5)] Call inside `.assign` RHS `d = rebind_val(&p, &b);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 rebind_val(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; return 1u; }
u32 bad_assign_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  u32 d = 0u;
  d = rebind_val(&p, &b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y + d - d;
}
") "moved-from"

-- [P0-18 (6)] Reference-passed arg `rebind_ref(&p, b);` REJECTED
#guard errHas (compileCpp0ToC0 "
void rebind_ref(UniquePtr<u32> ** pp, UniquePtr<u32> & q) { *pp = &q; }
u32 bad_rebind_ref(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  rebind_ref(&p, b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- [P0-18 (7)] Pointer returned from ref arg `get_ptr_from_ref(b)` REJECTED
#guard errHas (compileCpp0ToC0 "
UniquePtr<u32> * get_ptr_from_ref(UniquePtr<u32> & q) { return &q; }
u32 bad_get_ptr_ref(void * h) {
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = get_ptr_from_ref(b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- =========================================================================
-- [P0-19] `break` / `continue` alias preservation across loops & `switch`
-- =========================================================================

-- [P0-19 (1)] `while` loop `if (flag) { p = &b; break; }` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_while_break_alias(void * h, bool flag) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  while (flag) {
    if (flag) { p = &b; break; }
    break;
  }
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- [P0-19 (2)] `for` loop `continue` alias propagation to next iteration REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_for_cont_alias(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  for (u32 i = 0u; i < 2u; i++) {
    if (i == 0u) { p = &b; continue; }
    UniquePtr<u32> y = std::move(*p);
    return *b + *y;
  }
  return 0u;
}
") "moved-from"

-- [P0-19 (3)] `switch` arm `if (flag) { p = &b; break; }` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_switch_break_alias(void * h, u32 tag, bool flag) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  switch (tag) {
    case 1u:
      if (flag) { p = &b; break; }
      break;
    default:
      break;
  }
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- [P0-19 (4)] `do-while` loop `if (flag) { p = &b; break; }` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_dowhile_break_alias(void * h, bool flag) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  do {
    if (flag) { p = &b; break; }
    break;
  } while (false);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- =========================================================================
-- [P0-20] Subobject, struct-ptr, double-ptr & ptr-arith UAM guards
-- =========================================================================

-- [P0-20 (1)] Direct `std::move(box.m)` followed by `*(box.m)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct SafeHolder { UniquePtr<u32> m; u32 tag; };
u32 bad_field_uam(void * h) {
  SafeHolder box;
  box.m = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> s = std::move(box.m);
  return *s + *(box.m);
}
") "moved-from"

-- [P0-20 (2)] Pointer-to-struct `std::move(p->m)` followed by `*(box.m)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct SafeHolder { UniquePtr<u32> m; u32 tag; };
u32 bad_arrow_field_uam(void * h) {
  SafeHolder box;
  box.m = MakeUnique<u32>(h, 11u);
  SafeHolder * p = &box;
  UniquePtr<u32> s = std::move(p->m);
  return *s + *(box.m);
}
") "moved-from"

-- [P0-20 (3)] Local array element `std::move(arr[0])` followed by `*(arr[0])` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_arr_elem_uam(void * h) {
  UniquePtr<u32> arr[2];
  arr[0] = MakeUnique<u32>(h, 11u);
  arr[1] = MakeUnique<u32>(h, 22u);
  UniquePtr<u32> s = std::move(arr[0]);
  return *s + *(arr[0]);
}
") "moved-from"

-- [P0-20 (4)] Struct-field pointer `pb.p = &a; std::move(*pb.p);` followed by `*a` REJECTED
#guard errHas (compileCpp0ToC0 "
struct PtrBox { UniquePtr<u32> * p; };
u32 bad_struct_ptr_uam(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  PtrBox pb;
  pb.p = &a;
  UniquePtr<u32> s = std::move(*pb.p);
  return *s + *a;
}
") "moved-from"

-- [P0-20 (5)] Multi-level pointer rebind `**ppp = &b; std::move(*p);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_double_ptr_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 22u);
  UniquePtr<u32> * p = &a;
  UniquePtr<u32> ** pp = &p;
  UniquePtr<u32> *** ppp = &pp;
  **ppp = &b;
  UniquePtr<u32> s = std::move(*p);
  return *s + *b;
}
") "moved-from"

-- [P0-20 (6)] In-place ptr arithmetic `q = q + 1; q = q - 1; std::move(*q);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_arith_uam(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> * q = &a;
  q = q + 1;
  q = q - 1;
  UniquePtr<u32> s = std::move(*q);
  return *s + *a;
}
") "moved-from"

-- [P0-20 (7)] Separate copy ptr arithmetic `r = q + 1; s = r - 1; std::move(*s);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_arith_copy_uam(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> * q = &a;
  UniquePtr<u32> * r = q + 1;
  UniquePtr<u32> * s = r - 1;
  UniquePtr<u32> u = std::move(*s);
  return *u + *a;
}
") "moved-from"

-- [P0-20 (8)] Pointer `q++; q--; std::move(*q);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_incdec_uam(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> * q = &a;
  q++;
  q--;
  UniquePtr<u32> s = std::move(*q);
  return *s + *a;
}
") "moved-from"

-- [P0-20 (9)] Commuted pointer addition `q = 1 + q; q = q - 1; std::move(*q);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ptr_commuted_arith_uam(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 11u);
  UniquePtr<u32> * q = &a;
  q = 1 + q;
  q = q - 1;
  UniquePtr<u32> s = std::move(*q);
  return *s + *a;
}
") "moved-from"

-- =========================================================================
-- [P0-21] Direct `pruneBodyDtors` unit guards on `.callStmt [.decl ...]`
-- =========================================================================

private def r100PruneSym : SymbolTable :=
  let ci : ClassInfo := {
    canonName := "RaiiBox"
    rawName := "RaiiBox"
    kind := .regHandle 8
    hasUserDtor := true
    hasMoveCtor := true
    dtorMangledName := some "RaiiBox__dtor"
  }
  { classes := ({} : Std.HashMap String ClassInfo).insert "RaiiBox" ci }

private partial def stmtListHasAliveDecl (nm : String) : List CppStmt → Bool
  | [] => false
  | s :: rest =>
    let here := match s with
      | .decl _ vnm _ => vnm == s!"__cpp_alive_{nm}"
      | .block ss => stmtListHasAliveDecl nm ss
      | .ifStmt _ t e? =>
        stmtListHasAliveDecl nm [t] || (e?.map (fun e => stmtListHasAliveDecl nm [e]) |>.getD false)
      | .labelStmt _ inner => stmtListHasAliveDecl nm [inner]
      | _ => false
    here || stmtListHasAliveDecl nm rest

private partial def stmtListHasGuardedDtor (nm : String) : List CppStmt → Bool
  | [] => false
  | s :: rest =>
    let here := match s with
      | .ifStmt (.var condNm)
          (.block [.exprStmt (.methodCall (.var vnm) "RaiiBox__dtor" [])]) none =>
        condNm == s!"__cpp_alive_{nm}" && vnm == nm
      | .block ss => stmtListHasGuardedDtor nm ss
      | .ifStmt _ t e? =>
        stmtListHasGuardedDtor nm [t] ||
          (e?.map (fun e => stmtListHasGuardedDtor nm [e]) |>.getD false)
      | .labelStmt _ inner => stmtListHasGuardedDtor nm [inner]
      | _ => false
    here || stmtListHasGuardedDtor nm rest

-- [P0-21 (1)] Conditional move of `.callStmt [.decl boxTy "u"]` MUST emit BOTH
-- `bool __cpp_alive_u = true` AND `if (__cpp_alive_u) RaiiBox__dtor(u)` (never delete dtor!)
private def r100P21CondMoveOk : Bool :=
  let boxTy := QualType.plain (.structTag ["RaiiBox"] false)
  let body : List CppStmt := [
    .callStmt [.decl boxTy "u", .decl (QualType.plain CppType.u32) "tag"] ["mk_pair"] false [],
    .ifStmt (.var "cond") (mkMarkDead "u") none,
    .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])
  ]
  let out := pruneBodyDtors r100PruneSym [{ name := some "cond", ty := QualType.plain .bool }] body
  stmtListHasAliveDecl "u" out && stmtListHasGuardedDtor "u" out

#guard r100P21CondMoveOk == true

-- [P0-21 (2)] `goto`-exhaustion (`maxGotoRounds? := some 0`, `forceAllMaybe := true`) on
-- `.callStmt [.decl boxTy "u"]` MUST emit BOTH `bool __cpp_alive_u = true` AND guarded dtor!
private def r100P21GotoExhaustOk : Bool :=
  let boxTy := QualType.plain (.structTag ["RaiiBox"] false)
  let body : List CppStmt := [
    .callStmt [.decl boxTy "u"] ["mk_one"] false [],
    .labelStmt "L0" (mkMarkDead "u"),
    .ifStmt (.boolLit true) (.gotoStmt "L0") none,
    .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])
  ]
  let out := pruneBodyDtors r100PruneSym [{ name := some "cond", ty := QualType.plain .bool }]
    body (maxGotoRounds? := some 1)
  stmtListHasAliveDecl "u" out && stmtListHasGuardedDtor "u" out

#guard r100P21GotoExhaustOk == true

-- [P0-21 (3)] Inner `.callStmt [.decl boxTy "u"]` shadowing outer `RaiiBox u`:
-- inner unconditional move MUST NOT delete outer `u`'s dtor!
private def r100P21ShadowOk : Bool :=
  let boxTy := QualType.plain (.structTag ["RaiiBox"] false)
  let body : List CppStmt := [
    .decl boxTy "u" .zeroInit,
    .block [
      .callStmt [.decl boxTy "u"] ["mk_one"] false [],
      mkMarkDead "u",
      .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])
    ],
    .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])
  ]
  let out := pruneBodyDtors r100PruneSym [] body
  -- Last statement MUST still be the unguarded outer dtor (not pruned!)
  out.getLast? == some (.exprStmt (.methodCall (.var "u") "RaiiBox__dtor" []))

#guard r100P21ShadowOk == true

-- [P0-21 (4)] Unconditional move after `.callStmt [.decl boxTy "u"]` cleanly elides dtor
private def r100P21UncondMoveElidesDtor : Bool :=
  let boxTy := QualType.plain (.structTag ["RaiiBox"] false)
  let body : List CppStmt := [
    .callStmt [.decl boxTy "u"] ["mk_one"] false [],
    mkMarkDead "u",
    .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])
  ]
  let out := pruneBodyDtors r100PruneSym [] body
  !(stmtListHasGuardedDtor "u" out) &&
    !(out.any (· == .exprStmt (.methodCall (.var "u") "RaiiBox__dtor" [])))

#guard r100P21UncondMoveElidesDtor == true

-- [P0-21 (5)] `.callStmt [.decl (optional<RaiiBox>) "o"]` conditional move guards std dtor
private def r100P21OptStdDtorOk : Bool :=
  let boxTy := QualType.plain (.structTag ["RaiiBox"] false)
  let optTy := QualType.plain (.optional boxTy)
  let body : List CppStmt := [
    .callStmt [.decl optTy "o"] ["mk_opt"] false [],
    .ifStmt (.var "cond") (mkMarkDead "o") none,
    .exprStmt (.stdCall "__cpp_std_dtor" [optTy] [.var "o"])
  ]
  let out := pruneBodyDtors r100PruneSym [{ name := some "cond", ty := QualType.plain .bool }] body
  let hasGuardedOpt : Bool := out.any fun
    | .ifStmt (.var cnm) (.block [.exprStmt (.stdCall "__cpp_std_dtor" _ [.var "o"])]) none =>
      cnm == "__cpp_alive_o"
    | _ => false
  stmtListHasAliveDecl "o" out && hasGuardedOpt

#guard r100P21OptStdDtorOk == true

end NegativeAndUnitGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r100_soundness_wf_std3 : ∀ f ∈ r100_cpp_mod_fns, f.Wf :=
  r100_cpp_mod_fns_wf

#assert_std3 r100_soundness_wf_std3

end LeanQbeTest.T.SoundnessR100Cpp0Test
