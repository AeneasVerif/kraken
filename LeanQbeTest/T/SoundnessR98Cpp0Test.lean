/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
import LeanQbe.T.Frontend.C0.Cpp.MoveSemCheck
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
meta import LeanQbe.T.Frontend.C0.Cpp.MoveSemCheck
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R98 C++0 Soundness Regression & Adversarial Suite (`SoundnessR98Cpp0Test`)

4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` C99
`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, `PrintCpp.ppTModule`),
`C0Heap` zero-leak / zero-double-free assertions, semantic `errHas` fail-closed negative guards,
and `#assert_std3` axiom audit closing 100% of Audit R98 C++0 findings
(`P0-9..P0-15`, `P1-18`, `P1-19`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR98Cpp0Test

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
    throwError "SoundnessR98Cpp0Test leaked arch imports: {arch.toList}"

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
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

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

/-! ## 1. Stackalloc-Free Alias & Positive Parity Module (`FlatInterp`, `FastInterp`, `PrintC`) -/

cpp0_decl! (wf := true, prune_inline := true) r98_alias_mod "
// =========================================================================
// [P0-13] ConstRefAlias: typedef/using, auto decl, cpp0::destroy, poly vdtor
// =========================================================================
struct Evil {
  u64 raw;
  inline Evil(u64 r) : raw(r) {}
  inline Evil(const Evil & o) : raw(o.raw) {}
  inline ~Evil() { *reinterpret_cast<u32 *>(raw) = 99u; }
};

using EvilAlias = Evil;
typedef Evil EvilTypedef;

namespace p13ns {
  using NsEvilAlias = Evil;
  u32 probe_ns_typedef_dtor(u64 raw, const u32 & probe) {
    u32 a = probe;
    { NsEvilAlias g(raw); }
    return a * 100u + probe; // 799 (NOT stale 707)
  }
}

u32 probe_typedef_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  { EvilAlias g(raw); }
  return a * 100u + probe; // 799 (NOT stale 707)
}

u32 probe_c_typedef_dtor(u64 raw, const u32 & probe) {
  u32 a = probe;
  { EvilTypedef g(raw); }
  return a * 100u + probe; // 799 (NOT stale 707)
}

u32 sneak_field_init(u64 raw) {
  if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  return 3u;
}

struct SynthFieldDef {
  u32 k = sneak_field_init(0ULL);
};
using DefAlias = SynthFieldDef;

u32 probe_typedef_synth_def(const u32 & probe) {
  DefAlias s;
  return probe + s.k - s.k;
}

struct FieldDefWrap {
  u64 r;
  u32 k = sneak_field_init(r);
  inline FieldDefWrap(u64 x) : r(x) {}
};
using WrapAlias = FieldDefWrap;

u32 probe_typedef_field_def(u64 raw, const u32 & probe) {
  u32 a = probe;
  WrapAlias w(raw);
  return a * 100u + probe + w.k - w.k; // 799
}

u32 probe_auto_dtor(const Evil * gp, const u32 & probe) {
  u32 a = probe;
  { auto g = *gp; }
  return a * 100u + probe; // 799 (NOT stale 707)
}

u32 probe_destroy_direct(Evil * gp, const u32 & probe) {
  u32 a = probe;
  cpp0::destroy(gp);
  return a * 100u + probe; // 799 (NOT stale 707)
}

struct PolyBase {
  u64 raw;
  inline PolyBase(u64 r) : raw(r) {}
  virtual inline ~PolyBase() {}
};

struct PolyDerived : public PolyBase {
  inline PolyDerived(u64 r) : PolyBase(r) {}
  virtual inline ~PolyDerived() override {
    *reinterpret_cast<u32 *>(raw) = 99u;
  }
};

u32 probe_poly_destroy(PolyBase * bp, const u32 & probe) {
  u32 a = probe;
  cpp0::destroy(bp);
  return a * 100u + probe; // 799 (NOT stale 707)
}

// Clean control: must stay `.valueReg` (`i32`)!
u32 probe_clean_control(u32 x, const u32 & probe) {
  return x + probe;
}

extern \"C\" u32 test_r98_p13_alias_probes(u32 * cell, Evil * ev_slot, PolyDerived * pd_slot) {
  u64 raw = reinterpret_cast<u64>(cell);
  *cell = 7u;
  u32 r1 = probe_typedef_dtor(raw, *cell);
  if (r1 != 799u) { return 1301u; }
  *cell = 7u;
  u32 r2 = probe_c_typedef_dtor(raw, *cell);
  if (r2 != 799u) { return 1302u; }
  *cell = 7u;
  u32 r3 = p13ns::probe_ns_typedef_dtor(raw, *cell);
  if (r3 != 799u) { return 1303u; }
  *cell = 7u;
  u32 r4 = probe_typedef_field_def(raw, *cell);
  if (r4 != 799u) { return 1304u; }
  *cell = 7u;
  u32 r4b = probe_typedef_synth_def(*cell);
  if (r4b != 7u) { return 1305u; }
  Evil::init(ev_slot, raw);
  *cell = 7u;
  u32 r5 = probe_auto_dtor(ev_slot, *cell);
  if (r5 != 799u) { return 1306u; }
  *cell = 7u;
  u32 r6 = probe_destroy_direct(ev_slot, *cell);
  if (r6 != 799u) { return 1307u; }
  PolyDerived::init(pd_slot, raw);
  *cell = 7u;
  u32 r7 = probe_poly_destroy(pd_slot, *cell);
  if (r7 != 799u) { return 1308u; }
  u32 c0 = probe_clean_control(1u, *cell); // 1 + 99 = 100
  return r1 + r2 + r3 + r4 + r5 + r6 + r7 + c0; // 7 * 799 + 100 = 5693
}

// =========================================================================
// [P0-9..P0-12] Positive safe caller-pointer operations (non-escaping)
// =========================================================================
struct SafeS {
  u64 a;
  u64 b;
};

struct SafeOutSink {
  SafeS ** dst;
};

struct SafePair {
  SafeS * src;
  SafeS ** dst;
};

static void safe_stash_sink(SafeOutSink sink, SafeS * p) {
  *(sink.dst) = p;
}

static void safe_commit_pair_val(SafePair pr) {
  *(pr.dst) = pr.src;
}

static SafeS * safe_id_opt(optional<SafeS *> o, SafeS * fb) {
  return o.value_or(fb);
}

extern \"C\" u32 test_r98_p09_p10_safe_caller_ptrs(u32 * arr_in, SafeS * s1, SafeS * s2,
    SafeS ** out_slot) {
  // P0-9 safe optional / expected / span / min / max / clamp on caller pointers
  auto o1 = optional<SafeS *>::some(s1);
  auto o2 = optional<SafeS *>::none();
  SafeS * p_opt1 = o1.value();
  SafeS * p_opt2 = safe_id_opt(o2, s2);
  auto e1 = expected<SafeS *, u32>::ok(s1);
  auto e2 = expected<SafeS *, u32>::err(5u);
  SafeS * p_exp = e1.value();
  u32 err_v = e2.error();
  span<u32> sp(arr_in, 3ULL);
  span<u32> sp1 = sp.subspan(1ULL);
  u32 * dp = sp1.data();
  u32 v_span = sp[0] + sp.at(1ULL) + *dp;
  u32 v_minmax = std::min(arr_in[0], arr_in[1]) + std::max(arr_in[1], arr_in[2]) +
    std::clamp(arr_in[1], arr_in[0], arr_in[2]);

  // P0-10 safe FnPtr with by-value OutSink and Pair holding caller pointers
  SafeOutSink sink;
  sink.dst = out_slot;
  void (*fp_sink)(SafeOutSink, SafeS *) = safe_stash_sink;
  fp_sink(sink, s1);
  u32 v_sink = (u32)((*out_slot)->a);

  SafePair pr;
  pr.src = s2;
  pr.dst = out_slot;
  void (*fp_pair)(SafePair) = safe_commit_pair_val;
  fp_pair(pr);
  u32 v_pair = (u32)((*out_slot)->b);

  return (u32)(p_opt1->a + p_opt2->b + p_exp->a) + err_v + v_span + v_minmax + v_sink + v_pair;
}
"

private def r98AliasMod : LeanQbe.T.Module :=
  { fns := topoSortFns r98_alias_mod_fns.length [] r98_alias_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard r98AliasMod.checkAcyclic == true
#guard (PrintC.ppTModule r98AliasMod).isOk
#guard (PrintC.ppTHeader r98AliasMod).isOk
#guard (PrintCpp.ppTModule r98AliasMod).isOk

-- [P0-13] ABI verification: every dirty probe MUST pass `const u32 & probe` as `i64` (`.memPtr`),
-- while clean control MUST keep `.valueReg` (`i32`)!
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_typedef_dtor"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_c_typedef_dtor"
#guard fnLastParamIsI64 r98_alias_mod_fns "p13ns__probe_ns_typedef_dtor"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_typedef_synth_def"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_typedef_field_def"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_auto_dtor"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_destroy_direct"
#guard fnLastParamIsI64 r98_alias_mod_fns "probe_poly_destroy"
#guard fnLastParamIsI32 r98_alias_mod_fns "probe_clean_control"

-- 1.1 `FlatInterp` parity on `r98AliasMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 1024
  let ((r13, ()), m1) ← runFlatOn r98AliasMod "test_r98_p13_alias_probes"
    [i64, i64, i64] [i32] (64#64, 128#64, 192#64, ()) m0
  assertEqIO r13 5693#32 "FlatInterp P0-13 alias_probes"
  -- Seed arr_in = [10, 20, 30] at 256, s1 = {3, 4} at 320, s2 = {5, 6} at 352, out_slot at 384
  let m2 := storeMem (storeMem (storeMem m1 i32 256#64 10#32) i32 260#64 20#32) i32 264#64 30#32
  let m3 := storeMem (storeMem m2 i64 320#64 3#64) i64 328#64 4#64
  let m4 := storeMem (storeMem m3 i64 352#64 5#64) i64 360#64 6#64
  let ((r09, ()), _) ← runFlatOn r98AliasMod "test_r98_p09_p10_safe_caller_ptrs"
    [i64, i64, i64, i64] [i32] (256#64, 320#64, 352#64, 384#64, ()) m4
  -- p_opt1->a(3) + p_opt2->b(6) + p_exp->a(3) + err_v(5) + v_span(10+20+20=50) +
  -- v_minmax(10+30+20=60) + v_sink(3) + v_pair(6) = 136
  assertEqIO r09 136#32 "FlatInterp P0-9..10 safe_caller_ptrs"

-- 1.2 `FastInterp.EntryRo` parity on `r98AliasMod`
private def memToByteArray (len : Nat) (m : Mem 64) : ByteArray :=
  ByteArray.mk <| (List.range len).toArray.map fun i => (m.get? (BitVec.ofNat 64 i)).getD 0

private def byteArrayToMem (ba : ByteArray) : Mem 64 :=
  (ba.data.toList).At 0#64

private def runR98AliasFast (fused : Bool) : IO Unit := do
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.execPack64Ro r98AliasMod fn args (memToByteArray 1024 m)
        2048 1200000 with
    | .ok ([r], m') => pure (r, byteArrayToMem (m'.extract 0 1024))
    | .ok (rs, _) => throw (IO.userError s!"EntryRo {fn}: bad arity {rs}")
    | .error e => throw (IO.userError s!"EntryRo(fused={fused}) {fn} failed: {e}")
  let m0 := zeroMemRegion 0#64 1024
  let (r13, m1) ← run1 "test_r98_p13_alias_probes" [64, 128, 192] m0
  assertEqIO r13.toUInt32 5693 s!"RB64(fused={fused}) P0-13 alias_probes"
  let m2 := storeMem (storeMem (storeMem m1 i32 256#64 10#32) i32 260#64 20#32) i32 264#64 30#32
  let m3 := storeMem (storeMem m2 i64 320#64 3#64) i64 328#64 4#64
  let m4 := storeMem (storeMem m3 i64 352#64 5#64) i64 360#64 6#64
  let (r09, _) ← run1 "test_r98_p09_p10_safe_caller_ptrs" [256, 320, 352, 384] m4
  assertEqIO r09.toUInt32 136 s!"RB64(fused={fused}) P0-9..10 safe_caller_ptrs"

#eval runR98AliasFast false
#eval runR98AliasFast true

/-! ## 2. StackAlloc, `UniquePtr`, `P0-13` Virtual `UniquePtr`, `P0-14` & `P0-15` Positive Module -/

cpp0_decl! (wf := true, prune_inline := true) r98_stack_mod "
// =========================================================================
// [P0-13 (3c)] Polymorphic `UniquePtr<PolyBase>` holding dirty `PolyDerived`
// =========================================================================
struct PolyBaseS {
  u64 raw;
  inline PolyBaseS() : raw(0ULL) {}
  inline void set_raw(u64 r) { raw = r; }
  virtual inline ~PolyBaseS() {}
};

struct PolyDerivedS : public PolyBaseS {
  inline PolyDerivedS() : PolyBaseS() {}
  virtual inline ~PolyDerivedS() override {
    if (raw != 0ULL) { *reinterpret_cast<u32 *>(raw) = 99u; }
  }
};

// `probe_poly_uptr_dtor` never mentions `PolyDerivedS`: tests reverse polymorphic dtor edge!
u32 probe_poly_uptr_dtor(void * h, PolyBaseS * raw_base, const u32 & probe) {
  u32 a = probe;
  {
    UniquePtr<PolyBaseS> p(h, raw_base);
  }
  return a * 100u + probe; // 799 (NOT stale 707)
}

extern \"C\" u32 test_r98_p13_poly_uptr(void * h, u32 * cell) {
  *cell = 7u;
  UniquePtr<PolyDerivedS> d = MakeUnique<PolyDerivedS>(h);
  d->set_raw(reinterpret_cast<u64>(cell));
  PolyBaseS * raw_base = (PolyBaseS *)d.release();
  return probe_poly_uptr_dtor(h, raw_base, *cell); // 799
}

// =========================================================================
// [P0-14] `pruneMovedDtors` loop fixpoint: while / do-while / for / goto
//         move+revive loops must NEVER delete live RAII dtor (0 leaks!)
// =========================================================================
static u32 p14_while_move_revive(void * h, u32 n) {
  UniquePtr<u32> b = MakeUnique<u32>(h, 1u);
  u32 i = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> sink0 = std::move(b);
    acc += *sink0;
  }
  while (i < n) {
    b = MakeUnique<u32>(h, 2u);
    if (i == 1u) {
      acc += *b;
      i = n;
      continue;
    }
    {
      UniquePtr<u32> sink = std::move(b);
      acc += *sink;
    }
    i = i + 1u;
  }
  return acc;
}

static u32 p14_dowhile_move_revive(void * h, u32 n) {
  UniquePtr<u32> b = MakeUnique<u32>(h, 3u);
  u32 i = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> sink0 = std::move(b);
    acc += *sink0;
  }
  do {
    b = MakeUnique<u32>(h, 4u);
    if (i == 1u) {
      acc += *b;
      break;
    }
    {
      UniquePtr<u32> sink = std::move(b);
      acc += *sink;
    }
    i = i + 1u;
  } while (i < n);
  return acc;
}

static u32 p14_for_move_revive(void * h, u32 n) {
  UniquePtr<u32> b = MakeUnique<u32>(h, 5u);
  u32 acc = 0u;
  {
    UniquePtr<u32> sink0 = std::move(b);
    acc += *sink0;
  }
  for (u32 i = 0u; i < n; i = i + 1u) {
    b = MakeUnique<u32>(h, 6u);
    if (i == 1u) {
      acc += *b;
      i = n;
      continue;
    }
    {
      UniquePtr<u32> sink = std::move(b);
      acc += *sink;
    }
  }
  return acc;
}

static u32 p14_goto_exit_loop_dtor(void * h, u32 n) {
  UniquePtr<u32> b = MakeUnique<u32>(h, 7u);
  u32 i = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> sink0 = std::move(b);
    acc += *sink0;
  }
  while (i < n) {
    b = MakeUnique<u32>(h, 8u);
    if (i == 1u) {
      acc += *b;
      goto loop_done;
    }
    {
      UniquePtr<u32> sink = std::move(b);
      acc += *sink;
    }
    i = i + 1u;
  }
loop_done:
  return acc;
}

extern \"C\" u32 test_r98_p14_goto_loop_dtors(void * h) {
  u32 a = p14_while_move_revive(h, 0u);     // 1
  u32 b = p14_while_move_revive(h, 1u);     // 1 + 2 = 3
  u32 c = p14_while_move_revive(h, 2u);     // 1 + 2 + 2 = 5 (b live at exit -> freed!)
  u32 d = p14_dowhile_move_revive(h, 2u);   // 3 + 4 + 4 = 11 (b live at exit -> freed!)
  u32 e = p14_for_move_revive(h, 2u);       // 5 + 6 + 6 = 17 (b live at exit -> freed!)
  u32 f = p14_goto_exit_loop_dtor(h, 2u);   // 7 + 8 + 8 = 23 (b live at goto exit -> freed!)
  return a + b + c + d + e + f;             // 60
}

// =========================================================================
// [P0-15] Positive safe MoveSem companions (MUST-alias revival, goto, fields)
// =========================================================================
struct SafeHolder {
  UniquePtr<u32> m;
  u32 tag;
};

extern \"C\" u32 test_r98_p15_safe_moves(void * h, u32 flag) {
  // 1. Safe MUST-alias pointer revival
  UniquePtr<u32> a = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &a;
  UniquePtr<u32> y = std::move(a);
  *p = MakeUnique<u32>(h, 42u);
  u32 r1 = *a + *y; // 49

  // 2. Safe MUST-alias reference revival
  UniquePtr<u32> b = MakeUnique<u32>(h, 8u);
  UniquePtr<u32> & rb = b;
  UniquePtr<u32> z = std::move(b);
  rb = MakeUnique<u32>(h, 12u);
  u32 r2 = *b + *z; // 20

  // 3. Safe goto alias flow with explicit revival on moved local
  UniquePtr<u32> g1 = MakeUnique<u32>(h, 3u);
  UniquePtr<u32> g2 = MakeUnique<u32>(h, 4u);
  UniquePtr<u32> * gp = &g1;
  if (flag != 0u) {
    gp = &g2;
    goto do_move;
  }
do_move:
  {
    UniquePtr<u32> sink = std::move(*gp);
    r1 += *sink;
  }
  g1 = MakeUnique<u32>(h, 10u);
  g2 = MakeUnique<u32>(h, 20u);
  u32 r3 = *g1 + *g2; // 30

  // 4. Safe field move + sibling tag read + field revival
  SafeHolder box;
  box.m = MakeUnique<u32>(h, 11u);
  box.tag = 5u;
  UniquePtr<u32> stolen = std::move(box.m);
  u32 t = box.tag;
  box.m = MakeUnique<u32>(h, 13u);
  return r1 + r2 + r3 + *stolen + t + *(box.m); // (49 + (flag?4:3)) + 20 + 30 + 11 + 5 + 13
}

// =========================================================================
// [P0-9..P0-12] Local non-escaping arrays / inline arrays / double-deref
//               + safe interprocedural deref/ref helpers
// =========================================================================
struct LocalS { u64 a; u64 b; };
struct LocalArrBox { LocalS * arr[2]; };
struct LocalBox { LocalS * p; };
struct LocalOuter { LocalBox * bp; };

static LocalS * safe_id_deref_read(LocalS * p) {
  LocalS * slot = nullptr;
  LocalS ** pp = &slot;
  *pp = p;
  return *pp;
}

static LocalS * safe_id_ref_post(LocalS * p) {
  LocalS * slot = nullptr;
  LocalS * & r = slot;
  slot = p;
  return r;
}

extern \"C\" u32 test_r98_p09_p12_local_non_escaping(void) {
  LocalS x; x.a = 10ULL; x.b = 20ULL;
  LocalArrBox ab; ab.arr[0] = &x; ab.arr[1] = &x;
  LocalS * slot = &x;
  LocalS ** pp = &slot;
  LocalS *** ppp = &pp;
  LocalBox lb; lb.p = &x;
  LocalOuter lo; lo.bp = &lb;
  auto opt = optional<LocalS *>::some(&x);
  u32 vals[2] = {0}; vals[0] = 7u; vals[1] = 9u;
  span<u32> sp(vals, 2ULL);
  LocalS * p_d = safe_id_deref_read(&x);
  LocalS * p_r = safe_id_ref_post(&x);
  return (u32)(ab.arr[0]->a + (**ppp)->b + lo.bp->p->a + opt.value()->b +
    p_d->a - p_d->a + p_r->b - p_r->b) + sp[0] + sp.at(1ULL); // 76
}
"

private def r98StackFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r98_stack_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r98StackFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r98StackFullMod).isOk
#guard (PrintC.ppTHeader r98StackFullMod).isOk
#guard (PrintCpp.ppTModule r98StackFullMod).isOk
#guard fnLastParamIsI64 r98_stack_mod_fns "probe_poly_uptr_dtor"

-- 2.1 `FlatInterp` parity on `r98StackFullMod` + C0Heap 0-leak / 0-double-free checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r98StackFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r98Stack c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r13u, ()), m1) ← runFlatOn r98StackFullMod "test_r98_p13_poly_uptr"
    [i64, i64] [i32] (h, sc + 64#64, ()) mh0
  assertEqIO r13u 799#32 "FlatInterp P0-13 poly_uptr"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "P0-13 poly_uptr live_allocs == 0"

  let ((r14, ()), m2) ← runFlatOn r98StackFullMod "test_r98_p14_goto_loop_dtors"
    [i64] [i32] (h, ()) m1
  assertEqIO r14 60#32 "FlatInterp P0-14 goto_loop_dtors"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "P0-14 live_allocs == 0"
  assertEqIO (loadVal m2 i64 (h + 64#64)) (some 0#64) "P0-14 live_bytes == 0"

  let ((r15a, ()), m3) ← runFlatOn r98StackFullMod "test_r98_p15_safe_moves"
    [i64, i32] [i32] (h, 0#32, ()) m2
  assertEqIO r15a 131#32 "FlatInterp P0-15 safe_moves(0)"
  let ((r15b, ()), m4) ← runFlatOn r98StackFullMod "test_r98_p15_safe_moves"
    [i64, i32] [i32] (h, 1#32, ()) m3
  assertEqIO r15b 132#32 "FlatInterp P0-15 safe_moves(1)"
  assertEqIO (loadVal m4 i64 (h + 56#64)) (some 0#64) "P0-15 live_allocs == 0"

  let ((rLoc, ()), m5) ← runFlatOn r98StackFullMod "test_r98_p09_p12_local_non_escaping"
    [] [i32] () m4
  assertEqIO rLoc 76#32 "FlatInterp P0-9..12 local_non_escaping"
  assertEqIO (loadVal m5 i64 (h + 56#64)) (some 0#64) "r98Stack live_allocs == 0"
  assertEqIO (loadVal m5 i64 (h + 64#64)) (some 0#64) "r98Stack live_bytes == 0"
  assertEqIO (loadVal m5 i32 (h + 76#64)) free0 "r98Stack free_pages restored"

-- 2.2 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r98AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r98_alias.h\"\n" ++
  "#include \"r98_stack.h\"\n\n" ++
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
  "  uint8_t scratch[1024];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  uint32_t arr_in[3] = { 10u, 20u, 30u };\n" ++
  "  uint64_t s1[2] = { 3ULL, 4ULL };\n" ++
  "  uint64_t s2[2] = { 5ULL, 6ULL };\n" ++
  "  uint64_t out_slot = 0ULL;\n" ++
  "  for (unsigned it = 0u; it < 100u; it++) {\n" ++
  "    ASSERT(test_r98_p13_alias_probes(sc + 64ULL, sc + 128ULL, sc + 192ULL) == 5693u);\n" ++
  "    ASSERT(test_r98_p09_p10_safe_caller_ptrs((uint64_t)(uintptr_t)arr_in,\n" ++
  "           (uint64_t)(uintptr_t)s1, (uint64_t)(uintptr_t)s2,\n" ++
  "           (uint64_t)(uintptr_t)&out_slot) == 136u);\n" ++
  "    ASSERT(test_r98_p13_poly_uptr(h, sc + 256ULL) == 799u);\n" ++
  "    ASSERT(test_r98_p14_goto_loop_dtors(h) == 60u);\n" ++
  "    ASSERT(test_r98_p15_safe_moves(h, 0u) == 131u);\n" ++
  "    ASSERT(test_r98_p15_safe_moves(h, 1u) == 132u);\n" ++
  "    ASSERT(test_r98_p09_p12_local_non_escaping() == 76u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R98_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emitPair (m : LeanQbe.T.Module) : IO (String × String) := do
    let c ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
    let h ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
    pure (c, h)
  let (aliasC, aliasH) ← emitPair r98AliasMod
  let (stackC, stackH) ← emitPair r98StackFullMod
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r98_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r98_alias.h") aliasH
    IO.FS.writeFile (dir / "r98_alias.c") aliasC
    IO.FS.writeFile (dir / "r98_stack.h") stackH
    IO.FS.writeFile (dir / "r98_stack.c") stackC
    IO.FS.writeFile (dir / "driver.c") r98AsanDriver
    let bin := dir / "r98_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r98_alias.c").toString, (dir / "r98_stack.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R98_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Semantic `errHas` Negative Guards (ALL Audit R98 C++0 Findings) -/

section NegativeGuards

-- =========================================================================
-- [P0-9] Pass-3 `.stdCall "__cpp_*"` stack-escape guards (11 cases)
-- =========================================================================

-- [P0-9 (1)] `optional<S *>::value()` returning dangling `&x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * leak_opt_value(void) {
  S x = {0};
  auto o = optional<S *>::some(&x);
  return o.value();
}
") "dangling stack pointer"

-- [P0-9 (2)] `optional<S *>::value_unchecked()` returning dangling `&x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * leak_opt_unchk(void) {
  S x = {0};
  auto o = optional<S *>::some(&x);
  return o.value_unchecked();
}
") "dangling stack pointer"

-- [P0-9 (3)] `optional<S *>::value_or(&x)` returning dangling fallback REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * leak_opt_valor(optional<S *> o) {
  S x = {0};
  return o.value_or(&x);
}
") "dangling stack pointer"

-- [P0-9 (4)] `expected<S *, u32>::value()` returning dangling `&x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * leak_exp_value(void) {
  S x = {0};
  auto e = expected<S *, u32>::ok(&x);
  return e.value();
}
") "dangling stack pointer"

-- [P0-9 (5)] `expected<u32, S *>::error()` returning dangling `&x` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * leak_exp_error(void) {
  S x = {0};
  auto e = expected<u32, S *>::err(&x);
  return e.error();
}
") "dangling stack pointer"

-- [P0-9 (6)] `span<u32>::data()` returning dangling local array REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * leak_span_data(void) {
  u32 a[2]; a[0] = 1u; a[1] = 2u;
  span<u32> sp(a, 2ULL);
  return sp.data();
}
") "dangling stack pointer"

-- [P0-9 (7)] `span<u32>::subspan(1).data()` returning dangling local array REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * leak_span_subspan(void) {
  u32 a[2]; a[0] = 1u; a[1] = 2u;
  span<u32> sp(a, 2ULL);
  return sp.subspan(1ULL).data();
}
") "dangling stack pointer"

-- [P0-9 (8)] `return sp[0];` returning `u32 &` to local array REJECTED
#guard errHas (compileCpp0ToC0 "
u32 & leak_span_ref(void) {
  u32 a[2]; a[0] = 1u; a[1] = 2u;
  span<u32> sp(a, 2ULL);
  return sp[0];
}
") "dangling reference"

-- [P0-9 (9)] `return &sp.at(0);` taking address of local span element REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * leak_span_at_addr(void) {
  u32 a[2]; a[0] = 1u; a[1] = 2u;
  span<u32> sp(a, 2ULL);
  return &sp.at(0ULL);
}
") "dangling stack pointer"

-- [P0-9 (10a)] `std::min` carrying local stack pointer REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * leak_min_ptr(u32 * p) {
  u32 x = 1u;
  return reinterpret_cast<u32 *>(std::min(reinterpret_cast<u64>(&x), reinterpret_cast<u64>(p)));
}
") "dangling stack pointer"

-- [P0-9 (10b)] `std::clamp` carrying local stack pointer REJECTED
#guard errHas (compileCpp0ToC0 "
u32 * leak_clamp_ptr(u32 * lo, u32 * hi) {
  u32 x = 1u;
  return reinterpret_cast<u32 *>(std::clamp(reinterpret_cast<u64>(&x),
    reinterpret_cast<u64>(lo), reinterpret_cast<u64>(hi)));
}
") "dangling stack pointer"

-- [P0-9 (11)] Interprocedural `S * h(optional<S *> o) { return o.value(); }` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * h(optional<S *> o) { return o.value(); }
S * bad_interproc_opt(void) {
  S x = {0};
  auto o = optional<S *>::some(&x);
  return h(o);
}
") "dangling stack pointer"

-- =========================================================================
-- [P0-10] Unknown / FnPtr / extern "C" struct-by-value sink & `j == i` (6 cases)
-- =========================================================================

-- [P0-10 (1)] Struct-by-value sink `OutSink { S ** dst; }` through FnPtr REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct OutSink { S ** dst; };
void real_stash(OutSink sink, S * p) { *(sink.dst) = p; }
void bad_struct_sink_fp(S ** caller_out) {
  OutSink sink; sink.dst = caller_out;
  void (*fp)(OutSink, S *) = real_stash;
  S local = {0};
  fp(sink, &local);
}
") "dangling pointer"

-- [P0-10 (2)] Interprocedural wrapper passing `OutSink` & `&local` to FnPtr REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct OutSink { S ** dst; };
typedef void (*SinkFn)(OutSink, S *);
void wrap_sink(SinkFn fp, OutSink sink, S * p) { fp(sink, p); }
void real_stash(OutSink sink, S * p) { *(sink.dst) = p; }
void bad_struct_sink_wrap(S ** caller_out) {
  OutSink sink; sink.dst = caller_out;
  S local = {0};
  wrap_sink(real_stash, sink, &local);
}
") "dangling pointer"

-- [P0-10 (3)] Single-arg `j == i` `Pair *` self-aliasing deep store through FnPtr REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Pair { S * src; S ** dst; };
void commit_pair(Pair * p) { *(p->dst) = p->src; }
void bad_pair_fp(S ** caller_out) {
  S local = {0};
  Pair pr = {0}; pr.src = &local; pr.dst = caller_out;
  void (*fp)(Pair *) = commit_pair;
  fp(&pr);
}
") "dangling pointer"

-- [P0-10 (4)] Single-arg `j == i` `Pair *` passed to `extern "C"` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Pair { S * src; S ** dst; };
extern \"C\" void ext_commit(Pair * p);
void bad_pair_extern(S ** caller_out) {
  S local = {0};
  Pair pr = {0}; pr.src = &local; pr.dst = caller_out;
  ext_commit(&pr);
}
") "dangling pointer"

-- [P0-10 (5)] Single-arg by-value `Pair` (`j == i`) through FnPtr REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Pair { S * src; S ** dst; };
void commit_pair_val(Pair p) { *(p.dst) = p.src; }
void bad_pair_val_fp(S ** caller_out) {
  S local = {0};
  Pair pr = {0}; pr.src = &local; pr.dst = caller_out;
  void (*fp)(Pair) = commit_pair_val;
  fp(pr);
}
") "dangling pointer"

-- [P0-10 (6)] Interprocedural wrapper passing `Pair *` to `extern "C"` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Pair { S * src; S ** dst; };
extern \"C\" void ext_commit(Pair * p);
void wrap_pair(Pair * p) { ext_commit(p); }
void bad_wrap_pair(S ** caller_out) {
  S local = {0};
  Pair pr = {0}; pr.src = &local; pr.dst = caller_out;
  wrap_pair(&pr);
}
") "dangling pointer"

-- =========================================================================
-- [P0-11] `StackAllocPrepSummary` `localPts` & local/inline array guards (5 cases)
-- =========================================================================

-- [P0-11 (1)] `sneak_deref_read`: `*pp = p; return *pp;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_deref_read(S * p) { S * slot = nullptr; S ** pp = &slot; *pp = p; return *pp; }
S * bad1(void) { S local = {0}; return sneak_deref_read(&local); }
") "dangling stack pointer"

-- [P0-11 (2)] `sneak_ref_post`: `S * & r = slot; slot = p; return r;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_ref_post(S * p) { S * slot = nullptr; S * & r = slot; slot = p; return r; }
S * bad2(void) { S local = {0}; return sneak_ref_post(&local); }
") "dangling stack pointer"

-- [P0-11 (3)] `sneak_arr`: `S * arr[2]; arr[0] = p; return arr[0];` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_arr(S * p) { S * arr[2]; arr[0] = p; return arr[0]; }
S * bad3(void) { S local = {0}; return sneak_arr(&local); }
") "dangling stack pointer"

-- [P0-11 (4)] `sneak_inline_arr`: `ArrBox ab; ab.arr[0] = p; return ab.arr[0];` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct ArrBox { S * arr[2]; };
S * sneak_inline_arr(S * p) { ArrBox ab = {0}; ab.arr[0] = p; return ab.arr[0]; }
S * bad4(void) { S local = {0}; return sneak_inline_arr(&local); }
") "dangling stack pointer"

-- [P0-11 (5)] `sneak_arr_elem_addr`: `S ** pp = &arr[0]; *pp = p; return arr[0];` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * sneak_arr_elem_addr(S * p) {
  S * arr[2]; S ** pp = &arr[0]; *pp = p; return arr[0];
}
S * bad5(void) { S local = {0}; return sneak_arr_elem_addr(&local); }
") "dangling stack pointer"

-- =========================================================================
-- [P0-12] Single-function `ab.arr[0]`, `ab.arr`, `**ppp`, `o.bp->p` (4 cases)
-- =========================================================================

-- [P0-12 (1)] `ab.arr[0] = &x; return ab.arr[0];` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct ArrBox { S * arr[2]; };
S * bad_inline_arr(void) { S x = {0}; ArrBox ab = {0}; ab.arr[0] = &x; return ab.arr[0]; }
") "dangling stack pointer"

-- [P0-12 (2)] Inline C-array decay `return ab.arr;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct ArrBox { S arr[2]; };
S * bad_inline_arr_decay(void) { ArrBox ab = {0}; return ab.arr; }
") "dangling stack pointer"

-- [P0-12 (3)] Double deref `slot = &x; return **ppp;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad_double_deref(void) {
  S x = {0}; S * slot = nullptr; S ** pp = &slot; S *** ppp = &pp; slot = &x; return **ppp;
}
") "dangling stack pointer"

-- [P0-12 (4)] Struct pointer field `o.bp = &b; b.p = &x; return o.bp->p;` REJECTED
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
struct Outer { Box * bp; };
S * bad_outer_ptr_field(void) {
  S x = {0}; Box b = {0}; Outer o = {0}; o.bp = &b; b.p = &x; return o.bp->p;
}
") "dangling stack pointer"

-- =========================================================================
-- [P0-15] Cross-statement alias UAM guards in `MoveSemCheck` (10 cases)
-- =========================================================================

-- [P0-15 (1a)] MAY-alias false revival via `if (c) { p = other; }` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_may_alias_revive(void * h, bool c, UniquePtr<u32> * other) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &a;
  if (c) { p = other; }
  UniquePtr<u32> y = std::move(a);
  *p = MakeUnique<u32>(h, 42u);
  return *a + *y;
}
") "moved-from"

-- [P0-15 (1b)] MAY-alias false revival via `UniquePtr<u32> & r = *p;` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_may_alias_ref_revive(void * h, bool c, UniquePtr<u32> * other) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &a;
  if (c) { p = other; }
  UniquePtr<u32> & r = *p;
  UniquePtr<u32> y = std::move(a);
  r = MakeUnique<u32>(h, 42u);
  return *a + *y;
}
") "moved-from"

-- [P0-15 (1b')] Ternary on RAII `c ? *other : a` also fail-closed REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ternary_raii_ref(void * h, bool c, UniquePtr<u32> * other) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> & r = c ? *other : a;
  UniquePtr<u32> y = std::move(a);
  r = MakeUnique<u32>(h, 42u);
  return *a + *y;
}
") "unsupported"

-- [P0-15 (1c)] MAY-alias false revival via `if (c) { p = nullptr; }` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_may_alias_null_revive(void * h, bool c) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &a;
  if (c) { p = nullptr; }
  UniquePtr<u32> y = std::move(a);
  *p = MakeUnique<u32>(h, 42u);
  return *a + *y;
}
") "moved-from"

-- [P0-15 (2a)] Field alias `p = &box.m; r = box.m;` after `std::move(box)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder { UniquePtr<u32> m; };
u32 bad_field_alias(void * h) {
  Holder box; box.m = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &box.m;
  UniquePtr<u32> & r = box.m;
  Holder moved = std::move(box);
  return *(*p) + *r + *(moved.m);
}
") "moved-from"

-- [P0-15 (2b)] Field pointer alias `p = &box.m` after `std::move(box)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder { UniquePtr<u32> m; };
u32 bad_field_ptr_alias(void * h) {
  Holder box; box.m = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> * p = &box.m;
  Holder moved = std::move(box);
  return *(*p) + *(moved.m);
}
") "moved-from"

-- [P0-15 (2c)] Field reference alias `r = box.m` after `std::move(box)` REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder { UniquePtr<u32> m; };
u32 bad_field_ref_alias(void * h) {
  Holder box; box.m = MakeUnique<u32>(h, 7u);
  UniquePtr<u32> & r = box.m;
  Holder moved = std::move(box);
  return *r + *(moved.m);
}
") "moved-from"

-- [P0-15 (3)] Ternary pointer `p = c ? &a : &b; std::move(*p);` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_ternary_ptr(void * h, bool c) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = c ? &a : &b;
  UniquePtr<u32> y = std::move(*p);
  return *a + *b + *y;
}
") "moved-from"

-- [P0-15 (4a)] Forward `goto` alias propagation (`p = &b; goto target;`) REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_goto_alias(void * h, bool flag) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  if (flag) { p = &b; goto target; }
  return 0u;
target:
  { UniquePtr<u32> y = std::move(*p); }
  return *b;
}
") "moved-from"

-- [P0-15 (4b)] Indirect pointer rebind `*pp = &b;` followed by `std::move(*p)` REJECTED
#guard errHas (compileCpp0ToC0 "
u32 bad_pp_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  UniquePtr<u32> ** pp = &p;
  *pp = &b;
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- [P0-15 (4c)] Call-site pointer rebind `rebind(&p, &b);` followed by `std::move(*p)` REJECTED
#guard errHas (compileCpp0ToC0 "
void rebind(UniquePtr<u32> ** pp, UniquePtr<u32> * q) { *pp = q; }
u32 bad_call_rebind(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = MakeUnique<u32>(h, 2u);
  UniquePtr<u32> * p = &a;
  rebind(&p, &b);
  UniquePtr<u32> y = std::move(*p);
  return *b + *y;
}
") "moved-from"

-- =========================================================================
-- [P1-19] `StackAllocPrepSummary` deep-store `dUnk` & `localPtsUnk` (2 cases)
-- =========================================================================

-- [P1-19 (1)] Unknown-target `dUnk` in `paramDeepStore` propagates to `addrTakenLocals`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S ** dst; };
void deep_stash(Box * b, S * p) { *(b->dst) = p; }
extern \"C\" Box * pick_box(Box * a);
S * sneak_deep_dunk(S * p) {
  S * slot = nullptr;
  Box bx; bx.dst = &slot;
  deep_stash(pick_box(&bx), p);
  return slot;
}
S * bad_p19_dunk(void) {
  S local = {0};
  return sneak_deep_dunk(&local);
}
") "dangling stack pointer"

-- [P1-19 (2)] Unknown-target `localPtsUnk` on `bx.dst` propagates in `paramDeepStore`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S ** dst; };
void deep_stash(Box * b, S * p) { *(b->dst) = p; }
extern \"C\" S ** pick_slot(S ** a);
S * sneak_deep_pts_unk(S * p) {
  S * slot = nullptr;
  Box bx; bx.dst = pick_slot(&slot);
  deep_stash(&bx, p);
  return slot;
}
S * bad_p19_pts_unk(void) {
  S local = {0};
  return sneak_deep_pts_unk(&local);
}
") "dangling stack pointer"

-- =========================================================================
-- [P1-18] Fail-closed `goto` fixpoint exhaustion (`MoveSemCheck` + `MoveSemHelpers`)
-- =========================================================================

-- [P1-18 (1)] `MoveSemCheck.checkMoveBody` throws fail-closed on goto fixpoint exhaustion
private def r98CheckMoveGotoExhaust : Except String Unit :=
  let uptrTy : QualType := QualType.plain (.uniquePtr (QualType.plain CppType.u32))
  let ptrTy : QualType := QualType.plain (.ptr uptrTy)
  let body : List CppStmt := [
    .decl uptrTy "a" .zeroInit,
    .decl uptrTy "b" .zeroInit,
    .decl ptrTy "p" (.expr (.unary .addrOf (.var "a"))),
    .labelStmt "lbl" (.assign (.var "p") none (.unary .addrOf (.var "b"))),
    .ifStmt (.boolLit true) (.gotoStmt "lbl") none
  ]
  checkMoveBody {} [] body (maxGotoRounds? := some 1)

#guard errHas r98CheckMoveGotoExhaust "move analysis goto/label fixpoint did not converge"

-- [P0-14] Direct `pruneBodyDtors` fixpoint unit guards on exact `goto`-into-loop ASTs
-- (`while`, `doWhile`, `for`): exit dtor MUST remain guarded by `__cpp_alive_b`, NEVER deleted!
private def r98RaiiBoxSym : SymbolTable :=
  let boxCi : ClassInfo := {
    canonName := "RaiiBox", rawName := "RaiiBox", hasUserDtor := true
    dtorMangledName := some "RaiiBox__dtor"
  }
  { classes := ({} : Std.HashMap String ClassInfo).insert "RaiiBox" boxCi }

private def r98HasGuardedBoxDtor : CppStmt → Bool
  | .ifStmt (.var condNm)
      (.block [.exprStmt (.methodCall (.var "b") "RaiiBox__dtor" [])]) none =>
    condNm == "__cpp_alive_b"
  | .block ss => ss.any r98HasGuardedBoxDtor
  | .ifStmt _ t e? => r98HasGuardedBoxDtor t || (e?.map r98HasGuardedBoxDtor |>.getD false)
  | .labelStmt _ inner => r98HasGuardedBoxDtor inner
  | _ => false

private def r98PruneGotoIntoLoopPreservesDtor (loopKind : Nat) : Bool := Id.run do
  let boxTy : QualType := QualType.plain (.structTag ["RaiiBox"] false)
  let bodyBlock : CppStmt := .block [
    mkMarkLive "b",
    .ifStmt (.var "c") (.block [.continueStmt]) none,
    .labelStmt "enter_loop" (mkMarkDead "b")
  ]
  let loopStmt : CppStmt :=
    if loopKind == 0 then .whileStmt (.var "cond") bodyBlock
    else if loopKind == 1 then .doWhileStmt bodyBlock (.var "cond")
    else .forStmt none (some (.var "cond")) none bodyBlock
  let stmts : List CppStmt := [
    .decl boxTy "b" .zeroInit,
    .gotoStmt "enter_loop",
    loopStmt,
    .exprStmt (.methodCall (.var "b") "RaiiBox__dtor" [])
  ]
  (pruneBodyDtors r98RaiiBoxSym [] stmts).any r98HasGuardedBoxDtor

#guard r98PruneGotoIntoLoopPreservesDtor 0 == true
#guard r98PruneGotoIntoLoopPreservesDtor 1 == true
#guard r98PruneGotoIntoLoopPreservesDtor 2 == true

-- [P1-18 (2)] `MoveSemHelpers.pruneBodyDtors` preserves guarded dtors on goto exhaustion!
-- Even when round 1 sees `b` dead (which would delete `b`'s dtor without `forceAllMaybe`),
-- exhausting `maxGotoRounds? := some 1` forces `if (__cpp_alive_b)` guard instead of deleting!
private def r98PruneBodyHasDtorGuard : Bool := Id.run do
  let boxTy : QualType := QualType.plain (.structTag ["RaiiBox"] false)
  let stmts : List CppStmt := [
    .decl boxTy "b" .zeroInit,
    .labelStmt "L" (mkMarkDead "b"),
    .ifStmt (.boolLit true) (.gotoStmt "L") none,
    .exprStmt (.methodCall (.var "b") "RaiiBox__dtor" [])
  ]
  (pruneBodyDtors r98RaiiBoxSym [] stmts (maxGotoRounds? := some 1)).any r98HasGuardedBoxDtor

#guard r98PruneBodyHasDtorGuard == true

end NegativeGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r98_soundness_wf_std3 :
    (∀ f ∈ r98_alias_mod_fns, f.Wf) ∧
    (∀ f ∈ r98_stack_mod_fns, f.Wf) :=
  ⟨r98_alias_mod_fns_wf, r98_stack_mod_fns_wf⟩

#assert_std3 r98_soundness_wf_std3

end LeanQbeTest.T.SoundnessR98Cpp0Test
