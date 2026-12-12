/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.Rep.RcOwned
import LeanQbe.T.Logic.Rep.RecordElab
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
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Logic.Rep.RecordElab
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
# Audit R92 C++0 Soundness Regression Suite (`SoundnessR92Cpp0Test`)

Comprehensive 4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`,
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` linked
with `C0Alloc`, plus `PrintCpp.ppTModule` emission checks), `.rodata` & `Logic/Rep` unit
theorems, fail-closed compile-time negative guards, and `#assert_std3` axiom audit closing
ALL 36 Audit R92 C++0 soundness findings (`P0-9..P0-26`, `P1-10..P1-20`, `P2-15..P2-22`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR92Cpp0Test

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
    throwError "SoundnessR92Cpp0Test leaked arch imports: {arch.toList}"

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
  match LeanQbe.T.interpModuleRoFullAuto m fuel fn argTys retTys args m0
      (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Stackalloc-Free Positive Module (`FlatInterp`, `FastInterp.RB64`, `PrintC`, `PrintCpp`) -/

cpp0_decl! (wf := true, prune_inline := true) r92_fast_mod "
class RegTrack {
private:
  u32 * m_dtors;
public:
  inline RegTrack() : m_dtors(nullptr) {}
  inline RegTrack(u32 * d) : m_dtors(d) {}
  RegTrack(const RegTrack &) = delete;
  RegTrack & operator=(const RegTrack &) = delete;
  inline RegTrack(RegTrack && o) : m_dtors(o.m_dtors) {
    o.m_dtors = nullptr;
  }
  inline RegTrack & operator=(RegTrack && o) {
    if (this != &o) {
      if (m_dtors != nullptr) { *m_dtors += 1u; }
      m_dtors = o.m_dtors;
      o.m_dtors = nullptr;
    }
    return *this;
  }
  inline ~RegTrack() {
    if (m_dtors != nullptr) { *m_dtors += 1u; }
  }
  inline bool alive(void) const { return m_dtors != nullptr; }
  inline u32 score(void) const {
    return static_cast<u32>(reinterpret_cast<u64>(m_dtors) != 0ULL) * 42u;
  }
};

// =========================================================================
// [P0-12] Inline non-static method `hasThisParam` RAII temp & by-value param
// =========================================================================
struct Peeker {
  u32 bias;
  inline Peeker(u32 b) : bias(b) {}
  inline u32 peek(const RegTrack & p) const {
    return p.score() + bias;
  }
};

struct Taker {
  u32 bias;
  inline Taker(u32 b) : bias(b) {}
  inline u32 take(const u32 & tag, UniquePtr<u32> p) const {
    return tag + *p + bias;
  }
};

extern \"C\" u32 test_r92_p0_12_inline_method_raii(void * heap) {
  auto dt = MakeUnique<u32>(heap, 0u);
  auto tag_box = MakeUnique<u32>(heap, 10u);
  Peeker pk(3u);
  Taker tk(5u);
  u32 a = pk.peek(RegTrack(dt.get()));
  if (*dt != 1u) { return 1201u; }
  u32 b = tk.take(*tag_box, MakeUnique<u32>(heap, 42u));
  return a + b; // 45 + 57 = 102
}

// =========================================================================
// [P0-13] LValue RAII temps (`*MakeUnique = 42`, `++*MakeUnique`, `->fld++`)
// =========================================================================
struct PairBox {
  u32 a;
  u32 b;
  inline PairBox() : a(10u), b(20u) {}
};

static (u32, u32) make_pair_u32(u32 x, u32 y) {
  return (x, y);
}

extern \"C\" u32 test_r92_p0_13_lval_temp_and_sbind(void * heap, u32 * dtors) {
  *dtors = 0u;
  *MakeUnique<u32>(heap, 1u) = 42u;
  ++(*MakeUnique<u32>(heap, 1u));
  (*MakeUnique<PairBox>(heap)).a = 30u;
  MakeUnique<PairBox>(heap)->b++;
  auto [x, y] = make_pair_u32(37u, 22u);
  return x + y; // 59
}

// =========================================================================
// [P0-16] Overloaded `fnEdges` & `explicit operator bool()` aliasing
// =========================================================================
struct Mut {
  u32 dummy;
  inline Mut(u32 d) : dummy(d) {}
  inline void run(u64 raw) const {
    *reinterpret_cast<u32 *>(raw) = 99u;
  }
  inline void run(void) const {}
};

u32 r92_probe_overload(const Mut & m, u64 raw, const u32 & probe) {
  u32 a = probe;
  m.run(raw);
  u32 b = probe;
  return a * 100u + b;
}

struct SneakyBool {
  u64 raw;
  inline SneakyBool(u64 r) : raw(r) {}
  explicit operator bool() const {
    *reinterpret_cast<u32 *>(raw) = 99u;
    return true;
  }
};

u32 r92_probe_bool_if(const SneakyBool & sb, const u32 & probe) {
  u32 a = probe;
  if (sb) { return a * 100u + probe; }
  return 0u;
}

u32 r92_probe_bool_not(const SneakyBool & sb, const u32 & probe) {
  u32 a = probe;
  if (!sb) { return 0u; }
  return a * 100u + probe;
}

u32 r92_probe_bool_and(const SneakyBool & sb, const u32 & probe) {
  u32 a = probe;
  bool ok = sb && true;
  return ok ? (a * 100u + probe) : 0u;
}

extern \"C\" u32 test_r92_p0_16_overload_and_bool_alias(u32 * cell, Mut * mp, SneakyBool * sbp) {
  mp->dummy = 1u;
  u64 raw = reinterpret_cast<u64>(cell);
  sbp->raw = raw;
  *cell = 7u;
  u32 r1 = r92_probe_overload(*mp, raw, *cell);
  if (r1 != 799u) { return 1601u; }
  *cell = 7u;
  u32 r2 = r92_probe_bool_if(*sbp, *cell);
  if (r2 != 799u) { return 1602u; }
  *cell = 7u;
  u32 r3 = r92_probe_bool_not(*sbp, *cell);
  if (r3 != 799u) { return 1603u; }
  *cell = 7u;
  u32 r4 = r92_probe_bool_and(*sbp, *cell);
  if (r4 != 799u) { return 1604u; }
  return r1 + r2 + r3 + r4; // 3196
}

// =========================================================================
// [P0-26] Shielded `span<T>` element lvalues (`methodUsesMemThis`, single-eval, mut)
// =========================================================================
struct RegBox {
  u32 v;
  u32 tag;
  inline RegBox() : v(0u), tag(0u) {}
  inline RegBox(u32 x, u32 t) : v(x), tag(t) {}
  inline void bump(u32 d) { v += d; }
  inline u32 read_mem(u64 raw) const {
    *reinterpret_cast<u32 *>(raw) = 77u;
    return v;
  }
};

struct SroaPair {
  u32 a;
  u32 b;
  u32 c;
  inline SroaPair() : a(0u), b(0u), c(0u) {}
  inline SroaPair(u32 x, u32 y, u32 z) : a(x), b(y), c(z) {}
  inline u32 operator()(void) const { return a + b + c; }
};

static u32 sum_sroa_pair(SroaPair p) {
  return p.a + p.b + p.c;
}

static u64 next_idx(u32 * calls) {
  *calls += 1u;
  return 0ULL;
}

extern \"C\" u32 test_r92_p0_26_span_elem_lvals(RegBox * rbuf, SroaPair * sbuf,
    u32 * calls) {
  *calls = 0u;
  rbuf[0] = RegBox(1u, 2u);
  span<RegBox> rsp(rbuf, 1ULL);
  u32 r1 = rsp[0].read_mem(reinterpret_cast<u64>(&rbuf[0].v));
  if (r1 != 77u) { return 2601u; }
  rsp[0].bump(3u);
  if (rbuf[0].v != 80u) { return 2602u; }
  sbuf[0].a = 10u;
  sbuf[0].b = 20u;
  sbuf[0].c = 30u;
  span<SroaPair> ssp(sbuf, 1ULL);
  u32 r2 = sum_sroa_pair(ssp.at(next_idx(calls)));
  if (*calls != 1u || r2 != 60u) { return 2603u; }
  return r1 + rbuf[0].v + r2; // 77 + 80 + 60 = 217
}

// =========================================================================
// [P1-10] SSA-unrolled `InplaceVector::TryPushBack` evaluates `valE` when full / cap=0
// =========================================================================
static u32 inc_and_get(u32 * cnt) {
  *cnt += 1u;
  return *cnt;
}

extern \"C\" u32 test_r92_p1_10_ivec_full_eval(u32 * cnt) {
  *cnt = 0u;
  InplaceVector<u32, 1> v1;
  if (!v1.TryPushBack(10u)) { return 3101u; }
  bool f1 = v1.TryPushBack(inc_and_get(cnt));
  if (f1 || *cnt != 1u) { return 3102u; }
  InplaceVector<u32, 0> v0;
  bool f0 = v0.TryPushBack(inc_and_get(cnt));
  if (f0 || *cnt != 2u) { return 3103u; }
  return v1[0] + *cnt; // 10 + 2 = 12
}

// =========================================================================
// [P1-15] Unevaluated `sizeof(RegTrack(dtors))` does NOT construct/destroy
// =========================================================================
extern \"C\" u32 test_r92_p1_15_uneval_sizeof(u32 * dtors) {
  *dtors = 0u;
  u64 sz = sizeof(RegTrack(dtors));
  if (*dtors != 0u) { return 3501u; }
  return static_cast<u32>(sz); // 8
}

// =========================================================================
// [P1-16] `const u32 & r = cond ? *px : *py;` observes mutation when mem-backed
// =========================================================================
extern \"C\" u32 test_r92_p1_16_ternary_mem_ref(u32 * px, u32 * py, u32 cond) {
  *px = 10u;
  *py = 20u;
  const u32 & r = (cond != 0u) ? *px : *py;
  *px = 77u;
  *py = 88u;
  return r; // 77 if cond != 0, 88 if cond == 0
}

// =========================================================================
// [P1-19] `std::swap` (`__cpp_swap_lhs` `isLVal := true`) on locals & fields
// =========================================================================
extern \"C\" u32 test_r92_p1_19_std_swap(SroaPair * sp) {
  u32 a = 11u;
  u32 b = 29u;
  std::swap(a, b);
  sp->a = 3u;
  sp->b = 7u;
  std::swap(sp->a, sp->b);
  return a * 10u + sp->a; // 290 + 7 = 297
}

// =========================================================================
// [P2-21] Non-RAII shadowed self-binding `u32 r = 10u; { const u32 & r = r; }`
// =========================================================================
extern \"C\" u32 test_r92_p2_21_non_raii_shadow_ref(void) {
  u32 r = 10u;
  u32 out = 0u;
  {
    const u32 & r = r;
    out = r;
  }
  return out; // 10
}

// =========================================================================
// [P2-22] `.logand`/`.logor` RHS transfer temp cleanup on both true & false paths
// =========================================================================
static bool check_uptr_val(UniquePtr<u32> p) {
  return p != nullptr && *p == 19u;
}

extern \"C\" u32 test_r92_p2_22_logand_rref_temp(void * heap, u32 cond_t, u32 cond_f) {
  u32 acc = 0u;
  {
    UniquePtr<u32> a = MakeUnique<u32>(heap, 19u);
    if ((cond_t != 0u) && check_uptr_val(std::move(a))) { acc += 10u; }
  }
  {
    UniquePtr<u32> b = MakeUnique<u32>(heap, 19u);
    if ((cond_f != 0u) && check_uptr_val(std::move(b))) { acc += 100u; }
  }
  {
    UniquePtr<u32> c = MakeUnique<u32>(heap, 19u);
    if ((cond_f != 0u) || check_uptr_val(std::move(c))) { acc += 20u; }
  }
  {
    UniquePtr<u32> d = MakeUnique<u32>(heap, 19u);
    if ((cond_t != 0u) || check_uptr_val(std::move(d))) { acc += 5u; }
  }
  return acc; // 10 + 0 + 20 + 5 = 35
}

// =========================================================================
// [B8 / P1-15] Unevaluated `sizeof(take_val(std::move(p)))` keeps `p` live!
// =========================================================================
static u32 take_uptr_b8(UniquePtr<u32> p) {
  return *p;
}

extern \"C\" u32 test_r92_b8_sizeof_move(void * heap) {
  auto p = MakeUnique<u32>(heap, 42u);
  u64 sz = sizeof(take_uptr_b8(std::move(p)));
  return *p + static_cast<u32>(sz); // 42 + 4 = 46
}

// =========================================================================
// [B9 / P0-13] Multi-return RAII temporary destroyed cleanly (0 leak!)
// =========================================================================
static (u32, u32) make_b9_ret(void * h) {
  return (*MakeUnique<u32>(h, 7u), 9u);
}

extern \"C\" u32 test_r92_b9_multiret_temp(void * heap) {
  auto [a, b] = make_b9_ret(heap);
  return a * 10u + b; // 79
}

// =========================================================================
// [B10 / P0-26] `.sroa` `span<const Tri24>` `sp[0]` passed by value
// =========================================================================
struct Tri24 {
  u64 a;
  u64 b;
  u64 c;
  inline u64 operator()(void) const { return a + b + c; }
};

static u64 sum_tri24(Tri24 t) {
  return t();
}

extern \"C\" u64 test_r92_b10_span_const_sroa(Tri24 * tbuf) {
  tbuf[0].a = 10ULL;
  tbuf[0].b = 20ULL;
  tbuf[0].c = 30ULL;
  span<const Tri24> sp(tbuf, 1ULL);
  Tri24 loc = sp[0];
  return (sum_tri24(sp[0]) + loc.a + loc.b + loc.c) / 2ULL; // 60
}
"

private def r92FastFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r92_fast_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r92FastFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r92FastFullMod).isOk
#guard (PrintC.ppTHeader r92FastFullMod).isOk
#guard (PrintCpp.ppTModule r92FastFullMod).isOk

-- [P0-16] Verify `probe` parameter is `.memPtr` (`i64`), NOT `.valueReg` (`i32`)!
private def fnLastParamIsI64 (fns : List Fn) (nm : String) : Bool :=
  match fns.find? (·.name == nm) with
  | some f => f.as.getLast? == some i64
  | none => false

#guard fnLastParamIsI64 r92_fast_mod_fns "r92_probe_overload"
#guard fnLastParamIsI64 r92_fast_mod_fns "r92_probe_bool_if"
#guard fnLastParamIsI64 r92_fast_mod_fns "r92_probe_bool_not"
#guard fnLastParamIsI64 r92_fast_mod_fns "r92_probe_bool_and"

-- [P2-18] `extern "C"` bodyless callee with non-const ptr forces `const u32 & probe` to `.memPtr`
#guard match lowerCpp0ToLModule "
extern \"C\" void ext_mut(u64 * p);
u32 ext_probe_caller(u64 * p, const u32 & probe) {
  u32 a = probe;
  ext_mut(p);
  return a + probe;
}
" with
  | .ok lmod =>
    match lmod.fns.find? (·.name == "ext_probe_caller") with
    | some f => f.params.getLast?.map (·.ty) == some i64
    | none => false
  | .error _ => false

-- [P0-13] `ClassRaii` structured-binding RAII destruction & discard cleanup + goto guard
#eval show IO Unit from do
  let sbSrc := "
class TrackSB {
  u32 * m_dtors;
public:
  inline TrackSB(u32 * d) : m_dtors(d) {}
  inline ~TrackSB() { if (m_dtors != nullptr) { *m_dtors += 1u; } }
  inline bool alive(void) const { return m_dtors != nullptr; }
};
static (TrackSB, u32) make_sb(u32 * d) { return (TrackSB(d), 11u); }
extern \"C\" u32 test_sb_raii(u32 * dtors) {
  *dtors = 0u;
  u32 acc = 0u;
  { auto [t, m] = make_sb(dtors); if (!t.alive()) { return 901u; } acc += m; }
  if (*dtors != 1u) { return 902u; }
  { auto [_, k] = make_sb(dtors); acc += k; }
  if (*dtors != 2u) { return 903u; }
  return acc;
}
"
  let tu ← match compileCpp0ClassRaii sbSrc {} with
    | .ok t => pure t
    | .error e => throw (IO.userError s!"P0-13 ClassRaii compile failed: {e}")
  let lmod ← match lowerTranslationUnit tu (pruneInline := true) with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"P0-13 lower failed: {e}")
  let tfs ← match lmod.fns.mapM (lFnToTFlatFn []) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError s!"P0-13 toTFlat failed: {e}")
  let fns := tflatFnsToFns tfs
  let m : LeanQbe.T.Module := { fns := topoSortFns fns.length [] fns, externs := [], exits := [] }
  let ((res, ()), _) ← runFlatOn m "test_sb_raii" [i64] [i32] (16#64, ()) (zeroMemRegion 0#64 64)
  assertEqIO res 22#32 "FlatInterp P0-13 ClassRaii struct-bind RAII"

#guard errHas (compileCpp0ClassRaii "
class TrackSB {
  u32 * m_dtors;
public:
  inline TrackSB(u32 * d) : m_dtors(d) {}
  inline ~TrackSB() { if (m_dtors != nullptr) { *m_dtors += 1u; } }
};
static (TrackSB, u32) make_sb(u32 * d) { return (TrackSB(d), 11u); }
u32 bad(u32 * d) {
  goto skip;
  auto [t, m] = make_sb(d);
skip:
  return 0u;
}
" {}) "bypasses initialization"

-- 1.1 `FlatInterp` verification of `r92FastFullMod` + C0Heap 0-leak checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r92FastFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r92Fast c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r12, ()), m1) ← runFlatOn r92FastFullMod "test_r92_p0_12_inline_method_raii"
    [i64] [i32] (h, ()) mh0
  assertEqIO r12 102#32 "FlatInterp P0-12 inline_method_raii"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "P0-12 live_allocs == 0"

  let ((r13, ()), m2) ← runFlatOn r92FastFullMod "test_r92_p0_13_lval_temp_and_sbind"
    [i64, i64] [i32] (h, sc, ()) m1
  assertEqIO r13 59#32 "FlatInterp P0-13 lval_temp_and_sbind"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "P0-13 live_allocs == 0"

  let ((r16, ()), m3) ← runFlatOn r92FastFullMod "test_r92_p0_16_overload_and_bool_alias"
    [i64, i64, i64] [i32] (sc + 16#64, sc + 224#64, sc + 240#64, ()) m2
  assertEqIO r16 3196#32 "FlatInterp P0-16 overload_and_bool_alias"

  let ((r26, ()), m4) ← runFlatOn r92FastFullMod "test_r92_p0_26_span_elem_lvals"
    [i64, i64, i64] [i32] (sc + 32#64, sc + 64#64, sc + 128#64, ()) m3
  assertEqIO r26 217#32 "FlatInterp P0-26 span_elem_lvals"

  let ((r110, ()), m5) ← runFlatOn r92FastFullMod "test_r92_p1_10_ivec_full_eval"
    [i64] [i32] (sc + 144#64, ()) m4
  assertEqIO r110 12#32 "FlatInterp P1-10 ivec_full_eval"

  let ((r115, ()), m6) ← runFlatOn r92FastFullMod "test_r92_p1_15_uneval_sizeof"
    [i64] [i32] (sc + 160#64, ()) m5
  assertEqIO r115 8#32 "FlatInterp P1-15 uneval_sizeof"

  let ((r116t, ()), m7) ← runFlatOn r92FastFullMod "test_r92_p1_16_ternary_mem_ref"
    [i64, i64, i32] [i32] (sc + 176#64, sc + 192#64, 1#32, ()) m6
  assertEqIO r116t 77#32 "FlatInterp P1-16 ternary_mem_ref true"

  let ((r116f, ()), m8) ← runFlatOn r92FastFullMod "test_r92_p1_16_ternary_mem_ref"
    [i64, i64, i32] [i32] (sc + 176#64, sc + 192#64, 0#32, ()) m7
  assertEqIO r116f 88#32 "FlatInterp P1-16 ternary_mem_ref false"

  let ((r119, ()), m10) ← runFlatOn r92FastFullMod "test_r92_p1_19_std_swap"
    [i64] [i32] (sc + 64#64, ()) m8
  assertEqIO r119 297#32 "FlatInterp P1-19 std_swap"

  let ((r221, ()), m11) ← runFlatOn r92FastFullMod "test_r92_p2_21_non_raii_shadow_ref"
    [] [i32] () m10
  assertEqIO r221 10#32 "FlatInterp P2-21 non_raii_shadow_ref"

  let ((r222, ()), m12) ← runFlatOn r92FastFullMod "test_r92_p2_22_logand_rref_temp"
    [i64, i32, i32] [i32] (h, 1#32, 0#32, ()) m11
  assertEqIO r222 35#32 "FlatInterp P2-22 logand_rref_temp"

  let ((rb8, ()), m13) ← runFlatOn r92FastFullMod "test_r92_b8_sizeof_move"
    [i64] [i32] (h, ()) m12
  assertEqIO rb8 46#32 "FlatInterp B8 sizeof_move"

  let ((rb9, ()), m14) ← runFlatOn r92FastFullMod "test_r92_b9_multiret_temp"
    [i64] [i32] (h, ()) m13
  assertEqIO rb9 79#32 "FlatInterp B9 multiret_temp"

  let ((rb10, ()), m15) ← runFlatOn r92FastFullMod "test_r92_b10_span_const_sroa"
    [i64] [i64] (sc + 256#64, ()) m14
  assertEqIO rb10 60#64 "FlatInterp B10 span_const_sroa"
  assertEqIO (loadVal m15 i64 (h + 56#64)) (some 0#64) "r92Fast live_allocs == 0"
  assertEqIO (loadVal m15 i64 (h + 64#64)) (some 0#64) "r92Fast live_bytes == 0"
  assertEqIO (loadVal m15 i32 (h + 76#64)) free0 "r92Fast free_pages restored"

-- 1.2 Unfused & Fused `FastInterp.RB64` runtime parity on `r92FastFullMod`
private def runFastR92 (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt r92FastFullMod
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.RB64 compile failed (fused={fused}): {repr e}")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes r92FastFullMod 0x1000_0000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes: {e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let poolCap : Nat := 65536
  let sc : UInt64 := poolCap.toUInt64
  let m0 := (roBA.data.toList.At 0x1000_0000#64).union (zeroMemRegion 0#64 (poolCap + 1024))
  let (h, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (r12, m2) ← run1 "test_r92_p0_12_inline_method_raii" [h] m1
  assertEqIO r12.toUInt32 102 s!"RB64(fused={fused}) P0-12"
  let (r13, m3) ← run1 "test_r92_p0_13_lval_temp_and_sbind" [h, sc] m2
  assertEqIO r13.toUInt32 59 s!"RB64(fused={fused}) P0-13"
  let (r16, m4) ← run1 "test_r92_p0_16_overload_and_bool_alias" [sc + 16, sc + 224, sc + 240] m3
  assertEqIO r16.toUInt32 3196 s!"RB64(fused={fused}) P0-16"
  let (r26, m5) ← run1 "test_r92_p0_26_span_elem_lvals" [sc + 32, sc + 64, sc + 128] m4
  assertEqIO r26.toUInt32 217 s!"RB64(fused={fused}) P0-26"
  let (r110, m6) ← run1 "test_r92_p1_10_ivec_full_eval" [sc + 144] m5
  assertEqIO r110.toUInt32 12 s!"RB64(fused={fused}) P1-10"
  let (r115, m7) ← run1 "test_r92_p1_15_uneval_sizeof" [sc + 160] m6
  assertEqIO r115.toUInt32 8 s!"RB64(fused={fused}) P1-15"
  let (r116t, m8) ← run1 "test_r92_p1_16_ternary_mem_ref" [sc + 176, sc + 192, 1] m7
  assertEqIO r116t.toUInt32 77 s!"RB64(fused={fused}) P1-16 true"
  let (r116f, m9) ← run1 "test_r92_p1_16_ternary_mem_ref" [sc + 176, sc + 192, 0] m8
  assertEqIO r116f.toUInt32 88 s!"RB64(fused={fused}) P1-16 false"
  let (r119, m11) ← run1 "test_r92_p1_19_std_swap" [sc + 64] m9
  assertEqIO r119.toUInt32 297 s!"RB64(fused={fused}) P1-19"
  let (r221, m12) ← run1 "test_r92_p2_21_non_raii_shadow_ref" [] m11
  assertEqIO r221.toUInt32 10 s!"RB64(fused={fused}) P2-21"
  let (r222, m13) ← run1 "test_r92_p2_22_logand_rref_temp" [h, 1, 0] m12
  assertEqIO r222.toUInt32 35 s!"RB64(fused={fused}) P2-22"
  let (rb8, m14) ← run1 "test_r92_b8_sizeof_move" [h] m13
  assertEqIO rb8.toUInt32 46 s!"RB64(fused={fused}) B8"
  let (rb9, m15) ← run1 "test_r92_b9_multiret_temp" [h] m14
  assertEqIO rb9.toUInt32 79 s!"RB64(fused={fused}) B9"
  let (rb10, _) ← run1 "test_r92_b10_span_const_sroa" [sc + 256] m15
  assertEqIO rb10 60 s!"RB64(fused={fused}) B10"

#eval runFastR92 false
#eval runFastR92 true

/-! ## 2. StackAlloc Positive Module (`FlatInterp`, `PrintC` ASan+UBSan, `PrintCpp`) -/

cpp0_decl! (wf := true, prune_inline := true) r92_stack_mod "
class RegTrackS {
private:
  u32 * m_dtors;
public:
  inline RegTrackS() : m_dtors(nullptr) {}
  inline RegTrackS(u32 * d) : m_dtors(d) {}
  RegTrackS(const RegTrackS &) = delete;
  RegTrackS & operator=(const RegTrackS &) = delete;
  inline RegTrackS(RegTrackS && o) : m_dtors(o.m_dtors) {
    o.m_dtors = nullptr;
  }
  inline RegTrackS & operator=(RegTrackS && o) {
    if (this != &o) {
      if (m_dtors != nullptr) { *m_dtors += 1u; }
      m_dtors = o.m_dtors;
      o.m_dtors = nullptr;
    }
    return *this;
  }
  inline ~RegTrackS() {
    if (m_dtors != nullptr) { *m_dtors += 1u; }
  }
  inline bool alive(void) const { return m_dtors != nullptr; }
};

// =========================================================================
// [P0-14] Memory-backed `InplaceVector<NoDefTrack, 4>` non-default-constructible RAII
// =========================================================================
struct NoDefTrack {
  u32 * m_live;
  u32 * m_dtors;
  u32 m_tag;
  inline NoDefTrack(u32 * l, u32 * d, u32 t) : m_live(l), m_dtors(d), m_tag(t) {
    if (m_live != nullptr) { *m_live += 1u; }
  }
  NoDefTrack(const NoDefTrack &) = delete;
  NoDefTrack & operator=(const NoDefTrack &) = delete;
  inline NoDefTrack(NoDefTrack && o)
      : m_live(o.m_live), m_dtors(o.m_dtors), m_tag(o.m_tag) {
    o.m_live = nullptr;
    o.m_dtors = nullptr;
    o.m_tag = 0u;
  }
  inline NoDefTrack & operator=(NoDefTrack && o) {
    if (this != &o) {
      if (m_dtors != nullptr) {
        *m_live -= 1u;
        *m_dtors += 1u;
      }
      m_live = o.m_live;
      m_dtors = o.m_dtors;
      m_tag = o.m_tag;
      o.m_live = nullptr;
      o.m_dtors = nullptr;
      o.m_tag = 0u;
    }
    return *this;
  }
  inline ~NoDefTrack() {
    if (m_dtors != nullptr) {
      *m_live -= 1u;
      *m_dtors += 1u;
    }
  }
};

extern \"C\" u32 test_r92_p0_14_ivec_nodef_raii(u32 * live, u32 * dtors) {
  *live = 0u;
  *dtors = 0u;
  u32 tag_sum = 0u;
  {
    InplaceVector<NoDefTrack, 4> v;
    NoDefTrack a(live, dtors, 10u);
    NoDefTrack b(live, dtors, 20u);
    if (!v.TryPushBack(std::move(a))) { return 1401u; }
    if (!v.TryPushBack(std::move(b))) { return 1402u; }
    if (*live != 2u || *dtors != 0u) { return 1403u; }
    v.PopBack();
    if (*live != 1u || *dtors != 1u || v.size() != 1ULL) { return 1404u; }
    NoDefTrack c(live, dtors, 30u);
    if (!v.TryPushBack(std::move(c))) { return 1405u; }
    v.Shrink(1ULL);
    if (*live != 1u || *dtors != 2u || v.size() != 1ULL) { return 1406u; }
    NoDefTrack d(live, dtors, 40u);
    if (!v.TryPushBack(std::move(d))) { return 1407u; }
    v.clear();
    if (*live != 0u || *dtors != 4u || v.size() != 0ULL) { return 1408u; }
    NoDefTrack e(live, dtors, 50u);
    if (!v.TryPushBack(std::move(e))) { return 1409u; }
    InplaceVector<NoDefTrack, 4> v2 = std::move(v);
    if (v2.size() != 1ULL || *live != 1u || *dtors != 4u) { return 1410u; }
    InplaceVector<NoDefTrack, 4> v3;
    NoDefTrack f(live, dtors, 60u);
    if (!v3.TryPushBack(std::move(f))) { return 1411u; }
    v3 = std::move(v2);
    if (v3.size() != 1ULL || *live != 1u || *dtors != 5u) { return 1412u; }
    tag_sum = v3[0].m_tag; // 50
  }
  if (*live != 0u || *dtors != 6u) { return 1413u; }
  return tag_sum + *dtors; // 50 + 6 = 56
}

// =========================================================================
// [P0-25] `addrTaken` moved-from local refilled via `*pp` & NRVO unwind refill
// =========================================================================
static u32 consume_uptr_s(UniquePtr<u32> p) {
  return *p;
}

struct RefillResetter {
  UniquePtr<u32> * m_p;
  void * m_h;
  inline RefillResetter(UniquePtr<u32> * p, void * h) : m_p(p), m_h(h) {}
  inline ~RefillResetter() {
    *m_p = MakeUnique<u32>(m_h, 33u);
  }
};

static UniquePtr<u32> make_nrvo_refill(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 44u);
  RefillResetter rr(&p, h);
  return std::move(p);
}

extern \"C\" u32 test_r92_p0_25_addrtaken_refill(void * heap) {
  u32 acc = 0u;
  {
    UniquePtr<u32> p = MakeUnique<u32>(heap, 11u);
    UniquePtr<u32> * pp = &p;
    acc += consume_uptr_s(std::move(p));
    *pp = MakeUnique<u32>(heap, 22u);
    acc += *(*pp);
  }
  {
    UniquePtr<u32> q = make_nrvo_refill(heap);
    if (q == nullptr || *q != 44u) { return 2501u; }
    acc += *q;
  }
  return acc; // 11 + 22 + 44 = 77
}

// =========================================================================
// [P1-12] Nested `[=]` lambda snapshots outer mutable capture by value
// =========================================================================
extern \"C\" u32 test_r92_p1_12_nested_val_lambda(void) {
  u32 x = 10u;
  auto outer = [x]() mutable {
    auto inner = [=]() { return x; };
    x = 99u;
    return inner() * 100u + x;
  };
  return outer(); // 1099
}

// =========================================================================
// [P1-17] Local RAII array `RegTrackS scratch[1]` inside move ctor & move assign
// =========================================================================
struct ArrMoveCls {
  u32 * m_d;
  u32 m_tag;
  inline ArrMoveCls() : m_d(nullptr), m_tag(0u) {}
  inline ArrMoveCls(u32 * d, u32 t) : m_d(d), m_tag(t) {}
  ArrMoveCls(const ArrMoveCls &) = delete;
  ArrMoveCls & operator=(const ArrMoveCls &) = delete;
  inline ArrMoveCls(ArrMoveCls && o) : m_d(o.m_d), m_tag(o.m_tag) {
    RegTrackS scratch[1];
    scratch[0] = RegTrackS(o.m_d);
    o.m_d = nullptr;
    o.m_tag = 0u;
  }
  inline ArrMoveCls & operator=(ArrMoveCls && o) {
    if (this != &o) {
      if (m_d != nullptr) { *m_d += 1u; }
      RegTrackS scratch[1];
      scratch[0] = RegTrackS(o.m_d);
      m_d = o.m_d;
      m_tag = o.m_tag;
      o.m_d = nullptr;
      o.m_tag = 0u;
    }
    return *this;
  }
  inline ~ArrMoveCls() {
    if (m_d != nullptr) { *m_d += 1u; }
  }
};

extern \"C\" u32 test_r92_p1_17_move_ctor_local_raii_arr(u32 * dtors) {
  *dtors = 0u;
  u32 tag = 0u;
  {
    ArrMoveCls a(dtors, 41u);
    ArrMoveCls b = std::move(a);
    // scratch[0] inside move ctor MUST have been destroyed before ctor exited!
    if (*dtors != 1u) { return 3701u; }
    ArrMoveCls c;
    c = std::move(b);
    // scratch[0] inside move assign MUST have been destroyed before assign exited!
    if (*dtors != 2u) { return 3702u; }
    tag = c.m_tag;
  }
  if (*dtors != 3u) { return 3703u; }
  return tag + *dtors; // 41 + 3 = 44
}

// =========================================================================
// [P1-20] Shadowing self-move `T x = std::move(x);` on addrTaken .sroa & .memOnly
// =========================================================================
struct SelfSroa {
  u32 * m_d;
  void * m_self;
  inline SelfSroa() : m_d(nullptr), m_self(nullptr) {}
  inline SelfSroa(u32 * d) : m_d(d), m_self(nullptr) {}
  SelfSroa(const SelfSroa &) = delete;
  SelfSroa & operator=(const SelfSroa &) = delete;
  inline SelfSroa(SelfSroa && o) : m_d(o.m_d), m_self(this) {
    o.m_d = nullptr;
  }
  inline ~SelfSroa() {
    if (m_d != nullptr) { *m_d += 1u; }
  }
};

struct SelfMem {
  u32 * m_d;
  void * m_self;
  u64 m_pad[2];
  inline SelfMem() : m_d(nullptr), m_self(nullptr) {
    m_pad[0] = 0ULL; m_pad[1] = 0ULL;
  }
  inline SelfMem(u32 * d) : m_d(d), m_self(nullptr) {
    m_pad[0] = 1ULL; m_pad[1] = 2ULL;
  }
  SelfMem(const SelfMem &) = delete;
  SelfMem & operator=(const SelfMem &) = delete;
  inline SelfMem(SelfMem && o) : m_d(o.m_d), m_self(this) {
    m_pad[0] = o.m_pad[0]; m_pad[1] = o.m_pad[1];
    o.m_d = nullptr;
  }
  inline ~SelfMem() {
    if (m_d != nullptr) { *m_d += 1u; }
  }
};

extern \"C\" u32 test_r92_p1_20_shadow_self_move_this(u32 * dtors) {
  *dtors = 0u;
  {
    SelfSroa x(dtors);
    void * p_outer = &x;
    {
      SelfSroa x = std::move(x);
      if (x.m_self != &x || x.m_self == p_outer) { return 4001u; }
    }
    if (*dtors != 1u) { return 4002u; }
  }
  if (*dtors != 1u) { return 4003u; }
  {
    SelfMem y(dtors);
    void * p_outer = &y;
    {
      SelfMem y = std::move(y);
      if (y.m_self != &y || y.m_self == p_outer) { return 4004u; }
    }
    if (*dtors != 2u) { return 4005u; }
  }
  if (*dtors != 2u) { return 4006u; }
  return 20u + *dtors; // 22
}

// =========================================================================
// [P2-15] `InplaceVector` with struct `fieldDefaults` runs defaults properly
// =========================================================================
struct DefVal {
  u32 x = 42u;
};

extern \"C\" u32 test_r92_p2_15_ivec_field_defaults(void) {
  InplaceVector<DefVal, 2> dv;
  if (!dv.TryPushBack(DefVal())) { return 4501u; }
  return dv[0].x; // 42
}

// =========================================================================
// [B11 / P0-14] Non-zero sentinel RAII `FdGuard` & move-constructible-only in IVec
// =========================================================================
struct FdGuard {
  i32 m_fd;
  u32 * m_closes;
  u32 * m_bad_zero;
  inline FdGuard(i32 fd, u32 * closes, u32 * bad_zero)
      : m_fd(fd), m_closes(closes), m_bad_zero(bad_zero) {}
  FdGuard(const FdGuard &) = delete;
  FdGuard & operator=(const FdGuard &) = delete;
  FdGuard & operator=(FdGuard &&) = delete;
  inline FdGuard(FdGuard && o)
      : m_fd(o.m_fd), m_closes(o.m_closes), m_bad_zero(o.m_bad_zero) {
    o.m_fd = -1;
    o.m_closes = nullptr;
    o.m_bad_zero = nullptr;
  }
  inline ~FdGuard() {
    if (m_fd >= 0 && m_closes != nullptr) {
      if (m_fd == 0 && m_bad_zero != nullptr) { *m_bad_zero += 1u; }
      *m_closes += 1u;
    }
  }
};

extern \"C\" u32 test_r92_b11_ivec_fd_sentinel(u32 * closes, u32 * bad_zero) {
  *closes = 0u;
  *bad_zero = 0u;
  i32 sum_fd = 0;
  {
    InplaceVector<FdGuard, 3> v;
    FdGuard f1(3, closes, bad_zero);
    FdGuard f2(4, closes, bad_zero);
    if (!v.TryPushBack(std::move(f1))) { return 5101u; }
    if (!v.TryPushBack(std::move(f2))) { return 5102u; }
    v.PopBack();
    if (*closes != 1u || *bad_zero != 0u) { return 5103u; }
    FdGuard f3(5, closes, bad_zero);
    if (!v.TryPushBack(std::move(f3))) { return 5104u; }
    InplaceVector<FdGuard, 3> v2 = std::move(v);
    if (v2.size() != 2ULL || *closes != 1u || *bad_zero != 0u) { return 5105u; }
    sum_fd = v2[0].m_fd + v2[1].m_fd; // 3 + 5 = 8
  }
  if (*closes != 3u || *bad_zero != 0u) { return 5106u; }
  return static_cast<u32>(sum_fd) * 10u + *closes; // 83
}

// =========================================================================
// [P1-18] `.fnPtr` taking `T &&` with synchronized `sigKey` (`callTable`)
// =========================================================================
static u32 sink_rref_s(RegTrackS && th) {
  RegTrackS owned = std::move(th);
  return owned.alive() ? 33u : 0u;
}

extern \"C\" u32 test_r92_p1_18_fnptr_rref(u32 * dtors) {
  *dtors = 0u;
  u32 (*fp)(RegTrackS &&) = sink_rref_s;
  u32 out = 0u;
  {
    RegTrackS th(dtors);
    out = fp(std::move(th));
    if (*dtors != 1u) { return 3801u; }
  }
  if (*dtors != 1u) { return 3802u; }
  return out; // 33
}

// =========================================================================
// [B13 / P1-16] Mixed mem/reg ternary `const u32 & r = cond ? *px : y;`
// =========================================================================
extern \"C\" u32 test_r92_b13_mixed_ternary_ref(u32 * px, u32 cond) {
  *px = 10u;
  u32 y = 25u;
  const u32 & r = (cond != 0u) ? *px : y;
  *px = 88u;
  return r; // 88 if cond != 0, 25 if cond == 0
}
"

private def r92StackFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r92_stack_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r92StackFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r92StackFullMod).isOk
#guard (PrintC.ppTHeader r92StackFullMod).isOk
#guard (PrintCpp.ppTModule r92StackFullMod).isOk

-- 2.1 `FlatInterp` parity on `r92StackFullMod` + C0Heap 0-leak checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r92StackFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r92Stack c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r14, ()), m1) ← runFlatOn r92StackFullMod "test_r92_p0_14_ivec_nodef_raii"
    [i64, i64] [i32] (sc, sc + 16#64, ()) mh0
  assertEqIO r14 56#32 "FlatInterp P0-14 ivec_nodef_raii"

  let ((r25, ()), m2) ← runFlatOn r92StackFullMod "test_r92_p0_25_addrtaken_refill"
    [i64] [i32] (h, ()) m1
  assertEqIO r25 77#32 "FlatInterp P0-25 addrtaken_refill"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "P0-25 live_allocs == 0"

  let ((r112, ()), m3) ← runFlatOn r92StackFullMod "test_r92_p1_12_nested_val_lambda"
    [] [i32] () m2
  assertEqIO r112 1099#32 "FlatInterp P1-12 nested_val_lambda"

  let ((r117, ()), m4) ← runFlatOn r92StackFullMod "test_r92_p1_17_move_ctor_local_raii_arr"
    [i64] [i32] (sc + 32#64, ()) m3
  assertEqIO r117 44#32 "FlatInterp P1-17 move_ctor_local_raii_arr"

  let ((r120, ()), m5) ← runFlatOn r92StackFullMod "test_r92_p1_20_shadow_self_move_this"
    [i64] [i32] (sc + 48#64, ()) m4
  assertEqIO r120 22#32 "FlatInterp P1-20 shadow_self_move_this"

  let ((r215, ()), m6) ← runFlatOn r92StackFullMod "test_r92_p2_15_ivec_field_defaults"
    [] [i32] () m5
  assertEqIO r215 42#32 "FlatInterp P2-15 ivec_field_defaults"

  let ((rb11, ()), m7) ← runFlatOn r92StackFullMod "test_r92_b11_ivec_fd_sentinel"
    [i64, i64] [i32] (sc + 64#64, sc + 80#64, ()) m6
  assertEqIO rb11 83#32 "FlatInterp B11 ivec_fd_sentinel"

  let ((rb13t, ()), m8) ← runFlatOn r92StackFullMod "test_r92_b13_mixed_ternary_ref"
    [i64, i32] [i32] (sc + 96#64, 1#32, ()) m7
  assertEqIO rb13t 88#32 "FlatInterp B13 mixed_ternary_ref true"

  let ((rb13f, ()), m9) ← runFlatOn r92StackFullMod "test_r92_b13_mixed_ternary_ref"
    [i64, i32] [i32] (sc + 96#64, 0#32, ()) m8
  assertEqIO rb13f 25#32 "FlatInterp B13 mixed_ternary_ref false"

  let ((r118, ()), m10) ← runFlatOn r92StackFullMod "test_r92_p1_18_fnptr_rref"
    [i64] [i32] (sc + 208#64, ()) m9
  assertEqIO r118 33#32 "FlatInterp P1-18 fnptr_rref"
  assertEqIO (loadVal m10 i64 (h + 56#64)) (some 0#64) "r92Stack live_allocs == 0"
  assertEqIO (loadVal m10 i64 (h + 64#64)) (some 0#64) "r92Stack live_bytes == 0"
  assertEqIO (loadVal m10 i32 (h + 76#64)) free0 "r92Stack free_pages restored"

-- 2.2 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r92AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r92_fast.h\"\n" ++
  "#include \"r92_stack.h\"\n\n" ++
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
  "  for (unsigned it = 0u; it < 100u; it++) {\n" ++
  "    ASSERT(test_r92_p0_12_inline_method_raii(h) == 102u);\n" ++
  "    ASSERT(test_r92_p0_13_lval_temp_and_sbind(h, sc) == 59u);\n" ++
  "    ASSERT(test_r92_p0_16_overload_and_bool_alias(" ++
  "sc + 16ULL, sc + 224ULL, sc + 240ULL) == 3196u);\n" ++
  "    ASSERT(test_r92_p0_26_span_elem_lvals(sc + 32ULL, sc + 64ULL, sc + 128ULL) == 217u);\n" ++
  "    ASSERT(test_r92_p1_10_ivec_full_eval(sc + 144ULL) == 12u);\n" ++
  "    ASSERT(test_r92_p1_15_uneval_sizeof(sc + 160ULL) == 8u);\n" ++
  "    ASSERT(test_r92_p1_16_ternary_mem_ref(sc + 176ULL, sc + 192ULL, 1u) == 77u);\n" ++
  "    ASSERT(test_r92_p1_16_ternary_mem_ref(sc + 176ULL, sc + 192ULL, 0u) == 88u);\n" ++
  "    ASSERT(test_r92_p1_18_fnptr_rref(sc + 208ULL) == 33u);\n" ++
  "    ASSERT(test_r92_p1_19_std_swap(sc + 64ULL) == 297u);\n" ++
  "    ASSERT(test_r92_p2_21_non_raii_shadow_ref() == 10u);\n" ++
  "    ASSERT(test_r92_p2_22_logand_rref_temp(h, 1u, 0u) == 35u);\n" ++
  "    ASSERT(test_r92_b8_sizeof_move(h) == 46u);\n" ++
  "    ASSERT(test_r92_b9_multiret_temp(h) == 79u);\n" ++
  "    ASSERT(test_r92_b10_span_const_sroa(sc + 256ULL) == 60ULL);\n" ++
  "    ASSERT(test_r92_p0_14_ivec_nodef_raii(sc, sc + 16ULL) == 56u);\n" ++
  "    ASSERT(test_r92_p0_25_addrtaken_refill(h) == 77u);\n" ++
  "    ASSERT(test_r92_p1_12_nested_val_lambda() == 1099u);\n" ++
  "    ASSERT(test_r92_p1_17_move_ctor_local_raii_arr(sc + 32ULL) == 44u);\n" ++
  "    ASSERT(test_r92_p1_20_shadow_self_move_this(sc + 48ULL) == 22u);\n" ++
  "    ASSERT(test_r92_p2_15_ivec_field_defaults() == 42u);\n" ++
  "    ASSERT(test_r92_b11_ivec_fd_sentinel(sc + 64ULL, sc + 80ULL) == 83u);\n" ++
  "    ASSERT(test_r92_b13_mixed_ternary_ref(sc + 96ULL, 1u) == 88u);\n" ++
  "    ASSERT(test_r92_b13_mixed_ternary_ref(sc + 96ULL, 0u) == 25u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R92_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let fastC ← match PrintC.ppTModule r92FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let fastH ← match PrintC.ppTHeader r92FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackOnlyMod : LeanQbe.T.Module := {
    fns := r92_stack_mod_fns
    externs := c0AllocMod.fns.map fun f => { name := f.name, as := f.as, rs := f.rs }
    exits := ["c0_abort"]
  }
  let stackC ← match PrintC.ppTModule stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackH ← match PrintC.ppTHeader stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r92_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r92_fast.h") fastH
    IO.FS.writeFile (dir / "r92_fast.c") fastC
    IO.FS.writeFile (dir / "r92_stack.h") stackH
    IO.FS.writeFile (dir / "r92_stack.c") stackC
    IO.FS.writeFile (dir / "driver.c") r92AsanDriver
    let bin := dir / "r92_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r92_fast.c").toString, (dir / "r92_stack.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R92_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. `.rodata` Shadowing (`P0-17`, `P2-16`) & `Logic/Rep` (`P1-14`, `P2-19`, `P2-20`) -/

cpp0_rodata_decl! (wf := true) r92_rodata_mod "
struct Pair {
  u32 a;
  u32 b;
};

static const Pair k = { 10u, 20u };

struct ShadowS {
  Pair k;
  inline ShadowS(u32 x, u32 y) { k.a = x; k.b = y; }
  inline u32 get(void) const { return k.a; }
  u32 get_ool(void) const;
};

u32 ShadowS::get_ool(void) const { return k.a; }

struct BaseK {
  Pair k;
  inline BaseK(u32 x, u32 y) { k.a = x; k.b = y; }
};

struct DerivedK : BaseK {
  inline DerivedK(u32 x, u32 y) : BaseK(x, y) {}
  inline u32 f(void) const { return k.a; }
};

u32 ro_direct_k(void) { return k.a + k.b; }
u64 ro_sizeof_k(void) { return sizeof(k); }
u32 ro_shadow_param(Pair k) { return k.a; }
u32 ro_shadow_param_entry(void) {
  Pair p;
  p.a = 99u;
  p.b = 88u;
  return ro_shadow_param(p);
}
u64 ro_shadow_local(void) {
  u8 k = 0u;
  return sizeof(k);
}
u32 ro_shadow_member(void) {
  ShadowS s(77u, 88u);
  return s.get();
}
u32 ro_shadow_ool_and_derived(void) {
  ShadowS s(61u, 1u);
  DerivedK d(55u, 2u);
  return s.get_ool() + d.f(); // 61 + 55 = 116
}
u32 ro_shadow_for(void) {
  u32 sum = 0u;
  for (u32 k = 1u; k <= 3u; ++k) { sum += k; }
  return sum;
}
u64 ro_sizeof_paren_str(void) {
  return sizeof((\"abc\")) * 10ULL + sizeof(((\"abc\")));
}
"

#eval show IO Unit from do
  let roSt ← match RoState.ofModule 0x4000_0000#64 r92_rodata_mod_module with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"RoState.ofModule failed: {e}")
  let runRo (fn : Sym) (as rs : List Ty) (args : Tup Val as) : IO (Tup Val rs) :=
    match interpModuleRo r92_rodata_mod_module roSt 200000 fn as rs args ∅ with
    | .ok r _ => pure r
    | .ub => throw (IO.userError s!"r92_rodata_mod {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"r92_rodata_mod {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"r92_rodata_mod {fn}: exit {f}")
  let (rDir, ()) ← runRo "ro_direct_k" [] [i32] ()
  assertEqIO rDir 30#32 "P0-17 ro_direct_k"
  let (rSz, ()) ← runRo "ro_sizeof_k" [] [i64] ()
  assertEqIO rSz 8#64 "P0-17 ro_sizeof_k"
  let (rPar, ()) ← runRo "ro_shadow_param_entry" [] [i32] ()
  assertEqIO rPar 99#32 "P0-17 ro_shadow_param"
  let (rLoc, ()) ← runRo "ro_shadow_local" [] [i64] ()
  assertEqIO rLoc 1#64 "P0-17 ro_shadow_local"
  let (rMem, ()) ← runRo "ro_shadow_member" [] [i32] ()
  assertEqIO rMem 77#32 "P0-17 ro_shadow_member"
  let (rOol, ()) ← runRo "ro_shadow_ool_and_derived" [] [i32] ()
  assertEqIO rOol 116#32 "B12 ro_shadow_ool_and_derived"
  let (rFor, ()) ← runRo "ro_shadow_for" [] [i32] ()
  assertEqIO rFor 6#32 "P0-17 ro_shadow_for"
  let (rStr, ()) ← runRo "ro_sizeof_paren_str" [] [i64] ()
  assertEqIO rStr 44#64 "P2-16 ro_sizeof_paren_str"

-- [B12 / M5 / P0-17] Block-shadowed `::Pair k` stays shadowed across `if`/`else`
#guard match preprocessCpp0Rodata "
struct Pair { u32 a; u32 b; };
static const Pair k = { 10u, 20u };
u32 f(Pair p) { ::Pair k = p; if (k.a > 0u) { return k.a; } else { return k.a; } }
u32 g(void) { return k.a; }
" with
  | .ok res => strHas res.src "else { return k.a; }" && strHas res.src "k__ro_bytes"
  | .error _ => false

-- [P1-14] `Logic/Rep/RecordElab` FP fields & `>8B` union alignment
namespace R92RepCheck
  cpp0_record_bytes! [F64Wrap, F64Pair, Union16] "
  struct F64Wrap { f64 v; };
  struct F64Pair { f64 a; u64 b; };
  union Union16 { u64 w; u8 buf[16]; };
  "
  c0_rep_of_record! F64Wrap
  c0_rep_of_record! F64Pair
  c0_rep_of_record! Union16
end R92RepCheck

theorem r92_p1_14_rep_abi_check :
    R92RepCheck.F64Wrap.rep.abi = AbiClass.memOnly ∧
    R92RepCheck.F64Pair.rep.abi = AbiClass.memOnly ∧
    R92RepCheck.Union16.rep.align = 8 ∧
    R92RepCheck.Union16.rep.abi = AbiClass.memOnly :=
  ⟨rfl, rfl, rfl, rfl⟩

-- [P2-19] `RcOwned` `LeanObjHdr.kind` for `rc >= 2^31` consistent with `isShared = false`
#guard (LeanObjHdr.mk 0x80000000#32 0#16 0#8 0#8).isShared == false
#guard (LeanObjHdr.mk 0x80000000#32 0#16 0#8 0#8).kind == .persistent

theorem r92_p2_19_rc_kind :
    (LeanObjHdr.mk 0x80000000#32 0#16 0#8 0#8).isShared = false ∧
    (LeanObjHdr.mk 0x80000000#32 0#16 0#8 0#8).kind = .persistent :=
  ⟨by decide, by decide⟩

-- [P2-20] `Slice` `fixedBufBytes` `Nat.lcm 8` & `FixedBufAt.of_record_padded_tail`
#guard fixedBufBytes 12 1 12 == 24
#guard fixedBufBytes 16 1 16 == 32
#guard fixedBufBytes 8 4 8 == 40

theorem r92_p2_20_padded_tail_typecheck {α : Type} (R : BytesRep α) {N : Nat}
    (pBuf : BitVec 64) (data : FC.C0Arr α N) (padBytes tailBytes : List UInt8) (len : BitVec 64)
    (hf : FixedBufFits R N pBuf) (hlen : len.toNat ≤ N)
    (hpad : padBytes.length = fixedBufLenOff R.size N - R.size * N)
    (htail : tailBytes.length = fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))
    {m : Mem 64}
    (hm : bytes pBuf
      (FC.c0ArrToBytes R.toBytes data ++
        (padBytes ++ (Int.toBytes 8 len.toInt ++ tailBytes))) m) :
    FixedBufAt R N pBuf (data.toList.take len.toNat) m :=
  FixedBufAt.of_record_padded_tail R pBuf data padBytes tailBytes len hf hlen hpad htail hm

/-! ## 4. Fail-Closed Compile-Time Negative Guards (ALL Audit R92 Exploit PoCs) -/

section NegativeGuards

-- [P0-9 (a)] Interprocedural escape via `stash(caller_out, &local);` in `.exprStmt` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
void stash(S ** dst, S * p) { *dst = p; }
void bad(S ** caller_out) {
  S local = {0};
  stash(caller_out, &local);
}
") "dangling pointer"

-- [P0-9 (b)] Same-function UAF via method call `b.set(&inner);` in `.exprStmt` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box {
  S * p;
  void set(S * q) { p = q; }
};
S * bad(void) {
  Box b = {0};
  {
    S inner = {0};
    b.set(&inner);
  }
  return b.p;
}
") "use-after-scope"

-- [P0-10 (a)] Indirect pointer-to-pointer escape `*pp = &local;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S local = {0};
  S * out = nullptr;
  S ** pp = &out;
  *pp = &local;
  return out;
}
") "dangling stack pointer"

-- [P0-10 (b)] Same-function UAF via `pp[0] = &inner;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S * out = nullptr;
  {
    S inner = {0};
    S ** pp = &out;
    pp[0] = &inner;
  }
  return out;
}
") "use-after-scope"

-- [P0-10 (c)] Ternary pointer alias `bp = (0 ? &inner_b : &outer); bp->p = &inner;` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
S * bad(void) {
  Box outer = {0};
  {
    S inner = {0};
    Box inner_b = {0};
    Box * bp = (0 ? &inner_b : &outer);
    bp->p = &inner;
  }
  return outer.p;
}
") "use-after-scope"

-- [P0-10 (d)] `da7017183` bypasses (`*pp_inner = &inner`, `Box & r = *bp_outer; r.p = &inner`)
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S * out = nullptr;
  {
    S inner = {0};
    S ** pp_inner = &out;
    *pp_inner = &inner;
  }
  return out;
}
") "use-after-scope"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
S * bad(void) {
  Box outer = {0};
  Box * bp_outer = &outer;
  {
    S inner = {0};
    Box & r = *bp_outer;
    r.p = &inner;
  }
  return outer.p;
}
") "use-after-scope"

-- [P0-11 (a)] Backward `goto loop;` stack-pointer escape REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S s = {0};
  S * p = nullptr;
  S * q = nullptr;
  u32 n = 0u;
loop:
  p = q;
  q = &s;
  n += 1u;
  if (n < 2u) { goto loop; }
  return p;
}
") "dangling stack pointer"

-- [P0-11 (b)] User method `w.get_p()` returning stack ptr REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Wrap {
  S * p;
  Wrap(S * q) : p(q) {}
  S * get_p(void) const { return p; }
};
S * bad(void) {
  S s = {0};
  Wrap w(&s);
  return w.get_p();
}
") "dangling stack pointer"

-- [P0-11 (c)] Compound assign `u += reinterpret_cast<u64>(&s)` escape REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S s = {0};
  u64 u = 0ULL;
  u += reinterpret_cast<u64>(&s);
  return reinterpret_cast<S *>(u);
}
") "dangling stack pointer"

-- [P0-11 (d)] Integer copy `u64 v = u; return reinterpret_cast<S *>(v);` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S s = {0};
  u64 u = reinterpret_cast<u64>(&s);
  u64 v = u;
  return reinterpret_cast<S *>(v);
}
") "dangling stack pointer"

-- [P0-11 (e)] Bitwise `| 0ULL` and double-neg `0ULL - (0ULL - ...)` escape REJECTED!
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S s = {0};
  u64 u = reinterpret_cast<u64>(&s) | 0ULL;
  return reinterpret_cast<S *>(u);
}
") "dangling stack pointer"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(void) {
  S s = {0};
  u64 u = 0ULL - (0ULL - reinterpret_cast<u64>(&s));
  return reinterpret_cast<S *>(u);
}
") "dangling stack pointer"

-- [P0-15 (a, b, c)] Unhoistable SROA temp receiver in `while`, `&&`, and `for` cond REJECTED!
#guard errHas (compileCpp0ToC0 "
struct State {
  u32 a; u32 b; u32 c;
  State(u32 x) : a(x), b(0u), c(0u) {}
  bool nonzero(void) const { return a != 0u; }
};
State next_state(u32 * cnt) { *cnt += 1u; return State(*cnt < 2u ? 1u : 0u); }
u32 bad(u32 * cnt) {
  while (next_state(cnt).nonzero()) {}
  return *cnt;
}
") "cannot hoist temporary SROA receiver"

#guard errHas (compileCpp0ToC0 "
struct State {
  u32 a; u32 b; u32 c;
  State(u32 x) : a(x), b(0u), c(0u) {}
  bool nonzero(void) const { return a != 0u; }
};
State next_state(u32 * cnt) { *cnt += 1u; return State(1u); }
bool bad(u32 * cnt) {
  return false && next_state(cnt).nonzero();
}
") "cannot hoist temporary SROA receiver"

#guard errHas (compileCpp0ToC0 "
struct State {
  u32 a; u32 b; u32 c;
  State(u32 x) : a(x), b(0u), c(0u) {}
  bool nonzero(void) const { return a != 0u; }
};
State next_state(u32 * cnt) { *cnt += 1u; return State(*cnt < 2u ? 1u : 0u); }
u32 bad(u32 * cnt) {
  for (u32 i = 0u; next_state(cnt).nonzero(); ++i) {}
  return *cnt;
}
") "cannot hoist temporary SROA receiver"

-- [P0-18 (a, b)] Unified `MoveConflictKey` across `p[0]`, `p[0].m_p`, `*(p + 0)` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(UniquePtr<u32> * p) {
  return *(p[0]) + consume(std::move(*p));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
struct Box { UniquePtr<u32> m_p; };
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(Box * p) {
  return *(p[0].m_p) + consume(std::move(p->m_p));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(UniquePtr<u32> * p) {
  return *(*(p + 0)) + consume(std::move(*p));
}
") "cannot read and std::move"

-- [P0-19 (a, b, c)] `MoveAliasMap` ref / ptr / capturing-lambda alias + move REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 take_two(u32 v, UniquePtr<u32> p) { return v + *p; }
u32 bad(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  UniquePtr<u32> & r = p;
  return take_two(*r, std::move(p));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
u32 take_two(u32 v, UniquePtr<u32> p) { return v + *p; }
u32 bad(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  UniquePtr<u32> * pp = &p;
  return take_two(**pp, std::move(p));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
u32 invoke2(cpp0::function_ref<u32()> f, UniquePtr<u32> p) { return f() + *p; }
u32 bad(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  auto lam = [&p]() { return *p; };
  return invoke2(lam, std::move(p));
}
") "cannot read and std::move"

-- [P0-20 (a, b)] Symmetric `consume(std::move(sp[0])) + *(sp[0])` & multi-return REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(span<UniquePtr<u32>> sp) {
  return consume(std::move(sp[0])) + *(sp[0]);
}
") "cannot std::move and read"

#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
(u32, u32) bad(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  return (*p, consume(std::move(p)));
}
") "cannot read and std::move"

-- [P0-21] `p->next = std::move(p);` lvalue-assign move conflict REJECTED!
#guard errHas (compileCpp0ToC0 "
struct Node {
  u32 val;
  UniquePtr<Node> next;
};
void bad(void * h) {
  UniquePtr<Node> p = MakeUnique<Node>(h);
  p->next = std::move(p);
}
") "cannot read and std::move"

-- [P0-22 (a, b)] `const Array<T> & ca`: `ca.__make_span()[0]` & `ca.__last(1ULL)[0]` REJECTED!
#guard errHas (compileCpp0ToC0 "
void bad(const Array<UniquePtr<u32>> & ca) {
  auto s = std::move(ca.__make_span()[0]);
}
") "cannot access private method"

#guard errHas (compileCpp0ToC0 "
void bad(const Array<u32> & ca) {
  ca.__last(1ULL)[0] = 999u;
}
") "cannot access private method"

-- [P0-23 (a, b)] `const` method `for (auto & x : m_arr)` & `const` array decay to `Elem *`
#guard errHas (compileCpp0ToC0 "
struct ConstRangeBox {
  UniquePtr<u32> m_arr[2];
  ConstRangeBox(void * h) { m_arr[0] = MakeUnique<u32>(h, 1u); }
  void bad(void) const {
    for (auto & x : m_arr) {
      auto s = std::move(x);
    }
  }
};
") "cannot move from const"

#guard errHas (compileCpp0ToC0 "
struct Elem { u32 x; };
u32 take_elem(Elem * p) { return p->x; }
struct ConstArrOv {
  Elem m_arr[2];
  ConstArrOv() { m_arr[0].x = 1u; m_arr[1].x = 2u; }
  u32 bad(void) const { return take_elem(m_arr); }
};
") "no matching overload for 'take_elem(const"

-- [P0-24] `std::find` with move-only `RH` AND heterogeneous `UniquePtr<u32>` REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool operator==(const RH & o) const { return p == o.p; }
};
bool bad(span<RH> sp, u32 * p) {
  RH needle(p);
  return std::find(sp, needle).has_value();
}
") "std::find: move-only/RAII"

#guard errHas (compileCpp0ToC0 "
struct UptrEq {
  u32 v;
  bool operator==(const UniquePtr<u32> & p) const { return p != nullptr && *p == v; }
};
bool bad(span<UptrEq> sp, void * h) {
  auto needle = MakeUnique<u32>(h, 1u);
  return std::find(sp, needle).has_value();
}
") "std::find: move-only/RAII"

-- [P1-11] `const cpp0::function_ref<u32()> & r = [&x]() { return x; };` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(u32 x) {
  const cpp0::function_ref<u32()> & r = [&x]() { return x; };
  return r();
}
") "cannot bind 'const T &' for >8B aggregate to non-memory temporary"

-- [P1-16] Register-only `const u32 & r = cond ? x : y; x = 10u;` frozen alias REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(bool cond) {
  u32 x = 1u;
  u32 y = 2u;
  const u32 & r = cond ? x : y;
  x = 10u;
  return r;
}
") "while const reference 'r' aliases it"

-- [P1-18] `.fnPtr` taking `const TrackHandle &&` or `.memOnly &&` REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(void (*fp)(const RH &&), u32 * p) {
  RH h(p);
  fp(std::move(h));
}
") "cannot have type 'const RH &&' for move-only/RAII class"

#guard errHas (compileCpp0ToC0 "
struct BigMem {
  u64 arr[4];
  BigMem() { arr[0] = 0ULL; }
  BigMem(const BigMem &) = delete;
  BigMem(BigMem && o) { arr[0] = o.arr[0]; o.arr[0] = 0ULL; }
};
void bad(void (*fp)(BigMem &&)) {
  BigMem m;
  fp(std::move(m));
}
") "cannot pass non-SROA class 'BigMem' as rvalue reference"

-- [P1-19] `optional<CopyHandle>`, `expected<CopyHandle, u32>`, `std::min` on non-regHandle RAII
-- (8B `.regHandle` RAII `optional`/`expected` is now supported by `C0PP-M4c #1`; `.sroa` RAII and
-- RAII `expected` error types remain strictly rejected.)
#guard errHas (compileCpp0ToC0 "
class CopyHandle {
  u32 * p;
  u64 tag;
public:
  CopyHandle() : p(nullptr), tag(0ULL) {}
  CopyHandle(u32 * x) : p(x), tag(1ULL) {}
  CopyHandle(const CopyHandle & o) : p(o.p), tag(o.tag) { if (p) *p += 1u; }
  ~CopyHandle() { if (p) *p -= 1u; }
};
void bad(u32 * p) {
  CopyHandle h(p);
  auto o = optional<CopyHandle>::some(h);
}
") "non-.regHandle RAII class 'CopyHandle' is unsupported inside optional/expected"

#guard errHas (compileCpp0ToC0 "
class CopyHandle {
  u32 * p;
  u64 tag;
public:
  CopyHandle() : p(nullptr), tag(0ULL) {}
  CopyHandle(u32 * x) : p(x), tag(1ULL) {}
  CopyHandle(const CopyHandle & o) : p(o.p), tag(o.tag) { if (p) *p += 1u; }
  ~CopyHandle() { if (p) *p -= 1u; }
};
void bad(u32 * p) {
  CopyHandle h(p);
  auto e = expected<CopyHandle, u32>::ok(h);
}
") "non-.regHandle RAII class 'CopyHandle' is unsupported inside optional/expected"

#guard errHas (compileCpp0ToC0 "
class CopyHandle {
  u32 * p;
public:
  CopyHandle() : p(nullptr) {}
  CopyHandle(u32 * x) : p(x) {}
  CopyHandle(const CopyHandle & o) : p(o.p) { if (p) *p += 1u; }
  CopyHandle & operator=(const CopyHandle & o) { p = o.p; return *this; }
  ~CopyHandle() { if (p) *p -= 1u; }
  bool operator<(const CopyHandle & o) const { return p < o.p; }
};
void bad(u32 * p1, u32 * p2) {
  CopyHandle a(p1);
  CopyHandle b(p2);
  CopyHandle c = std::min(a, b);
}
") "std::min cannot copy move-only/RAII class 'CopyHandle' by value"

-- [P2-17] `static const char buf[4] = "abcd";` & struct `char buf[4]` NUL overflow REJECTED!
#guard errHas (preprocessCpp0Rodata "
static const char buf[4] = \"abcd\";
char f(void) { return buf[0]; }
") "incl. NUL"

#guard errHas (preprocessCpp0Rodata "
struct S { char buf[4]; };
static const S kS = { \"abcd\" };
char f(void) { return kS.buf[0]; }
") "incl. NUL"

-- =========================================================================
-- Wave 2 Adversarial Bypass Guards (`B1`..`B5`, `B7`)
-- =========================================================================

-- [B1 (a, b)] Ref-to-pointer alias (`Box * & r = bp; r = ext_box / &outer; bp->p = &local;`)
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
void bad(Box * ext_box) {
  Box dummy = {0};
  Box * bp = &dummy;
  Box * & r = bp;
  r = ext_box;
  S local = {0};
  bp->p = &local;
}
") "dangling pointer"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
S * bad(void) {
  Box outer = {0};
  {
    Box dummy = {0};
    Box * bp = &dummy;
    Box * & r = bp;
    r = &outer;
    S local = {0};
    bp->p = &local;
  }
  return outer.p;
}
") "use-after-scope"

-- [B2 (a, b)] Method ref-param stash (`dst.p = &src`) & ref-param address return (`&x`)
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
struct H {
  void stash(Box & dst, S & src) { dst.p = &src; }
};
S * bad(void) {
  Box outer = {0};
  H h;
  {
    S inner = {0};
    h.stash(outer, inner);
  }
  return outer.p;
}
") "use-after-scope"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct H {
  S * addr(S & x) { return &x; }
};
S * bad(void) {
  S local = {0};
  H h;
  return h.addr(local);
}
") "dangling stack pointer"

-- [B3] Constructor member-init taking address of by-value parameter `Bad(u32 a) : p(&a) {}`
#guard errHas (compileCpp0ToC0 "
struct Bad {
  u32 * p;
  Bad(u32 a) : p(&a) {}
};
Bad bad(u32 x) {
  return Bad(x);
}
") "cannot take address of local variable"

-- [B4] Laundering `&local` through struct `RawAddr { u64 raw; }` wrapper function
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct RawAddr { u64 raw; };
RawAddr wrap(u64 x) {
  RawAddr r;
  r.raw = x;
  return r;
}
S * bad(void) {
  S local = {0};
  RawAddr r = wrap(reinterpret_cast<u64>(&local));
  return reinterpret_cast<S *>(r.raw);
}
") "dangling stack pointer"

-- [B5 (a, b)] Pointer-difference laundering & double-indirection `copy2(Box **, Box **)`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
void bad(Box * ext_box) {
  Box dummy = {0};
  u64 u = reinterpret_cast<u64>(&dummy) -
    (reinterpret_cast<u64>(&dummy) - reinterpret_cast<u64>(ext_box));
  Box * bp = reinterpret_cast<Box *>(u);
  S local = {0};
  bp->p = &local;
}
") "dangling pointer"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Box { S * p; };
void copy2(Box ** dst, Box ** src) { (*dst)->p = (*src)->p; }
void bad(Box * ext_box) {
  S local = {0};
  Box in_b = {0};
  in_b.p = &local;
  Box * p_out = ext_box;
  Box * p_in = &in_b;
  copy2(&p_out, &p_in);
}
") "dangling pointer"

-- [B7 (a, b, c)] `*(i + p)`, `[pp]()` ptr-capture alias, & `arr[consume(move(sp[0]))] = *sp[0]`
#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(UniquePtr<u32> * p) {
  u64 i = 0ULL;
  return **p + consume(std::move(*(i + p)));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
template<typename F>
u32 invoke2(F f, UniquePtr<u32> p) { return f() + *p; }
u32 bad(void * h) {
  UniquePtr<u32> p = MakeUnique<u32>(h, 9u);
  UniquePtr<u32> * pp = &p;
  auto lam = [pp]() { return **pp; };
  return invoke2(lam, std::move(p));
}
") "cannot read and std::move"

#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
void bad(u32 * arr, span<UniquePtr<u32>> sp) {
  arr[consume(std::move(sp[0]))] = *(sp[0]);
}
") "cannot std::move and read"

end NegativeGuards

/-! ## 5. `<= std3` Axiom Audit Gate -/

theorem r92_soundness_wf_std3 :
    (∀ f ∈ r92_fast_mod_fns, f.Wf) ∧
    (∀ f ∈ r92_stack_mod_fns, f.Wf) ∧
    (∀ f ∈ r92_rodata_mod_fns, f.Wf) :=
  ⟨r92_fast_mod_fns_wf, r92_stack_mod_fns_wf, r92_rodata_mod_fns_wf⟩

#assert_std3 r92_soundness_wf_std3
#assert_std3 r92_p1_14_rep_abi_check
#assert_std3 r92_p2_19_rc_kind
#assert_std3 r92_p2_20_padded_tail_typecheck

end LeanQbeTest.T.SoundnessR92Cpp0Test
