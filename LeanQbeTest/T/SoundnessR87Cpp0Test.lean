/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Lexer
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.Rep.RcOwned
import LeanQbe.T.Logic.Rep.Containers
import LeanQbe.T.Logic.Rep.RecordElab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Lexer
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Logic.Rep.RecordElab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R85/R86/R87 C++0 Soundness Regression Suite (`SoundnessR87Cpp0Test`)

End-to-end negative compile-time guards, `FlatInterp` / `FastInterp.RB64` (unfused & fused) /
`PrintC` C99 (`gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) runtime parity
tests, and `<= std3` unit checks closing EVERY remaining C++0 soundness finding:
- Audit R85: `P0-13` (virtual by-value RAII temp & unbound `MakeUnique`), `P1-5` (`InplaceVector`).
- Audit R86: `P0-19` (`InplaceVector<T, N>` live-only `[0..m_size)` dtor), `P0-20`
  (`Array<T>::CopyFrom` self-aliasing spans), `P1-16..19` (`UniquePtr::reset`, local IVec routing,
  single-eval `span::last`/`back`/`Array::last`, private/const check on `++uptr->fld`).
- Audit R87: `P0-9` (unevaluated `sizeof(&wb)` desync), `P0-10` (stack-escape & same-function
  reclaimed-`stackalloc` UAF), `P0-11` (`(*it)++`, lambdas, fnptrs), `P0-12` (`function_ref`
  virtual dispatch & access/deleted/pure-virtual), `P0-16` (`.rodata` raw `\x80..\xff`,
  `static const char[]` unescaping, adjacent struct strings, `bool` bitfields), `P0-18`
  (`StdTypes` `sroaVars` isolation), `P0-19` (`AstMap`/`MonoState` nested lambdas & template calls),
  plus `P1-7..11` and `P1-13..18`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR87Cpp0Test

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

private def isErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessR87Cpp0Test leaked arch imports: {arch.toList}"

/-! ## 1. Non-StackAlloc FastInterp.RB64 + FlatInterp + ASan/UBSan Parity Module -/

cpp0_decl! (wf := true, prune_inline := true) r87_fast_mod "
// =========================================================================
// [R85 P0-13] Virtual by-value RAII temp & unbound MakeUnique<T>()
// =========================================================================
struct TrackR {
  u32 * dtors;
  u32 tag;
  inline TrackR() : dtors(nullptr), tag(0u) {}
  inline TrackR(u32 * d, u32 t) : dtors(d), tag(t) {}
  TrackR(const TrackR &) = delete;
  TrackR & operator=(const TrackR &) = delete;
  inline TrackR(TrackR && o) : dtors(o.dtors), tag(o.tag) {
    o.dtors = nullptr; o.tag = 0u;
  }
  inline TrackR & operator=(TrackR && o) {
    if (this != &o) {
      if (dtors != nullptr) { *dtors += 1u; }
      dtors = o.dtors; tag = o.tag;
      o.dtors = nullptr; o.tag = 0u;
    }
    return *this;
  }
  inline ~TrackR() {
    if (dtors != nullptr) { *dtors += 1u; }
  }
};

struct RegR {
  u32 * dtors;
  inline RegR() : dtors(nullptr) {}
  inline RegR(u32 * d) : dtors(d) {}
  RegR(const RegR &) = delete;
  RegR & operator=(const RegR &) = delete;
  inline RegR(RegR && o) : dtors(o.dtors) { o.dtors = nullptr; }
  inline RegR & operator=(RegR && o) {
    if (this != &o) {
      if (dtors != nullptr) { *dtors += 1u; }
      dtors = o.dtors; o.dtors = nullptr;
    }
    return *this;
  }
  inline ~RegR() { if (dtors != nullptr) { *dtors += 1u; } }
  inline bool alive(void) const { return dtors != nullptr; }
};

struct VirtSinkBase {
  u32 bias;
  inline VirtSinkBase(u32 b) : bias(b) {}
  virtual u32 take_val(RegR t) { return (t.alive() ? 10u : 0u) + bias; }
  virtual ~VirtSinkBase() {}
};

struct VirtSinkDer : VirtSinkBase {
  inline VirtSinkDer() : VirtSinkBase(5u) {}
  u32 take_val(RegR t) override { return (t.alive() ? 20u : 0u) + bias; }
};

static TrackR make_track_r(u32 * d, u32 t) {
  return TrackR(d, t);
}

static RegR make_reg_r(u32 * d) {
  return RegR(d);
}

extern \"C\" u32 test_r85_p0_13_virt_and_makeunique(void * heap, u32 * dtors) {
  *dtors = 0u;
  // Unbound MakeUnique temporary MUST be destroyed (0 heap leaks!)
  MakeUnique<u32>(heap, 42u);
  // Virtual method taking temporary RAII by value MUST destroy exactly once!
  auto sink = MakeUnique<VirtSinkDer>(heap);
  VirtSinkBase * bp = sink.get();
  u32 v1 = bp->take_val(RegR(dtors));
  if (*dtors != 1u) { return 9001u; }
  // Unbound function returning RAII by value MUST destroy at full-expression end!
  make_track_r(dtors, 7u);
  if (*dtors != 2u) { return 9002u; }
  // Lifetime extension on non-ctor RAII-returning function!
  {
    const RegR & ext = make_reg_r(dtors);
    if (!ext.alive() || *dtors != 2u) { return 9003u; }
  }
  if (*dtors != 3u) { return 9004u; }
  return v1 * 10u + *dtors; // 25 * 10 + 3 = 253
}

// =========================================================================
// [R86 P0-20] Array<T>::CopyFrom self-aliasing & cross-heap spans
// =========================================================================
extern \"C\" u32 test_r86_p0_20_array_copyfrom_alias(void * h1, void * h2) {
  Array<u32> buf(h1);
  if (!buf.Init(5ULL)) { return 9101u; }
  for (u64 i = 0ULL; i < 5ULL; i++) {
    buf[i] = static_cast<u32>(i + 10u);
  }
  // Self-aliasing full span copy
  if (!buf.CopyFrom(buf.MakeSpan())) { return 9102u; }
  if (buf.size() != 5ULL || buf[0] != 10u || buf[4] != 14u) { return 9103u; }
  // Self-aliasing overlapping subspan [1..4) -> [11, 12, 13]
  if (!buf.CopyFrom(buf.MakeSpan().subspan(1ULL, 3ULL))) { return 9104u; }
  if (buf.size() != 3ULL || buf[0] != 11u || buf[1] != 12u || buf[2] != 13u) {
    return 9105u;
  }
  // Cross-heap self-aliasing copy from h1 -> h2
  if (!buf.CopyFrom(h2, buf.MakeSpan())) { return 9106u; }
  if (buf.size() != 3ULL || buf[0] != 11u || buf[2] != 13u) { return 9107u; }
  return buf[0] + buf[1] + buf[2]; // 36
}

// =========================================================================
// [R86 P1-16] UniquePtr::reset(non_null_ptr) clears stale m_heap + self-reset
// =========================================================================
extern \"C\" u32 test_r86_p1_16_uptr_reset(void * heap, u32 * ext_cell) {
  *ext_cell = 77u;
  u32 got = 0u;
  {
    auto up = MakeUnique<u32>(heap, 12u);
    u32 * p0 = up.get();
    // Self-reset must not UAF!
    up.reset(p0);
    got += *up; // 12
    // Reset to non-heap pointer must free old heap alloc AND clear m_heap!
    up.reset(ext_cell);
    got += *up; // 12 + 77 = 89
  }
  return got; // 89 (ext_cell MUST NOT be freed on `heap`!)
}

// =========================================================================
// [R86 P1-18] Single-eval receiver & argument in span::last/back & Array::last
// =========================================================================
static span<const u32> get_sp_once(const u32 * data, u64 len, u32 * calls) {
  *calls += 1u;
  return span<const u32>(data, len);
}

static Array<u32> * get_arr_once(Array<u32> * a, u32 * calls) {
  *calls += 1u;
  return a;
}

static u64 dec_arg_once(u64 * n, u32 * calls) {
  *calls += 1u;
  u64 prev = *n;
  *n = prev - 1ULL;
  return prev;
}

extern \"C\" u32 test_r86_p1_18_single_eval(void * heap, u32 * tmp_buf, u64 * n_cell) {
  tmp_buf[0] = 10u; tmp_buf[1] = 20u; tmp_buf[2] = 30u; tmp_buf[3] = 40u;
  tmp_buf[4] = 0u; // sp_calls
  tmp_buf[5] = 0u; // arg_calls
  tmp_buf[6] = 0u; // arr_calls
  n_cell[0] = 2ULL;
  n_cell[1] = 2ULL;
  auto tail = get_sp_once(tmp_buf, 4ULL, &tmp_buf[4]).last(
    dec_arg_once(&n_cell[0], &tmp_buf[5]));
  if (tmp_buf[4] != 1u || tmp_buf[5] != 1u || n_cell[0] != 1ULL || tail.size() != 2ULL) {
    return 9201u;
  }
  u32 bk = get_sp_once(tmp_buf, 4ULL, &tmp_buf[4]).back();
  if (tmp_buf[4] != 2u || bk != 40u) { return 9202u; }
  auto arr = MakeUnique<Array<u32>>(heap);
  if (!arr->Init(heap, 4ULL)) { return 9203u; }
  for (u64 i = 0ULL; i < 4ULL; i++) { (*arr)[i] = static_cast<u32>((i + 1ULL) * 5u); }
  auto atail = get_arr_once(arr.get(), &tmp_buf[6])->last(
    dec_arg_once(&n_cell[1], &tmp_buf[5]));
  if (tmp_buf[6] != 1u || tmp_buf[5] != 2u || atail.size() != 2ULL || atail[0] != 15u) {
    return 9204u;
  }
  auto asp = get_arr_once(arr.get(), &tmp_buf[6])->MakeSpan();
  if (tmp_buf[6] != 2u || asp.size() != 4ULL) { return 9205u; }
  return tail[0] + tail[1] + bk + atail[0] + atail[1]; // 30+40+40+15+20 = 145
}

// =========================================================================
// [R87 P0-9] Non-mutating sizeof(&wb) + const WordBox& r = wb
// =========================================================================
class WordBox {
  u64 m_w;
public:
  inline WordBox(u64 w) : m_w(w) {}
  inline u64 get(void) const { return m_w; }
  inline void add(u64 d) { m_w += d; }
};

extern \"C\" u64 test_r87_p0_9_sizeof_ok(void) {
  WordBox wb(10ULL);
  u64 sz = sizeof(&wb);
  const WordBox & r = wb;
  return r.get() + sz; // 18
}

// =========================================================================
// [R87 P0-18] StdTypes ensureOptEqHelper / ensureExpEqHelper sroaVars isolation
// =========================================================================
struct EqPair {
  u32 x;
  u32 y;
  inline EqPair() : x(0u), y(0u) {}
  inline EqPair(u32 a0, u32 b0) : x(a0), y(b0) {}
  inline bool operator==(const EqPair & o) const {
    return x == o.x && y == o.y;
  }
};

extern \"C\" u32 test_r87_p0_18_std_eq_sroa_clash(u32 k) {
  // Enclosing SROA variables literally named `a`, `b`, `a_ok`, `b_ok`, `a_err`, `b_err`!
  optional<u32> a = optional<u32>::some(k);
  optional<u32> b = optional<u32>::some(k + 1u);
  optional<u32> a_ok = optional<u32>::some(1u);
  optional<u32> b_ok = optional<u32>::some(2u);
  optional<u32> a_err = optional<u32>::some(3u);
  optional<u32> b_err = optional<u32>::some(4u);
  EqPair p1(1u, 2u);
  EqPair p2(1u, 2u);
  EqPair p3(1u, 9u);
  optional<EqPair> o1 = optional<EqPair>::some(p1);
  optional<EqPair> o2 = optional<EqPair>::some(p2);
  optional<EqPair> o3 = optional<EqPair>::some(p3);
  expected<EqPair, u32> e1 = expected<EqPair, u32>::ok(p1);
  expected<EqPair, u32> e2 = expected<EqPair, u32>::ok(p2);
  expected<EqPair, u32> e3 = expected<EqPair, u32>::err(7u);
  u32 res = 0u;
  if (o1 == o2) { res += 1u; }
  if (o1 != o3) { res += 2u; }
  if (e1 == e2) { res += 4u; }
  if (e1 != e3) { res += 8u; }
  res += a.value_unchecked() + b.value_unchecked() +
         a_ok.value_unchecked() + b_ok.value_unchecked() +
         a_err.value_unchecked() + b_err.value_unchecked();
  return res; // 15 + k + (k+1) + 10 = 26 + 2*k (for k=5 -> 36)
}

// =========================================================================
// [R87 P0-19] desugarLambdaArgInMono: template call, nested lambda, [this], multi-ret
// =========================================================================
template<typename T>
static T id_tmpl(T v) {
  return v;
}

template<typename F>
static u64 run_fn_u64(F f, u32 arg) {
  return static_cast<u64>(f(arg));
}

struct ThisLambdaHost {
  u64 secret;
  u64 pad;
  inline ThisLambdaHost() : secret(7ULL), pad(0ULL) {}
  inline u64 base_mul(u32 y) const { return secret * static_cast<u64>(y); }
  inline u64 eval_with_this(u32 y) const {
    return run_fn_u64([this](u32 v) { return base_mul(v) + secret; }, y);
  }
};

extern \"C\" u64 test_r87_p0_19_mono_lambda_arg(void * heap, u32 x) {
  // 1. Lambda passed to template whose body calls another template
  u64 r1 = run_fn_u64([x](u32 y) { return id_tmpl<u32>(x + y); }, 10u);
  // 2. Nested lambda inside template argument
  u64 r2 = run_fn_u64([=](u32 y) {
    auto inner = [=]() { return x + y; };
    return inner();
  }, 20u);
  // 3. [this] member return deduction inside class method (memory-backed via MakeUnique)
  auto host = MakeUnique<ThisLambdaHost>(heap);
  u64 r3 = host->eval_with_this(3u); // 7*3 + 7 = 28
  // 4. Multi-return unification: u32 + u64 -> u64 (no silent u32 truncation!)
  u64 r4 = run_fn_u64([](u32 v) {
    if (v == 0u) { return 1u; }
    return 0x100000005ULL;
  }, 1u);
  if (r4 != 0x100000005ULL) { return 9301ULL; }
  return r1 + r2 + r3 + (r4 & 0xFFULL); // (5+10) + (5+20) + 28 + 5 = 73
}
"

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def r87FastFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r87_fast_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r87FastFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r87FastFullMod).isOk
#guard (PrintC.ppTHeader r87FastFullMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runFlatOn (M : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000) :
    IO (Tup Val retTys × Mem 64) :=
  match LeanQbe.T.interpModuleRoFullAuto M fuel fn argTys retTys args m0
      (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

-- 1.1 FlatInterp verification of `r87FastFullMod` + C0Heap 0-leak check
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let pool2Base : BitVec 64 := BitVec.ofNat 64 poolCap
  let scratch : BitVec 64 := BitVec.ofNat 64 (poolCap * 2)
  let m0 := zeroMemRegion 0#64 (poolCap * 2 + 512)
  let ((h1, ()), m1) ← runFlatOn r87FastFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  let ((h2, ()), m2) ← runFlatOn r87FastFullMod "c0_heap_init" [i64, i64] [i64]
    (pool2Base, BitVec.ofNat 64 poolCap, ()) m1
  assertEqIO (h1 != 0#64 && h2 != 0#64) true "c0_heap_init h1 & h2 ok"

  let ((r13, ()), m3) ← runFlatOn r87FastFullMod "test_r85_p0_13_virt_and_makeunique"
    [i64, i64] [i32] (h1, scratch, ()) m2
  assertEqIO r13 253#32 "R85 P0-13 FlatInterp"
  assertEqIO (loadVal m3 i64 (h1 + 56#64)) (some 0#64) "R85 P0-13 h1 live_allocs == 0"

  let ((r20, ()), m4) ← runFlatOn r87FastFullMod "test_r86_p0_20_array_copyfrom_alias"
    [i64, i64] [i32] (h1, h2, ()) m3
  assertEqIO r20 36#32 "R86 P0-20 FlatInterp"
  assertEqIO (loadVal m4 i64 (h1 + 56#64)) (some 0#64) "R86 P0-20 h1 live_allocs == 0"
  assertEqIO (loadVal m4 i64 (h2 + 56#64)) (some 0#64) "R86 P0-20 h2 live_allocs == 0"

  let ((r16, ()), m5) ← runFlatOn r87FastFullMod "test_r86_p1_16_uptr_reset"
    [i64, i64] [i32] (h1, scratch + 16#64, ()) m4
  assertEqIO r16 89#32 "R86 P1-16 FlatInterp"
  assertEqIO (loadVal m5 i64 (h1 + 56#64)) (some 0#64) "R86 P1-16 h1 live_allocs == 0"

  let ((r18, ()), m6) ← runFlatOn r87FastFullMod "test_r86_p1_18_single_eval"
    [i64, i64, i64] [i32] (h1, scratch + 64#64, scratch + 128#64, ()) m5
  assertEqIO r18 145#32 "R86 P1-18 FlatInterp"
  assertEqIO (loadVal m6 i64 (h1 + 56#64)) (some 0#64) "R86 P1-18 h1 live_allocs == 0"

  let ((r09, ()), m7) ← runFlatOn r87FastFullMod "test_r87_p0_9_sizeof_ok" [] [i64] () m6
  assertEqIO r09 18#64 "R87 P0-9 FlatInterp"

  let ((r818, ()), m8) ← runFlatOn r87FastFullMod "test_r87_p0_18_std_eq_sroa_clash"
    [i32] [i32] (5#32, ()) m7
  assertEqIO r818 36#32 "R87 P0-18 FlatInterp"

  let ((r819, ()), m9) ← runFlatOn r87FastFullMod "test_r87_p0_19_mono_lambda_arg"
    [i64, i32] [i64] (h1, 5#32, ()) m8
  assertEqIO r819 73#64 "R87 P0-19 FlatInterp"
  assertEqIO (loadVal m9 i64 (h1 + 56#64)) (some 0#64) "R87 P0-19 h1 live_allocs == 0"

-- 1.2 Unfused & Fused FastInterp.RB64 runtime parity on `r87FastFullMod`
private def runFastR87 (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt r87FastFullMod
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp.RB64 compile failed (fused={fused})")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes r87FastFullMod 0x1000_0000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes: {e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let poolCap : Nat := 65536
  let pool2 : UInt64 := poolCap.toUInt64
  let sc : UInt64 := (poolCap * 2).toUInt64
  let m0 := (roBA.data.toList.At 0x1000_0000#64).union (zeroMemRegion 0#64 (poolCap * 2 + 512))
  let (h1, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (h2, m2) ← run1 "c0_heap_init" [pool2, poolCap.toUInt64] m1
  let (r13, m3) ← run1 "test_r85_p0_13_virt_and_makeunique" [h1, sc] m2
  assertEqIO r13.toUInt32 253 s!"RB64(fused={fused}) R85 P0-13"
  let (r20, m4) ← run1 "test_r86_p0_20_array_copyfrom_alias" [h1, h2] m3
  assertEqIO r20.toUInt32 36 s!"RB64(fused={fused}) R86 P0-20"
  let (r16, m5) ← run1 "test_r86_p1_16_uptr_reset" [h1, sc + 16] m4
  assertEqIO r16.toUInt32 89 s!"RB64(fused={fused}) R86 P1-16"
  let (r18, m6) ← run1 "test_r86_p1_18_single_eval" [h1, sc + 64, sc + 128] m5
  assertEqIO r18.toUInt32 145 s!"RB64(fused={fused}) R86 P1-18"
  let (r09, m7) ← run1 "test_r87_p0_9_sizeof_ok" [] m6
  assertEqIO r09 18 s!"RB64(fused={fused}) R87 P0-9"
  let (r818, m8) ← run1 "test_r87_p0_18_std_eq_sroa_clash" [5] m7
  assertEqIO r818.toUInt32 36 s!"RB64(fused={fused}) R87 P0-18"
  let (r819, _) ← run1 "test_r87_p0_19_mono_lambda_arg" [h1, 5] m8
  assertEqIO r819 73 s!"RB64(fused={fused}) R87 P0-19"

#eval runFastR87 false
#eval runFastR87 true

/-! ## 2. StackAlloc Module (`InplaceVector` RAII, `function_ref` Virtual/Ternary/LIFO, P1-9/10) -/

cpp0_decl! (wf := true, prune_inline := true) r87_stack_mod "
// =========================================================================
// [R86 P0-19 & R85 P1-5 & R86 P1-17] Memory-backed InplaceVector<T, N> live-only dtor
// =========================================================================
struct TrackBox {
  u32 * dtors;
  u32 id;
  inline TrackBox() : dtors(nullptr), id(0u) {}
  inline TrackBox(u32 * d, u32 v) : dtors(d), id(v) {}
  TrackBox(const TrackBox &) = delete;
  TrackBox & operator=(const TrackBox &) = delete;
  inline TrackBox(TrackBox && o) : dtors(o.dtors), id(o.id) {
    o.dtors = nullptr; o.id = 0u;
  }
  inline TrackBox & operator=(TrackBox && o) {
    if (this != &o) {
      if (dtors != nullptr) { *dtors += 1u; }
      dtors = o.dtors; id = o.id;
      o.dtors = nullptr; o.id = 0u;
    }
    return *this;
  }
  inline ~TrackBox() {
    if (dtors != nullptr) { *dtors += 1u; }
  }
};

struct NoDefTrack {
  u32 * dtors;
  u32 id;
  inline NoDefTrack(u32 * d, u32 v) : dtors(d), id(v) {}
  NoDefTrack(const NoDefTrack &) = delete;
  NoDefTrack & operator=(const NoDefTrack &) = delete;
  inline NoDefTrack(NoDefTrack && o) : dtors(o.dtors), id(o.id) {
    o.dtors = nullptr; o.id = 0u;
  }
  inline NoDefTrack & operator=(NoDefTrack && o) {
    if (this != &o) {
      if (dtors != nullptr) { *dtors += 1u; }
      dtors = o.dtors; id = o.id;
      o.dtors = nullptr; o.id = 0u;
    }
    return *this;
  }
  inline ~NoDefTrack() {
    if (dtors != nullptr) { *dtors += 1u; }
  }
};

extern \"C\" u32 test_r86_p0_19_ivec_live_dtor(void * heap, u32 * dtors) {
  *dtors = 0u;
  // 1. Empty InplaceVector<TrackBox, 4> and <TrackBox, 0> MUST run 0 dtors!
  {
    InplaceVector<TrackBox, 4> empty4;
    InplaceVector<TrackBox, 0> empty0;
    if (!empty4.empty() || !empty0.empty()) { return 9401u; }
  }
  if (*dtors != 0u) { return 9402u; }
  // 2. Push 3, PopBack (1 dtor), Shrink(1) (1 dtor), Push 1, clear (2 dtors), exit (0 extra!)
  {
    InplaceVector<TrackBox, 4> v;
    TrackBox t1(dtors, 1u);
    TrackBox t2(dtors, 2u);
    TrackBox t3(dtors, 3u);
    if (!v.TryPushBack(std::move(t1))) { return 9403u; }
    if (!v.TryPushBack(std::move(t2))) { return 9404u; }
    if (!v.TryPushBack(std::move(t3))) { return 9405u; }
    v.PopBack();
    if (*dtors != 1u || v.size() != 2ULL) { return 9406u; }
    v.Shrink(1ULL);
    if (*dtors != 2u || v.size() != 1ULL) { return 9407u; }
    TrackBox t4(dtors, 4u);
    if (!v.TryPushBack(std::move(t4))) { return 9408u; }
    v.clear();
    if (*dtors != 4u || v.size() != 0ULL) { return 9409u; }
  }
  if (*dtors != 4u) { return 9410u; }
  // 3. Non-default-constructible RAII element: PopBack + scope exit MUST NOT double-destroy!
  {
    InplaceVector<NoDefTrack, 3> nv;
    NoDefTrack a(dtors, 10u);
    NoDefTrack b(dtors, 20u);
    if (!nv.TryPushBack(std::move(a))) { return 9411u; }
    if (!nv.TryPushBack(std::move(b))) { return 9412u; }
    nv.PopBack();
    if (*dtors != 5u) { return 9413u; }
  }
  if (*dtors != 6u) { return 9414u; }
  // 4. InplaceVector<UniquePtr<u32>, 4>: push, move-ctor, PopBack, scope exit (0 leaks!)
  u32 sum = 0u;
  {
    InplaceVector<UniquePtr<u32>, 4> uv;
    auto u1 = MakeUnique<u32>(heap, 100u);
    auto u2 = MakeUnique<u32>(heap, 200u);
    if (!uv.TryPushBack(std::move(u1))) { return 9415u; }
    if (!uv.TryPushBack(std::move(u2))) { return 9416u; }
    InplaceVector<UniquePtr<u32>, 4> uv2 = std::move(uv);
    if (uv2.size() != 2ULL) { return 9417u; }
    sum += *uv2[0] + *uv2[1];
    uv2.PopBack();
  }
  return sum + *dtors; // 300 + 6 = 306
}

// =========================================================================
// [R87 P0-12 & P2-6] function_ref virtual dispatch + dual const/non-const operator()
// =========================================================================
struct PolyFnBase {
  u64 base_bias;
  inline PolyFnBase(u64 b) : base_bias(b) {}
  virtual u64 operator()(u64 x) const = 0;
  virtual ~PolyFnBase() {}
};

struct PolyFnDer : PolyFnBase {
  u64 mul;
  inline PolyFnDer(u64 b, u64 m) : PolyFnBase(b), mul(m) {}
  u64 operator()(u64 x) const override { return x * mul + base_bias; }
};

struct DualConstFun {
  u64 calls;
  inline DualConstFun() : calls(0ULL) {}
  inline u64 operator()(u64 x) { calls += 1ULL; return x + 100ULL; }
  inline u64 operator()(u64 x) const { return x + 1ULL; }
};

static u64 invoke_fnref(cpp0::function_ref<u64(u64)> f, u64 x) {
  return f(x);
}

extern \"C\" u64 test_r87_p0_12_fnref_virtual(void) {
  PolyFnDer der(7ULL, 3ULL);
  const PolyFnBase & bref = der;
  // Must dispatch virtually to PolyFnDer::operator(), NOT BaseFn!
  u64 r1 = invoke_fnref(bref, 10ULL); // 10*3 + 7 = 37
  // Non-const functor with both const and non-const operator() picks non-const!
  DualConstFun df;
  u64 r2 = invoke_fnref(df, 5ULL); // 105, df.calls == 1
  const DualConstFun & cdf = df;
  u64 r3 = invoke_fnref(cdf, 5ULL); // 6
  return r1 + r2 + r3 + df.calls; // 37 + 105 + 6 + 1 = 149
}

// =========================================================================
// [R87 P1-7 & P1-8 & P1-9 & P1-10] Ternary usualArith, LIFO temp hoisting, <=8B .sroa
// =========================================================================
static cpp0::function_ref<u32(u32)> id_cb(cpp0::function_ref<u32(u32)> cb) {
  return cb;
}

struct GuardedFun {
  u64 * log;
  u64 tag;
  inline GuardedFun(u64 * l, u64 t) : log(l), tag(t) {}
  inline ~GuardedFun() { *log = (*log) * 10ULL + tag; }
  inline u64 operator()(u64 x) const { return x + tag; }
};

struct SmallInner {
  u16 a; u16 b;
  inline SmallInner() : a(0u), b(0u) {}
  inline SmallInner(u16 x, u16 y) : a(x), b(y) {}
};
struct SmallNested {
  SmallInner in; u16 c;
  inline SmallNested(u16 x, u16 y, u16 z) : in(x, y), c(z) {}
};

extern \"C\" u64 test_r87_p1_7_8_9_10(u32 cond) {
  // P1-7: ternary usualArithCpp does not truncate u64 branch to u32!
  auto inc1 = [](u32 x) { return x + 1u; };
  cpp0::function_ref<u32(u32)> cb = inc1;
  u64 tern = (cond != 0u) ? id_cb(cb)(1u) : 0x100000005ULL;
  if (cond == 0u && tern != 0x100000005ULL) { return 9501ULL; }

  // P1-8: temporary callable RAII dtor runs at full-expression end BEFORE next statement!
  u64 log[1] = {0};
  u64 v1 = invoke_fnref(GuardedFun(&log[0], 1ULL), 10ULL);
  log[0] = log[0] * 10ULL + 2ULL; // Expect 12 (temp dtor 1 ran before 2!)
  if (invoke_fnref(GuardedFun(&log[0], 3ULL), 0ULL) == 3ULL) {
    log[0] = log[0] * 10ULL + 4ULL; // Expect 1234 (cond temp dtor 3 ran before body 4!)
  }
  if (log[0] != 1234ULL) { return 9502ULL; }

  // P1-8: labelStmt with hoisted temp callable
  u64 v2 = 0ULL;
  goto run_lbl;
run_lbl:
  v2 = invoke_fnref([v1](u64 x) { return x + v1; }, 4ULL);

  // P1-9: <= 8B .sroa class bound to const T &
  SmallNested sn(2u, 3u, 5u);
  const SmallNested & rsn = sn;
  u64 sn_sum = static_cast<u64>(rsn.in.a) + static_cast<u64>(rsn.in.b) +
               static_cast<u64>(rsn.c); // 10

  // P1-10: taking &cb on function_ref + scoped using alias
  using Cb64 = cpp0::function_ref<u64(u64)>;
  auto add9 = [v1](u64 x) { return x + v1; };
  Cb64 cb2 = add9;
  const Cb64 * pcb = &cb2;
  u64 v3 = (*pcb)(1ULL);

  return (tern & 0xFFULL) + v1 + v2 + sn_sum + v3; // 5 + 11 + 15 + 10 + 12 = 53
}
"

private def r87StackFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r87_stack_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r87StackFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r87StackFullMod).isOk
#guard (PrintC.ppTHeader r87StackFullMod).isOk

-- 2.1 FlatInterp verification of `r87StackFullMod` + C0Heap 0-leak check
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let scratch : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 512)
  let ((h, ()), m1) ← runFlatOn r87StackFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  let ((r19, ()), m2) ← runFlatOn r87StackFullMod "test_r86_p0_19_ivec_live_dtor"
    [i64, i64] [i32] (h, scratch, ()) m1
  assertEqIO r19 306#32 "R86 P0-19 FlatInterp"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "R86 P0-19 C0Heap live_allocs == 0"
  let ((r12, ()), m3) ← runFlatOn r87StackFullMod "test_r87_p0_12_fnref_virtual" [] [i64] () m2
  assertEqIO r12 149#64 "R87 P0-12 FlatInterp"
  let ((r789, ()), _) ← runFlatOn r87StackFullMod "test_r87_p1_7_8_9_10" [i32] [i64] (0#32, ()) m3
  assertEqIO r789 53#64 "R87 P1-7..10 FlatInterp"

-- 2.2 PrintC C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r87AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r87_fast.h\"\n" ++
  "#include \"r87_stack.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  size_t pool_sz = 128u * 1024u;\n" ++
  "  uint8_t * p1 = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  uint8_t * p2 = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  ASSERT(p1 != NULL && p2 != NULL);\n" ++
  "  uint64_t h1 = c0_heap_init((uint64_t)(uintptr_t)p1, (uint64_t)pool_sz);\n" ++
  "  uint64_t h2 = c0_heap_init((uint64_t)(uintptr_t)p2, (uint64_t)pool_sz);\n" ++
  "  ASSERT(h1 != 0ULL && h2 != 0ULL);\n" ++
  "  uint32_t dtors = 0u, cell = 0u, tmp[8] = {0};\n" ++
  "  uint64_t ncell[2] = {0};\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r85_p0_13_virt_and_makeunique(h1, (uint64_t)(uintptr_t)&dtors) == 253u);\n" ++
  "    ASSERT(test_r86_p0_20_array_copyfrom_alias(h1, h2) == 36u);\n" ++
  "    ASSERT(test_r86_p1_16_uptr_reset(h1, (uint64_t)(uintptr_t)&cell) == 89u);\n" ++
  "    ASSERT(test_r86_p1_18_single_eval(h1, (uint64_t)(uintptr_t)tmp,\n" ++
  "                                      (uint64_t)(uintptr_t)ncell) == 145u);\n" ++
  "    ASSERT(test_r87_p0_9_sizeof_ok() == 18ULL);\n" ++
  "    ASSERT(test_r87_p0_18_std_eq_sroa_clash(5u) == 36u);\n" ++
  "    ASSERT(test_r87_p0_19_mono_lambda_arg(h1, 5u) == 73ULL);\n" ++
  "    ASSERT(test_r86_p0_19_ivec_live_dtor(h1, (uint64_t)(uintptr_t)&dtors) == 306u);\n" ++
  "    ASSERT(test_r87_p0_12_fnref_virtual() == 149ULL);\n" ++
  "    ASSERT(test_r87_p1_7_8_9_10(0u) == 53ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h1 + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h2 + 56ULL) == 0ULL);\n" ++
  "  }\n" ++
  "  free(p1); free(p2);\n" ++
  "  printf(\"R87_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let fastC ← match PrintC.ppTModule r87FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let fastH ← match PrintC.ppTHeader r87FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackOnlyMod : LeanQbe.T.Module := {
    fns := r87_stack_mod_fns
    externs := c0AllocMod.fns.map fun f => { name := f.name, as := f.as, rs := f.rs }
    exits := ["c0_abort"]
  }
  let stackC ← match PrintC.ppTModule stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackH ← match PrintC.ppTHeader stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r87_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r87_fast.h") fastH
    IO.FS.writeFile (dir / "r87_fast.c") fastC
    IO.FS.writeFile (dir / "r87_stack.h") stackH
    IO.FS.writeFile (dir / "r87_stack.c") stackC
    IO.FS.writeFile (dir / "driver.c") r87AsanDriver
    let bin := dir / "r87_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r87_fast.c").toString, (dir / "r87_stack.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R87_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. `.rodata` (`R87 P0-16`, `P1-14`, `P1-15`, `P1-16`) & `INL-2` (`P1-11`) Checks -/

cpp0_rodata! (wf := true) r87RoA "
struct BfRow {
  bool flag : 1;
  u8 tag : 7;
  char label[8];
};

static const BfRow kRows[1] = {
  { 2, 5, \"foo\" \"bar\" }
};

static const char kEscArr[] = \"a\\nb\\xff\";
static const char kAdjArr[] = \"hi\" \"!\";
static const u8 kFixed16[16] = { 1, 2 };
static const char kUtf8[] = \"é\";

struct NoHijack {
  u64 kRows;
  inline NoHijack(u64 v) : kRows(v) {}
  inline u64 read_self(void) const { return this->kRows; }
};

const char * ro_hi_byte(void) { return \"\\xff\\200\"; }
u64 ro_sizeof_unparen(void) { return sizeof kFixed16 + sizeof \"abc\"; }
u64 ro_utf8_sizeof(void) { return sizeof kUtf8; }
u8 ro_esc_byte(u32 i) { return static_cast<u8>(kEscArr[i]); }
u8 ro_adj_byte(u32 i) { return static_cast<u8>(kAdjArr[i]); }
u8 ro_bf_flag(void) { return kRows[0].flag ? 1u : 0u; }
u8 ro_struct_str(u32 i) { return static_cast<u8>(kRows[0].label[i]); }
u64 ro_no_hijack(void) { NoHijack h(42ULL); return h.read_self(); }
"

cpp0_rodata! (wf := true) r87RoB "
const char * ro_b_str(void) { return \"\\xff\\200\"; }
"

-- P0-16: raw bytes (0xFF, 0x80, 0x00), NOT UTF-8 double-encoded [0xC3, 0xBF, ...]
#guard r87RoA_str_0_raw == [0xFF, 0x80]
#guard r87RoA_str_0_rodata.evalBytes == [0xFF, 0x80, 0x00]
-- P1-16: cross-module string symbol uniqueness
#guard (r87RoA_module.rodata.map (·.name)).all fun n =>
  !(r87RoB_module.rodata.map (·.name)).contains n

-- P0-16: C0 Lexer unescapes `\n` properly (not `"anb"`) and fails closed on `\xff`
#guard match tokenizeWithMacros "const char * s = \"a\\nb\";" with
  | .ok out => out.toks.any fun t => match t.kind with
    | .strLit s => s == "a\nb"
    | _ => false
  | .error _ => false
#guard isErr (tokenizeWithMacros "const char * s = \"\\xff\";")

-- P1-14: ELF64 `rodataAlign`, C99 `TQBE_C_ALIGNAS`, and `RoDataImage.packChecked` validation
private def roAlign64Const : RoConst := .blob "k64" 64 (ByteArray.mk #[1, 2, 3, 4])
#guard (RoDataImage.pack [roAlign64Const]).maxAlign == 64
#guard ((RoDataImage.pack [roAlign64Const]).toElf64Input
  .x86_64 ByteArray.empty []).rodataAlign == 64
#guard strHas (RoDataImage.pack [roAlign64Const]).ppC99Consts "TQBE_C_ALIGNAS(64)"
#guard strHas (RoDataImage.pack [roAlign64Const]).ppC99Image "TQBE_C_ALIGNAS(64)"
#guard isErr (RoDataImage.packChecked [roAlign64Const, roAlign64Const])
#guard isErr (RoDataImage.packChecked [.blob "bad0" 0 (ByteArray.mk #[1])])
#guard isErr (RoDataImage.packChecked [.blob "bad3" 3 (ByteArray.mk #[1])])

-- P0-16 & P1-15 & P1-16 runtime checks on `r87RoA`
#eval show IO Unit from do
  let roSt ← match RoState.ofModule 0x4000_0000#64 r87RoA_module with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"RoState.ofModule failed: {e}")
  let runRo (fn : Sym) (as rs : List Ty) (args : Tup Val as) : IO (Tup Val rs) :=
    match interpModuleRo r87RoA_module roSt 200000 fn as rs args ∅ with
    | .ok r _ => pure r
    | .ub => throw (IO.userError s!"r87RoA {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"r87RoA {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"r87RoA {fn}: exit {f}")
  -- P1-15/P1-16: unparenthesized sizeof kFixed16 (16) + sizeof "abc" (4) = 20
  let (sz, ()) ← runRo "ro_sizeof_unparen" [] [i64] ()
  assertEqIO sz 20#64 "P1-15/P1-16 ro_sizeof_unparen"
  -- P1-15: UTF-8 "é" is 2 bytes + NUL = 3
  let (usz, ()) ← runRo "ro_utf8_sizeof" [] [i64] ()
  assertEqIO usz 3#64 "P1-15 ro_utf8_sizeof"
  -- P0-16: static const char kEscArr[] = "a\nb\xff" -> [0x61, 0x0a, 0x62, 0xff, 0x00]
  let (b1, ()) ← runRo "ro_esc_byte" [i32] [i8] (1#32, ())
  let (b3, ()) ← runRo "ro_esc_byte" [i32] [i8] (3#32, ())
  assertEqIO b1 0x0a#8 "P0-16 kEscArr[1] == '\\n'"
  assertEqIO b3 0xff#8 "P0-16 kEscArr[3] == 0xff"
  -- P0-16: adjacent static const char kAdjArr[] = "hi" "!"
  let (a2, ()) ← runRo "ro_adj_byte" [i32] [i8] (2#32, ())
  assertEqIO a2 0x21#8 "P0-16 kAdjArr[2] == '!'"
  -- P0-16: bool flag : 1 = 2 normalized to 1!
  let (fl, ()) ← runRo "ro_bf_flag" [] [i8] ()
  assertEqIO fl 1#8 "P0-16 bool bitfield 2 -> 1"
  -- P0-16: adjacent string literals in struct field `{ "foo" "bar" }` -> 'b' at [3]!
  let (s3, ()) ← runRo "ro_struct_str" [i32] [i8] (3#32, ())
  assertEqIO s3 0x62#8 "P0-16 struct adj str [3] == 'b'"
  -- P1-16: `this->kRows` not hijacked by global `kRows`
  let (nh, ()) ← runRo "ro_no_hijack" [] [i64] ()
  assertEqIO nh 42#64 "P1-16 this->kRows not hijacked"

-- P1-11: `INL-2` inline attributes propagated on `.sroa`/`.regHandle` methods, out-of-line, op()
#guard match compileCpp0ToC0WithAttrs "
struct SroaCls {
  u64 a; u64 b;
  inline SroaCls(u64 x, u64 y) : a(x), b(y) {}
  [[gnu::noinline]] u64 slow(void) const { return a + b; }
  [[gnu::always_inline]] u64 fast(void) const;
  [[gnu::noinline]] u64 operator()(u64 x) const { return a + x; }
};
u64 SroaCls::fast(void) const { return a * b; }
[[gnu::cold]] u64 cold_fwd(u64 x);
u64 cold_fwd(u64 x) { return x + 1ULL; }
u64 entry(u64 x) {
  SroaCls s(x, 2ULL);
  return s.slow() + s.fast() + s(3ULL) + cold_fwd(x);
}
" with
  | .ok (_, attrs) =>
    let hasAttr (sub : String) (a : FnInlineAttr) :=
      attrs.any fun (nm, at_) => strHas nm sub && at_ == a
    hasAttr "slow" .noinline && hasAttr "fast" .alwaysInline &&
      hasAttr "__op_call" .noinline && hasAttr "cold_fwd" .cold
  | .error _ => false

/-! ## 4. `Logic/Rep` Soundness Unit Checks (`R87 P1-13`, `P1-17`, `P1-18`) -/

-- P1-13: `RcObjCellAt` payload offset aligns to `R.align` when `> 8`, and `incRc` guards `< 2^31`
#guard (Rep.alignUp 8 16) == 16
#guard ({ rc := 0x7FFF_FFFF#32, csSz := 0#16, other := 0#8, tag := 0#8 : LeanObjHdr }).incRc.rc ==
       0x7FFF_FFFF#32

-- P1-17: `fixedBufBytes` includes tail padding when `elemAlign > 8`
#guard fixedBufBytes 16 1 16 == 32
#guard fixedBufBytes 8 4 8 == 40

-- P1-18: `c0_rep_of_record!` works in nested namespace, keeps `_pad_val`, and treats unions memOnly
namespace RepNsCheck
  cpp0_decl_and_record_bytes! (wf := true) nsRecMod [UserPadRec, SmallUnion] "
  struct UserPadRec {
    u32 _pad_val;
    u32 real_val;
  };
  union SmallUnion {
    u64 w;
    u32 lo;
  };
  u32 read_user_pad(const UserPadRec * p) { return p->_pad_val + p->real_val; }
  "
  c0_rep_of_record! UserPadRec
  c0_rep_of_record! SmallUnion
end RepNsCheck

example : RepNsCheck.UserPadRec.bytesRep.size = 8 := rfl
example : RepNsCheck.SmallUnion.bytesRep.size = 8 := rfl

/-! ## 5. Fail-Closed Compile-Time Negative Guards (ALL Closed P0s & P1s) -/

section NegativeGuards

-- [R86 P1-19] `++uptr->priv_fld` / `++uptr->const_fld` / `++uptr->non_scalar` REJECTED
#guard errHas (compileCpp0ToC0 "
class PrivBox {
  u32 secret;
public:
  const u32 cval;
  PrivBox() : secret(1u), cval(2u) {}
};
void bad(void * h) {
  auto p = MakeUnique<PrivBox>(h);
  ++p->secret;
}
") "private"

#guard errHas (compileCpp0ToC0 "
struct ConstBox {
  const u32 cval;
  ConstBox() : cval(2u) {}
};
void bad(void * h) {
  auto p = MakeUnique<ConstBox>(h);
  p->cval--;
}
") "const"

-- [R87 P0-9] `sizeof(&wb)` + `const WordBox& r = wb; wb.add(5ULL);` MUST be rejected (frozen!)
#guard errHas (compileCpp0ToC0 "
class WordBox {
  u64 m_w;
public:
  WordBox(u64 w) : m_w(w) {}
  u64 get() const { return m_w; }
  void add(u64 d) { m_w += d; }
};
u64 bad(void) {
  WordBox wb(10ULL);
  u64 sz = sizeof(&wb);
  const WordBox & r = wb;
  wb.add(5ULL);
  return r.get() + sz;
}
") "alias"

-- [R87 P0-10] 1. Block taint erasure returning dangling function_ref
#guard errHas (compileCpp0ToC0 "
cpp0::function_ref<u64(u64)> bad(u64 a) {
  cpp0::function_ref<u64(u64)> r = nullptr;
  auto lam = [a](u64 x) { return a + x; };
  { r = lam; }
  return r;
}
") "dangling"

-- [R87 P0-10] 2. Same-function reclaimed-stackalloc UAF across inner block!
#guard errHas (compileCpp0ToC0 "
u64 bad(u64 a) {
  cpp0::function_ref<u64(u64)> r = nullptr;
  {
    auto lam = [a](u64 x) { return a + x; };
    r = lam;
  }
  return r(10ULL);
}
") "use-after-scope"

-- [R87 P0-10] 3. Loop-carried stack-pointer escape
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
S * bad(u32 n) {
  S s = {0};
  S * p = nullptr;
  S * q = nullptr;
  for (u32 i = 0u; i < n; i++) {
    p = q;
    q = &s;
  }
  return p;
}
") "dangling"

-- [R87 P0-10] 4. Dangling `const S& r = s; return r;`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
const S & bad(void) {
  S s = {0};
  const S & r = s;
  return r;
}
") "dangling"

-- [R87 P0-10] 5. Promoted `__capslot` `&x` return
#guard errHas (compileCpp0ToC0 "
u32 * bad(void) {
  u32 x = 5u;
  auto f = [&x]() { x += 1u; };
  f();
  return &x;
}
") "dangling"

-- [R87 P0-10] 6. `&arr[0].a` return
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
u64 * bad(void) {
  S arr[2] = {0};
  return &arr[0].a;
}
") "dangling"

-- [R87 P0-10] 7. Non-local store through `S *& out`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
void bad(S *& out) {
  S s = {0};
  out = &s;
}
") "dangling"

-- [R87 P0-10] 8. Non-local store through `this->ptr`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Hold {
  S * ptr;
  void bad(void) {
    S s = {0};
    this->ptr = &s;
  }
};
") "dangling"

-- [R87 P0-10] 9. Aliased `S ** q = out; *q = &s;`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
void bad(S ** out) {
  S s = {0};
  S ** q = out;
  *q = &s;
}
") "dangling"

-- [R87 P0-10] 10. Wrapper returns (`Wrap(&s)`, `span(arr, 4)`, `optional<S*>::some(&s)`)
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
struct Wrap { S * p; Wrap(S * q) : p(q) {} };
Wrap bad(void) {
  S s = {0};
  return Wrap(&s);
}
") "dangling"

#guard errHas (compileCpp0ToC0 "
span<u64> bad(void) {
  u64 arr[4] = {0};
  return span<u64>(arr, 4ULL);
}
") "dangling"

#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
optional<S *> bad(void) {
  S s = {0};
  return optional<S *>::some(&s);
}
") "dangling"

-- [R87 P0-10] 11. Range-for `for (auto & x : arr) { return [&x](){ return x; }; }`
#guard errHas (compileCpp0ToC0 "
auto bad(void) {
  u64 arr[2] = {0};
  for (auto & x : arr) {
    return [&x]() { return x; };
  }
  return [&arr]() { return arr[0]; };
}
") "dangling"

-- [R87 P0-10] 12. `[&r = *p]` where `p = &s`
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
auto bad(void) {
  S s = {0};
  S * p = &s;
  return [&r = *p]() { return r.a; };
}
") "dangling"

-- [R87 P0-10] 13. `[p = &s]` by-value pointer capture of stack address
#guard errHas (compileCpp0ToC0 "
struct S { u64 a; u64 b; };
auto bad(void) {
  S s = {0};
  return [p = &s]() { return p->a; };
}
") "dangling"

-- [R87 P0-12] Private `operator()`, deleted `operator()`, private static method REJECTED
#guard errHas (compileCpp0ToC0 "
class PrivFun {
  u64 operator()(u64 x) const { return x; }
public:
  PrivFun() {}
};
u64 call_f(cpp0::function_ref<u64(u64)> f) { return f(1ULL); }
u64 bad(void) { PrivFun pf; return call_f(pf); }
") "private"

#guard errHas (compileCpp0ToC0 "
struct DelFun {
  u64 operator()(u64 x) const = delete;
};
u64 call_f(cpp0::function_ref<u64(u64)> f) { return f(1ULL); }
u64 bad(void) { DelFun df; return call_f(df); }
") "deleted"

#guard errHas (compileCpp0ToC0 "
class PrivStat {
  static u64 f(u64 x) { return x; }
  static u32 f(u32 x) { return x; }
public:
  PrivStat() {}
};
u64 call_f(cpp0::function_ref<u64(u64)> cb) { return cb(1ULL); }
u64 bad(void) { return call_f(PrivStat::f); }
") "private"

-- [R87 P1-8] Temporary callable passed to constructor `function_ref` parameter REJECTED
#guard errHas (compileCpp0ToC0 "
struct Holder {
  cpp0::function_ref<u64(u64)> cb;
  Holder(cpp0::function_ref<u64(u64)> f) : cb(f) {}
};
u64 bad(u64 a) {
  Holder h([a](u64 x) { return a + x; });
  return h.cb(1ULL);
}
") "temporary capturing callable"

-- [R87 P0-16 / P1-16 / P1-15] Invalid escapes, union multi-init, excess array initializer
#guard errHas (preprocessCpp0Rodata "const char * s(void) { return \"\\x\"; }") "invalid \\x"
#guard errHas (preprocessCpp0Rodata "const char * s(void) { return \"\\x100\"; }") "out of"
#guard errHas (preprocessCpp0Rodata "const char * s(void) { return \"\\400\"; }") "out of"
#guard errHas (preprocessCpp0Rodata "
union U { u32 a; u32 b; };
static const U kU = { 1, 2 };
u32 f(void) { return kU.a; }
") "union"
#guard errHas (compileCpp0ToC0 "
static const u8 kBad[2] = { 1, 2, 3 };
u8 f(void) { return kBad[0]; }
") "excess elements"

-- [R87 P0-19] Conflicting lambda multi-return types (void vs u32) REJECTED
#guard errHas (compileCpp0ToC0 "
template<typename F>
u32 run(F f, u32 x) { return f(x); }
u32 bad(u32 x) {
  return run([](u32 v) {
    if (v == 0u) { return; }
    return v;
  }, x);
}
") "conflicting"

-- [R87 P1-11] Conflicting same-TU inline attributes REJECTED
#guard errHas (compileCpp0ToC0WithAttrs "
[[gnu::always_inline]] u64 conflict_fn(u64 x);
[[gnu::noinline]] u64 conflict_fn(u64 x) { return x + 1ULL; }
") "conflicting inline"

end NegativeGuards

/-! ## 6. `<= std3` Axiom Audit Gate -/

theorem r87_soundness_wf_std3 :
    (∀ f ∈ r87_fast_mod_fns, f.Wf) ∧
    (∀ f ∈ r87_stack_mod_fns, f.Wf) ∧
    (∀ f ∈ r87RoA_fns, f.Wf) ∧
    r87RoA_str_0_rodata.evalBytes[2]? = some 0 :=
  ⟨r87_fast_mod_fns_wf, r87_stack_mod_fns_wf, r87RoA_fns_wf, r87RoA_str_0_nul⟩

#assert_std3 r87_soundness_wf_std3

end LeanQbeTest.T.SoundnessR87Cpp0Test
