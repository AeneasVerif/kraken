/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Soundness P0-9 C++0 Frontend Regression & Verification Suite (`SoundnessP0Cpp0Test`)

M6 private-import leaf test verifying remediation of ALL Shard-3 CRITICAL, HIGH, and applicable
MEDIUM `LeanQbe/T/Frontend/C0/Cpp/*` soundness findings:
1. `S3-14`: Alias-aware `const T &` (locals, parameters, and `.regHandle const` methods) preserving
   alias writes while keeping alias-free `const T &` / `const` methods in 0-load registers.
2. `S3-15`: `do { ... continue; } while (cond)` with hoisted condition calls (`optional`/`expected`
   & `InplaceVector`) re-evaluates `cond` on `continue`.
3. `S3-31`: Constant integer right-shift arithmetic floor division (`Int.fdiv`) and cast truncation.
4. `S3-32`: Temporary RAII object destructor execution (`Guard(flag);`, `Guard(flag).get()`, etc.)
   plus preserved single-move elision.
5. `S3-33`: Single-evaluation SROA init/assignment and wrapped-field `.field`/`->` projection.
6. `S3-34`: Normalized `constexpr` substitution (`u32 M = -1`, `bool`, `u8`, `i8`) and ISO C++
   §7.3.6 multi-level pointer qualification checks (`T **` -> `const T **` rejected).
7. `S3-51` & `S3-52`: Overload mangling collisions, top-level `const` merging, RAII + ref return,
   subobject default ctors with default args, eager `value_or`, and `expected<T, span<u8>>::error`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.SoundnessP0Cpp0Test

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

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
    throwError "SoundnessP0Cpp0Test leaked arch imports: {arch.toList}"

/-! ## 1. Positive Reproduction Module (`cpp0_decl!`) -/

cpp0_decl! (wf := true, prune_inline := true) sound_p0_mod "
namespace s3 {

// S3-31 & S3-34: constexpr normalization, arithmetic right shift, narrow & bool types
static constexpr u32 MASK32 = -1;
static constexpr bool FLAG_TRUE = 42;
static constexpr u8 BYTE_TRUNC = 300;
static constexpr i8 SBYTE_TRUNC = 255;
static constexpr i32 NEG_SHR_8 = (-8) >> 1;
static constexpr i32 NEG_SHR_1 = (-1) >> 1;
static constexpr u32 U32_CAST_SHR = static_cast<u32>(-1) >> 1;
static constexpr i8 CAST_I8 = static_cast<i8>(255);
static constexpr u8 CAST_U8 = static_cast<u8>(300);

static_assert(sizeof(MASK32) == 4, \"constexpr u32 size\");
static_assert(sizeof(FLAG_TRUE) == 1, \"constexpr bool size\");
static_assert(sizeof(BYTE_TRUNC) == 1, \"constexpr u8 size\");
static_assert(MASK32 == 4294967295u, \"constexpr u32 normalized\");
static_assert(NEG_SHR_8 == -4, \"negative arithmetic shr\");
static_assert(NEG_SHR_1 == -1, \"negative -1 arithmetic shr\");
static_assert(U32_CAST_SHR == 2147483647u, \"unsigned cast shr\");
static_assert(BYTE_TRUNC == 44, \"u8 constexpr normalized\");
static_assert(CAST_U8 == 44, \"u8 cast normalized\");
static_assert(SBYTE_TRUNC == -1, \"i8 signed constexpr wrap\");
static_assert(CAST_I8 == -1, \"i8 cast wrap\");

u64 mask32_widen(void) {
  return static_cast<u64>(MASK32) + static_cast<u64>(sizeof(FLAG_TRUE)) +
         static_cast<u64>(BYTE_TRUNC);
}

// S3-14: Aliasing const T & parameters, local mem refs, and .regHandle const methods
u32 read_after_write(const u32 & r, u32 * p) {
  *p = 99u;
  return r;
}

struct SmallHandle {
  u64 raw;
};

u64 read_non_alias_handle(const SmallHandle & h) {
  return h.raw + 1ULL;
}

struct RegBox {
  u32 x;
  u32 get_after_write(u32 * p) const {
    *p = 77u;
    return x;
  }
  u32 peek_pure(void) const { return x; }
};

u32 test_aliasing_cases(u32 * buf, RegBox * rb) {
  *buf = 10u;
  u32 a = read_after_write(*buf, buf);
  rb->x = 5u;
  u32 b = rb->get_after_write(&rb->x);
  const u32 & lr = *buf;
  *buf = 123u;
  u32 c = lr;
  RegBox local_rb = {0};
  local_rb.x = 12u;
  u32 d = local_rb.get_after_write(buf);
  return a * 10000ULL + b * 100ULL + c + d;
}

// S3-34: Legal C++ multi-level pointer qualification `u32 **` -> `const u32 * const *`
u32 legal_multilevel_const(u32 ** p) {
  const u32 * const * q = p;
  return **q;
}

// S3-15: `do { ... continue; } while (cond)` with hoisted std & InplaceVector calls
static inline optional<u32> opt_step(u32 * cur, u32 limit) {
  *cur += 1u;
  if (*cur >= limit) {
    return std::nullopt;
  }
  return optional<u32>::some(*cur);
}

u32 do_while_cont_opt(u32 * cur, u32 limit) {
  *cur = 0u;
  u32 sum = 0u;
  do {
    if ((*cur % 2u) == 1u) {
      continue;
    }
    sum += *cur;
  } while (opt_step(cur, limit).value_or(0u) > 0u);
  return sum * 100u + *cur;
}

u32 do_while_cont_ivec(u32 n) {
  InplaceVector<u32, 3> iv;
  iv.TryPushBack(1u);
  u32 k = 0u;
  u32 acc = 0u;
  do {
    if (k < n) {
      k += 1u;
      continue;
    }
    acc += iv[iv.size() - 1ULL];
    k += 1u;
  } while (iv.TryPushBack(10u + k));
  return acc * 1000u + static_cast<u32>(iv.size()) * 100u + k;
}

// S3-32: Temporary RAII objects (standalone, `.get()`, `&&`, `if`, `while`, `return`)
class Guard {
private:
  u32 * m_p;
  u32 m_old;
public:
  inline Guard(u32 * p, u32 v) : m_p(p), m_old(*p) { *m_p = v; }
  inline ~Guard() { *m_p = m_old; }
  inline u32 get(void) const { return *m_p; }
};

u32 test_temp_raii(u32 * flag) {
  *flag = 7u;
  Guard(flag, 55u);
  u32 after_standalone = *flag;
  u32 during_call = Guard(flag, 88u).get();
  u32 after_call = *flag;
  u32 sc_hit = 0u;
  if (false && (Guard(flag, 99u).get() == 99u)) {
    sc_hit = 1u;
  }
  u32 after_sc = *flag;
  if (after_sc != 7u || sc_hit != 0u) {
    return 999999u;
  }
  return after_standalone * 10000u + during_call * 100u + after_call;
}

u32 test_temp_raii_return(u32 * f1, u32 * f2) {
  *f1 = 3u;
  *f2 = 4u;
  Guard outer(f1, 10u);
  return Guard(f2, 20u).get() + outer.get();
}

// S3-33: SROA init/assign and wrapped-field arrow reads must NOT duplicate RHS side effects
struct Pair16 {
  u64 a;
  u64 b;
};

static inline Pair16 * next_pair_ptr(Pair16 * arr, u32 * calls) {
  u32 idx = *calls;
  *calls = idx + 1u;
  return &arr[idx];
}

struct WrapOpt {
  optional<u64> opt;
};

static inline WrapOpt * next_wrap_ptr(WrapOpt * arr, u32 * calls) {
  u32 idx = *calls;
  *calls = idx + 1u;
  return &arr[idx];
}

u64 test_sroa_no_dup(Pair16 * pairs, WrapOpt * wraps, u32 * c1, u32 * c2) {
  *c1 = 0u;
  *c2 = 0u;
  Pair16 p = *next_pair_ptr(pairs, c1);
  Pair16 q = {0};
  q = *next_pair_ptr(pairs, c1);
  optional<u64> ov = next_wrap_ptr(wraps, c2)->opt;
  return p.a + p.b + q.a + q.b + ov.value_or(5ULL);
}

// S3-51: Prototype + definition with top-level const, plus non-colliding `f(A, u32)` vs `f(A_u32)`
u32 proto_merge(u32 x);
u32 proto_merge(const u32 x) { return x + 5u; }

struct A { u32 v; };
struct A_u32 { u32 v; };

u32 collide_ov(A a, u32 b) { return a.v + b + 100u; }
u32 collide_ov(A_u32 a) { return a.v + 200u; }

u32 test_mangle_fixes(void) {
  A x = {0};
  x.v = 3u;
  A_u32 y = {0};
  y.v = 4u;
  return proto_merge(10u) + collide_ov(x, 2u) + collide_ov(y);
}

// S3-52: Returning `const T &` with live RAII guard, subobject default ctor with default args,
// eager `value_or`, and `expected<T, span<u8>>::error()`
struct SubDef {
  u32 a;
  inline SubDef(u32 v = 42u) : a(v) {}
};

class HolderDef {
public:
  SubDef sub;
  inline HolderDef() {}
};

const u32 & ref_ret_with_raii(u32 * flag, const u32 * out_p) {
  Guard g(flag, 91u);
  return *out_p;
}

static inline u32 bump_and_ret(u32 * cnt, u32 val) {
  *cnt += 1u;
  return val;
}

u32 test_s3_52(u32 * flag, const u32 * out_p, u32 * side_cnt, const u8 * err_bytes) {
  HolderDef hd;
  *flag = 6u;
  const u32 & r = ref_ret_with_raii(flag, out_p);
  auto o1 = optional<u32>::some(3u);
  *side_cnt = 0u;
  u32 v1 = o1.value_or(bump_and_ret(side_cnt, 99u));
  auto sp = MakeConstSpan(err_bytes, 2ULL);
  auto ex = expected<u32, span<const u8>>::err(sp);
  auto sp_err = ex.error();
  u32 b0 = static_cast<u32>(sp_err[0ULL]);
  return hd.sub.a + r + *flag + v1 + *side_cnt + b0;
}

} // namespace s3
"

/-! ## 2. Compile-Time & Execution Parity Checks (`FlatInterp` + `FastInterp`) -/

private def p0Mod : LeanQbe.T.Module :=
  { fns := sound_p0_mod_fns, externs := [], exits := ["c0_abort"] }

#guard (PrintC.ppTModule p0Mod).isOk

private def zeroMem (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At 0#64

private def writeBytes (m : Mem 64) (addr : BitVec 64) (bs : List UInt8) : Mem 64 :=
  bs.zipIdx.foldl (fun acc (b, i) => acc.insert (addr + BitVec.ofNat 64 i) b) m

private def writeU32 (m : Mem 64) (addr : BitVec 64) (v : BitVec 32) : Mem 64 :=
  let bs := (List.range 4).map fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) &&& 0xFF)
  writeBytes m addr bs

private def writeU64 (m : Mem 64) (addr : BitVec 64) (v : BitVec 64) : Mem 64 :=
  let bs := (List.range 8).map fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) &&& 0xFF)
  writeBytes m addr bs

private def runFlat {argTys retTys : List Ty} (fn : Sym) (args : Tup Val argTys)
    (m0 : Mem 64) : IO (Tup Val retTys × Mem 64) :=
  match interpModule p0Mod 400000 fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def runFast1 (fused : Bool) (fn : Sym) (args : List UInt64) (m0 : Mem 64) :
    IO (UInt64 × Mem 64) := do
  let prog0 ← match FastInterp.compile p0Mod with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp compile failed on {fn}")
  let prog := if fused then FastInterp.fuse prog0 else prog0
  match FastInterp.AVM.run prog 400000 (FastInterp.AVM.init prog fn args m0) with
  | .done [r] m' => pure (r, m')
  | .done _ _ => throw (IO.userError s!"FastInterp {fn}: unexpected return arity")
  | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
  | .trap => throw (IO.userError s!"FastInterp {fn}: trap")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

#eval show IO Unit from do
  -- S3-34/S3-31: MASK32 = 0xFFFFFFFF + 1 + 44 = 4294967340
  let ((rMask, ()), _) ← runFlat (argTys := []) (retTys := [i64]) "s3__mask32_widen" () (zeroMem 64)
  assertEqIO rMask 4294967340#64 "s3__mask32_widen"

  -- S3-14: aliasing const T &, .regHandle const methods, local mem const &
  let m0 := zeroMem 256
  let ((rAlias, ()), _) ← runFlat (argTys := [i64, i64]) (retTys := [i32])
    "s3__test_aliasing_cases" (16#64, 32#64, ()) m0
  -- a = 99, b = 77, c = 123, d = 12 -> 99*10000 + 77*100 + 123 + 12 = 997835
  assertEqIO rAlias 997835#32 "s3__test_aliasing_cases"

  -- S3-34 valid multilevel qualification
  let mPtr := writeU32 (writeU64 m0 8#64 64#64) 64#64 321#32
  let ((rMulti, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "s3__legal_multilevel_const" (8#64, ()) mPtr
  assertEqIO rMulti 321#32 "s3__legal_multilevel_const"

  -- S3-15: do-while continue with hoisted std & InplaceVector conditions
  -- limit = 4: even cur values 0 + 2 = 2, final cur = 4 -> 204
  let ((rDwOpt, ()), _) ← runFlat (argTys := [i64, i32]) (retTys := [i32])
    "s3__do_while_cont_opt" (16#64, 4#32, ()) m0
  assertEqIO rDwOpt 204#32 "s3__do_while_cont_opt"
  -- n = 2: 2 continues push 11 & 12 (size 3), then acc += iv[2] (12), k=3, TryPushBack fails
  let ((rDwIvec, ()), _) ← runFlat (argTys := [i32]) (retTys := [i32])
    "s3__do_while_cont_ivec" (2#32, ()) m0
  assertEqIO rDwIvec 12303#32 "s3__do_while_cont_ivec"

  -- S3-32: Temporary RAII destructors
  let ((rTemp, ()), mTemp) ← runFlat (argTys := [i64]) (retTys := [i32])
    "s3__test_temp_raii" (16#64, ()) m0
  assertEqIO rTemp 78807#32 "s3__test_temp_raii"
  assertEqIO (loadVal mTemp i32 16#64) (some 7#32) "temp raii restored flag"
  let ((rTempRet, ()), mTempRet) ← runFlat (argTys := [i64, i64]) (retTys := [i32])
    "s3__test_temp_raii_return" (16#64, 32#64, ()) m0
  assertEqIO rTempRet 30#32 "s3__test_temp_raii_return"
  assertEqIO (loadVal mTempRet i32 16#64) (some 3#32) "outer guard restored on return"
  assertEqIO (loadVal mTempRet i32 32#64) (some 4#32) "temp guard restored on return"

  -- S3-33: SROA init/assign & wrapped arrow single evaluation
  let mSroa :=
    writeU64 (writeU64 (writeU64 (writeU64 m0 16#64 11#64) 24#64 22#64) 32#64 33#64) 40#64 44#64
  let mSroa := writeU64 (mSroa.insert 64#64 (1 : UInt8)) 72#64 55#64
  let ((rSroa, ()), mSroa') ← runFlat (argTys := [i64, i64, i64, i64]) (retTys := [i64])
    "s3__test_sroa_no_dup" (16#64, 64#64, 128#64, 136#64, ()) mSroa
  -- p={11,22}, q={33,44}, ov=55 -> sum = 165; c1 = 2 (NOT 4!), c2 = 1 (NOT 2!)
  assertEqIO rSroa 165#64 "s3__test_sroa_no_dup"
  assertEqIO (loadVal mSroa' i32 128#64) (some 2#32) "sroa pair ptr called once per bind"
  assertEqIO (loadVal mSroa' i32 136#64) (some 1#32) "wrapped arrow called once across fields"

  -- S3-51: mangling fixes
  let ((rMgl, ()), _) ← runFlat (argTys := []) (retTys := [i32]) "s3__test_mangle_fixes" () m0
  assertEqIO rMgl 324#32 "s3__test_mangle_fixes"

  -- S3-52: subobj default arg + ref_ret_with_raii + eager value_or + expected<T, span>::error
  let m52 := writeU32 m0 48#64 19#32
  let m52 := (m52.insert 96#64 (27 : UInt8)).insert 97#64 (99 : UInt8)
  let ((r52, ()), _) ← runFlat (argTys := [i64, i64, i64, i64]) (retTys := [i32])
    "s3__test_s3_52" (16#64, 48#64, 64#64, 96#64, ()) m52
  -- 42 + 19 + 6 + 3 + 1 + 27 = 98
  assertEqIO r52 98#32 "s3__test_s3_52"

  -- FastInterp unfused + fused parity spot checks
  for fused in [false, true] do
    let (rsMask, _) ← runFast1 fused "s3__mask32_widen" [] m0
    assertEqIO rsMask 4294967340 s!"FastInterp(fused={fused}) s3__mask32_widen"
    let (rsAlias, _) ← runFast1 fused "s3__test_aliasing_cases" [16, 32] m0
    assertEqIO rsAlias.toUInt32 997835 s!"FastInterp(fused={fused}) s3__test_aliasing_cases"
    let (rsDw, _) ← runFast1 fused "s3__do_while_cont_opt" [16, 4] m0
    assertEqIO rsDw.toUInt32 204 s!"FastInterp(fused={fused}) s3__do_while_cont_opt"
    let (rs52, _) ← runFast1 fused "s3__test_s3_52" [16, 48, 64, 96] m52
    assertEqIO rs52.toUInt32 98 s!"FastInterp(fused={fused}) s3__test_s3_52"

/-! ## 3. Fail-Closed Negative Soundness Tests (`errHas`) -/

section NegativeSoundnessTests

-- S3-14: Mutating non-memory local frozen by `const T &` alias (assign / inc / mut method / move)
#guard errHas (compileCpp0ToC0 "
u32 f(void) { u32 x = 10u; const u32 & r = x; x = 42u; return r; }
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
u32 f(void) { u32 x = 10u; const u32 & r = x; x++; return r; }
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
struct S { u32 v; void set(u32 k) { v = k; } };
u32 f(void) { S s = {0}; s.v = 1u; const S & r = s; s.set(9u); return r.v; }
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
u64 f(void) { u64 x = 5ULL; const u64 & r = x; return std::move(x) + r; }
") "while const reference 'r' aliases it"

-- S3-14: Passing non-memory argument to memory-backed aliasing `const T &` parameter
#guard errHas (compileCpp0ToC0 "
u32 raw(const u32 & r, u32 * p) { *p = 9u; return r; }
u32 bad(u32 * p) { return raw(42u, p); }
") "no matching overload"

#guard errHas (compileCpp0Core "
u32 raw(const u32 & r, u32 * p) { *p = 9u; return r; }
u32 bad(u32 * p) { return raw(42u, p); }
") "cannot bind memory-backed 'const T &' to non-memory argument"

-- S3-34: Unsafe multi-level pointer qualification `T **` -> `const T **` across = and casts
#guard errHas (compileCpp0ToC0 "
u32 f(u32 ** p) { const u32 ** q = p; return **q; }
") "missing intervening 'const'"

#guard errHas (compileCpp0ToC0 "
u32 f(u32 ** p) { const u32 ** q = static_cast<const u32 **>(p); return **q; }
") "missing intervening 'const'"

#guard errHas (compileCpp0ToC0 "
u32 f(u32 ** p) { const u32 ** q = reinterpret_cast<const u32 **>(p); return **q; }
") "missing intervening 'const'"

#guard errHas (compileCpp0ToC0 "
u32 f(u32 ** p) { const u32 ** q = (const u32 **)p; return **q; }
") "missing intervening 'const'"

#guard errHas (compileCpp0ToC0 "
u32 f(u32 *** p) { const u32 * const ** q = p; return ***q; }
") "missing intervening 'const'"

-- S3-32: Unlowerable temporary RAII inside ternary branch, do-while cond, or dangling ref return
#guard errHas (compileCpp0ToC0 "
class G { u32 * p; u32 o; public: G(u32 * x) : p(x), o(*x) { *p = 1u; } ~G() { *p = o; }
  u32 get() const { return *p; } };
u32 f(bool c, u32 * x) { return c ? G(x).get() : 0u; }
") "temporary RAII object inside '?:' branch"

#guard errHas (compileCpp0ToC0 "
class G { u32 * p; u32 o; public: G(u32 * x) : p(x), o(*x) { *p = 1u; } ~G() { *p = o; }
  u32 get() const { return *p; } };
const G & f(u32 * x) { return G(x); }
") "non-memory temporary"

#guard errHas (compileCpp0ToC0 "
const u32 & f(void) { u32 loc = 7u; return loc; }
") "dangling reference"

-- S3-51: Cross-namespace mangled identifier collision fails closed (`a::b__c` vs `a::b::c`)
#guard errHas (compileCpp0ToC0 "
namespace a { u32 b__c(void) { return 1u; } }
namespace a { namespace b { u32 c(void) { return 2u; } } }
") "mangled identifier collision"

-- S3-52: Returning const T & to inline const table entry fails closed
#guard errHas (compileCpp0ToC0 "
static const u32 kT[2] = {1u, 2u};
const u32 & bad(void) { return kT[0]; }
") "inline constant table entry"

end NegativeSoundnessTests

/-! ## 4. Formal `FrameCalc` Soundness WP Proofs (`<= std3`) -/

section WpProofs

theorem read_after_write_wp (Γ : Env) (X : XPost) (p : BitVec 64) (v0 : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell (t := i32) p v0 ⋆ R) m) :
    Func.wp Γ s3__read_after_write_body (p, p, ()) m
      (fun r m' => r.1 = 99#32 ∧ (cell (t := i32) p 99#32 ⋆ R) m') X := by
  dsimp only [Func.wp, s3__read_after_write_body]
  sym =>
    fsteps
    framecalc

theorem read_non_alias_handle_wp (Γ : Env) (X : XPost) (raw : BitVec 64) (m : Mem 64) :
    Func.wp Γ s3__read_non_alias_handle_body (raw, ()) m
      (fun r m' => r.1 = raw + 1#64 ∧ m' = m) X := by
  dsimp only [Func.wp, s3__read_non_alias_handle_body]
  sym =>
    fsteps
    framecalc

theorem mask32_widen_wp (Γ : Env) (X : XPost) (m : Mem 64) :
    Func.wp Γ s3__mask32_widen_body () m
      (fun r m' => r.1 = 4294967340#64 ∧ m' = m) X := by
  dsimp only [Func.wp, s3__mask32_widen_body]
  sym =>
    fsteps
    framecalc

end WpProofs

#assert_std3 sound_p0_mod_fns_wf
#assert_std3 read_after_write_wp
#assert_std3 read_non_alias_handle_wp
#assert_std3 mask32_widen_wp

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``sound_p0_mod_fns_wf
    , ``read_after_write_wp
    , ``read_non_alias_handle_wp
    , ``mask32_widen_wp
    ]

end

end LeanQbeTest.T.SoundnessP0Cpp0Test
