/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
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
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# `C0PP-M4b` Upstream Porting-Fidelity Suite (`CopySem`, Scalar `&local`, `Abi16B`, `MultiTuMerge`)

Comprehensive 4-way differential verification (`FlatInterp`, unfused & fused `FastInterp.RB64`,
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, and `PrintCpp`
emission checks), fail-closed compile-time negative guards, and `#assert_std3` axiom audit:
1. **`Cpp/CopySem.lean` (`LK-F1`):** copyable 8-byte `.regHandle` RC smart pointers (`ObjRef`
   matching Lean 4's `object_ref` with `(raw & 1)` scalar skip & `m_rc == 0` persistent `.olean`
   skip, inc-before-dec & `this != &o` copy-assign, copy-init, pass/return-by-value, NRVO, move
   steal, temporary lifetime extension, ternary/short-circuit, and RAII cleanup across early
   `return`/`break`/`continue`/`goto`) + strict move-only non-copyable rejection.
2. **Scalar `&local` `stackalloc` Promotion (`BF-4` / `LK-F2`):** `&out_len`, `&b`, `&flag`, `&ptr`,
   compound assign, pre/post inc/dec, mutable `T &`, alias-promoted `const T &`, address-taken
   scalar param spill, address-taken `ObjRef`, non-aliased `const T &` register preservation, and
   escape / use-after-scope negative guards.
3. **`Cpp/Abi16B.lean` (`BF-5`):** 16-byte 2-register `[i64, i64]` value ABI for `CBS`,
   `span<const u8>`, `Pair64`, and packed 3-field `Packed16` across `extern "C"` chains and loops
   (zero `stackalloc`), plus 6-GPR ceiling and `f64` rejection guards.
4. **`Cpp/MultiTuMerge.lean` (`BF-5` / `LK-F4`):** multi-TU `header.hpp` + `tu_a.cpp` + `tu_b.cpp`
   linking with out-of-line ctors/dtors/methods, class-scoped `using size_type`, cross-TU overload
   mangling unification, alpha-equivalent inline helper dedup, and TU-private `static` isolation.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0ppM4bFidelityTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: 0 X64/Arm64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "C0ppM4bFidelityTest leaked arch imports: {arch.toList}"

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
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 800000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Stackalloc-Free Positive Module: Copyable 8B RC `ObjRef` & 16B 2-Reg `CBS`/`Span` ABI -/

cpp0_decl! (wf := true, prune_inline := true) m4b_fast_mod "
struct RcAudit {
  u32 incs;
  u32 decs;
  u32 frees;
};

struct LeanObj {
  i32 m_rc;
  u32 m_tag;
  u64 m_payload;
  RcAudit * m_aud;
};

static inline void lean_inc(LeanObj * o) {
  u64 raw = reinterpret_cast<u64>(o);
  if (raw == 0ULL || (raw & 1ULL) != 0ULL) { return; }
  if (o->m_rc > 0) {
    o->m_rc += 1;
    o->m_aud->incs += 1u;
  }
}

static inline void lean_dec(LeanObj * o) {
  u64 raw = reinterpret_cast<u64>(o);
  if (raw == 0ULL || (raw & 1ULL) != 0ULL) { return; }
  if (o->m_rc > 0) {
    o->m_rc -= 1;
    o->m_aud->decs += 1u;
    if (o->m_rc == 0) {
      o->m_aud->frees += 1u;
    }
  }
}

class ObjRef {
private:
  LeanObj * m_obj;
public:
  inline ObjRef() : m_obj(nullptr) {}
  inline ObjRef(LeanObj * o) : m_obj(o) {}
  inline ObjRef(const ObjRef & o) : m_obj(o.m_obj) {
    lean_inc(m_obj);
  }
  inline ObjRef & operator=(const ObjRef & o) {
    lean_inc(o.m_obj);
    lean_dec(m_obj);
    m_obj = o.m_obj;
    return *this;
  }
  inline ObjRef(ObjRef && o) : m_obj(o.m_obj) {
    o.m_obj = nullptr;
  }
  inline ObjRef & operator=(ObjRef && o) {
    if (this != &o) {
      lean_dec(m_obj);
      m_obj = o.m_obj;
      o.m_obj = nullptr;
    }
    return *this;
  }
  inline ~ObjRef() {
    lean_dec(m_obj);
  }
  inline u64 raw_bits(void) const { return reinterpret_cast<u64>(m_obj); }
  inline u64 payload(void) const {
    u64 raw = reinterpret_cast<u64>(m_obj);
    if (raw == 0ULL) { return 0ULL; }
    if ((raw & 1ULL) != 0ULL) { return raw >> 1ULL; }
    return m_obj->m_payload;
  }
};

static_assert(sizeof(ObjRef) == 8ULL, \"ObjRef must be 8-byte regHandle\");

class SelfGuardRef {
private:
  LeanObj * m_obj;
public:
  inline SelfGuardRef() : m_obj(nullptr) {}
  inline SelfGuardRef(LeanObj * o) : m_obj(o) {}
  inline SelfGuardRef(const SelfGuardRef & o) : m_obj(o.m_obj) {
    lean_inc(m_obj);
  }
  inline SelfGuardRef & operator=(const SelfGuardRef & o) {
    if (this != &o) {
      lean_dec(m_obj);
      m_obj = o.m_obj;
      lean_inc(m_obj);
    }
    return *this;
  }
  inline ~SelfGuardRef() {
    lean_dec(m_obj);
  }
  inline u64 payload(void) const {
    return (m_obj == nullptr) ? 0ULL : m_obj->m_payload;
  }
};

static u64 take_obj_by_val(ObjRef x) {
  return x.payload();
}

static u64 borrow_obj_ref(const ObjRef & x) {
  return x.payload();
}

static ObjRef make_nrvo_obj(LeanObj * o) {
  ObjRef local(o);
  return local;
}

static ObjRef copy_from_cref(const ObjRef & r) {
  return r;
}

static bool check_val_nonzero(ObjRef x) {
  return x.payload() != 0ULL;
}

static u64 test_rc_exit_paths(LeanObj * obj, u32 mode) {
  ObjRef outer(obj);
  if (mode == 0u) {
    ObjRef inner = outer;
    return inner.payload();
  }
  u64 sum = 0ULL;
  if (mode == 1u) {
    u32 i = 0u;
    while (i < 4u) {
      ObjRef lp = outer;
      sum += lp.payload();
      if (i == 1u) { break; }
      i += 1u;
    }
    return sum;
  }
  if (mode == 2u) {
    for (u32 i = 0u; i < 3u; i += 1u) {
      ObjRef lp = outer;
      if (i == 1u) { continue; }
      sum += lp.payload();
    }
    return sum;
  }
  {
    ObjRef g = outer;
    sum = g.payload();
    goto done_lbl;
  }
done_lbl:
  return sum;
}

extern \"C\" u64 test_m4b_rc_copy_semantics(LeanObj * objA, LeanObj * objB,
    LeanObj * persistObj, RcAudit * aud) {
  u64 acc = 0ULL;
  // 1. Copy-init, direct copy-ctor, auto copy, borrow, pass-by-val, move, self-assign
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  objA->m_rc = 1; objA->m_tag = 1u; objA->m_payload = 11ULL; objA->m_aud = aud;
  objB->m_rc = 1; objB->m_tag = 2u; objB->m_payload = 22ULL; objB->m_aud = aud;
  {
    ObjRef a(objA);
    ObjRef b = a;
    ObjRef c(a);
    auto d = b;
    if (objA->m_rc != 4 || aud->incs != 3u) { return 1001ULL; }
    u32 incs_before_borrow = aud->incs;
    acc += borrow_obj_ref(a); // +11 (0 incs!)
    if (aud->incs != incs_before_borrow || objA->m_rc != 4) { return 1002ULL; }
    acc += take_obj_by_val(a); // +11 (1 inc + 1 dec)
    if (objA->m_rc != 4 || aud->incs != 4u || aud->decs != 1u) { return 1003ULL; }
    acc += take_obj_by_val(std::move(d)); // +11 (0 incs, 1 dec)
    if (objA->m_rc != 3 || aud->incs != 4u || aud->decs != 2u) { return 1004ULL; }
    b = ObjRef(objB); // move-assign: objA 3->2, b owns objB (rc==1)
    if (objA->m_rc != 2 || objB->m_rc != 1) { return 1005ULL; }
    // Inc-before-dec self-assignment on rc == 1 MUST NOT free objB!
    b = b;
    if (objB->m_rc != 1 || aud->frees != 0u) { return 1006ULL; }
    c = b; // copy-assign: objB 1->2, objA 2->1
    if (objB->m_rc != 2 || objA->m_rc != 1) { return 1007ULL; }
    acc += c.payload(); // +22
  }
  if (objA->m_rc != 0 || objB->m_rc != 0 || aud->frees != 2u) { return 1008ULL; }

  // 2. NRVO, non-NRVO return, temp lifetime extension, ternary, short-circuit
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  objA->m_rc = 1; objB->m_rc = 1;
  {
    ObjRef r1 = make_nrvo_obj(objA); // NRVO: 0 incs, 0 decs
    if (aud->incs != 0u || aud->decs != 0u || objA->m_rc != 1) { return 1009ULL; }
    ObjRef r2 = copy_from_cref(r1); // copy-return: 1 inc
    if (aud->incs != 1u || objA->m_rc != 2) { return 1010ULL; }
    const ObjRef & lext = copy_from_cref(r1); // lifetime-extended temp: rc == 3
    if (objA->m_rc != 3) { return 1011ULL; }
    bool flag = true;
    ObjRef t1 = flag ? r1 : ObjRef(objB); // true branch copies r1 -> rc == 4, objB untouched!
    if (objA->m_rc != 4 || objB->m_rc != 1) { return 1012ULL; }
    u32 incs_sc = aud->incs;
    bool sc_false = false && check_val_nonzero(r1);
    if (sc_false || aud->incs != incs_sc) { return 1013ULL; }
    bool sc_true = true && check_val_nonzero(r1);
    if (!sc_true || aud->incs != incs_sc + 1u || objA->m_rc != 4) { return 1014ULL; }
    acc += lext.payload() + t1.payload() + r2.payload(); // +33
  }
  if (objA->m_rc != 0 || aud->frees != 1u) { return 1015ULL; }
  // Clean up unused objB via ObjRef
  { ObjRef dropB(objB); }
  if (objB->m_rc != 0 || aud->frees != 2u) { return 1016ULL; }

  // 3. Tagged scalar ((raw & 1) == 1) & persistent .olean (m_rc == 0): 0 RC traffic!
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  persistObj->m_rc = 0; persistObj->m_tag = 9u; persistObj->m_payload = 77ULL;
  persistObj->m_aud = aud;
  {
    LeanObj * tagged = reinterpret_cast<LeanObj *>(0x15ULL); // payload = 0x15 >> 1 = 10
    ObjRef ts1(tagged);
    ObjRef ts2 = ts1;
    ts2 = ts1;
    ObjRef po1(persistObj);
    ObjRef po2 = po1;
    po2 = po1;
    acc += take_obj_by_val(ts2) + take_obj_by_val(po2); // +10 + 77
  }
  if (aud->incs != 0u || aud->decs != 0u || aud->frees != 0u || persistObj->m_rc != 0) {
    return 1017ULL;
  }

  // 4. SelfGuardRef (this != &o) + RAII cleanup on early return, break, continue, goto
  aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
  objA->m_rc = 1;
  {
    SelfGuardRef sg(objA);
    sg = sg; // this == &o skipped -> 0 incs, 0 decs!
    if (aud->incs != 0u || aud->decs != 0u || objA->m_rc != 1) { return 1018ULL; }
    SelfGuardRef sg2 = sg;
    sg2 = sg;
    acc += sg2.payload(); // +11
  }
  if (objA->m_rc != 0 || aud->frees != 1u) { return 1019ULL; }

  for (u32 m = 0u; m < 4u; m += 1u) {
    aud->incs = 0u; aud->decs = 0u; aud->frees = 0u;
    objA->m_rc = 1;
    u64 r = test_rc_exit_paths(objA, m);
    if (objA->m_rc != 0 || aud->frees != 1u) { return 1020ULL + static_cast<u64>(m); }
    acc += r; // m=0:11, m=1:22, m=2:22, m=3:11 => +66
  }
  return acc; // 11+11+11+22 + 33 + 10+77 + 11 + 66 = 252
}

// =========================================================================
// 16-Byte 2-Register Value ABI (`CBS`, `Packed16`, `Pair64`, `span<const u8>`)
// =========================================================================
struct CBS {
  const u8 * data;
  u64 len;
  inline CBS() : data(nullptr), len(0ULL) {}
  inline CBS(const u8 * d, u64 l) : data(d), len(l) {}
  inline u64 size(void) const { return len; }
  inline void skip(u64 n) {
    if (n <= len) {
      data = data + n;
      len -= n;
    }
  }
};

struct Packed16 {
  u32 lo_a;
  u32 lo_b;
  u64 hi_c;
};

struct Pair64 {
  u64 first;
  u64 second;
};

static_assert(sizeof(CBS) == 16ULL, \"CBS must be 16B\");
static_assert(sizeof(Packed16) == 16ULL, \"Packed16 must be 16B\");

extern \"C\" CBS c0pp_cbs_make(const u8 * p, u64 n) {
  return CBS(p, n);
}

extern \"C\" CBS c0pp_cbs_advance(CBS c, u64 n) {
  c.skip(n);
  return c;
}

extern \"C\" u64 c0pp_cbs_sum(CBS c) {
  u64 acc = 0ULL;
  while (c.size() > 0ULL) {
    acc += static_cast<u64>(c.data[0]);
    c.skip(1ULL);
  }
  return acc;
}

extern \"C\" Packed16 c0pp_packed16_step(Packed16 p, u32 da, u32 db) {
  p.lo_a += da;
  p.lo_b += db;
  p.hi_c += static_cast<u64>(p.lo_a) + static_cast<u64>(p.lo_b);
  return p;
}

extern \"C\" span<const u8> c0pp_span_trim(span<const u8> s, u64 skip) {
  return s.subspan(skip);
}

extern \"C\" Pair64 c0pp_pair_swap(Pair64 p) {
  Pair64 out;
  out.first = p.second;
  out.second = p.first;
  return out;
}

extern \"C\" u64 test_m4b_abi16b_chains(const u8 * buf, u64 len) {
  // 1. CBS multi-function value chain + loop carry (0 stackalloc!)
  CBS c0 = c0pp_cbs_make(buf, len);
  CBS c1 = c0pp_cbs_advance(c0, 1ULL);
  u64 s1 = c0pp_cbs_sum(c1);
  // 2. Packed16 (3 fields -> exact 2 x i64 regs!)
  Packed16 p0;
  p0.lo_a = 3u;
  p0.lo_b = 7u;
  p0.hi_c = 100ULL;
  Packed16 p1 = c0pp_packed16_step(p0, 2u, 4u); // lo_a=5, lo_b=11, hi_c=116
  Packed16 p2 = c0pp_packed16_step(p1, 1u, 1u); // lo_a=6, lo_b=12, hi_c=134
  // 3. extern \"C\" span<const u8> 2-reg ABI
  span<const u8> sp0(buf, len);
  span<const u8> sp1 = c0pp_span_trim(sp0, 2ULL);
  u64 s2 = 0ULL;
  for (u64 i = 0ULL; i < sp1.size(); i += 1ULL) {
    s2 += static_cast<u64>(sp1[i]);
  }
  // 4. Pair64 value swap
  Pair64 pr;
  pr.first = 10ULL;
  pr.second = 25ULL;
  Pair64 sw = c0pp_pair_swap(pr);
  return s1 + p2.hi_c + static_cast<u64>(p2.lo_a + p2.lo_b) + s2 + sw.first * 2ULL + sw.second;
}

// Non-aliased `const u32 &` MUST stay 1 register (`.valueReg`, 0 stackalloc!)
u32 test_m4b_const_ref_reg_only(const u32 & x) {
  return x + 1u;
}
"

-- Verify exact 2-register `[i64, i64]` ABI signatures & zero `stackalloc`!
#guard c0pp_cbs_make.as == [i64, i64] && c0pp_cbs_make.rs == [i64, i64]
#guard c0pp_cbs_advance.as == [i64, i64, i64] && c0pp_cbs_advance.rs == [i64, i64]
#guard c0pp_cbs_sum.as == [i64, i64] && c0pp_cbs_sum.rs == [i64]
#guard c0pp_packed16_step.as == [i64, i64, i32, i32] && c0pp_packed16_step.rs == [i64, i64]
#guard c0pp_span_trim.as == [i64, i64, i64] && c0pp_span_trim.rs == [i64, i64]
#guard c0pp_pair_swap.as == [i64, i64] && c0pp_pair_swap.rs == [i64, i64]
#guard test_m4b_const_ref_reg_only.as == [i32] && test_m4b_const_ref_reg_only.rs == [i32]
#guard m4b_fast_mod_fns.all Fn.noStackAlloc == true

private def m4bFastMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4b_fast_mod_fns.length [] m4b_fast_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4bFastMod.checkAcyclic == true
#guard (PrintC.ppTModule m4bFastMod).isOk
#guard (PrintC.ppTHeader m4bFastMod).isOk
#guard (PrintCpp.ppTModule m4bFastMod).isOk

-- Expected ABI16B sum for buf = [10, 20, 30, 40]:
-- s1 = 20+30+40 = 90; p2.hi_c = 134; p2.lo_a+p2.lo_b = 18;
-- s2 = 30+40 = 70; sw.first*2 + sw.second = 50 + 10 = 60 => total = 372
private def seedBufMem (base : BitVec 64) : Mem 64 :=
  let m0 := zeroMemRegion 0#64 512
  let m1 := ([10, 20, 30, 40] : List UInt8).At base
  m0.union m1

-- 1.1 `FlatInterp` parity on `m4bFastMod`
#eval show IO Unit from do
  let m0 := seedBufMem 256#64
  let ((rRc, ()), m1) ← runFlatOn m4bFastMod "test_m4b_rc_copy_semantics"
    [i64, i64, i64, i64] [i64] (64#64, 96#64, 128#64, 160#64, ()) m0
  assertEqIO rRc 252#64 "FlatInterp m4b_rc_copy_semantics"
  let ((rAbi, ()), _) ← runFlatOn m4bFastMod "test_m4b_abi16b_chains"
    [i64, i64] [i64] (256#64, 4#64, ()) m1
  assertEqIO rAbi 372#64 "FlatInterp m4b_abi16b_chains"

-- 1.2 Unfused & Fused `FastInterp.RB64` parity on `m4bFastMod`
private def runM4bFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt m4bFastMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 800000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let m0 := seedBufMem 256#64
  let (rRc, m1) ← run1 "test_m4b_rc_copy_semantics" [64, 96, 128, 160] m0
  assertEqIO rRc 252 s!"FastInterp(fused={fused}) m4b_rc_copy_semantics"
  let (rAbi, _) ← run1 "test_m4b_abi16b_chains" [256, 4] m1
  assertEqIO rAbi 372 s!"FastInterp(fused={fused}) m4b_abi16b_chains"

#eval runM4bFastSuite false
#eval runM4bFastSuite true

/-! ## 2. StackAlloc Positive Module: Scalar `&local` Promotion (`BF-4` / `LK-F2`) -/

cpp0_decl! (wf := true, prune_inline := true) m4b_stack_mod "
struct CBS {
  const u8 * data;
  u64 len;
  inline CBS(const u8 * d, u64 l) : data(d), len(l) {}
};

static bool cbs_get_u8(CBS * cbs, u8 * out) {
  if (cbs->len == 0ULL) { return false; }
  *out = cbs->data[0];
  cbs->data = cbs->data + 1;
  cbs->len -= 1ULL;
  return true;
}

static void write_out_len(u64 * out_len, u64 val) {
  *out_len = val;
}

static void set_bool_flag(bool * flag) {
  *flag = true;
}

struct Node {
  i32 rc;
  u32 val;
};

static void helper_out_node(Node ** out, Node * src) {
  *out = src;
}

static void bump_mut_ref(u32 & r) {
  r += 1u;
}

static u32 alias_bump_probe(u32 * w, const u32 & probe) {
  u32 before = probe;
  *w += 1u;
  u32 after = probe;
  return before * 100u + after;
}

static void inc_u32_ptr(u32 * p) {
  *p += 1u;
}

static u32 spill_param_inc(u32 x) {
  inc_u32_ptr(&x);
  return x;
}

class LocalRc {
private:
  Node * m_n;
public:
  inline LocalRc() : m_n(nullptr) {}
  inline LocalRc(Node * n) : m_n(n) {}
  inline LocalRc(const LocalRc & o) : m_n(o.m_n) {
    if (m_n != nullptr) { m_n->rc += 1; }
  }
  inline LocalRc & operator=(const LocalRc & o) {
    if (o.m_n != nullptr) { o.m_n->rc += 1; }
    if (m_n != nullptr) { m_n->rc -= 1; }
    m_n = o.m_n;
    return *this;
  }
  inline LocalRc(LocalRc && o) : m_n(o.m_n) { o.m_n = nullptr; }
  inline LocalRc & operator=(LocalRc && o) {
    if (this != &o) {
      if (m_n != nullptr) { m_n->rc -= 1; }
      m_n = o.m_n;
      o.m_n = nullptr;
    }
    return *this;
  }
  inline ~LocalRc() {
    if (m_n != nullptr) { m_n->rc -= 1; }
  }
  inline u32 val(void) const { return (m_n == nullptr) ? 0u : m_n->val; }
};

static void swap_rc_ptrs(LocalRc * a, LocalRc * b) {
  LocalRc tmp = *a;
  *a = *b;
  *b = tmp;
}

extern \"C\" u64 test_m4b_scalar_addr_stackalloc(const u8 * buf, u64 len,
    Node * nA, Node * nB) {
  // 1. CBS_get_u8(&cbs, &b0) & (&b1)
  CBS cbs(buf, len);
  u8 b0 = 0u;
  u8 b1 = 0u;
  if (!cbs_get_u8(&cbs, &b0) || !cbs_get_u8(&cbs, &b1)) { return 2001ULL; }
  // 2. &out_len (u64) + &flag (bool)
  u64 out_len = 0ULL;
  write_out_len(&out_len, 42ULL);
  bool flag = false;
  set_bool_flag(&flag);
  if (!flag || out_len != 42ULL) { return 2002ULL; }
  // 3. Compound assign + pre/post inc/dec on address-taken u32 local
  u32 acc = 10u;
  u32 * pa = &acc;
  acc += 5u;
  acc++;
  ++acc;
  *pa += 3u;
  if (acc != 20u) { return 2003ULL; }
  // 4. Address-taken pointer local `Node * r = nullptr; helper(&r, ...)`
  nA->rc = 1; nA->val = 31u;
  nB->rc = 1; nB->val = 59u;
  Node * r = nullptr;
  helper_out_node(&r, nA);
  if (r == nullptr || r->val != 31u) { return 2004ULL; }
  // 5. Mutable reference binding `u32 & rr = refv;` + `bump_mut_ref(refv)`
  u32 refv = 7u;
  u32 & rr = refv;
  rr += 4u;
  bump_mut_ref(refv);
  if (refv != 12u) { return 2005ULL; }
  // 6. Alias-promoted `const u32 &` param with `&probe`
  u32 probe = 5u;
  u32 ap = alias_bump_probe(&probe, probe);
  if (ap != 506u || probe != 6u) { return 2006ULL; }
  // 7. Address-taken scalar parameter spill
  u32 sp_res = spill_param_inc(19u);
  if (sp_res != 20u) { return 2007ULL; }
  // 8. Address-taken copyable .regHandle RC locals (&ha, &hb) with exact RC == 0 at exit
  u32 rc_sum = 0u;
  {
    LocalRc ha(nA);
    LocalRc hb(nB);
    swap_rc_ptrs(&ha, &hb);
    rc_sum = ha.val() * 2u + hb.val(); // 59*2 + 31 = 149
  }
  if (nA->rc != 0 || nB->rc != 0) { return 2008ULL; }
  return static_cast<u64>(b0) + static_cast<u64>(b1) + out_len +
    static_cast<u64>(acc) + static_cast<u64>(refv) + static_cast<u64>(ap) +
    static_cast<u64>(sp_res) + static_cast<u64>(rc_sum);
}
"

private def m4bStackMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4b_stack_mod_fns.length [] m4b_stack_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4bStackMod.checkAcyclic == true
#guard (PrintC.ppTModule m4bStackMod).isOk
#guard (PrintC.ppTHeader m4bStackMod).isOk
#guard (PrintCpp.ppTModule m4bStackMod).isOk

-- Expected scalar stackalloc sum: b0(10) + b1(20) + 42 + 20 + 12 + 506 + 20 + 149 = 779
#eval show IO Unit from do
  let m0 := seedBufMem 256#64
  let ((rStk, ()), _) ← runFlatOn m4bStackMod "test_m4b_scalar_addr_stackalloc"
    [i64, i64, i64, i64] [i64] (256#64, 4#64, 64#64, 96#64, ()) m0
  assertEqIO rStk 779#64 "FlatInterp m4b_scalar_addr_stackalloc"

/-! ## 3. Multi-TU C0++ Linking & Execution (`header.hpp` + `tu_a.cpp` + `tu_b.cpp`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_c0pp_m4b_multitu_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "account.hpp"
  let tuAPath := tmpDir / "tu_a.cpp"
  let tuBPath := tmpDir / "tu_b.cpp"
  IO.FS.writeFile hdrPath "
#ifndef ACCOUNT_HPP
#define ACCOUNT_HPP

namespace bank {

class Account {
public:
  using size_type = u64;
private:
  u32 m_id;
  size_type m_bal;
public:
  Account(u32 id, size_type init);
  ~Account();
  void deposit(size_type amt);
  size_type balance(void) const;
  inline size_type doubled(void) const {
    size_type b = balance();
    return b * 2ULL;
  }
};

u64 scale_val(u32 x);
u64 shared_add(u64 a, u64 b);

} // namespace bank

#endif
"
  IO.FS.writeFile tuAPath "
#include \"cpp0.h\"
#include \"account.hpp\"

static u32 private_helper(u32 x) {
  return x + 10u;
}

extern \"C\" u64 test_m4b_multitu_entry(u32 x) {
  bank::Account acct(1u, static_cast<u64>(private_helper(x)));
  acct.deposit(bank::scale_val(x));
  u64 d = acct.doubled();
  return bank::shared_add(d, acct.balance());
}
"
  IO.FS.writeFile tuBPath "
#include \"cpp0.h\"
#include \"account.hpp\"

static u32 private_helper(u32 x) {
  return x * 3u;
}

namespace bank {

Account::Account(u32 id, size_type init) : m_id(id), m_bal(init) {}

Account::~Account() {
  m_bal = 0ULL;
}

void Account::deposit(size_type amt) {
  m_bal += amt + static_cast<size_type>(private_helper(m_id));
}

Account::size_type Account::balance(void) const {
  return m_bal;
}

// TU B defines TWO overloads of `scale_val` while TU A only saw `scale_val(u32)`!
u64 scale_val(u32 x) {
  return static_cast<u64>(x) * 4ULL;
}

u64 scale_val(u64 x) {
  return x * 8ULL;
}

// Also exercises inline `Account::doubled()` in TU B (different freshTmp IDs -> alpha-dedup!)
u64 shared_add(u64 a, u64 b) {
  Account tmp(2u, 1ULL);
  return a + b + tmp.doubled() - 2ULL;
}

} // namespace bank
"
  try
    elabCpp0Files (some `m4b_multitu_mod) [tuAPath.toString, tuBPath.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tuAPath catch _ => pure ()
    try IO.FS.removeFile tuBPath catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def m4bMultiTuMod : LeanQbe.T.Module :=
  { fns := topoSortFns m4b_multitu_mod_fns.length [] m4b_multitu_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard m4bMultiTuMod.checkAcyclic == true
#guard (PrintC.ppTModule m4bMultiTuMod).isOk
#guard (PrintC.ppTHeader m4bMultiTuMod).isOk
#guard (PrintCpp.ppTModule m4bMultiTuMod).isOk

-- Expected multi-TU result for x = 5:
-- init = tuA::private_helper(5) = 15
-- deposit(scale_val(5)=20): m_bal = 15 + 20 + tuB::private_helper(1)=3 => 38
-- doubled = 76, shared_add(76, 38) = 76 + 38 + 2 - 2 = 114!
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 64
  let ((rMt, ()), _) ← runFlatOn m4bMultiTuMod "test_m4b_multitu_entry"
    [i32] [i64] (5#32, ()) m0
  assertEqIO rMt 114#64 "FlatInterp m4b_multitu_entry(5)"

/-! ## 4. `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` -/

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def m4bAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"m4b_fast.h\"\n" ++
  "#include \"m4b_stack.h\"\n" ++
  "#include \"m4b_multitu.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t scratch[512];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  scratch[256] = 10u; scratch[257] = 20u; scratch[258] = 30u; scratch[259] = 40u;\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 200u; it++) {\n" ++
  "    ASSERT(test_m4b_rc_copy_semantics(base, base + 32ULL, base + 64ULL, base + 96ULL)\n" ++
  "           == 252ULL);\n" ++
  "    ASSERT(test_m4b_abi16b_chains(base + 256ULL, 4ULL) == 372ULL);\n" ++
  "    ASSERT(test_m4b_const_ref_reg_only(41u) == 42u);\n" ++
  "    ASSERT(test_m4b_scalar_addr_stackalloc(base + 256ULL, 4ULL, base, base + 32ULL)\n" ++
  "           == 779ULL);\n" ++
  "    ASSERT(test_m4b_multitu_entry(5u) == 114ULL);\n" ++
  "  }\n" ++
  "  printf(\"C0PP_M4B_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let fastC ← match PrintC.ppTModule m4bFastMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let fastH ← match PrintC.ppTHeader m4bFastMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackC ← match PrintC.ppTModule m4bStackMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackH ← match PrintC.ppTHeader m4bStackMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let mtC ← match PrintC.ppTModule m4bMultiTuMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let mtH ← match PrintC.ppTHeader m4bMultiTuMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/c0pp_m4b_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "m4b_fast.h") fastH
    IO.FS.writeFile (dir / "m4b_fast.c") fastC
    IO.FS.writeFile (dir / "m4b_stack.h") stackH
    IO.FS.writeFile (dir / "m4b_stack.c") stackC
    IO.FS.writeFile (dir / "m4b_multitu.h") mtH
    IO.FS.writeFile (dir / "m4b_multitu.c") mtC
    IO.FS.writeFile (dir / "driver.c") m4bAsanDriver
    let bin := dir / "m4b_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "m4b_fast.c").toString, (dir / "m4b_stack.c").toString
       , (dir / "m4b_multitu.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "C0PP_M4B_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Fail-Closed Negative Compile-Time Guards -/

section NegativeGuards

-- 5.1 Move-only `= delete` copy ctor / copy assign STILL strictly rejected!
#guard errHas (compileCpp0ToC0 "
class MoveOnly8 {
  u32 * p;
public:
  MoveOnly8(u32 * x) : p(x) {}
  MoveOnly8(const MoveOnly8 &) = delete;
  MoveOnly8 & operator=(const MoveOnly8 &) = delete;
  MoveOnly8(MoveOnly8 && o) : p(o.p) { o.p = nullptr; }
  ~MoveOnly8() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  MoveOnly8 a(p);
  MoveOnly8 b = a;
}
") "copy"

#guard errHas (compileCpp0ToC0 "
class MoveOnly8 {
  u32 * p;
public:
  MoveOnly8(u32 * x) : p(x) {}
  MoveOnly8(const MoveOnly8 &) = delete;
  MoveOnly8 & operator=(const MoveOnly8 &) = delete;
  MoveOnly8(MoveOnly8 && o) : p(o.p) { o.p = nullptr; }
  MoveOnly8 & operator=(MoveOnly8 && o) { p = o.p; o.p = nullptr; return *this; }
  ~MoveOnly8() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  MoveOnly8 a(p);
  MoveOnly8 b(p);
  b = a;
}
") "copy-assign"

-- 5.2 RAII `.regHandle` with `~T()` and NO user copy ctor STILL non-copyable!
#guard errHas (compileCpp0ToC0 "
class NoCopyDtor {
  u32 * p;
public:
  NoCopyDtor(u32 * x) : p(x) {}
  ~NoCopyDtor() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  NoCopyDtor a(p);
  NoCopyDtor b = a;
}
") "copy"

-- 5.3 Escaping `&scalar_local` return / outer-scope store / non-local store REJECTED!
#guard errHas (compileCpp0ToC0 "
u64 * bad(void) {
  u64 x = 7ULL;
  return &x;
}
") "dangling stack pointer"

#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  u32 * outer = nullptr;
  {
    u32 inner = 5u;
    outer = &inner;
  }
  return *outer;
}
") "use-after-scope"

#guard errHas (compileCpp0ToC0 "
void bad(u64 ** out_pp) {
  u64 x = 1ULL;
  *out_pp = &x;
}
") "dangling pointer"

#guard errHas (compileCpp0ToC0 "
u32 & bad(void) {
  u32 x = 1u;
  return x;
}
") "dangling reference"

#guard errHas (compileCpp0ToC0 "
u32 & bad(u32 x) {
  return x;
}
") "dangling reference"

-- 5.4 16B struct SysV 5-GPR straddle-to-stack guard & f64 16B guard REJECTED!
#guard errHas (compileCpp0ToC0 "
struct CBS { const u8 * data; u64 len; };
u64 bad(u64 a, u64 b, u64 c, u64 d, u64 e, CBS cbs) {
  return a + b + c + d + e + cbs.len;
}
") "6-register"

#guard errHas (compileCpp0ToC0 "
struct PairF64 { f64 x; f64 y; };
f64 bad(PairF64 p) {
  return p.x + p.y;
}
") "cannot pass >8B class"

-- 5.5 Conflicting non-inline duplicate across multi-TU REJECTED!
#guard errHas (compileCpp0MultiToC0 [
  ("u64 clash(u64 x) { return x + 1ULL; }", {}),
  ("u64 clash(u64 x) { return x + 2ULL; }", {})
]) "duplicate definition of function 'clash'"

end NegativeGuards

/-! ## 6. `<= std3` Axiom Audit Gate -/

theorem c0pp_m4b_wf_std3 :
    (∀ f ∈ m4b_fast_mod_fns, f.Wf) ∧
    (∀ f ∈ m4b_stack_mod_fns, f.Wf) ∧
    (∀ f ∈ m4b_multitu_mod_fns, f.Wf) :=
  ⟨m4b_fast_mod_fns_wf, m4b_stack_mod_fns_wf, m4b_multitu_mod_fns_wf⟩

#assert_std3 c0pp_m4b_wf_std3

end LeanQbeTest.T.C0ppM4bFidelityTest
