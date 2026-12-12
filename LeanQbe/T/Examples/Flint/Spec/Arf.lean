/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb

/-!
# FrameCalc WP Specs for All 32 FLINT / Arb `arf` C0 Functions (`Flint/Spec/Arf.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) contracts matching every function in
`Flint/Src/Arf.lean` (`arb_ctx_alloc`, `arf_bi_*` helpers, `arf_*` constructors, predicates,
exact total order, `mag` bounds, and rigorous error-bounded arithmetic `arf_{add,sub,mul,div,
set_fmpq,sqrt}_err`), closing `flintArfSpecs` (`32` rows) cleanly for `flintArfMod_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Value & Rounding-Error Predicates -/

/-- Exact rational error-bound coverage: when `(vr, er)` is finite `(m, some e)`,
`q ∈ [m - e, m + e]`. -/
def ArfRatErrCovers (q : Rat) (vr : ArfVal) (er : Option Rat) : Prop :=
  match vr, er with
  | .finite m, some e => 0 ≤ e ∧ m - e ≤ q ∧ q ≤ m + e
  | _, _ => True

/-- Exact real error-bound coverage: when `(vr, er)` is finite `(m, some e)`,
`x ∈ [m - e, m + e]`. -/
def ArfRealErrCovers (x : CReal) (vr : ArfVal) (er : Option Rat) : Prop :=
  match vr, er with
  | .finite m, some e => 0 ≤ e ∧ CReal.ofRat (m - e) ≤ x ∧ x ≤ CReal.ofRat (m + e)
  | _, _ => True

/-- Exact `Nat` bit-length of `n : Nat` (`0` for `0`, `⌊log2 n⌋ + 1` for `n > 0`). -/
def natBitLen (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + natBitLen (n / 2)
termination_by n

/-- Exact signed 64-bit sign result (`-1, 0, +1`) of an `ArfVal`. -/
def arfSgnVal : ArfVal → Int
  | .finite q => if q < 0 then -1 else if 0 < q then 1 else 0
  | .posInf => 1
  | .negInf => -1
  | .nan => 0

/-- Exact total order comparison `(-1, 0, +1)` on non-NaN `ArfVal`s (`0` if either is `nan`). -/
def arfCmpVal : ArfVal → ArfVal → Int
  | .nan, _ => 0
  | _, .nan => 0
  | .negInf, .negInf => 0
  | .negInf, _ => -1
  | _, .negInf => 1
  | .posInf, .posInf => 0
  | .posInf, _ => 1
  | _, .posInf => -1
  | .finite x, .finite y => if x < y then -1 else if y < x then 1 else 0

/-- Exact `ArfVal` negation. -/
def ArfVal.neg : ArfVal → ArfVal
  | .finite q => .finite (-q)
  | .posInf => .negInf
  | .negInf => .posInf
  | .nan => .nan

/-- Exact `ArfVal` absolute value. -/
def ArfVal.abs : ArfVal → ArfVal
  | .finite q => .finite q.abs
  | .posInf => .posInf
  | .negInf => .posInf
  | .nan => .nan

/-- Extended non-negative magnitude `Option Rat` of `|x|` (`none` for `±∞` or `NaN`). -/
def ArfVal.absMagOpt : ArfVal → Option Rat
  | .finite q => some q.abs
  | _ => none

/-- `ARB_PREC_MAX = 65536`. -/
def arbPrecMax : Nat := 65536

/-- Limb-count upper bound on the `BigInt` mantissa of an `arf_t` stored at `p` in `m`. -/
def ArfLimbsLe (st : PoolState) (m : Mem 64) (p : BitVec 64) (bound : Nat) : Prop :=
  ∀ mant : BitVec 64, loadVal m i64 p = some mant →
    ∀ z : Int, BigInt.Denotes st mant z → biLimbs z ≤ bound

/-- Shifted limb buffer size `na + shift/64 + (shift%64 ≠ 0 ? 1 : 0)` used by `arf_bi_shl`. -/
def arfShlLimbs (na shift : Nat) : Nat :=
  na + shift / 64 + if shift % 64 ≠ 0 then 1 else 0

/-- Pool-limb upper bound consumed by `arf_add_err`. -/
def arfAddCost (bx by_ : Nat) : Nat :=
  2 * (bx + by_) + 12304

/-- Pool-budget precondition for `arf_add_err`. -/
def arfAddBudget (bx by_ p : Nat) (st : PoolState) : Prop :=
  p ≤ arbPrecMax ∧ arfAddCost bx by_ ≤ st.freeLimbs ∧ 8192 ≤ st.scratch.length

/-- Pool-limb upper bound consumed by `arf_sub_err`. -/
def arfSubCost (bx by_ : Nat) : Nat :=
  by_ + 1 + arfAddCost bx by_

/-- Pool-budget precondition for `arf_sub_err`. -/
def arfSubBudget (bx by_ p : Nat) (st : PoolState) : Prop :=
  p ≤ arbPrecMax ∧ arfSubCost bx by_ ≤ st.freeLimbs ∧ 8192 ≤ st.scratch.length

/-- Pool-limb upper bound consumed by `arf_mul_err`. -/
def arfMulCost (bx by_ : Nat) : Nat :=
  3 * (bx + by_) + 3

/-- Pool-budget precondition for `arf_mul_err`. -/
def arfMulBudget (bx by_ : Nat) (st : PoolState) : Prop :=
  bx ≤ biOpLimbLimit ∧ by_ ≤ biOpLimbLimit ∧
  arfMulCost bx by_ ≤ st.freeLimbs ∧ 2 * (bx + by_) ≤ st.scratch.length

/-- Working limb size for `arf_div_err`. -/
def arfDivWorkLimbs (bx by_ p : Nat) : Nat :=
  bx + by_ + p / 64 + 4

/-- Pool-limb upper bound consumed by `arf_div_err`. -/
def arfDivCost (bx by_ p : Nat) : Nat :=
  10 * arfDivWorkLimbs bx by_ p + 16

/-- Pool-budget precondition for `arf_div_err`. -/
def arfDivBudget (bx by_ p : Nat) (st : PoolState) : Prop :=
  let m := arfDivWorkLimbs bx by_ p
  m ≤ biOpLimbLimit / 2 ∧ arfDivCost bx by_ p ≤ st.freeLimbs ∧
  6 * m + 4 ≤ st.scratch.length

/-- Working limb size for `arf_sqrt_err`. -/
def arfSqrtWorkLimbs (bx p : Nat) : Nat :=
  bx + 2 * (p / 64) + 5

/-- Pool-limb upper bound consumed by `arf_sqrt_err`. -/
def arfSqrtCost (bx p : Nat) : Nat :=
  let m := arfSqrtWorkLimbs bx p
  (32 * m + 2) * (3 * m + 5) + 6 * m + 8

/-- Pool-budget precondition for `arf_sqrt_err`. -/
def arfSqrtBudget (bx p : Nat) (st : PoolState) : Prop :=
  let m := arfSqrtWorkLimbs bx p
  m ≤ biOpLimbLimit / 2 ∧ arfSqrtCost bx p ≤ st.freeLimbs ∧
  6 * m + 4 ≤ st.scratch.length

/-! ## 2. Scratch Allocator & `BiPool` Bit Helpers -/

/-- `arb_ctx_alloc(ctx, bytes) -> ptr`: 8-byte aligned bump allocation from `ArbCtx` scratch. -/
def arbCtxAllocSpec : Spec [i64, i64] [i64] := fun (ctxPtr, bytes, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (R : Mem 64 → Prop),
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) scrPtr ⋆
      cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R) m ∧
    let req := if bytes.toNat = 0 then 8 else bytes.toNat
    let al := ((req + 7) / 8) * 8
    ∀ (ret : BitVec 64) (m' : Mem 64),
      ((ret = 0#64 ∧
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) scrPtr ⋆
          cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R) m') ∨
       (ret = scrPtr ∧ ret ≠ 0#64 ∧ al ≤ scrCap ∧
        (cell64 ctxPtr poolPtr ⋆
          cell64 (ctxPtr + 8#64) (scrPtr + BitVec.ofNat 64 al) ⋆
          cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 (scrCap - al)) ⋆
          region scrPtr al ⋆
          region (scrPtr + BitVec.ofNat 64 al) (scrCap - al) ⋆ R) m')) →
      Q (ret, ()) m'

/-- `arf_bi_bitlen(pool, a) -> len`: exact bit-length of `|z|` (`0` on `0`/`BI_OOM`). -/
def arfBiBitlenSpec : Spec [i64, i64] [i64] := fun (poolPtr, a, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st a z ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    Q (BitVec.ofNat 64 (natBitLen z.natAbs), ()) m

/-- `arf_bi_top64(pool, a) -> (top, sticky)`: left-aligned top 64 bits of `|z|` + sticky bit. -/
def arfBiTop64Spec : Spec [i64, i64] [i64, i64] := fun (poolPtr, a, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st a z ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ top sticky : BitVec 64,
      (z = 0 → top = 0#64 ∧ sticky = 0#64) →
      (z ≠ 0 →
        let bl := natBitLen z.natAbs
        2 ^ 63 ≤ top.toNat ∧ (sticky = 0#64 ∨ sticky = 1#64) ∧
        (bl ≤ 64 → sticky = 0#64 ∧ top.toNat = z.natAbs * 2 ^ (64 - bl)) ∧
        (64 < bl →
          top.toNat = z.natAbs / 2 ^ (bl - 64) ∧
          (sticky = 0#64 ↔ z.natAbs % 2 ^ (bl - 64) = 0))) →
      Q (top, sticky, ()) m

/-- `arf_bi_shl(pool, a, shift) -> h`: exact `z * 2^shift` or `BI_OOM`. -/
def arfBiShlSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, a, shift, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    let nout := arfShlLimbs (biLimbs z) shift.toNat
    st.Wf ∧ BigInt.Denotes st a z ∧
    (z ≠ 0 → shift ≠ 0#64 → nout ≤ biMaxLimbs → biLimbs z + nout ≤ st.scratch.length →
      nout < biMaxLimbs ∧ nout + 1 ≤ st.freeLimbs) ∧
    (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if res = biOom then 0 else nout + 1) →
      (z ≠ 0 → shift ≠ 0#64 → nout < biMaxLimbs → biLimbs z + nout ≤ st.scratch.length →
        res ≠ biOom) →
      (res ≠ biOom → z ≠ 0 → shift.toNat < 64 * (biMaxLimbs + 1)) →
      (res = biOom ∨ BigInt.Denotes st' res (z * (2 ^ shift.toNat : Nat))) →
      (BiPool.At poolPtr st' ⋆ R) m' → Q (res, ()) m'

/-- `arf_bi_shr_rnd(pool, a, shift, rnd) -> (h, inexact)`:
directed/nearest right shift by `2^shift`. -/
def arfBiShrRndSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (poolPtr, a, shift, rnd, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st a z ∧
      (z ≠ 0 → shift ≠ 0#64 → 2 * biLimbs z + 1 ≤ st.scratch.length →
        biLimbs z + 1 ≤ st.freeLimbs) ∧
      (BiPool.At poolPtr st ⋆ R) m ∧
      ∀ (res inx : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        st'.len ≤ st.len + (if res = biOom then 0 else biLimbs z + 1) →
        (z ≠ 0 → shift ≠ 0#64 → 2 * biLimbs z + 1 ≤ st.scratch.length → res ≠ biOom) →
        (res = biOom ∨
          ∃ q : Int, BigInt.Denotes st' res q ∧
            biLimbs q ≤ biLimbs z ∧
            (inx = 0#64 → z = q * (2 ^ shift.toNat : Nat)) ∧
            (inx ≠ 0#64 →
              (q - 1) * (2 ^ shift.toNat : Nat) ≤ z ∧
              z ≤ (q + 1) * (2 ^ shift.toNat : Nat)) ∧
            (rnd = 0#64 → q = z.tdiv (2 ^ shift.toNat : Nat)) ∧
            (rnd = 2#64 → q = z.ediv (2 ^ shift.toNat : Nat)) ∧
            (rnd = 4#64 →
              (2 * q - 1) * (2 ^ shift.toNat : Nat) ≤ 2 * z ∧
              2 * z ≤ (2 * q + 1) * (2 ^ shift.toNat : Nat))) →
        (BiPool.At poolPtr st' ⋆ R) m' → Q (res, inx, ()) m'

/-! ## 3. Constructors, Predicates, Sign, & Comparisons -/

/-- Generic 1-arg constant `arf_*` setter spec. -/
def arfConstSetSpec (v : ArfVal) : Spec [i64] [] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfSlot xPtr ⋆ R) m ∧
    ∀ m', (ArfAt st xPtr v ⋆ R) m' → Q () m'

def arfZeroSpec : Spec [i64] [] := arfConstSetSpec (.finite 0)
def arfOneSpec : Spec [i64] [] := arfConstSetSpec (.finite 1)
def arfPosInfSpec : Spec [i64] [] := arfConstSetSpec .posInf
def arfNegInfSpec : Spec [i64] [] := arfConstSetSpec .negInf
def arfNanSpec : Spec [i64] [] := arfConstSetSpec .nan

def arfIsZeroSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfAt st xPtr vx ⋆ R) m ∧
    Q (if vx = .finite 0 then 1#64 else 0#64, ()) m

def arfIsFiniteSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfAt st xPtr vx ⋆ R) m ∧
    Q (match vx with | .finite _ => 1#64 | _ => 0#64, ()) m

def arfIsNanSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfAt st xPtr vx ⋆ R) m ∧
    Q (if vx = .nan then 1#64 else 0#64, ()) m

def arfSgnSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfAt st xPtr vx ⋆ R) m ∧
    Q (BitVec.ofInt 64 (arfSgnVal vx), ()) m

def arfSetSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfSlot resPtr ⋆ ArfAt st xPtr vx ⋆ R) m ∧
    ∀ m', (ArfAt st resPtr vx ⋆ ArfAt st xPtr vx ⋆ R) m' → Q () m'

def arfUnaryExactSpec (f : ArfVal → ArfVal) : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (vx : ArfVal) (bx : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ArfLimbsLe st m xPtr bx ∧ bx + 1 ≤ st.freeLimbs ∧
      (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ ArfAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        st'.len ≤ st.len + bx + 1 →
        (rc = 1#64 → ArfLimbsLe st' m' resPtr bx →
          (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr (f vx) ⋆ ArfAt st' xPtr vx ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ ArfAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

def arfNegSpec : Spec [i64, i64, i64] [i64] := arfUnaryExactSpec ArfVal.neg
def arfAbsSpec : Spec [i64, i64, i64] [i64] := arfUnaryExactSpec ArfVal.abs

def arfSetSiSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ 2 ≤ st.freeLimbs ∧ (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 2 →
      (rc = 1#64 → ArfLimbsLe st' m' resPtr 1 →
        (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr (.finite (v.toInt : Rat)) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

def arfSetFmpzSpec : Spec [i64, i64] [i64] := fun (resPtr, zH, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st zH z ∧ (ArfSlot resPtr ⋆ R) m ∧
    ∀ m', ArfLimbsLe st m' resPtr (biLimbs z) →
      (ArfAt st resPtr (.finite (z : Rat)) ⋆ R) m' → Q (1#64, ()) m'

def arfSetFmpz2ExpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, zH, e, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st zH z ∧ (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ q : Rat, vr = .finite q →
            (-arfExpBound ≤ e.toInt ∧ e.toInt ≤ arfExpBound → q = dyadicVal z e.toInt)) →
          (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

def arfSetRoundFmpzErrSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, errPtr, zH, e, prec, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st zH z ∧
      2 * (biLimbs z + 1) ≤ st.freeLimbs ∧
      (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        st'.len ≤ st.len + 2 * (biLimbs z + 1) →
        (rc = 1#64 →
          ArfRatErrCovers (dyadicVal z e.toInt) vr er →
          ArfLimbsLe st' m' resPtr (min (biLimbs z) ((max 1 prec.toNat + 63) / 64)) →
          (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr vr ⋆ MagAt errPtr er ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆ R) m' → Q (0#64, ()) m')

def arfCmpSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx vy : ArfVal) (bx by_ : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ ArfLimbsLe st m xPtr bx ∧ ArfLimbsLe st m yPtr by_ ∧
    max bx by_ + 1 < biMaxLimbs ∧
    max bx by_ + 2 ≤ st.freeLimbs ∧
    2 * max bx by_ + 2 ≤ st.scratch.length ∧
    (BiPool.At poolPtr st ⋆ ArfAt st xPtr vx ⋆ ArfAt st yPtr vy ⋆ R) m ∧
    ∀ (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → st'.len ≤ st.len + max bx by_ + 2 →
      (BiPool.At poolPtr st' ⋆ ArfAt st' xPtr vx ⋆ ArfAt st' yPtr vy ⋆ R) m' →
      Q (BitVec.ofInt 64 (arfCmpVal vx vy), ()) m'

def arfGetMagSpec : Spec [i64, i64, i64] [] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ MagSlot resPtr ⋆ ArfAt st xPtr vx ⋆ R) m ∧
    ∀ (vr : Option Rat) (m' : Mem 64),
      magLe vx.absMagOpt vr →
      (BiPool.At poolPtr st ⋆ MagAt resPtr vr ⋆ ArfAt st xPtr vx ⋆ R) m' → Q () m'

def arfGetMagLowerSpec : Spec [i64, i64, i64] [] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ MagSlot resPtr ⋆ ArfAt st xPtr vx ⋆ R) m ∧
    ∀ (vr : Option Rat) (m' : Mem 64),
      magLe vr vx.absMagOpt →
      (BiPool.At poolPtr st ⋆ MagAt resPtr vr ⋆ ArfAt st xPtr vx ⋆ R) m' → Q () m'

def arfCmpAbsMagSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, xPtr, mPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (vm : Option Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfAt st xPtr vx ⋆ MagAt mPtr vm ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (∀ q r, vx = .finite q → vm = some r →
        (rc = BitVec.ofInt 64 (-1) ↔ q.abs < r) ∧
        (rc = 0#64 ↔ q.abs = r) ∧
        (rc = 1#64 ↔ r < q.abs)) →
      Q (rc, ()) m

def arfGetSiFloorSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (bx : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ ArfLimbsLe st m xPtr bx ∧
    bx + 1 ≤ st.freeLimbs ∧ 2 * bx + 1 ≤ st.scratch.length ∧
    (BiPool.At poolPtr st ⋆ ArfAt st xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → st'.len ≤ st.len + bx + 1 →
      (∀ q : Rat, vx = .finite q →
        -(2 ^ 60 : Int) ≤ q.floor → q.floor ≤ (2 ^ 60 : Int) → rc.toInt = q.floor) →
      (BiPool.At poolPtr st' ⋆ ArfAt st' xPtr vx ⋆ R) m' →
      Q (rc, ()) m'

/-! ## 4. Rigorous Error-Bounded Arithmetic (`arf_{add,sub,mul,div,set_fmpq,sqrt}_err`) -/

/-- Generic binary error-bounded `arf` op contract (`∀ qx qy, P qx qy → f qx qy ∈ [vr ± er]`). -/
def arfBinErrSpec (P : Rat → Rat → Prop) (f : Rat → Rat → Rat)
    (Budget : Nat → Nat → Nat → PoolState → Prop) (Cost : Nat → Nat → Nat → Nat) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, xPtr, yPtr, prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap bx by_ : Nat) (vx vy : ArfVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      ArfLimbsLe st m xPtr bx ∧ ArfLimbsLe st m yPtr by_ ∧
      Budget bx by_ prec.toNat st ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
        ArfAt st xPtr vx ⋆ ArfAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        st'.len ≤ st.len + Cost bx by_ prec.toNat →
        (rc = 1#64 →
          (∀ qx qy : Rat, vx = .finite qx → vy = .finite qy → P qx qy →
            ArfRatErrCovers (f qx qy) vr er) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆ MagAt errPtr er ⋆
            ArfAt st' xPtr vx ⋆ ArfAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
            ArfAt st' xPtr vx ⋆ ArfAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

def arfAddErrSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrSpec (fun _ _ => True) (· + ·) arfAddBudget (fun bx by_ _ => arfAddCost bx by_)

def arfSubErrSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrSpec (fun _ _ => True) (· - ·) arfSubBudget (fun bx by_ _ => arfSubCost bx by_)

def arfMulErrSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrSpec (fun _ _ => True) (· * ·) (fun bx by_ _ st => arfMulBudget bx by_ st)
    (fun bx by_ _ => arfMulCost bx by_)

def arfDivErrSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrSpec (fun _ qy => qy ≠ 0) (· / ·) arfDivBudget arfDivCost

def arfSetFmpqErrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, qPtr, prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (q : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      arfDivBudget (biLimbs q.num) (biLimbs (q.den : Int)) prec.toNat st ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        st'.len ≤ st.len + arfDivCost (biLimbs q.num) (biLimbs (q.den : Int)) prec.toNat →
        (rc = 1#64 →
          ArfRatErrCovers q vr er →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆ MagAt errPtr er ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

def arfSqrtErrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, xPtr, prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap bx : Nat) (vx : ArfVal) (R : Mem 64 → Prop),
      st.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      ArfLimbsLe st m xPtr bx ∧
      arfSqrtBudget bx prec.toNat st ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
        ArfAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        st'.len ≤ st.len + arfSqrtCost bx prec.toNat →
        (rc = 1#64 →
          (∀ q : Rat, vx = .finite q → 0 ≤ q →
            ArfRealErrCovers (cSqrt (CReal.ofRat q)) vr er) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆ MagAt errPtr er ⋆
            ArfAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
            ArfAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. Closed 32-Row `flintArfSpecs` Table -/

/-- Exact 32-function `SpecEntry` table matching `flintArf_fns` order verbatim. -/
def flintArfSpecs : List SpecEntry :=
  [ ⟨"arb_ctx_alloc", [i64, i64], [i64], arbCtxAllocSpec, false⟩
  , ⟨"arf_bi_bitlen", [i64, i64], [i64], arfBiBitlenSpec, false⟩
  , ⟨"arf_bi_top64", [i64, i64], [i64, i64], arfBiTop64Spec, false⟩
  , ⟨"arf_bi_shl", [i64, i64, i64], [i64], arfBiShlSpec, false⟩
  , ⟨"arf_bi_shr_rnd", [i64, i64, i64, i64], [i64, i64], arfBiShrRndSpec, false⟩
  , ⟨"arf_zero", [i64], [], arfZeroSpec, false⟩
  , ⟨"arf_one", [i64], [], arfOneSpec, false⟩
  , ⟨"arf_pos_inf", [i64], [], arfPosInfSpec, false⟩
  , ⟨"arf_neg_inf", [i64], [], arfNegInfSpec, false⟩
  , ⟨"arf_nan", [i64], [], arfNanSpec, false⟩
  , ⟨"arf_is_zero", [i64], [i64], arfIsZeroSpec, false⟩
  , ⟨"arf_is_finite", [i64], [i64], arfIsFiniteSpec, false⟩
  , ⟨"arf_is_nan", [i64], [i64], arfIsNanSpec, false⟩
  , ⟨"arf_sgn", [i64, i64], [i64], arfSgnSpec, false⟩
  , ⟨"arf_set", [i64, i64], [], arfSetSpec, false⟩
  , ⟨"arf_neg", [i64, i64, i64], [i64], arfNegSpec, false⟩
  , ⟨"arf_abs", [i64, i64, i64], [i64], arfAbsSpec, false⟩
  , ⟨"arf_set_si", [i64, i64, i64], [i64], arfSetSiSpec, false⟩
  , ⟨"arf_set_fmpz", [i64, i64], [i64], arfSetFmpzSpec, false⟩
  , ⟨"arf_set_fmpz_2exp", [i64, i64, i64, i64], [i64], arfSetFmpz2ExpSpec, false⟩
  , ⟨"arf_set_round_fmpz_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfSetRoundFmpzErrSpec, false⟩
  , ⟨"arf_cmp", [i64, i64, i64], [i64], arfCmpSpec, false⟩
  , ⟨"arf_get_mag", [i64, i64, i64], [], arfGetMagSpec, false⟩
  , ⟨"arf_get_mag_lower", [i64, i64, i64], [], arfGetMagLowerSpec, false⟩
  , ⟨"arf_cmp_abs_mag", [i64, i64, i64], [i64], arfCmpAbsMagSpec, false⟩
  , ⟨"arf_get_si_floor", [i64, i64], [i64], arfGetSiFloorSpec, false⟩
  , ⟨"arf_add_err", [i64, i64, i64, i64, i64, i64], [i64], arfAddErrSpec, false⟩
  , ⟨"arf_sub_err", [i64, i64, i64, i64, i64, i64], [i64], arfSubErrSpec, false⟩
  , ⟨"arf_mul_err", [i64, i64, i64, i64, i64, i64], [i64], arfMulErrSpec, false⟩
  , ⟨"arf_div_err", [i64, i64, i64, i64, i64, i64], [i64], arfDivErrSpec, false⟩
  , ⟨"arf_set_fmpq_err", [i64, i64, i64, i64, i64], [i64], arfSetFmpqErrSpec, false⟩
  , ⟨"arf_sqrt_err", [i64, i64, i64, i64, i64], [i64], arfSqrtErrSpec, false⟩
  ]

/-- Closed specification environment for `flintArfMod` (`Std.BigNum` + `Mag` + `Arf`). -/
abbrev flintArfEnv : Env := Env.ofTable (bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs)

end

end LeanQbe.T.Examples.Flint.Spec
