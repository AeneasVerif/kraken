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
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom

/-!
# Unbudgeted OOM-Safe & Aliasing-Safe `arf` Contracts (`Flint/Spec/ArfOom.lean`)

Extends `flintArfSpecs` (`Spec/Arf.lean`) via `Spec.or` with unbudgeted (`st.Wf`-only — zero
`ArfLimbsLe`, zero `arf*Budget`, zero `prec` cap) OOM-returning, read-snapshot (`ArfReads`), and
aliasing-safe (`ArfUnaryPre` / `ArfBinPre`) contracts for all fallible/aliased functions in
`Flint/Src/Arf.lean`, built over `bigNumOomSpecs` (`Spec/BigNumOom.lean`).

Exports:
* `ArbCtxPtrs`: explicit-`poolPtr` `ArbCtx` predicate bundling scratch non-wraparound bounds
  (`scrCap < 2^58`, `0 < scrPtr`, `scrPtr + scrCap < 2^64`).
* `MagReads`, `ArfReads`, `MagUnaryRest`, `MagBinRest`, `ArfUnary{Rest,Pre}`, `ArfBin{Rest,Pre}`.
* `flintArfOomSpecs` (`32`-row `Spec.or` table matching `flintArf_fns` order verbatim),
  `flintArfOomEnv`, `sat_flintArfSpecs_of_oom`, and `has_*` capability accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Explicit-Pointer `ArbCtxPtrs`, Read Snapshots, & Aliasing Bundles -/

/-- Explicit-pointer form of `ArbCtxAt` preserving `poolPtr` and scratch non-wraparound bounds
(`scrCap < 2^58`, `0 < scrPtr`, `scrPtr + scrCap < 2^64`) across `ArbCtx`-taking calls. -/
def ArbCtxPtrs (ctxPtr poolPtr : BitVec 64) (st : PoolState) (scrPtr : BitVec 64)
    (scrCap : Nat) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 ctxPtr poolPtr ⋆
     cell64 (ctxPtr + 8#64) scrPtr ⋆
     cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     region scrPtr scrCap) m

/-- Read-only non-owning snapshot of a well-formed 16-byte `mag_t` at `p` in memory `m`. -/
def MagReads (m : Mem 64) (p : BitVec 64) (v : Option Rat) : Prop :=
  ∃ R : Mem 64 → Prop, (MagAt p v ⋆ R) m

/-- Read-only non-owning snapshot of a well-formed 24-byte `arf_t` at `p` in memory `m`. -/
def ArfReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (v : ArfVal) : Prop :=
  ∃ mant exp spec : BitVec 64,
    ArfWord.Wf st mant exp spec v ∧
    loadVal m i64 p = some mant ∧
    loadVal m i64 (p + 8#64) = some exp ∧
    loadVal m i64 (p + 16#64) = some spec

/-- Non-aliased read-only `mag_t` operand for a unary operation (`res ≠ x`). -/
def MagUnaryRest (resPtr xPtr : BitVec 64) (vx : Option Rat) : Mem 64 → Prop :=
  if resPtr = xPtr then emp else MagAt xPtr vx

/-- Non-aliased read-only `mag_t` operand(s) for a binary operation. -/
def MagBinRest (resPtr xPtr yPtr : BitVec 64) (vx vy : Option Rat) : Mem 64 → Prop :=
  if resPtr = xPtr then (if resPtr = yPtr then emp else MagAt yPtr vy)
  else if resPtr = yPtr then MagAt xPtr vx
  else if xPtr = yPtr then MagAt xPtr vx
  else MagAt xPtr vx ⋆ MagAt yPtr vy

/-- Non-aliased read-only `arf_t` operand for a unary operation (`res ≠ x`). -/
def ArfUnaryRest (st : PoolState) (resPtr xPtr : BitVec 64) (vx : ArfVal) : Mem 64 → Prop :=
  if resPtr = xPtr then emp else ArfAt st xPtr vx

/-- Aliasing-safe unary `arf_t` precondition bundle (`res = x` in-place or `res ≠ x` disjoint). -/
def ArfUnaryPre (st : PoolState) (resPtr xPtr : BitVec 64) (vx : ArfVal) : Mem 64 → Prop :=
  if resPtr = xPtr then ArfAt st resPtr vx else ArfSlot resPtr ⋆ ArfAt st xPtr vx

/-- Non-aliased read-only `arf_t` operand(s) for a binary operation. -/
def ArfBinRest (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (vx vy : ArfVal) :
    Mem 64 → Prop :=
  if resPtr = xPtr then (if resPtr = yPtr then emp else ArfAt st yPtr vy)
  else if resPtr = yPtr then ArfAt st xPtr vx
  else if xPtr = yPtr then ArfAt st xPtr vx
  else ArfAt st xPtr vx ⋆ ArfAt st yPtr vy

/-- Aliasing-safe binary `arf_t` precondition bundle covering all 5 pointer-equality modes
(`res=x=y`, `res=x`, `res=y`, `x=y`, pairwise distinct). -/
def ArfBinPre (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (vx vy : ArfVal) :
    Mem 64 → Prop :=
  if resPtr = xPtr then
    if resPtr = yPtr then fun m => vx = vy ∧ ArfAt st resPtr vx m
    else ArfAt st resPtr vx ⋆ ArfAt st yPtr vy
  else if resPtr = yPtr then
    ArfAt st resPtr vy ⋆ ArfAt st xPtr vx
  else if xPtr = yPtr then
    fun m => vx = vy ∧ (ArfSlot resPtr ⋆ ArfAt st xPtr vx) m
  else
    ArfSlot resPtr ⋆ ArfAt st xPtr vx ⋆ ArfAt st yPtr vy

/-! ## 2. Unbudgeted OOM, Read-Snapshot, & Aliasing-Safe `arf_*` Contracts -/

/-- Unbudgeted `arf_bi_shl(pool, a, shift) -> h`: returns `BI_OOM` or exact `z * 2^shift`. -/
def arfBiShlOomSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, a, shift, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st a z ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res ≠ biOom → z ≠ 0 → shift.toNat < 64 * (biMaxLimbs + 1)) →
      (res = biOom ∨ BigInt.Denotes st' res (z * (2 ^ shift.toNat : Nat))) →
      (BiPool.At poolPtr st' ⋆ R) m' → Q (res, ()) m'

/-- Unbudgeted `arf_bi_shr_rnd(pool, a, shift, rnd) -> (h, inexact)`: returns `BI_OOM` or
directed/nearest rounded right shift `z / 2^shift`. -/
def arfBiShrRndOomSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (poolPtr, a, shift, rnd, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st a z ∧ (BiPool.At poolPtr st ⋆ R) m ∧
      ∀ (res inx : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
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

/-- Read-snapshot `arf_is_zero(x) -> {0, 1}` (requires only `ArfReads`, no framing). -/
def arfIsZeroReadsSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal),
    st.Wf ∧ ArfReads st m xPtr vx ∧
    Q (if vx = .finite 0 then 1#64 else 0#64, ()) m

/-- Read-snapshot `arf_is_finite(x) -> {0, 1}` (requires only `ArfReads`, no framing). -/
def arfIsFiniteReadsSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal),
    st.Wf ∧ ArfReads st m xPtr vx ∧
    Q (match vx with | .finite _ => 1#64 | _ => 0#64, ()) m

/-- Read-snapshot `arf_is_nan(x) -> {0, 1}` (requires only `ArfReads`, no framing). -/
def arfIsNanReadsSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal),
    st.Wf ∧ ArfReads st m xPtr vx ∧
    Q (if vx = .nan then 1#64 else 0#64, ()) m

/-- Read-snapshot `arf_sgn(pool, x) -> {-1, 0, 1}` (requires only `ArfReads`). -/
def arfSgnReadsSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArfReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    Q (BitVec.ofInt 64 (arfSgnVal vx), ()) m

/-- Aliasing-safe `arf_set(res, x)` (`res = x` in-place or disjoint). -/
def arfSetAliasSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArfUnaryPre st resPtr xPtr vx ⋆ R) m ∧
    ∀ m', (ArfAt st resPtr vx ⋆ ArfUnaryRest st resPtr xPtr vx ⋆ R) m' → Q () m'

/-- Generic unbudgeted aliasing-safe unary `arf` contract (`arf_neg`, `arf_abs`). -/
def arfUnaryOomSpec (f : ArfVal → ArfVal) : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
      st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr (f vx) ⋆
            ArfUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆
            ArfUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

def arfNegOomSpec : Spec [i64, i64, i64] [i64] := arfUnaryOomSpec ArfVal.neg
def arfAbsOomSpec : Spec [i64, i64, i64] [i64] := arfUnaryOomSpec ArfVal.abs

/-- Unbudgeted `arf_set_si(pool, res, v) -> {0, 1}` (`st.Wf`-only). -/
def arfSetSiOomSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr (.finite (v.toInt : Rat)) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted `arf_set_round_fmpz_err(pool, res, err, z, e, prec) -> {0, 1}` (`st.Wf`-only). -/
def arfSetRoundFmpzErrOomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, errPtr, zH, e, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st zH z ∧
      (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ArfRatErrCovers (dyadicVal z e.toInt) vr er →
          (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr vr ⋆ MagAt errPtr er ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe pair of read-only `arf_t` operands (`x = y` or disjoint), `⋆`-separated from
`BiPool.At` (used by `arf_cmp`, which reloads `x->mant`/`y->mant` after `arf_bi_shl`). -/
def ArfCmpPair (st : PoolState) (xPtr yPtr : BitVec 64) (vx vy : ArfVal) : Mem 64 → Prop :=
  if xPtr = yPtr then fun m => vx = vy ∧ ArfAt st xPtr vx m
  else ArfAt st xPtr vx ⋆ ArfAt st yPtr vy

/-- Unbudgeted aliasing-safe `arf_cmp(pool, x, y) -> {-1, 0, 1}` (returns `0` on OOM). -/
def arfCmpOomSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx vy : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfCmpPair st xPtr yPtr vx vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (rc = 0#64 ∨ rc = BitVec.ofInt 64 (arfCmpVal vx vy)) →
      (BiPool.At poolPtr st' ⋆ ArfCmpPair st' xPtr yPtr vx vy ⋆ R) m' →
      Q (rc, ()) m'

/-- Read-snapshot `arf_get_mag(pool, res, x)`: `|x| <= *res` without framing `x`.
Also certifies that `+inf` output on a finite `x` implies `|x| >= 2^(magExpBound - 1)`. -/
def arfGetMagReadsSpec : Spec [i64, i64, i64] [] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArfReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ MagSlot resPtr ⋆ R) m ∧
    ∀ (vr : Option Rat) (m' : Mem 64),
      magLe vx.absMagOpt vr →
      (∀ q : Rat, vx = .finite q → vr = none → dyadicVal 1 (magExpBound - 1) ≤ q.abs) →
      (BiPool.At poolPtr st ⋆ MagAt resPtr vr ⋆ R) m' → Q () m'

/-- Read-snapshot `arf_get_mag_lower(pool, res, x)`: `*res <= |x|` without framing `x`. -/
def arfGetMagLowerReadsSpec : Spec [i64, i64, i64] [] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArfReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ MagSlot resPtr ⋆ R) m ∧
    ∀ (vr : Option Rat) (m' : Mem 64),
      magLe vr vx.absMagOpt →
      (BiPool.At poolPtr st ⋆ MagAt resPtr vr ⋆ R) m' → Q () m'

/-- Read-snapshot `arf_cmp_abs_mag(pool, x, m) -> {-1, 0, 1}` without framing `x` or `m`. -/
def arfCmpAbsMagReadsSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, xPtr, mPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (vm : Option Rat) (R : Mem 64 → Prop),
    st.Wf ∧ ArfReads st m xPtr vx ∧ MagReads m mPtr vm ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (∀ q r, vx = .finite q → vm = some r →
        (rc = BitVec.ofInt 64 (-1) ↔ q.abs < r) ∧
        (rc = 0#64 ↔ q.abs = r) ∧
        (rc = 1#64 ↔ r < q.abs)) →
      Q (rc, ()) m

/-- Unbudgeted read-snapshot `arf_get_si_floor(pool, x) -> slong` (safe integer reduction hint,
returns `0` on OOM). -/
def arfGetSiFloorOomSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArfVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArfReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ R) m' →
      Q (rc, ()) m'

/-- Generic unbudgeted, aliasing-safe binary error-bounded `arf` contract (`ArbCtxPtrs` +
`ArfBinPre`, zero limb budgets, zero `prec` cap). -/
def arfBinErrOomSpec (P : Rat → Rat → Prop) (f : Rat → Rat → Rat) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx vy : ArfVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ MagSlot errPtr ⋆
        ArfBinPre st resPtr xPtr yPtr vx vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ qx qy : Rat, vx = .finite qx → vy = .finite qy → P qx qy →
            ArfRatErrCovers (f qx qy) vr er) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆
            MagAt errPtr er ⋆ ArfBinRest st' resPtr xPtr yPtr vx vy ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆
            MagSlot errPtr ⋆ ArfBinRest st' resPtr xPtr yPtr vx vy ⋆ R) m' →
            Q (0#64, ()) m')

def arfAddErrOomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrOomSpec (fun _ _ => True) (· + ·)

def arfSubErrOomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrOomSpec (fun _ _ => True) (· - ·)

def arfMulErrOomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrOomSpec (fun _ _ => True) (· * ·)

def arfDivErrOomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  arfBinErrOomSpec (fun _ qy => qy ≠ 0) (· / ·)

/-- Unbudgeted `arf_set_fmpq_err(ctx, res, err, q, prec) -> {0, 1}` (`ArbCtxPtrs`, `st.Wf`-only). -/
def arfSetFmpqErrOomSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, qPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (q : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArfSlot resPtr ⋆ MagSlot errPtr ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ArfRatErrCovers q vr er →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆
            MagAt errPtr er ⋆ BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆
            MagSlot errPtr ⋆ BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted, aliasing-safe `arf_sqrt_err(ctx, res, err, x, prec) -> {0, 1}` (`ArbCtxPtrs` +
`ArfUnaryPre`, `st.Wf`-only). -/
def arfSqrtErrOomSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, errPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArfVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ MagSlot errPtr ⋆
        ArfUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ q : Rat, vx = .finite q → 0 ≤ q →
            ArfRealErrCovers (cSqrt (CReal.ofRat q)) vr er) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfAt st' resPtr vr ⋆
            MagAt errPtr er ⋆ ArfUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArfSlot resPtr ⋆
            MagSlot errPtr ⋆ ArfUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-! ## 3. Closed 32-Row Dual-Mode `flintArfOomSpecs` Table -/

/-- Exact 32-row dual-mode (`budgeted ∨ oom/reads/alias`) table aligned 1-to-1 with
`flintArf_fns`. -/
def flintArfOomSpecs : List SpecEntry :=
  [ ⟨"arb_ctx_alloc", [i64, i64], [i64], arbCtxAllocSpec, false⟩
  , ⟨"arf_bi_bitlen", [i64, i64], [i64], arfBiBitlenSpec, false⟩
  , ⟨"arf_bi_top64", [i64, i64], [i64, i64], arfBiTop64Spec, false⟩
  , ⟨"arf_bi_shl", [i64, i64, i64], [i64], arfBiShlSpec.or arfBiShlOomSpec, false⟩
  , ⟨"arf_bi_shr_rnd", [i64, i64, i64, i64], [i64, i64],
      arfBiShrRndSpec.or arfBiShrRndOomSpec, false⟩
  , ⟨"arf_zero", [i64], [], arfZeroSpec, false⟩
  , ⟨"arf_one", [i64], [], arfOneSpec, false⟩
  , ⟨"arf_pos_inf", [i64], [], arfPosInfSpec, false⟩
  , ⟨"arf_neg_inf", [i64], [], arfNegInfSpec, false⟩
  , ⟨"arf_nan", [i64], [], arfNanSpec, false⟩
  , ⟨"arf_is_zero", [i64], [i64], arfIsZeroSpec.or arfIsZeroReadsSpec, false⟩
  , ⟨"arf_is_finite", [i64], [i64], arfIsFiniteSpec.or arfIsFiniteReadsSpec, false⟩
  , ⟨"arf_is_nan", [i64], [i64], arfIsNanSpec.or arfIsNanReadsSpec, false⟩
  , ⟨"arf_sgn", [i64, i64], [i64], arfSgnSpec.or arfSgnReadsSpec, false⟩
  , ⟨"arf_set", [i64, i64], [], arfSetSpec.or arfSetAliasSpec, false⟩
  , ⟨"arf_neg", [i64, i64, i64], [i64], arfNegSpec.or arfNegOomSpec, false⟩
  , ⟨"arf_abs", [i64, i64, i64], [i64], arfAbsSpec.or arfAbsOomSpec, false⟩
  , ⟨"arf_set_si", [i64, i64, i64], [i64], arfSetSiSpec.or arfSetSiOomSpec, false⟩
  , ⟨"arf_set_fmpz", [i64, i64], [i64], arfSetFmpzSpec, false⟩
  , ⟨"arf_set_fmpz_2exp", [i64, i64, i64, i64], [i64], arfSetFmpz2ExpSpec, false⟩
  , ⟨"arf_set_round_fmpz_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfSetRoundFmpzErrSpec.or arfSetRoundFmpzErrOomSpec, false⟩
  , ⟨"arf_cmp", [i64, i64, i64], [i64], arfCmpSpec.or arfCmpOomSpec, false⟩
  , ⟨"arf_get_mag", [i64, i64, i64], [], arfGetMagSpec.or arfGetMagReadsSpec, false⟩
  , ⟨"arf_get_mag_lower", [i64, i64, i64], [],
      arfGetMagLowerSpec.or arfGetMagLowerReadsSpec, false⟩
  , ⟨"arf_cmp_abs_mag", [i64, i64, i64], [i64],
      arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec, false⟩
  , ⟨"arf_get_si_floor", [i64, i64], [i64], arfGetSiFloorSpec.or arfGetSiFloorOomSpec, false⟩
  , ⟨"arf_add_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfAddErrSpec.or arfAddErrOomSpec, false⟩
  , ⟨"arf_sub_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfSubErrSpec.or arfSubErrOomSpec, false⟩
  , ⟨"arf_mul_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfMulErrSpec.or arfMulErrOomSpec, false⟩
  , ⟨"arf_div_err", [i64, i64, i64, i64, i64, i64], [i64],
      arfDivErrSpec.or arfDivErrOomSpec, false⟩
  , ⟨"arf_set_fmpq_err", [i64, i64, i64, i64, i64], [i64],
      arfSetFmpqErrSpec.or arfSetFmpqErrOomSpec, false⟩
  , ⟨"arf_sqrt_err", [i64, i64, i64, i64, i64], [i64],
      arfSqrtErrSpec.or arfSqrtErrOomSpec, false⟩
  ]

/-- Closed dual-mode specification environment for `flintArfMod`
(`bigNumOomSpecs` + `flintMagSpecs` + `flintArfOomSpecs`). -/
abbrev flintArfOomEnv : Env :=
  Env.ofTable (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs)

end

/-! ## 4. Structural Lemmas & Capability Accessors -/

public section

theorem sat_flintArfSpecs_of_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Sat flintArfSpecs := by
  intro e he
  simp only [flintArfSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_bi_shl", [i64, i64, i64], [i64], arfBiShlSpec.or arfBiShlOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_bi_shr_rnd", [i64, i64, i64, i64], [i64, i64],
          arfBiShrRndSpec.or arfBiShrRndOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
      Spec.le_or_left
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_is_zero", [i64], [i64], arfIsZeroSpec.or arfIsZeroReadsSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_is_finite", [i64], [i64], arfIsFiniteSpec.or arfIsFiniteReadsSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_is_nan", [i64], [i64], arfIsNanSpec.or arfIsNanReadsSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_sgn", [i64, i64], [i64], arfSgnSpec.or arfSgnReadsSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_set", [i64, i64], [], arfSetSpec.or arfSetAliasSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_neg", [i64, i64, i64], [i64], arfNegSpec.or arfNegOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_abs", [i64, i64, i64], [i64], arfAbsSpec.or arfAbsOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_set_si", [i64, i64, i64], [i64], arfSetSiSpec.or arfSetSiOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintArfOomSpecs])
  · exact h _ (by simp [flintArfOomSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_set_round_fmpz_err", [i64, i64, i64, i64, i64, i64], [i64],
          arfSetRoundFmpzErrSpec.or arfSetRoundFmpzErrOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_cmp", [i64, i64, i64], [i64], arfCmpSpec.or arfCmpOomSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_get_mag", [i64, i64, i64], [], arfGetMagSpec.or arfGetMagReadsSpec, false⟩ ∈
          flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_get_mag_lower", [i64, i64, i64], [],
          arfGetMagLowerSpec.or arfGetMagLowerReadsSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
      Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_cmp_abs_mag", [i64, i64, i64], [i64],
          arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
      Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_get_si_floor", [i64, i64], [i64],
          arfGetSiFloorSpec.or arfGetSiFloorOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
      Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_add_err", [i64, i64, i64, i64, i64, i64], [i64],
          arfAddErrSpec.or arfAddErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_sub_err", [i64, i64, i64, i64, i64, i64], [i64],
          arfSubErrSpec.or arfSubErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_mul_err", [i64, i64, i64, i64, i64, i64], [i64],
          arfMulErrSpec.or arfMulErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_div_err", [i64, i64, i64, i64, i64, i64], [i64],
          arfDivErrSpec.or arfDivErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_set_fmpq_err", [i64, i64, i64, i64, i64], [i64],
          arfSetFmpqErrSpec.or arfSetFmpqErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
      Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintArfOomSpecs] :
        ⟨"arf_sqrt_err", [i64, i64, i64, i64, i64], [i64],
          arfSqrtErrSpec.or arfSqrtErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_left

theorem has_arb_ctx_alloc {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arb_ctx_alloc" arbCtxAllocSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_ctx_alloc", [i64, i64], [i64], arbCtxAllocSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_bi_bitlen {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_bi_bitlen" arfBiBitlenSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_bi_bitlen", [i64, i64], [i64], arfBiBitlenSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_bi_top64 {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_bi_top64" arfBiTop64Spec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arf_bi_top64", [i64, i64], [i64, i64], arfBiTop64Spec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_bi_shl_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_bi_shl" arfBiShlOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_bi_shl", [i64, i64, i64], [i64], arfBiShlSpec.or arfBiShlOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_bi_shr_rnd_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_bi_shr_rnd" arfBiShrRndOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_bi_shr_rnd", [i64, i64, i64, i64], [i64, i64],
        arfBiShrRndSpec.or arfBiShrRndOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
    Spec.le_or_right

theorem has_arf_zero {Γ : Env} (h : Γ.Sat flintArfOomSpecs) : Γ.Has "arf_zero" arfZeroSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_zero", [i64], [], arfZeroSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_one {Γ : Env} (h : Γ.Sat flintArfOomSpecs) : Γ.Has "arf_one" arfOneSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_one", [i64], [], arfOneSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_pos_inf {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_pos_inf" arfPosInfSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_pos_inf", [i64], [], arfPosInfSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_neg_inf {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_neg_inf" arfNegInfSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_neg_inf", [i64], [], arfNegInfSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_nan {Γ : Env} (h : Γ.Sat flintArfOomSpecs) : Γ.Has "arf_nan" arfNanSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_nan", [i64], [], arfNanSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_is_zero_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_is_zero" arfIsZeroReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_is_zero", [i64], [i64], arfIsZeroSpec.or arfIsZeroReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_is_finite_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_is_finite" arfIsFiniteReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_is_finite", [i64], [i64], arfIsFiniteSpec.or arfIsFiniteReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_is_nan_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_is_nan" arfIsNanReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_is_nan", [i64], [i64], arfIsNanSpec.or arfIsNanReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_sgn_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_sgn" arfSgnReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_sgn", [i64, i64], [i64], arfSgnSpec.or arfSgnReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_set_alias {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set" arfSetAliasSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_set", [i64, i64], [], arfSetSpec.or arfSetAliasSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_neg_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_neg" arfNegOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_neg", [i64, i64, i64], [i64], arfNegSpec.or arfNegOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_abs_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_abs" arfAbsOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_abs", [i64, i64, i64], [i64], arfAbsSpec.or arfAbsOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_set_si_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set_si" arfSetSiOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_set_si", [i64, i64, i64], [i64], arfSetSiSpec.or arfSetSiOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_set_fmpz {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set_fmpz" arfSetFmpzSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arf_set_fmpz", [i64, i64], [i64], arfSetFmpzSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_set_fmpz_2exp {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set_fmpz_2exp" arfSetFmpz2ExpSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arf_set_fmpz_2exp", [i64, i64, i64, i64], [i64], arfSetFmpz2ExpSpec, false⟩)
    h (by simp [flintArfOomSpecs]) rfl

theorem has_arf_set_round_fmpz_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_set_round_fmpz_err", [i64, i64, i64, i64, i64, i64], [i64],
        arfSetRoundFmpzErrSpec.or arfSetRoundFmpzErrOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_cmp_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_cmp" arfCmpOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_cmp", [i64, i64, i64], [i64], arfCmpSpec.or arfCmpOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_get_mag_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_get_mag" arfGetMagReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_get_mag", [i64, i64, i64], [], arfGetMagSpec.or arfGetMagReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_get_mag_lower_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_get_mag_lower", [i64, i64, i64], [],
        arfGetMagLowerSpec.or arfGetMagLowerReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_cmp_abs_mag_reads {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_cmp_abs_mag", [i64, i64, i64], [i64],
        arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_get_si_floor_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_get_si_floor", [i64, i64], [i64],
        arfGetSiFloorSpec.or arfGetSiFloorOomSpec, false⟩ ∈
        flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_add_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_add_err" arfAddErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_add_err", [i64, i64, i64, i64, i64, i64], [i64],
        arfAddErrSpec.or arfAddErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_sub_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_sub_err" arfSubErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_sub_err", [i64, i64, i64, i64, i64, i64], [i64],
        arfSubErrSpec.or arfSubErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_mul_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_mul_err" arfMulErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_mul_err", [i64, i64, i64, i64, i64, i64], [i64],
        arfMulErrSpec.or arfMulErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_div_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_div_err" arfDivErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_div_err", [i64, i64, i64, i64, i64, i64], [i64],
        arfDivErrSpec.or arfDivErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_right

theorem has_arf_set_fmpq_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_set_fmpq_err" arfSetFmpqErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_set_fmpq_err", [i64, i64, i64, i64, i64], [i64],
        arfSetFmpqErrSpec.or arfSetFmpqErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le
    Spec.le_or_right

theorem has_arf_sqrt_err_oom {Γ : Env} (h : Γ.Sat flintArfOomSpecs) :
    Γ.Has "arf_sqrt_err" arfSqrtErrOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintArfOomSpecs] :
      ⟨"arf_sqrt_err", [i64, i64, i64, i64, i64], [i64],
        arfSqrtErrSpec.or arfSqrtErrOomSpec, false⟩ ∈ flintArfOomSpecs) rfl).of_le Spec.le_or_right

end

end LeanQbe.T.Examples.Flint.Spec
