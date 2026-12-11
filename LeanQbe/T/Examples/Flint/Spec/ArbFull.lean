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
public import LeanQbe.T.Examples.Flint.Spec.ArfOom

/-!
# Complete FrameCalc WP Specifications for All 44 FLINT / Arb `arb` Functions (`Spec/ArbFull.lean`)

Extends `Flint/Spec/Arb.lean` (without modifying it) with complete, unbudgeted (`st.Wf`-only, zero
limb budgets), aliasing-safe (`ArbUnaryPre` / `ArbBinPre` / `ArbSinCosPre`), read-snapshot
(`ArbReads`), and `ArbCtxPtrs`-based specifications for all `44` functions in `Flint/Src/Arb.lean`,
tailored so `Acb`, `Qqbar`, `QqbarRoots`, and `Ca` can invoke every `arb_*` function cleanly.

Exports:
* `cRealPow`, `ArbVal.neg`, `ArbReads`, `ArbUnary{Rest,Pre}`, `ArbBin{Rest,Pre}`,
  `OptArb{Slot,At}`, `ArbSinCos{Rest,Pre}`
* Exact 44-row `flintArbFullSpecs` table aligned 1-to-1 with `flintArb_fns`
* `flintArbFullEnv` (`150` fns: `44` `BigNumOom` + `30` `Mag` + `32` `ArfOom` + `44` `Arb`)
* `has_arb_*` capability accessors for all `44` functions (plus `Spec/Arb.lean` adapters).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Spec Helpers, `ArbReads`, & Aliasing Bundles -/

/-- Exact natural-number power `x ^ n` on `CReal` (pure spec copy, zero `Proofs` import). -/
def cRealPow (x : CReal) : Nat → CReal
  | 0 => 1
  | n + 1 => x * cRealPow x n

/-- Exact negation of an `ArbVal`. -/
def ArbVal.neg : ArbVal → ArbVal
  | .ball b => .ball b.neg
  | .indet => .indet

/-- Read-only non-owning snapshot of a 40-byte `arb_t` at `p` in memory `m`. -/
def ArbReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (v : ArbVal) : Prop :=
  ∃ (mv : ArfVal) (rv : Option Rat),
    (match v with
     | .ball b => mv = .finite b.mid ∧ rv = some b.rad
     | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
    ArfReads st m p mv ∧ MagReads m (p + 24#64) rv

/-- Non-aliased read-only `arb_t` operand for a unary operation (`res ≠ x`). -/
def ArbUnaryRest (st : PoolState) (resPtr xPtr : BitVec 64) (vx : ArbVal) : Mem 64 → Prop :=
  if resPtr = xPtr then emp else ArbAt st xPtr vx

/-- Aliasing-safe unary `arb_t` precondition bundle (`res = x` in-place or `res ≠ x` disjoint). -/
def ArbUnaryPre (st : PoolState) (resPtr xPtr : BitVec 64) (vx : ArbVal) : Mem 64 → Prop :=
  if resPtr = xPtr then ArbAt st resPtr vx else ArbSlot resPtr ⋆ ArbAt st xPtr vx

/-- Non-aliased read-only `arb_t` operand(s) for a binary operation. -/
def ArbBinRest (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (vx vy : ArbVal) :
    Mem 64 → Prop :=
  if resPtr = xPtr then (if resPtr = yPtr then emp else ArbAt st yPtr vy)
  else if resPtr = yPtr then ArbAt st xPtr vx
  else if xPtr = yPtr then ArbAt st xPtr vx
  else ArbAt st xPtr vx ⋆ ArbAt st yPtr vy

/-- Aliasing-safe binary `arb_t` precondition bundle covering all 5 pointer-equality modes
(`res=x=y`, `res=x`, `res=y`, `x=y`, pairwise distinct). -/
def ArbBinPre (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (vx vy : ArbVal) :
    Mem 64 → Prop :=
  if resPtr = xPtr then
    if resPtr = yPtr then fun m => vx = vy ∧ ArbAt st resPtr vx m
    else ArbAt st resPtr vx ⋆ ArbAt st yPtr vy
  else if resPtr = yPtr then
    ArbAt st resPtr vy ⋆ ArbAt st xPtr vx
  else if xPtr = yPtr then
    fun m => vx = vy ∧ (ArbSlot resPtr ⋆ ArbAt st xPtr vx) m
  else
    ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ ArbAt st yPtr vy

/-- Optional writable 40-byte `arb_t` slot (`emp` when pointer is `NULL = 0`). -/
def OptArbSlot (p : BitVec 64) : Mem 64 → Prop :=
  if p = 0#64 then emp else ArbSlot p

/-- Optional 40-byte `arb_t` value (`emp` when pointer is `NULL = 0`). -/
def OptArbAt (st : PoolState) (p : BitVec 64) (v : ArbVal) : Mem 64 → Prop :=
  if p = 0#64 then emp else ArbAt st p v

/-- Non-aliased read-only input `x` of `arb_sin_cos(ctx, s_out, c_out, x, prec)`. -/
def ArbSinCosRest (st : PoolState) (sPtr cPtr xPtr : BitVec 64) (vx : ArbVal) : Mem 64 → Prop :=
  if xPtr = sPtr ∨ xPtr = cPtr then
    if xPtr = 0#64 then ArbAt st xPtr vx else emp
  else ArbAt st xPtr vx

/-- Nullable and aliasing-safe precondition bundle for `arb_sin_cos(ctx, s_out, c_out, x, prec)`:
`s_out` and `c_out` are independently nullable, mutually disjoint when both non-null, and either
non-null output may alias `x` in place. -/
def ArbSinCosPre (st : PoolState) (sPtr cPtr xPtr : BitVec 64) (vx : ArbVal) : Mem 64 → Prop :=
  if sPtr = xPtr then
    if sPtr = 0#64 then OptArbSlot cPtr ⋆ ArbAt st xPtr vx
    else ArbAt st sPtr vx ⋆ OptArbSlot cPtr
  else if cPtr = xPtr then
    if cPtr = 0#64 then OptArbSlot sPtr ⋆ ArbAt st xPtr vx
    else OptArbSlot sPtr ⋆ ArbAt st cPtr vx
  else
    OptArbSlot sPtr ⋆ OptArbSlot cPtr ⋆ ArbAt st xPtr vx

/-! ## 2. Generic Full Unary, Binary, & Constant Ball-Inclusion Contracts -/

/-- Generic aliasing-safe, unbudgeted unary ball-inclusion contract with optional precision cap
`precBound` (`0` means unbounded) and finite-output domain certification. -/
def arbUnaryFullSpec (precBound : Option Nat) (P : CReal → Prop) (f : CReal → CReal)
    (certDom : Bool := false) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (∀ B, precBound = some B → prec.toNat ≤ B) ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → P r → vres.contains (f r)) →
          (certDom = true → vres.isFinite = true → ∀ r : CReal, vx.contains r → P r) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Generic aliasing-safe, unbudgeted binary ball-inclusion contract with optional finite-output
domain certification. -/
def arbBinaryFullSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal)
    (certDom : Bool := false) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆
        ArbBinPre st resPtr xPtr yPtr vx vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (certDom = true → vres.isFinite = true →
            ∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbBinRest st' resPtr xPtr yPtr vx vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbBinRest st' resPtr xPtr yPtr vx vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic unbudgeted constant enclosure contract (`arb_const_pi`, `arb_const_log2`). -/
def arbConstFullSpec (precBound : Nat) (c : CReal) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ prec.toNat ≤ precBound ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vres.contains c →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-! ## 3. Core, Predicate, & Conversion Contracts (`1`–`25`) -/

/-- `arb_is_finite(x) -> {0, 1}` (read-snapshot). -/
def arbIsFiniteFullSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal),
    st.Wf ∧ ArbReads st m xPtr vx ∧
    Q (if vx.isFinite then 1#64 else 0#64, ()) m

/-- `arb_set(res, x)` (aliasing-safe copy). -/
def arbSetFullSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
    ∀ m', (ArbAt st resPtr vx ⋆ ArbUnaryRest st resPtr xPtr vx ⋆ R) m' → Q () m'

/-- `arb_set_si(pool, res, v) -> {0, 1}` (exact integer ball `[v ± 0]`, unbudgeted). -/
def arbSetSiFullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr (.ball (RatBall.point (v.toInt : Rat))) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_set_fmpz(res, z) -> 1` (exact integer ball `[z ± 0]`). -/
def arbSetFmpzFullSpec : Spec [i64, i64] [i64] := fun (resPtr, zH, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st zH z ∧ (ArbSlot resPtr ⋆ R) m ∧
    ∀ m', (ArbAt st resPtr (.ball (RatBall.point (z : Rat))) ⋆ R) m' → Q (1#64, ()) m'

/-- `arb_set_fmpq(ctx, res, q, prec) -> {0, 1}` (certified rational enclosure `q ∈ res`). -/
def arbSetFmpqFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (q : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vres.contains (CReal.ofRat q) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_set_round(ctx, res, x, prec) -> {0, 1}` (aliasing-safe rounding preserving containment
and mapping indeterminate to indeterminate). -/
def arbSetRoundFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vres.contains r) →
          (vres.isFinite = true → vx.isFinite = true) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_neg(pool, res, x) -> {0, 1}` (aliasing-safe exact ball negation). -/
def arbNegFullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr vx.neg ⋆
          ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆
          ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_abs(pool, res, x) -> {0, 1}` (aliasing-safe rigorous absolute value). -/
def arbAbsFullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (∀ r : CReal, vx.contains r →
          (0 ≤ r → vres.contains r) ∧ (r ≤ 0 → vres.contains (-r))) →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr vres ⋆
          ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆
          ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_add_error_mag(x, err)`: widens radius of `x` by `*err`. -/
def arbAddErrorMagFullSpec : Spec [i64, i64] [] := fun (xPtr, errPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (ve : Option Rat) (R : Mem 64 → Prop),
    st.Wf ∧ MagReads m errPtr ve ∧ (ArbAt st xPtr vx ⋆ R) m ∧
    ∀ (vx' : ArbVal) (m' : Mem 64),
      (∀ r0 δ : CReal, vx.contains r0 →
        (∀ e : Rat, ve = some e → CReal.ofRat (-e) ≤ δ ∧ δ ≤ CReal.ofRat e) →
        vx'.contains (r0 + δ)) →
      (ArbAt st xPtr vx' ⋆ R) m' → Q () m'

/-- `arb_contains_zero(pool, x) -> {0, 1}` (read-snapshot exact iff). -/
def arbContainsZeroFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArbReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 ↔ ¬ vx.contains 0) →
      Q (rc, ()) m

/-- `arb_is_zero(x) -> {0, 1}` (read-snapshot exact point-zero check). -/
def arbIsZeroFullSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal),
    st.Wf ∧ ArbReads st m xPtr vx ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0) →
      Q (rc, ()) m

/-- `arb_is_nonzero(pool, x) -> {0, 1}` (read-snapshot exact iff). -/
def arbIsNonzeroFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArbReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ ¬ vx.contains 0) →
      Q (rc, ()) m

/-- `arb_is_positive(pool, x) -> {0, 1}` (read-snapshot exact strict positivity). -/
def arbIsPositiveFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArbReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ ∃ b : RatBall, vx = .ball b ∧ b.rad < b.mid) →
      (rc = 1#64 → ∀ r : CReal, vx.contains r → (0 : CReal) < r) →
      Q (rc, ()) m

/-- `arb_is_negative(pool, x) -> {0, 1}` (read-snapshot exact strict negativity). -/
def arbIsNegativeFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArbReads st m xPtr vx ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ ∃ b : RatBall, vx = .ball b ∧ b.mid < -b.rad) →
      (rc = 1#64 → ∀ r : CReal, vx.contains r → r < (0 : CReal)) →
      Q (rc, ()) m

/-- `arb_mul_2exp_si(res, x, e)`: aliasing-safe exact power-of-two scaling. -/
def arbMul2ExpSiFullSpec : Spec [i64, i64, i64] [] := fun (resPtr, xPtr, e, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
    ∀ (vres : ArbVal) (m' : Mem 64),
      (∀ r : CReal, vx.contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) →
      (vres.isFinite = true → vx.isFinite = true) →
      (∀ bx br : RatBall, vx = .ball bx → vres = .ball br →
        br.mid = bx.mid * dyadicVal 1 e.toInt) →
      (ArbAt st resPtr vres ⋆ ArbUnaryRest st resPtr xPtr vx ⋆ R) m' → Q () m'

/-- `arb_cmp_prec(pool, x, y) -> p`: adaptive comparison precision in `[64, 2048]`. -/
def arbCmpPrecFullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx vy : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ArbReads st m xPtr vx ∧ ArbReads st m yPtr vy ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ p : BitVec 64, 64 ≤ p.toNat → p.toNat ≤ 2048 → Q (p, ()) m

/-- Aliasing-safe pair of read-only `arb_t` operands (`x = y` or disjoint), `⋆`-separated from
`ArbCtxPtrs` (used by `arb_overlaps`, `arb_gt`, `arb_lt`). -/
def ArbCmpPair (st : PoolState) (xPtr yPtr : BitVec 64) (vx vy : ArbVal) : Mem 64 → Prop :=
  if xPtr = yPtr then fun m => vx = vy ∧ ArbAt st xPtr vx m
  else ArbAt st xPtr vx ⋆ ArbAt st yPtr vy

/-- `arb_overlaps(ctx, x, y) -> {0, 1}`: sound disjointness certification (`rc = 0 → disjoint`). -/
def arbOverlapsFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx vy : ArbVal)
    (R : Mem 64 → Prop),
    st.Wf ∧
    (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbCmpPair st xPtr yPtr vx vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ r : CReal, ¬ (vx.contains r ∧ vy.contains r)) →
      (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
        ArbCmpPair st' xPtr yPtr vx vy ⋆ R) m' → Q (rc, ()) m'

/-- `arb_gt(ctx, x, y) -> {0, 1}`: sound strict `x > y` certification. -/
def arbGtFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx vy : ArbVal)
    (R : Mem 64 → Prop),
    st.Wf ∧
    (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbCmpPair st xPtr yPtr vx vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ rx ry : CReal, vx.contains rx → vy.contains ry → ry < rx) →
      (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
        ArbCmpPair st' xPtr yPtr vx vy ⋆ R) m' → Q (rc, ()) m'

/-- `arb_lt(ctx, x, y) -> {0, 1}`: sound strict `x < y` certification. -/
def arbLtFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx vy : ArbVal)
    (R : Mem 64 → Prop),
    st.Wf ∧
    (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbCmpPair st xPtr yPtr vx vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ rx ry : CReal, vx.contains rx → vy.contains ry → rx < ry) →
      (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
        ArbCmpPair st' xPtr yPtr vx vy ⋆ R) m' → Q (rc, ()) m'

/-- `arb_get_unique_fmpz(ctx, z_out, x) -> {0, 1}`: certifies `k ∈ x` and uniqueness of `k ∈ ℤ`. -/
def arbGetUniqueFmpzFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, zOutPtr, xPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr oldZ : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ cell64 zOutPtr oldZ ⋆
        ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc zh : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ k : Int, BigInt.Denotes st' zh k ∧
            vx.contains (CReal.ofRat (k : Rat)) ∧
            (∀ k' : Int, vx.contains (CReal.ofRat (k' : Rat)) → k' = k)) →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ cell64 zOutPtr zh ⋆
          ArbAt st' xPtr vx ⋆ R) m' → Q (rc, ()) m'

/-! ## 4. Arithmetic & Transcendental Ball-Inclusion Contracts (`19`, `20`, `26`–`44`) -/

def arbAddFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· + ·)

def arbSubFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· - ·)

def arbMulFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· * ·)

/-- `arb_sqr(ctx, res, x, prec) -> {0, 1}`: aliasing-safe squaring with non-negative ball
guarantee (`mid >= rad >= 0` when finite). -/
def arbSqrFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vres.contains (r * r)) →
          (∀ b : RatBall, vres = .ball b → b.rad ≤ b.mid) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_mul_si(ctx, res, x, c, prec) -> {0, 1}`: aliasing-safe scalar multiplication. -/
def arbMulSiFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, c, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vres.contains (r * CReal.ofRat (c.toInt : Rat))) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

def arbDivFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ ry => ry ≠ 0) (· / ·) true

/-- `arb_div_si(ctx, res, x, c, prec) -> {0, 1}`: aliasing-safe scalar division. -/
def arbDivSiFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, c, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → c.toInt ≠ 0 →
            vres.contains (r / CReal.ofRat (c.toInt : Rat))) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

def arbInvFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec none (fun rx => rx ≠ 0) (·⁻¹) true

def arbSqrtFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec none (fun rx => 0 ≤ rx) cSqrt true

/-- `arb_pow_ui(ctx, res, x, e, prec) -> {0, 1}`: aliasing-safe binary exponentiation. -/
def arbPowUiFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, e, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbUnaryPre st resPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vres.contains (cRealPow r e.toNat)) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbUnaryRest st' resPtr xPtr vx ⋆ R) m' → Q (0#64, ()) m')

def arbHypotFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (fun rx ry => cSqrt (rx * rx + ry * ry))

def arbAtanSmallFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 28)) (fun _ => True) cAtan

def arbAtanFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 27)) (fun _ => True) cAtan

def arbConstPiFullSpec : Spec [i64, i64, i64] [i64] :=
  arbConstFullSpec (2 ^ 27) cPi

def arbAtanhSmallFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 28)) (fun rx => -(1 : CReal) < rx ∧ rx < 1) cAtanh true

def arbConstLog2FullSpec : Spec [i64, i64, i64] [i64] :=
  arbConstFullSpec (2 ^ 27) cLog2

/-- `arb_mag_expm1_upper(res, r)`: aliasing-safe upper bound `*res >= exp(*r) - 1`. -/
def arbMagExpm1UpperFullSpec : Spec [i64, i64] [] := fun (resPtr, rPtr, ()) m Q _ =>
  ∃ (vr : Option Rat) (R : Mem 64 → Prop),
    MagReads m rPtr vr ∧ (MagSlot resPtr ⋆ R) m ∧
    ∀ (vres : Option Rat) (m' : Mem 64),
      (∀ r e : Rat, vr = some r → vres = some e →
        cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat e) →
      (vr = none → vres = none) →
      (MagAt resPtr vres ⋆ R) m' → Q () m'

def arbExpFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 28)) (fun _ => True) cExp

def arbLogFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 26)) (fun rx => (0 : CReal) < rx) cLog true

/-- `arb_sin_cos(ctx, s_out, c_out, x, prec) -> {0, 1}`: nullable, aliasing-safe simultaneous
enclosure of `(cSin, cCos)`. -/
def arbSinCosFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ prec.toNat ≤ 2 ^ 28 ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSinCosPre st sPtr cPtr xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vs.contains (cSin rx) ∧ vc.contains (cCos rx)) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ OptArbAt st' sPtr vs ⋆
            OptArbAt st' cPtr vc ⋆ ArbSinCosRest st' sPtr cPtr xPtr vx ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ OptArbSlot sPtr ⋆
            OptArbSlot cPtr ⋆ ArbSinCosRest st' sPtr cPtr xPtr vx ⋆ R) m' →
            Q (0#64, ()) m')

def arbAtanhFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (some (2 ^ 25)) (fun rx => -(1 : CReal) < rx ∧ rx < 1) cAtanh true

/-! ## 5. Closed 44-Row `flintArbFullSpecs` Table & `flintArbFullEnv` (`150` Fns) -/

/-- Exact 44-row specification table aligned 1-to-1 with `flintArb_fns` order verbatim. -/
def flintArbFullSpecs : List SpecEntry :=
  [ ⟨"arb_is_finite", [i64], [i64], arbIsFiniteFullSpec, false⟩
  , ⟨"arb_zero", [i64], [], arbZeroSpec, false⟩
  , ⟨"arb_one", [i64], [], arbOneSpec, false⟩
  , ⟨"arb_indeterminate", [i64], [], arbIndeterminateSpec, false⟩
  , ⟨"arb_set", [i64, i64], [], arbSetFullSpec, false⟩
  , ⟨"arb_set_si", [i64, i64, i64], [i64], arbSetSiFullSpec, false⟩
  , ⟨"arb_set_fmpz", [i64, i64], [i64], arbSetFmpzFullSpec, false⟩
  , ⟨"arb_set_fmpq", [i64, i64, i64, i64], [i64], arbSetFmpqFullSpec, false⟩
  , ⟨"arb_set_round", [i64, i64, i64, i64], [i64], arbSetRoundFullSpec, false⟩
  , ⟨"arb_neg", [i64, i64, i64], [i64], arbNegFullSpec, false⟩
  , ⟨"arb_abs", [i64, i64, i64], [i64], arbAbsFullSpec, false⟩
  , ⟨"arb_add_error_mag", [i64, i64], [], arbAddErrorMagFullSpec, false⟩
  , ⟨"arb_contains_zero", [i64, i64], [i64], arbContainsZeroFullSpec, false⟩
  , ⟨"arb_is_zero", [i64], [i64], arbIsZeroFullSpec, false⟩
  , ⟨"arb_is_nonzero", [i64, i64], [i64], arbIsNonzeroFullSpec, false⟩
  , ⟨"arb_is_positive", [i64, i64], [i64], arbIsPositiveFullSpec, false⟩
  , ⟨"arb_is_negative", [i64, i64], [i64], arbIsNegativeFullSpec, false⟩
  , ⟨"arb_mul_2exp_si", [i64, i64, i64], [], arbMul2ExpSiFullSpec, false⟩
  , ⟨"arb_add", [i64, i64, i64, i64, i64], [i64], arbAddFullSpec, false⟩
  , ⟨"arb_sub", [i64, i64, i64, i64, i64], [i64], arbSubFullSpec, false⟩
  , ⟨"arb_cmp_prec", [i64, i64, i64], [i64], arbCmpPrecFullSpec, false⟩
  , ⟨"arb_overlaps", [i64, i64, i64], [i64], arbOverlapsFullSpec, false⟩
  , ⟨"arb_gt", [i64, i64, i64], [i64], arbGtFullSpec, false⟩
  , ⟨"arb_lt", [i64, i64, i64], [i64], arbLtFullSpec, false⟩
  , ⟨"arb_get_unique_fmpz", [i64, i64, i64], [i64], arbGetUniqueFmpzFullSpec, false⟩
  , ⟨"arb_mul", [i64, i64, i64, i64, i64], [i64], arbMulFullSpec, false⟩
  , ⟨"arb_sqr", [i64, i64, i64, i64], [i64], arbSqrFullSpec, false⟩
  , ⟨"arb_mul_si", [i64, i64, i64, i64, i64], [i64], arbMulSiFullSpec, false⟩
  , ⟨"arb_div", [i64, i64, i64, i64, i64], [i64], arbDivFullSpec, false⟩
  , ⟨"arb_div_si", [i64, i64, i64, i64, i64], [i64], arbDivSiFullSpec, false⟩
  , ⟨"arb_inv", [i64, i64, i64, i64], [i64], arbInvFullSpec, false⟩
  , ⟨"arb_sqrt", [i64, i64, i64, i64], [i64], arbSqrtFullSpec, false⟩
  , ⟨"arb_pow_ui", [i64, i64, i64, i64, i64], [i64], arbPowUiFullSpec, false⟩
  , ⟨"arb_hypot", [i64, i64, i64, i64, i64], [i64], arbHypotFullSpec, false⟩
  , ⟨"arb_atan_small", [i64, i64, i64, i64], [i64], arbAtanSmallFullSpec, false⟩
  , ⟨"arb_atan", [i64, i64, i64, i64], [i64], arbAtanFullSpec, false⟩
  , ⟨"arb_const_pi", [i64, i64, i64], [i64], arbConstPiFullSpec, false⟩
  , ⟨"arb_atanh_small", [i64, i64, i64, i64], [i64], arbAtanhSmallFullSpec, false⟩
  , ⟨"arb_const_log2", [i64, i64, i64], [i64], arbConstLog2FullSpec, false⟩
  , ⟨"arb_mag_expm1_upper", [i64, i64], [], arbMagExpm1UpperFullSpec, false⟩
  , ⟨"arb_exp", [i64, i64, i64, i64], [i64], arbExpFullSpec, false⟩
  , ⟨"arb_log", [i64, i64, i64, i64], [i64], arbLogFullSpec, false⟩
  , ⟨"arb_sin_cos", [i64, i64, i64, i64, i64], [i64], arbSinCosFullSpec, false⟩
  , ⟨"arb_atanh", [i64, i64, i64, i64], [i64], arbAtanhFullSpec, false⟩
  ]

/-- Closed 150-function specification environment for `flintArbMod`
(`44` `BigNumOom` + `30` `Mag` + `32` `ArfOom` + `44` `Arb`). -/
abbrev flintArbFullEnv : Env :=
  Env.ofTable (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs)

end

/-! ## 6. Capability Accessors (`has_arb_*`) for `Arb`, `Acb`, `Qqbar`, & `Ca` -/

public section

theorem has_arb_is_finite {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_is_finite" arbIsFiniteFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_is_finite", [i64], [i64], arbIsFiniteFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_zero {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_zero" arbZeroSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_zero", [i64], [], arbZeroSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_one {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_one" arbOneSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_one", [i64], [], arbOneSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_indeterminate {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_indeterminate" arbIndeterminateSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_indeterminate", [i64], [], arbIndeterminateSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_set {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_set" arbSetFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_set", [i64, i64], [], arbSetFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_set_si {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_set_si" arbSetSiFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_set_si", [i64, i64, i64], [i64], arbSetSiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_set_fmpz {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_set_fmpz", [i64, i64], [i64], arbSetFmpzFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_set_fmpq {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_set_fmpq", [i64, i64, i64, i64], [i64], arbSetFmpqFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_set_round {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_set_round" arbSetRoundFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_set_round", [i64, i64, i64, i64], [i64], arbSetRoundFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_neg {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_neg" arbNegFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_neg", [i64, i64, i64], [i64], arbNegFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_abs {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_abs" arbAbsFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_abs", [i64, i64, i64], [i64], arbAbsFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_add_error_mag {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_add_error_mag" arbAddErrorMagFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_add_error_mag", [i64, i64], [], arbAddErrorMagFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_contains_zero {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_contains_zero" arbContainsZeroFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_contains_zero", [i64, i64], [i64], arbContainsZeroFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_is_zero {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_is_zero" arbIsZeroFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_is_zero", [i64], [i64], arbIsZeroFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_is_nonzero {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_is_nonzero" arbIsNonzeroFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_is_nonzero", [i64, i64], [i64], arbIsNonzeroFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_is_positive {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_is_positive" arbIsPositiveFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_is_positive", [i64, i64], [i64], arbIsPositiveFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_is_negative {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_is_negative" arbIsNegativeFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_is_negative", [i64, i64], [i64], arbIsNegativeFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_mul_2exp_si {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_mul_2exp_si", [i64, i64, i64], [], arbMul2ExpSiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_add {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_add" arbAddFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_add", [i64, i64, i64, i64, i64], [i64], arbAddFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_sub {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_sub" arbSubFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_sub", [i64, i64, i64, i64, i64], [i64], arbSubFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_cmp_prec {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_cmp_prec" arbCmpPrecFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_cmp_prec", [i64, i64, i64], [i64], arbCmpPrecFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_overlaps {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_overlaps" arbOverlapsFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_overlaps", [i64, i64, i64], [i64], arbOverlapsFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_gt {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_gt" arbGtFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_gt", [i64, i64, i64], [i64], arbGtFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_lt {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_lt" arbLtFullSpec :=
  Env.Sat.has_of_noExit_false (e := ⟨"arb_lt", [i64, i64, i64], [i64], arbLtFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_get_unique_fmpz {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_get_unique_fmpz", [i64, i64, i64], [i64], arbGetUniqueFmpzFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_mul {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_mul" arbMulFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_mul", [i64, i64, i64, i64, i64], [i64], arbMulFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_sqr {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_sqr" arbSqrFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_sqr", [i64, i64, i64, i64], [i64], arbSqrFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_mul_si {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_mul_si" arbMulSiFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_mul_si", [i64, i64, i64, i64, i64], [i64], arbMulSiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_div {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_div" arbDivFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_div", [i64, i64, i64, i64, i64], [i64], arbDivFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_div_si {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_div_si" arbDivSiFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_div_si", [i64, i64, i64, i64, i64], [i64], arbDivSiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_inv {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_inv" arbInvFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_inv", [i64, i64, i64, i64], [i64], arbInvFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_sqrt {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_sqrt" arbSqrtFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_sqrt", [i64, i64, i64, i64], [i64], arbSqrtFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_pow_ui {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_pow_ui" arbPowUiFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_pow_ui", [i64, i64, i64, i64, i64], [i64], arbPowUiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_hypot {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_hypot" arbHypotFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_hypot", [i64, i64, i64, i64, i64], [i64], arbHypotFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_atan_small {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_atan_small" arbAtanSmallFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_atan_small", [i64, i64, i64, i64], [i64], arbAtanSmallFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_atan {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_atan" arbAtanFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_atan", [i64, i64, i64, i64], [i64], arbAtanFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_const_pi {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_const_pi" arbConstPiFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_const_pi", [i64, i64, i64], [i64], arbConstPiFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_atanh_small {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_atanh_small", [i64, i64, i64, i64], [i64], arbAtanhSmallFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_const_log2 {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_const_log2" arbConstLog2FullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_const_log2", [i64, i64, i64], [i64], arbConstLog2FullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_mag_expm1_upper {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_mag_expm1_upper", [i64, i64], [], arbMagExpm1UpperFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_exp {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_exp" arbExpFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_exp", [i64, i64, i64, i64], [i64], arbExpFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_log {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_log" arbLogFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_log", [i64, i64, i64, i64], [i64], arbLogFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_sin_cos {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_sin_cos" arbSinCosFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_sin_cos", [i64, i64, i64, i64, i64], [i64], arbSinCosFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

theorem has_arb_atanh {Γ : Env} (h : Γ.Sat flintArbFullSpecs) :
    Γ.Has "arb_atanh" arbAtanhFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"arb_atanh", [i64, i64, i64, i64], [i64], arbAtanhFullSpec, false⟩)
    h (by simp [flintArbFullSpecs]) rfl

end

end LeanQbe.T.Examples.Flint.Spec
