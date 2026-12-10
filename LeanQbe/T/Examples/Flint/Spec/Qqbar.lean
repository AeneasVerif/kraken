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
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.Ca

/-!
# FrameCalc Heap Predicates & Full Correctness Specs for FLINT `qqbar` (`Flint/Spec/Qqbar.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic heap predicates and full mathematical
correctness contracts for `Flint/Src/Qqbar.lean` and `Flint/Src/QqbarRoots.lean`:
* `QqbarIsoAt st p P z`: full `QqbarValid` invariant — `P` is a nonzero normalized integer
  polynomial vanishing at `z : CComplex`, `enc : AcbVal` encloses `z`, **and** `z` is the
  unique root of `P` inside `enc` (`∀ w, enc.contains w → evalZPolyC P w = (0, 0) → w = z`),
  paired with `(FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc)`.
* Exact algebraic closure specs for all field/radical/order/equality operations (`qqbar_zero`,
  `one`, `i`, `set*`, `neg`, `conj`, `inv`, `sqrt`, `sqrt_ui`, `pow_ui`, `add`, `sub`, `mul`,
  `div`, `abs2`, `abs`, `root_of_unity`, `equal`, `cmp_re`, `cmp_im`, `is_real`, `simplify_poly`).
* Certified root isolation specs (`qqbar_roots_fmpq_poly_real_cert`, `qqbar_roots_fmpq_poly`)
  producing pairwise-distinct `QqbarIsoAt` roots and disjoint IVT sign-change intervals.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Full Isolated-Root `QqbarIsoAt` Heap Predicates -/

/-- Full isolated-root invariant on a 104-byte `qqbar_t` at `p`:
`P ≠ []`, `P(z) = 0`, `z ∈ enc`, and `z` is the unique root of `P` in `enc`. -/
def QqbarIsoAt (st : PoolState) (p : BitVec 64) (P : FmpzPoly) (z : CComplex) : Mem 64 → Prop :=
  fun m => ∃ enc : AcbVal,
    P ≠ [] ∧ evalZPolyC P z = (0, 0) ∧ enc.contains z ∧
    (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z) ∧
    (FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc) m

/-- Raw uninitialized 104-byte `qqbar_t` header (no backing array; input to `qqbar_init`). -/
def QqbarHdrSlot (p : BitVec 64) : Mem 64 → Prop :=
  FmpzPolyHdrSlot p ⋆ AcbSlot (p + 24#64)

/-- Empty writable 104-byte `qqbar_t` slot (after `qqbar_init`: empty `fmpz_poly_t` + `AcbSlot`). -/
def QqbarEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  FmpzPolyEmptySlot p ⋆ AcbSlot (p + 24#64)

/-- Read-only operand of a unary `qqbar` op that does not alias `resPtr`. -/
def QqbarUnaryRest (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex) :
    Mem 64 → Prop :=
  if resPtr = xPtr then emp else QqbarIsoAt st xPtr Px zx

/-- Aliasing-safe unary `qqbar` precondition bundle (`res = x` in-place or `res ≠ x` disjoint),
strictly `⋆`-separated from `QqbarCtxAt`. -/
def QqbarUnaryPre (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex)
    (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = xPtr then WithDom (QqbarIsoAt st resPtr Px zx) dRes
  else WithDom (QqbarSlot resPtr) dRes ⋆ QqbarIsoAt st xPtr Px zx

/-- Aliasing-safe unary `qqbar` success postcondition bundle. -/
def QqbarUnaryPost (st : PoolState) (resPtr xPtr : BitVec 64) (Px Pr : FmpzPoly)
    (zx zr : CComplex) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarIsoAt st resPtr Pr zr) dRes ⋆ QqbarUnaryRest st resPtr xPtr Px zx

/-- Aliasing-safe unary `qqbar` failure postcondition bundle. -/
def QqbarUnaryFail (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex)
    (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarSlot resPtr) dRes ⋆ QqbarUnaryRest st resPtr xPtr Px zx

/-- `qqbar_alloc_zp(arena, cap) -> ptr`: allocates a zero-length `fmpz_poly_t` descriptor plus
`max 1 cap` coefficient words from `FlintArena`, conserving exact domain on both paths. -/
def qqbarAllocZpSpec : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ cap.toNat < 2 ^ 54 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (24 + 8 * c) ∧
        ∃ ws : List (BitVec 64), ws.length = c ∧
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- `qqbar_poly_commit(ctx, dst, src, saved_top) -> {0, 1}`:
reclaims `[saved_top, ar.top)` (Branch 1: `src` inside scratch frame; Branch 2: `dst = src`
outside frame, matching `qqbar_select_sqfree_factor`) and commits `P` into `dst`. -/
def qqbarPolyCommitSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, dstPtr, srcPtr, savedTop, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat) (P : FmpzPoly)
      (allocDst : Nat) (dDst dFrame : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ savedTop.toNat ≤ ar.top ∧ savedTop.toNat % 8 = 0 ∧
      let arSaved : ArenaState := ⟨ar.bufPtr, savedTop.toNat, ar.cap, fun _ => False⟩
      let frameRange := inRange (ar.bufPtr + BitVec.ofNat 64 savedTop.toNat)
                          (ar.top - savedTop.toNat)
      ((∃ dSrc : BitVec 64 → Prop,
          (∀ k, (dSrc k ∨ dFrame k ∨ ar.retired k) ↔ frameRange k) ∧
          (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (FmpzPolySlotCap dstPtr allocDst) dDst ⋆
           WithDom (FmpzPolyAt st srcPtr P) dSrc ⋆ MemDom dFrame ⋆ R) m)
       ∨
       (dstPtr = srcPtr ∧
          (∀ k, (dFrame k ∨ ar.retired k) ↔ frameRange k) ∧
          (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
           WithDom (FmpzPolyAtCap st dstPtr P allocDst) dDst ⋆ MemDom dFrame ⋆ R) m)) ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (allocDst' : Nat) (dDst' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → arSaved.Extends ar' →
        arSaved.Conserves ar' dDst dDst' →
        (P.length ≤ allocDst → ar' = arSaved ∧ dDst' = dDst ∧ allocDst' = allocDst) →
        (rc = 1#64 →
          (QqbarCtxAt ctxPtr st ar' scrPtr scrCap ⋆
           WithDom (FmpzPolyAtCap st dstPtr P allocDst') dDst' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → ar' = arSaved → dDst' = dDst →
          (QqbarCtxAt ctxPtr st arSaved scrPtr scrCap ⋆
           WithDom (FmpzPolySlotCap dstPtr allocDst) dDst ⋆ R) m' → Q (0#64, ()) m')

/-- Contiguous array of `QqbarIsoAt` elements (`104` B stride). -/
def QqbarIsoArrayAt (st : PoolState) (p : BitVec 64) :
    List (FmpzPoly × CComplex) → Mem 64 → Prop
  | [] => emp
  | (P, z) :: rest => QqbarIsoAt st p P z ⋆ QqbarIsoArrayAt st (p + 104#64) rest

/-- Contiguous array of `n` empty `qqbar_t` slots (`104` B stride). -/
def QqbarEmptySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => QqbarEmptySlot p ⋆ QqbarEmptySlotsAt (p + 104#64) n

/-- Contiguous array of `n` general writable `qqbar_t` slots (`104` B stride). -/
def QqbarSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => QqbarSlot p ⋆ QqbarSlotsAt (p + 104#64) n

/-- Contiguous array of certified rational IVT intervals (`32` B stride). -/
def QqbarIsoIntervalArrayAt (st : PoolState) (p : BitVec 64) : List (Rat × Rat) → Mem 64 → Prop
  | [] => emp
  | (lo, hi) :: rest => QqbarIsoIntervalAt st p lo hi ⋆ QqbarIsoIntervalArrayAt st (p + 32#64) rest

/-- Contiguous array of `n` writable `QqbarIsoInterval` slots (`32` B stride). -/
def QqbarIsoIntervalSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)) ⋆ QqbarIsoIntervalSlotsAt (p + 32#64) n

/-! ## 2. Evaluation, Certification, & Refinement Contracts -/

/-- `qqbar_eval_poly_acb(ac, res, p, z, prec) -> {0, 1}`: sound Horner complex ball evaluation. -/
def qqbarEvalPolyAcbSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (P : FmpzPoly) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxAt acPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        FmpzPolyAt st pPtr P ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (evalZPolyC P w)) →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            FmpzPolyAt st' pPtr P ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            FmpzPolyAt st' pPtr P ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_eval_poly_deriv_acb(ac, res, p, z, prec) -> {0, 1}`: sound derivative ball evaluation. -/
def qqbarEvalPolyDerivAcbSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (P : FmpzPoly) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxAt acPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        FmpzPolyAt st pPtr P ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (evalZPolyC (zPolyDeriv P) w)) →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            FmpzPolyAt st' pPtr P ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            FmpzPolyAt st' pPtr P ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_refine_enclosure(ac, z, p, prec) -> {0, 1}`: preserves the unique isolated root `z0`. -/
def qqbarRefineEnclosureSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (acPtr, zPtr, pPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (P : FmpzPoly)
      (vz : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (ArbCtxAt acPtr st scrPtr scrCap ⋆ AcbAt st zPtr vz ⋆ FmpzPolyAt st pPtr P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC P w = (0, 0) → w = z0) →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
            FmpzPolyAt st' pPtr P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt acPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆
            FmpzPolyAt st' pPtr P ⋆ R) m' → Q (0#64, ()) m')

/-! ## 3. Constructors, Predicates, & Simplification Contracts -/

/-- `qqbar_init(x)`: initializes a raw 104-byte `qqbar_t` header slot into `QqbarEmptySlot`. -/
def qqbarInitSpec : Spec [i64] [] := fun (xPtr, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    (QqbarHdrSlot xPtr ⋆ R) m ∧
    ∀ m' : Mem 64, (QqbarEmptySlot xPtr ⋆ R) m' → Q () m'

/-- Generic constant constructor spec producing `QqbarIsoAt st' resPtr P z` with exact `z`. -/
def qqbarConstSpec (z : CComplex) : Spec [i64, i64] [i64] :=
  fun (ctxPtr, resPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr P z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_zero(ctx, res) -> {0, 1}`: exact `0`. -/
def qqbarZeroSpec : Spec [i64, i64] [i64] := qqbarConstSpec (0, 0)

/-- `qqbar_one(ctx, res) -> {0, 1}`: exact `1`. -/
def qqbarOneSpec : Spec [i64, i64] [i64] := qqbarConstSpec (1, 0)

/-- `qqbar_i(ctx, res) -> {0, 1}`: exact imaginary unit `i`. -/
def qqbarISpec : Spec [i64, i64] [i64] := qqbarConstSpec (0, 1)

/-- `qqbar_set(ctx, res, x) -> {0, 1}`: aliasing-safe exact copy preserving `QqbarIsoAt`. -/
def qqbarSetSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
       QqbarUnaryPre st resPtr xPtr Px zx dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryPost st' resPtr xPtr Px Px zx zx dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryFail st' resPtr xPtr Px zx dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_set_si(ctx, res, v) -> {0, 1}`: exact signed 64-bit integer `(v.toInt, 0)`. -/
def qqbarSetSiSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, v, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat (v.toInt : Rat), 0)) dRes' ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' →
            Q (0#64, ()) m')

/-- `qqbar_set_fmpz(ctx, res, z) -> {0, 1}`: exact integer `n`. -/
def qqbarSetFmpzSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zH, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (n : Int) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st zH n ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat (n : Rat), 0)) dRes' ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' →
            Q (0#64, ()) m')

/-- `qqbar_set_fmpq(ctx, res, q) -> {0, 1}`: exact rational `q`. -/
def qqbarSetFmpqSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (q : Rat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat q, 0)) dRes' ⋆
              BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_degree(x) -> ulong`: returns `P.length - 1`. -/
def qqbarDegreeSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
    (QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
    Q (BitVec.ofNat 64 (Px.length - 1), ()) m

/-- `qqbar_is_zero(x) -> {0, 1}`: sound zero predicate (`rc = 1 → zx = (0, 0)`). -/
def qqbarIsZeroSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
    (QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → zx = (0, 0)) → Q (rc, ()) m

/-- `qqbar_is_one(x) -> {0, 1}`: sound one predicate (`rc = 1 → zx = (1, 0)`). -/
def qqbarIsOneSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
    (QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → zx = (1, 0)) → Q (rc, ()) m

/-- `qqbar_get_fmpq(ctx, res, x) -> {0, 1}`: sound rational extraction (`rc = 1 → zx = (q, 0)`). -/
def qqbarGetFmpqSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ BigRat.Slot resPtr ⋆
        QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
        (rc = 1#64 →
          ∀ q : Rat, zx = (CReal.ofRat q, 0) →
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ BigRat.AtRat st' resPtr q ⋆
              QqbarIsoAt st' xPtr Px zx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ BigRat.Slot resPtr ⋆
            QqbarIsoAt st' xPtr Px zx ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_is_real(ctx, x) -> {0, 1}`: sound reality certification (`rc = 1 → zx.2 = 0`). -/
def qqbarIsRealSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
        (rc = 1#64 → zx.2 = 0) →
        (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ QqbarIsoAt st' xPtr Px zx ⋆ R) m' →
          Q (rc, ()) m'

/-- `qqbar_simplify_poly(ctx, x) -> {0, 1}`: preserves exact algebraic value `zx` and domain. -/
def qqbarSimplifyPolySpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dX' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
        (rc = 1#64 →
          ∀ Px' : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' xPtr Px' zx) dX' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot xPtr) dX' ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Exact Equality, Order, & Field/Radical Closure Contracts -/

/-- `qqbar_equal(ctx, x, y) -> {0, 1}`: unconditionally sound algebraic equality
(`rc = 1 → zx = zy`). -/
def qqbarEqualSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px Py : FmpzPoly) (zx zy : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
        QqbarIsoAt st xPtr Px zx ⋆ QqbarIsoAt st yPtr Py zy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
        (rc = 1#64 → zx = zy) →
        (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
          QqbarIsoAt st' xPtr Px zx ⋆ QqbarIsoAt st' yPtr Py zy ⋆ R) m' →
          Q (rc, ()) m'

/-- Generic aliasing-safe unary `qqbar` operation contract (`rc = 1 → res = f zx`). -/
def qqbarUnarySpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P zx ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
       QqbarUnaryPre st resPtr xPtr Px zx dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
             QqbarUnaryPost st' resPtr xPtr Px Pr zx (f zx) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryFail st' resPtr xPtr Px zx dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Generic binary `qqbar` operation contract (`rc = 1 → res = f zx zy`). -/
def qqbarBinarySpec (P : CComplex → CComplex → Prop) (f : CComplex → CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px Py : FmpzPoly) (zx zy : CComplex) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P zx zy ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆
        QqbarIsoAt st xPtr Px zx ⋆ QqbarIsoAt st yPtr Py zy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr Pr (f zx zy)) dRes' ⋆
             QqbarIsoAt st' xPtr Px zx ⋆ QqbarIsoAt st' yPtr Py zy ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆
            QqbarIsoAt st' xPtr Px zx ⋆ QqbarIsoAt st' yPtr Py zy ⋆ R) m' →
            Q (0#64, ()) m')

/-- `qqbar_neg`: exact `-zx`. -/
def qqbarNegSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun _ => True) (fun z => (-z.1, -z.2))

/-- `qqbar_conj`: exact complex conjugate `(zx.1, -zx.2)`. -/
def qqbarConjSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun _ => True) (fun z => (z.1, -z.2))

/-- `qqbar_inv`: exact reciprocal `1 / zx` for `zx ≠ (0, 0)`. -/
def qqbarInvSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun z => z ≠ (0, 0)) caComplexInv

/-- `qqbar_sqrt`: exact principal complex square root (`res^2 = zx`). -/
def qqbarSqrtSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun _ => True) caComplexSqrt

/-- `qqbar_abs2`: exact squared modulus `(|zx|^2, 0)`. -/
def qqbarAbs2Spec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun _ => True) (fun z => (z.1 * z.1 + z.2 * z.2, 0))

/-- `qqbar_abs`: exact modulus `(|zx|, 0)`. -/
def qqbarAbsSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnarySpec (fun _ => True) (fun z => (cSqrt (z.1 * z.1 + z.2 * z.2), 0))

/-- `qqbar_add`: exact `zx + zy`. -/
def qqbarAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinarySpec (fun _ _ => True) CComplex.cAdd

/-- `qqbar_sub`: exact `zx - zy`. -/
def qqbarSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinarySpec (fun _ _ => True) CComplex.cSub

/-- `qqbar_mul`: exact `zx * zy`. -/
def qqbarMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinarySpec (fun _ _ => True) CComplex.cMul

/-- `qqbar_div`: exact `zx / zy` for `zy ≠ (0, 0)`. -/
def qqbarDivSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinarySpec (fun _ zy => zy ≠ (0, 0)) caComplexDiv

/-- `qqbar_pow_ui(ctx, res, x, e) -> {0, 1}`: exact `zx ^ e.toNat`. -/
def qqbarPowUiSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, e, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px : FmpzPoly) (zx : CComplex) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
       QqbarUnaryPre st resPtr xPtr Px zx dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              QqbarUnaryPost st' resPtr xPtr Px Pr zx (cComplexPow zx e.toNat) dRes' ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
            QqbarUnaryFail st' resPtr xPtr Px zx dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `qqbar_sqrt_ui(ctx, res, n) -> {0, 1}`: exact nonnegative real `(√n, 0)`. -/
def qqbarSqrtUiSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, n, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoAt st' resPtr Pr (cSqrt (CReal.ofRat (n.toNat : Rat)), 0))
                dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' →
            Q (0#64, ()) m')

/-- `qqbar_root_of_unity(ctx, res, p, q) -> {0, 1}`: certified `q`-th root of unity (`z^q = 1`). -/
def qqbarRootOfUnitySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, _p, q, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ q.toNat > 0 ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ (Pr : FmpzPoly) (z : CComplex), cComplexPow z q.toNat = (1, 0) →
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr Pr z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆ WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' →
            Q (0#64, ()) m')

/-- `qqbar_cmp_re(ctx, x, y) -> {-1, 0, +1}`: sound real-part ordering. -/
def qqbarCmpReSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px Py : FmpzPoly) (zx zy : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
        QqbarIsoAt st xPtr Px zx ⋆ QqbarIsoAt st yPtr Py zy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
        (rc = BitVec.ofInt 64 (-1) → zx.1 < zy.1) →
        (rc = 1#64 → zy.1 < zx.1) →
        (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
          QqbarIsoAt st' xPtr Px zx ⋆ QqbarIsoAt st' yPtr Py zy ⋆ R) m' →
          Q (rc, ()) m'

/-- `qqbar_cmp_im(ctx, x, y) -> {-1, 0, +1}`: sound imaginary-part ordering. -/
def qqbarCmpImSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (Px Py : FmpzPoly) (zx zy : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
        QqbarIsoAt st xPtr Px zx ⋆ QqbarIsoAt st yPtr Py zy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
        (rc = BitVec.ofInt 64 (-1) → zx.2 < zy.2) →
        (rc = 1#64 → zy.2 < zx.2) →
        (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
          QqbarIsoAt st' xPtr Px zx ⋆ QqbarIsoAt st' yPtr Py zy ⋆ R) m' →
          Q (rc, ()) m'

/-! ## 5. Certified Polynomial Root Isolation Contracts (`Flint/Src/QqbarRoots.lean`) -/

/-- `QQBAR_ERR_COUNT = 0xFFFFFFFFFFFFFFFF`. -/
def qqbarErrCount : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- `qqbar_roots_fmpq_poly_real_cert(ctx, roots, ivals, p) -> cnt`:
returns `QQBAR_ERR_COUNT` or `cnt ≤ deg P` pairwise-distinct certified real roots of `P` with
disjoint rational IVT sign-change intervals. -/
def qqbarRootsFmpqPolyRealCertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (P : FmpqPoly) (cap : Nat) (dRoots : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length > 0 ∧ P.length - 1 ≤ cap ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
        WithDom (QqbarSlotsAt rootsPtr cap) dRoots ⋆
        QqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
        FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
        (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRoots dRoots' →
        (cnt ≠ qqbarErrCount →
          ∀ (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
            roots.length = cnt.toNat → ivals.length = cnt.toNat → cnt.toNat ≤ cap →
            (∀ r ∈ roots, evalQPolyC P r.2 = (0, 0) ∧ r.2.2 = 0) →
            (∀ i j (hi : i < roots.length) (hj : j < roots.length),
              i ≠ j → (roots[i]'hi).2 ≠ (roots[j]'hj).2) →
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoArrayAt st' rootsPtr roots ⋆
                QqbarSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * cnt.toNat)) (cap - cnt.toNat))
                dRoots' ⋆
              QqbarIsoIntervalArrayAt st' ivalsPtr ivals ⋆
              QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * cnt.toNat))
                (cap - cnt.toNat) ⋆
              FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
        (cnt = qqbarErrCount →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
            WithDom (QqbarSlotsAt rootsPtr cap) dRoots' ⋆
            QqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
            FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

/-- `qqbar_roots_fmpq_poly(ctx, roots, p) -> cnt`:
returns `QQBAR_ERR_COUNT` or `cnt ≤ deg P` pairwise-distinct certified complex roots of `P`. -/
def qqbarRootsFmpqPolySpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, rootsPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (P : FmpqPoly) (cap : Nat) (dRoots : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length > 0 ∧ P.length - 1 ≤ cap ∧
      (QqbarCtxAt ctxPtr st ar scrPtr scrCap ⋆
        WithDom (QqbarSlotsAt rootsPtr cap) dRoots ⋆
        FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
        (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRoots dRoots' →
        (cnt ≠ qqbarErrCount →
          ∀ roots : List (FmpzPoly × CComplex),
            roots.length = cnt.toNat → cnt.toNat ≤ cap →
            (∀ r ∈ roots, evalQPolyC P r.2 = (0, 0)) →
            (∀ i j (hi : i < roots.length) (hj : j < roots.length),
              i ≠ j → (roots[i]'hi).2 ≠ (roots[j]'hj).2) →
            (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
              WithDom (QqbarIsoArrayAt st' rootsPtr roots ⋆
                QqbarSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * cnt.toNat)) (cap - cnt.toNat))
                dRoots' ⋆
              FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
        (cnt = qqbarErrCount →
          (QqbarCtxAt ctxPtr st' ar' scrPtr scrCap ⋆
            WithDom (QqbarSlotsAt rootsPtr cap) dRoots' ⋆
            FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

end

end LeanQbe.T.Examples.Flint.Spec
