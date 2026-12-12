/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull

/-!
# Full WP Specifications for FLINT `fmpq_poly` (`Flint/Spec/FmpqPolyFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`/`ar.Wf`-only) separation-logic
contracts for all `22` functions in `Flint/Src/FmpqPoly.lean`:
* Reuses `Spec/Poly.lean`'s `ArenaState`, `WithDom`, `FmpqPoly{RawAt,At,SlotCap,Slot}` and all `9`
  exported `fmpqPolySpecs` verbatim (`sat_fmpqPolySpecs_of_full`).
* Adds capacity-and-domain-preserving predicates (`FmpqPoly{BufAt,RawAtCap,AtCap}`,
  `FmpqPolyUnaryCap*`, `FmpqPolyOpt{Slot,At}Cap`) and `FlintPolyCtxPtrs`-preserving dual-mode
  contracts so internal mark/release frames in `gcd`, `xgcd`, `invmod`, and `qqbar_sturm_build`
  reclaim every temporary polynomial cleanly.
* Exports the exact `22`-row `flintFmpqPolyFullSpecs` table aligned 1-to-1 with
  `flintFmpqPoly_fns`, `flintFmpqPolyFullEnv`, `sat_fmpqPolySpecs_of_full`, and `has_*` accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Capacity-Indexed `fmpq_poly_t` Predicates & Aliasing / Optional-Slot Bundles -/

/-- Exact 32-byte `fmpq_poly_t { coeffs@0, den@8, length@16, alloc@24 }` buffer descriptor
exposing `length = n`, raw `den` handle `hd`, backing words `ws`, and `n ≤ ws.length`. -/
def FmpqPolyBufAt (p : BitVec 64) (n : Nat) (hd : BitVec 64) (ws : List (BitVec 64)) :
    Mem 64 → Prop :=
  fun m => ∃ cPtr : BitVec 64,
    n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) hd ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆
     array64 cPtr ws) m

/-- Uncanonicalized 32-byte `fmpq_poly_t` at `p` denoting `(cs, den)` with `den ≠ 0` and exact
backing capacity `alloc`. -/
def FmpqPolyRawAtCap (st : PoolState) (p : BitVec 64) (cs : FmpzPoly) (den : Int) (alloc : Nat) :
    Mem 64 → Prop :=
  fun m => ∃ (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
    den ≠ 0 ∧
    hs.length = cs.length ∧
    hs.length + tail.length = alloc ∧
    alloc < 2 ^ 58 ∧
    BigIntListDenotes st hs cs ∧
    BigInt.Denotes st hd den ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) hd ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
     array64 cPtr (hs ++ tail)) m

/-- Canonical 32-byte `fmpq_poly_t` at `p` denoting `P : FmpqPoly` with exact capacity `alloc`. -/
def FmpqPolyAtCap (st : PoolState) (p : BitVec 64) (P : FmpqPoly) (alloc : Nat) :
    Mem 64 → Prop :=
  fun m => ∃ (cs : FmpzPoly) (den : Nat),
    0 < den ∧
    zPolyIsNormal cs ∧
    (cs = [] → den = 1) ∧
    (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧
    P = qPolyOfZPoly cs den ∧
    FmpqPolyRawAtCap st p cs (den : Int) alloc m

/-- Read-only operand of a unary `fmpq_poly` op that does not alias `resPtr`. -/
def FmpqPolyUnaryCapRest (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpqPoly)
    (allocA : Nat) (dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then emp else WithDom (FmpqPolyAtCap st aPtr A allocA) dA

/-- Aliasing-safe unary `fmpq_poly` precondition bundle (`res = a` in-place or disjoint). -/
def FmpqPolyUnaryCapPre (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpqPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then WithDom (FmpqPolyAtCap st resPtr A alloc) dRes
  else WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆ WithDom (FmpqPolyAtCap st aPtr A allocA) dA

/-- Aliasing-safe unary `fmpq_poly` success postcondition bundle. -/
def FmpqPolyUnaryCapPost (st : PoolState) (resPtr aPtr : BitVec 64) (A Res : FmpqPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolyAtCap st resPtr Res alloc) dRes ⋆
  FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Aliasing-safe unary `fmpq_poly` failure postcondition bundle. -/
def FmpqPolyUnaryCapFail (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpqPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆
  FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Optional domain: `d k` when `p ≠ 0#64`, `False` when `p = 0#64`. -/
def optDom (p : BitVec 64) (d : BitVec 64 → Prop) (k : BitVec 64) : Prop :=
  p ≠ 0#64 ∧ d k

/-- Optional writable `fmpq_poly_t` slot (`emp` when `p = 0#64`). -/
def FmpqPolyOptSlotCap (p : BitVec 64) (alloc : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then emp else WithDom (FmpqPolySlotCap p alloc) d

/-- Optional canonical `fmpq_poly_t` value (`emp` when `p = 0#64`). -/
def FmpqPolyOptAtCap (st : PoolState) (p : BitVec 64) (P : FmpqPoly) (alloc : Nat)
    (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then emp else WithDom (FmpqPolyAtCap st p P alloc) d

/-! ## 2. Core Contracts (`arena_alloc`, `fit_length`, `pow_bi`, `normalise`, `canonicalise`) -/

/-- `fmpq_poly_arena_alloc(arena, bytes) -> ptr`: identical to `fmpzPolyArenaAllocSpec`. -/
def fmpqPolyArenaAllocSpec : Spec [i64, i64] [i64] :=
  fmpzPolyArenaAllocSpec

/-- `fmpq_poly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len` on any
`FmpqPolyBufAt`, preserving `hd` and `ws.take n`, retiring old `coeffs` into `ar'.retired`, and
conserving exact byte domain. -/
def fmpqPolyFitLengthSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, len, ()) m Q _ =>
    ∃ (ar : ArenaState) (n : Nat) (hd : BitVec 64) (ws : List (BitVec 64))
      (dOld : BitVec 64 → Prop) (R : Mem 64 → Prop),
      ar.Wf ∧ (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpqPolyBufAt pPtr n hd ws) dOld ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (ws' : List (BitVec 64)) (dNew : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOld dNew →
        (len.toNat ≤ ws.length → ar' = ar ∧ dNew = dOld ∧ ws' = ws) →
        (rc = 1#64 → ws.length ≤ ws'.length → len.toNat ≤ ws'.length →
          ws'.take n = ws.take n →
          (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpqPolyBufAt pPtr n hd ws') dNew ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → ar' = ar → dNew = dOld →
          (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpqPolyBufAt pPtr n hd ws) dOld ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpq_poly_pow_bi(pool, base, exp) -> h`: identical to `fmpzPolyPowBiSpec`. -/
def fmpqPolyPowBiSpec : Spec [i64, i64, i64] [i64] :=
  fmpzPolyPowBiSpec

/-- `fmpq_poly_normalise(p)`: strips trailing `BI_ZERO` handles and resets `den = 1` if zero,
preserving exact capacity `alloc` and byte domain `dP`. -/
def fmpqPolyNormaliseSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (den : Int) (alloc : Nat) (dP : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧
    (WithDom (FmpqPolyRawAtCap st pPtr cs den alloc) dP ⋆ R) m ∧
    let cs' := zPolyNormalise cs
    let den' := if cs' = [] then 1 else den
    ∀ m', (WithDom (FmpqPolyRawAtCap st pPtr cs' den' alloc) dP ⋆ R) m' → Q () m'

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}` preserving exact capacity `alloc` and domain. -/
def fmpqPolyCanonicaliseCapSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (den : Int) (alloc : Nat) (dP : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ WithDom (FmpqPolyRawAtCap st pPtr cs den alloc) dP ⋆ R) m ∧
    let P : FmpqPoly := qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ WithDom (FmpqPolyAtCap st' pPtr P alloc) dP ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ WithDom (FmpqPolySlotCap pPtr alloc) dP ⋆ R) m' →
          Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_canonicalise` contract (`Spec/Poly.lean` + `Cap`/`WithDom`). -/
def fmpqPolyCanonicaliseFullSpec : Spec [i64, i64] [i64] :=
  fmpqPolyCanonicaliseSpec.or fmpqPolyCanonicaliseCapSpec

/-! ## 3. Constructors, Predicates, & Unary Operations (`zero`..`make_monic`) -/

/-- `fmpq_poly_zero(p)`: sets `length = 0`, `den = 1`, preserving `alloc` and domain `dP`. -/
def fmpqPolyZeroSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧
    (WithDom (FmpqPolySlotCap pPtr alloc) dP ⋆ R) m ∧
    ∀ m', (WithDom (FmpqPolyAtCap st pPtr qPolyZero alloc) dP ⋆ R) m' → Q () m'

/-- `fmpq_poly_one(arena, p) -> {0, 1}`: sets `p = 1`, zero-realloc when `1 ≤ alloc`. -/
def fmpqPolyOneSpec : Spec [i64, i64] [i64] := fun (arenaPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (alloc : Nat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpqPolySlotCap pPtr alloc) dRes ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpqPolyAtCap st pPtr qPolyOne alloc') dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpqPolySlotCap pPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_is_zero(p) -> 1` iff `P = []`. -/
def fmpqPolyIsZeroSpec : Spec [i64] [i64] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpqPoly) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpqPolyAt st pPtr P ⋆ R) m ∧
    Q (if P = [] then 1#64 else 0#64, ()) m

/-- `fmpq_poly_equal(pool, a, b) -> 1` iff `A = B` (uses canonical representation uniqueness). -/
def fmpqPolyEqualSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpqPoly) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m

/-- `fmpq_poly_set(arena, res, a) -> {0, 1}`: aliasing-safe exact copy preserving capacity/domain
and doing zero realloc when `A.length ≤ alloc`. -/
def fmpqPolySetSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpqPoly) (alloc allocA : Nat)
    (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆
     FmpqPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpqPolyUnaryCapPost st resPtr aPtr A A alloc' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpqPolyUnaryCapFail st resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpq_poly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A` preserving `ctx` ptrs,
capacity/domain, and zero realloc when `A.length ≤ alloc`. -/
def fmpqPolyNegSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpqPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     FmpqPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpqPolyUnaryCapPost st' resPtr aPtr A (qPolyNeg A) alloc' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpqPolyUnaryCapFail st' resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpq_poly_make_monic(ctx, res, a) -> {0, 1}`: aliasing-safe `res = qPolyMakeMonic A`
preserving `ctx` ptrs, capacity/domain, and zero realloc when `A.length ≤ alloc`. -/
def fmpqPolyMakeMonicSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpqPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     FmpqPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpqPolyUnaryCapPost st' resPtr aPtr A (qPolyMakeMonic A) alloc' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpqPolyUnaryCapFail st' resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-! ## 4. Binary Arithmetic & Euclidean Division Contracts (`add`, `sub`, `mul`, `divrem`, `rem`) -/

/-- Capacity-and-`ctx`-pointer-preserving `fmpq_poly_add(ctx, res, a, b) -> {0, 1}` (disjoint). -/
def fmpqPolyAddCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolyAtCap st' resPtr (qPolyAdd A B) alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_add` contract (`Spec/Poly.lean` + `Cap`). -/
def fmpqPolyAddFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpqPolyAddSpec.or fmpqPolyAddCapSpec

/-- Capacity-and-`ctx`-pointer-preserving `fmpq_poly_sub(ctx, res, a, b) -> {0, 1}` (disjoint). -/
def fmpqPolySubCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolyAtCap st' resPtr (qPolySub A B) alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_sub` contract (`Spec/Poly.lean` + `Cap`). -/
def fmpqPolySubFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpqPolySubSpec.or fmpqPolySubCapSpec

/-- Capacity-and-`ctx`-pointer-preserving `fmpq_poly_mul(ctx, res, a, b) -> {0, 1}` (disjoint). -/
def fmpqPolyMulCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      let need := if A = [] ∨ B = [] then 0 else A.length + B.length - 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolyAtCap st' resPtr (qPolyMul A B) alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr alloc') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_mul` contract (`Spec/Poly.lean` + `Cap`). -/
def fmpqPolyMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpqPolyMulSpec.or fmpqPolyMulCapSpec

/-- Optional-output, capacity-and-`ctx`-pointer-preserving `fmpq_poly_divrem(ctx, q, r, a, b)`. -/
def fmpqPolyDivremCapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocQ allocR allocA allocB : Nat) (dQ dR dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpqPolyOptSlotCap qPtr allocQ dQ ⋆
       FmpqPolyOptSlotCap rPtr allocR dR ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      let needQ := if A.length < B.length then 0 else A.length - B.length + 1
      let needR := if A.length < B.length then A.length else B.length - 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocQ' allocR' : Nat)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => optDom qPtr dQ k ∨ optDom rPtr dR k)
                         (fun k => optDom qPtr dQ' k ∨ optDom rPtr dR' k) →
        ((qPtr = 0#64 ∨ needQ ≤ allocQ) → (rPtr = 0#64 ∨ needR ≤ allocR) →
          ar' = ar ∧ dQ' = dQ ∧ dR' = dR ∧ allocQ' = allocQ ∧ allocR' = allocR) →
        (rc = 1#64 →
          ∀ Qp Rp : FmpqPoly, qPolyDivremSpec Qp Rp A B →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpqPolyOptAtCap st' qPtr Qp allocQ' dQ' ⋆
             FmpqPolyOptAtCap st' rPtr Rp allocR' dR' ⋆
             WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpqPolyOptSlotCap qPtr allocQ' dQ' ⋆
           FmpqPolyOptSlotCap rPtr allocR' dR' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_divrem` contract (`Spec/Poly.lean` + `Cap`/optional-output). -/
def fmpqPolyDivremFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fmpqPolyDivremSpec.or fmpqPolyDivremCapSpec

/-- Capacity-and-`ctx`-pointer-preserving `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}`. -/
def fmpqPolyRemCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocR allocA allocB : Nat) (dR dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ rPtr ≠ 0#64 ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap rPtr allocR) dR ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      let needR := if A.length < B.length then A.length else B.length - 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocR' : Nat)
        (dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dR dR' →
        (needR ≤ allocR → ar' = ar ∧ dR' = dR ∧ allocR' = allocR) →
        (rc = 1#64 →
          ∀ Rp : FmpqPoly, (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp A B) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpqPolyAtCap st' rPtr Rp allocR') dR' ⋆
             WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap rPtr allocR') dR' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_rem` contract (`Spec/Poly.lean` + `Cap`). -/
def fmpqPolyRemFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpqPolyRemSpec.or fmpqPolyRemCapSpec

/-! ## 5. Scratch Helper, Scaling, GCD, XGCD, & Modular Inverse Contracts -/

/-- `fmpq_poly_alloc_temp(arena, cap) -> ptr`: allocates a 32-byte zero-length `fmpq_poly_t`
descriptor plus `cap` coefficient words (`1 ≤ cap < 2^60`) from `FlintArena`. -/
def fmpqPolyAllocTempSpec : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ 1 ≤ cap.toNat ∧ cap.toNat < 2 ^ 60 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (32 + 8 * cap.toNat) ∧
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpqPolySlotCap ret cap.toNat) (inRange ret (32 + 8 * cap.toNat)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- `fmpq_poly_scale_frac(pool, p, num, den) -> {0, 1}`: in-place rational scaling `p *= num/den`
preserving exact capacity `alloc` and byte domain `dP`. -/
def fmpqPolyScaleFracSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, pPtr, numH, denH, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpqPoly) (zn zd : Int) (alloc : Nat) (dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st numH zn ∧ BigInt.Denotes st denH zd ∧
      (BiPool.At poolPtr st ⋆ WithDom (FmpqPolyAtCap st pPtr P alloc) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → zd ≠ 0 →
          (BiPool.At poolPtr st' ⋆
           WithDom (FmpqPolyAtCap st' pPtr (qPolyScale ((zn : Rat) / (zd : Rat)) P) alloc) dP ⋆
           R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ WithDom (FmpqPolySlotCap pPtr alloc) dP ⋆ R) m' →
            Q (0#64, ()) m')

/-- Optional-output, capacity-and-`ctx`-pointer-preserving `fmpq_poly_xgcd(ctx, g, s, t, a, b)`. -/
def fmpqPolyXgcdCapSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, sPtr, tPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocG allocS allocT allocA allocB : Nat) (dG dS dT dA dB : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpqPolyOptSlotCap gPtr allocG dG ⋆
       FmpqPolyOptSlotCap sPtr allocS dS ⋆
       FmpqPolyOptSlotCap tPtr allocT dT ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      let needG := if A = [] then B.length else if B = [] then A.length else min A.length B.length
      let needS := if A = [] then 0 else if B = [] then 1 else B.length + 1
      let needT := if B = [] then 0 else if A = [] then 1 else A.length + 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocG' allocS' allocT' : Nat)
        (dG' dS' dT' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => optDom gPtr dG k ∨ optDom sPtr dS k ∨ optDom tPtr dT k)
                         (fun k => optDom gPtr dG' k ∨ optDom sPtr dS' k ∨ optDom tPtr dT' k) →
        ((gPtr = 0#64 ∨ needG ≤ allocG) → (sPtr = 0#64 ∨ needS ≤ allocS) →
         (tPtr = 0#64 ∨ needT ≤ allocT) →
          ar' = ar ∧ dG' = dG ∧ dS' = dS ∧ dT' = dT ∧
          allocG' = allocG ∧ allocS' = allocS ∧ allocT' = allocT) →
        (rc = 1#64 →
          ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpqPolyOptAtCap st' gPtr G allocG' dG' ⋆
             FmpqPolyOptAtCap st' sPtr S allocS' dS' ⋆
             FmpqPolyOptAtCap st' tPtr T allocT' dT' ⋆
             WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpqPolyOptSlotCap gPtr allocG' dG' ⋆
           FmpqPolyOptSlotCap sPtr allocS' dS' ⋆
           FmpqPolyOptSlotCap tPtr allocT' dT' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_poly_xgcd` contract (`Spec/Poly.lean` + `Cap`/optional-output). -/
def fmpqPolyXgcdFullSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fmpqPolyXgcdSpec.or fmpqPolyXgcdCapSpec

/-- Non-null `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}` (`resPtr ≠ 0#64`). -/
def fmpqPolyInvmodCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q X =>
    resPtr ≠ 0#64 ∧ fmpqPolyInvmodSpec (ctxPtr, resPtr, aPtr, bPtr, ()) m Q X

/-! ## 6. Exact `22`-Row `flintFmpqPolyFullSpecs` Table & Capability Accessors -/

/-- Full `22`-row `SpecEntry` table matching `flintFmpqPoly_fns` declaration order verbatim. -/
def flintFmpqPolyFullSpecs : List SpecEntry :=
  [ ⟨"fmpq_poly_arena_alloc", [i64, i64], [i64], fmpqPolyArenaAllocSpec, false⟩
  , ⟨"fmpq_poly_fit_length", [i64, i64, i64], [i64], fmpqPolyFitLengthSpec, false⟩
  , ⟨"fmpq_poly_pow_bi", [i64, i64, i64], [i64], fmpqPolyPowBiSpec, false⟩
  , ⟨"fmpq_poly_normalise", [i64], [], fmpqPolyNormaliseSpec, false⟩
  , ⟨"fmpq_poly_canonicalise", [i64, i64], [i64], fmpqPolyCanonicaliseFullSpec, false⟩
  , ⟨"fmpq_poly_zero", [i64], [], fmpqPolyZeroSpec, false⟩
  , ⟨"fmpq_poly_one", [i64, i64], [i64], fmpqPolyOneSpec, false⟩
  , ⟨"fmpq_poly_is_zero", [i64], [i64], fmpqPolyIsZeroSpec, false⟩
  , ⟨"fmpq_poly_equal", [i64, i64, i64], [i64], fmpqPolyEqualSpec, false⟩
  , ⟨"fmpq_poly_set", [i64, i64, i64], [i64], fmpqPolySetSpec, false⟩
  , ⟨"fmpq_poly_neg", [i64, i64, i64], [i64], fmpqPolyNegSpec, false⟩
  , ⟨"fmpq_poly_make_monic", [i64, i64, i64], [i64], fmpqPolyMakeMonicSpec, false⟩
  , ⟨"fmpq_poly_add", [i64, i64, i64, i64], [i64], fmpqPolyAddFullSpec, false⟩
  , ⟨"fmpq_poly_sub", [i64, i64, i64, i64], [i64], fmpqPolySubFullSpec, false⟩
  , ⟨"fmpq_poly_mul", [i64, i64, i64, i64], [i64], fmpqPolyMulFullSpec, false⟩
  , ⟨"fmpq_poly_divrem", [i64, i64, i64, i64, i64], [i64], fmpqPolyDivremCapSpec, false⟩
  , ⟨"fmpq_poly_rem", [i64, i64, i64, i64], [i64], fmpqPolyRemCapSpec, false⟩
  , ⟨"fmpq_poly_alloc_temp", [i64, i64], [i64], fmpqPolyAllocTempSpec, false⟩
  , ⟨"fmpq_poly_gcd", [i64, i64, i64, i64], [i64], fmpqPolyGcdSpec, false⟩
  , ⟨"fmpq_poly_scale_frac", [i64, i64, i64, i64], [i64], fmpqPolyScaleFracSpec, false⟩
  , ⟨"fmpq_poly_xgcd", [i64, i64, i64, i64, i64, i64], [i64], fmpqPolyXgcdCapSpec, false⟩
  , ⟨"fmpq_poly_invmod", [i64, i64, i64, i64], [i64], fmpqPolyInvmodCapSpec, false⟩
  ]

/-- Closed `66`-row environment combining `bigNumOomSpecs` (`44`) and `flintFmpqPolyFullSpecs`
(`22`), aligned 1-to-1 with `flintFmpqPolyMod.fns`. -/
abbrev flintFmpqPolyFullEnv : Env := Env.ofTable (bigNumOomSpecs ++ flintFmpqPolyFullSpecs)

end

public section

theorem flintFmpqPolyFullSpecs_nodup : (flintFmpqPolyFullSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

private theorem has_of_mem_fmpqPoly {Γ : Env} {nm : String} {as rs : List Ty} {S : Spec as rs}
    (h : Γ.Sat flintFmpqPolyFullSpecs) (hmem : ⟨nm, as, rs, S, false⟩ ∈ flintFmpqPolyFullSpecs) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false h hmem rfl

theorem has_fmpq_poly_canonicalise {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_canonicalise", [i64, i64], [i64], fmpqPolyCanonicaliseFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_left

theorem has_fmpq_poly_add {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_add" fmpqPolyAddSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_add", [i64, i64, i64, i64], [i64], fmpqPolyAddFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_left

theorem has_fmpq_poly_sub {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_sub" fmpqPolySubSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_sub", [i64, i64, i64, i64], [i64], fmpqPolySubFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_left

theorem has_fmpq_poly_mul {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_mul" fmpqPolyMulSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_mul", [i64, i64, i64, i64], [i64], fmpqPolyMulFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_left

theorem has_fmpq_poly_gcd {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_gcd" fmpqPolyGcdSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_invmod_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_invmod" fmpqPolyInvmodCapSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_arena_alloc {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_fit_length {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_pow_bi {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_pow_bi" fmpqPolyPowBiSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_normalise {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_canonicalise_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_canonicalise", [i64, i64], [i64], fmpqPolyCanonicaliseFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_right

theorem has_fmpq_poly_zero {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_one {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_one" fmpqPolyOneSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_set {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_set" fmpqPolySetSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_neg {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_make_monic {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_add_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_add" fmpqPolyAddCapSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_add", [i64, i64, i64, i64], [i64], fmpqPolyAddFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_right

theorem has_fmpq_poly_sub_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_sub", [i64, i64, i64, i64], [i64], fmpqPolySubFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_right

theorem has_fmpq_poly_mul_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec :=
  (has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs] :
    ⟨"fmpq_poly_mul", [i64, i64, i64, i64], [i64], fmpqPolyMulFullSpec, false⟩ ∈
      flintFmpqPolyFullSpecs)).of_le Spec.le_or_right

theorem has_fmpq_poly_divrem_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_rem_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_alloc_temp {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_scale_frac {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

theorem has_fmpq_poly_xgcd_cap {Γ : Env} (h : Γ.Sat flintFmpqPolyFullSpecs) :
    Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdCapSpec :=
  has_of_mem_fmpqPoly h (by simp [flintFmpqPolyFullSpecs])

end

end LeanQbe.T.Examples.Flint.Spec
