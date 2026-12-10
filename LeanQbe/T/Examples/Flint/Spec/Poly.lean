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

/-!
# FrameCalc Heap Predicates & WP Specs for FLINT Poly/Mat/Mpoly (`Flint/Spec/Poly.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic heap predicates and function contracts
matching `flint_poly_types.h` byte-for-byte:
* Allocator & context predicates: `ArenaState`, `FlintArenaAt` (`24` B + free tail `region`),
  `FlintPolyCtxAt` (`16` B + `BiPool.At` + `FlintArenaAt`)
* Data-structure predicates: `FmpzPolyRawAt` / `FmpzPolyAt` (`24` B), `FmpqPolyRawAt` /
  `FmpqPolyAt` (`32` B), `FmpqMatAt` (`24` B), `FmpzMpolyAt` (`40` B), `FmpzMpolyQAt` (`80` B)
* Contracts & `SpecEntry` tables (`fmpzPolySpecs`, `fmpqPolySpecs`, `fmpqMatSpecs`,
  `fmpzMpolySpecs`, `flintPolySpecs`) for the core exported operations across all 4 C0 modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Bump Arena & Packed Context Heap Predicates (`FlintArena`, `FlintPolyCtx`) -/

/-- Logical snapshot of a caller-supplied bump `FlintArena { buf, top, cap }`. -/
structure ArenaState where
  bufPtr : BitVec 64
  top : Nat
  cap : Nat
  deriving DecidableEq

/-- Structural well-formedness of an `ArenaState` (`8`-byte aligned `top ≤ cap`). -/
def ArenaState.Wf (ar : ArenaState) : Prop :=
  ar.top ≤ ar.cap ∧ ar.cap < 2 ^ 58 ∧ ar.top % 8 = 0

/-- Monotonic arena bump relation: preserves base pointer and capacity, advances `top`. -/
def ArenaState.Extends (ar ar' : ArenaState) : Prop :=
  ar'.bufPtr = ar.bufPtr ∧ ar'.cap = ar.cap ∧ ar.top ≤ ar'.top

/-- 24-byte `FlintArena { buf@0, top@8, cap@16 }` header plus its unallocated tail `[top, cap)`. -/
def FlintArenaAt (p : BitVec 64) (ar : ArenaState) : Mem 64 → Prop :=
  cell64 p ar.bufPtr ⋆
  cell64 (p + 8#64) (BitVec.ofNat 64 ar.top) ⋆
  cell64 (p + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
  region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top)

/-- 16-byte `FlintPolyCtx { pool@0, arena@8 }` header plus owned `BiPool` and `FlintArena`. -/
def FlintPolyCtxAt (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState) : Mem 64 → Prop :=
  fun m => ∃ poolPtr arenaPtr : BitVec 64,
    (cell64 ctxPtr poolPtr ⋆
     cell64 (ctxPtr + 8#64) arenaPtr ⋆
     BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar) m

/-! ## 2. Handle-List & Rational-Array Helpers -/

/-- Pointwise `BigInt.Denotes` relating a `BitVec 64` handle list to `List Int`. -/
def BigIntListDenotes (st : PoolState) : List (BitVec 64) → List Int → Prop
  | [], [] => True
  | h :: hs, z :: zs => BigInt.Denotes st h z ∧ BigIntListDenotes st hs zs
  | _, _ => False

/-- Contiguous array of canonical `BigRat` structs (`16` B stride) denoting `List Rat`. -/
def BigRatArrayAt (st : PoolState) (p : BitVec 64) : List Rat → Mem 64 → Prop
  | [] => emp
  | q :: qs => BigRat.AtRat st p q ⋆ BigRatArrayAt st (p + 16#64) qs

/-- Contiguous array of `n` writable `16`-byte `BigRat` output slots. -/
def BigRatSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => BigRat.Slot p ⋆ BigRatSlotsAt (p + 16#64) n

/-! ## 3. Polynomial, Matrix, & Multivariate Heap Predicates (`flint_poly_types.h`) -/

/-- Unnormalized 24-byte `fmpz_poly_t { coeffs@0, length@8, alloc@16 }` owning its `alloc`-word
backing array where the prefix `length` handles denote `cs : FmpzPoly`. -/
def FmpzPolyRawAt (st : PoolState) (p : BitVec 64) (cs : FmpzPoly) : Mem 64 → Prop :=
  fun m => ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
    hs.length = cs.length ∧
    hs.length + tail.length < 2 ^ 58 ∧
    BigIntListDenotes st hs cs ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
     array64 cPtr (hs ++ tail)) m

/-- Canonical normalized 24-byte `fmpz_poly_t` at `p` denoting `P : FmpzPoly`. -/
def FmpzPolyAt (st : PoolState) (p : BitVec 64) (P : FmpzPoly) : Mem 64 → Prop :=
  fun m => zPolyIsNormal P ∧ FmpzPolyRawAt st p P m

/-- Empty 24-byte `fmpz_poly_t` descriptor (`length = 0`, `alloc = 0`; owns no backing buffer,
so bump-allocating from `FlintArena` conserves every heap byte). -/
def FmpzPolyEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ cPtr : BitVec 64,
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) m

/-- Writable 24-byte `fmpz_poly_t` descriptor (either `{ cPtr, 0, 0 }` or owning `alloc` words). -/
def FmpzPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr len : BitVec 64) (ws : List (BitVec 64)),
    ws.length < 2 ^ 58 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) len ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆
     array64 cPtr ws) m

/-- Uncanonicalized 32-byte `fmpq_poly_t { coeffs@0, den@8, length@16, alloc@24 }`, `den ≠ 0`. -/
def FmpqPolyRawAt (st : PoolState) (p : BitVec 64) (cs : FmpzPoly) (den : Int) :
    Mem 64 → Prop :=
  fun m => ∃ (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
    den ≠ 0 ∧
    hs.length = cs.length ∧
    hs.length + tail.length < 2 ^ 58 ∧
    BigIntListDenotes st hs cs ∧
    BigInt.Denotes st hd den ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) hd ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
     array64 cPtr (hs ++ tail)) m

/-- Canonical 32-byte `fmpq_poly_t` at `p` denoting `P : FmpqPoly` (`den > 0`,
`gcd(content(cs), den) = 1`, `cs = [] → den = 1`, `P = qPolyOfZPoly cs den`). -/
def FmpqPolyAt (st : PoolState) (p : BitVec 64) (P : FmpqPoly) : Mem 64 → Prop :=
  fun m => ∃ (cs : FmpzPoly) (den : Nat),
    0 < den ∧
    zPolyIsNormal cs ∧
    (cs = [] → den = 1) ∧
    (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧
    P = qPolyOfZPoly cs den ∧
    FmpqPolyRawAt st p cs (den : Int) m

/-- Empty 32-byte `fmpq_poly_t` descriptor (`length = 0`, `alloc = 0`; owns no backing buffer). -/
def FmpqPolyEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr hd : BitVec 64),
    (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64) m

/-- Writable 32-byte `fmpq_poly_t` output descriptor. -/
def FmpqPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr hd len : BitVec 64) (ws : List (BitVec 64)),
    ws.length < 2 ^ 58 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) hd ⋆
     cell64 (p + 16#64) len ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆
     array64 cPtr ws) m

/-- 24-byte `fmpq_mat_t { entries@0, r@8, c@16 }` at `p` denoting well-formed `M : FmpqMat`. -/
def FmpqMatAt (st : PoolState) (p : BitVec 64) (M : FmpqMat) : Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    M.Wf ∧
    M.rows * M.cols < 2 ^ 56 ∧
    (cell64 p ePtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆
     BigRatArrayAt st ePtr M.entries) m

/-- Writable 24-byte `fmpq_mat_t` descriptor with dimensions `(r, c)` and `r * c` `BigRat` slots. -/
def FmpqMatSlot (p : BitVec 64) (r c : Nat) : Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    r * c < 2 ^ 56 ∧
    (cell64 p ePtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆
     BigRatSlotsAt ePtr (r * c)) m

/-- Flatten sparse term exponent vectors into packed `u32` words. -/
def mpolyEncodeExps (terms : List MpolyTerm) : List (BitVec 32) :=
  terms.flatMap fun t => t.exp.map (BitVec.ofNat 32)

/-- Every exponent entry fits in unsigned 32-bit `u32`. -/
def mpolyExpsU32 (terms : List MpolyTerm) : Prop :=
  ∀ t ∈ terms, ∀ e ∈ t.exp, e < 2 ^ 32

/-- Canonical 40-byte `fmpz_mpoly_t { coeffs@0, exps@8, length@16, alloc@24, nvars@32 }` at `p`
denoting `P : FmpzMpoly`. -/
def FmpzMpolyAt (st : PoolState) (p : BitVec 64) (P : FmpzMpoly) : Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr : BitVec 64) (hs cTail : List (BitVec 64)) (eTail : List (BitVec 32)),
    mpolyIsCanonical P ∧
    mpolyExpsU32 P.terms ∧
    hs.length = P.terms.length ∧
    let alloc := hs.length + cTail.length
    alloc < 2 ^ 56 ∧
    eTail.length = cTail.length * P.nvars ∧
    BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
     array64 cPtr (hs ++ cTail) ⋆
     array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) m

/-- Empty 40-byte `fmpz_mpoly_t` descriptor (`length = 0`, `alloc = 0`; owns no backing buffer). -/
def FmpzMpolyEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr nv : BitVec 64),
    (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv) m

/-- Writable 40-byte `fmpz_mpoly_t` output descriptor. -/
def FmpzMpolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr len nv : BitVec 64) (ws : List (BitVec 64)) (es : List (BitVec 32)),
    ws.length < 2 ^ 56 ∧
    es.length = ws.length * nv.toNat ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) len ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆
     cell64 (p + 32#64) nv ⋆
     array64 cPtr ws ⋆
     array (t := i32) ePtr es) m

/-- Contiguous array of canonical `40`-byte `fmpz_mpoly_t` structs at `p`. -/
def FmpzMpolyArrayAt (st : PoolState) (p : BitVec 64) : List FmpzMpoly → Mem 64 → Prop
  | [] => emp
  | g :: gs => FmpzMpolyAt st p g ⋆ FmpzMpolyArrayAt st (p + 40#64) gs

/-- Contiguous array of `n` empty `40`-byte `fmpz_mpoly_t` descriptors at `p`. -/
def FmpzMpolyEmptySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FmpzMpolyEmptySlot p ⋆ FmpzMpolyEmptySlotsAt (p + 40#64) n

/-- Contiguous array of `n` writable `40`-byte `fmpz_mpoly_t` output slots at `p`. -/
def FmpzMpolySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FmpzMpolySlot p ⋆ FmpzMpolySlotsAt (p + 40#64) n

/-- Optional empty `fmpz_mpoly_t` array (`emp` when `p = 0#64`). -/
def optFmpzMpolyEmptySlotsAt (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else FmpzMpolyEmptySlotsAt p n

/-- Optional `fmpz_mpoly_t` array (`emp` when `p = 0#64`). -/
def optFmpzMpolySlotsAt (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else FmpzMpolySlotsAt p n

/-- Optional `fmpz_mpoly_t` output array (`emp` when `p = 0#64`). -/
def optFmpzMpolyArrayAt (st : PoolState) (p : BitVec 64) (qs : List FmpzMpoly) : Mem 64 → Prop :=
  if p = 0#64 then emp else FmpzMpolyArrayAt st p qs

/-- Uncanonicalized 80-byte `fmpz_mpoly_q_t { num@0, den@40 }` with nonzero `den` and matching
`nvars`. -/
def FmpzMpolyQRawAt (st : PoolState) (p : BitVec 64) (Q : FmpzMpolyQ) : Mem 64 → Prop :=
  fun m =>
    Q.num.nvars = Q.den.nvars ∧ Q.den.terms ≠ [] ∧
    (FmpzMpolyAt st p Q.num ⋆ FmpzMpolyAt st (p + 40#64) Q.den) m

/-- Canonical 80-byte `fmpz_mpoly_q_t { num@0, den@40 }` at `p` denoting `Q : FmpzMpolyQ`. -/
def FmpzMpolyQAt (st : PoolState) (p : BitVec 64) (Q : FmpzMpolyQ) : Mem 64 → Prop :=
  fun m =>
    mpolyQIsCanonical Q ∧ (FmpzMpolyAt st p Q.num ⋆ FmpzMpolyAt st (p + 40#64) Q.den) m

/-- Empty 80-byte `fmpz_mpoly_q_t` descriptor (`alloc = 0` on both `num` and `den`). -/
def FmpzMpolyQEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  FmpzMpolyEmptySlot p ⋆ FmpzMpolyEmptySlot (p + 40#64)

/-- Writable 80-byte `fmpz_mpoly_q_t` output descriptor. -/
def FmpzMpolyQSlot (p : BitVec 64) : Mem 64 → Prop :=
  FmpzMpolySlot p ⋆ FmpzMpolySlot (p + 40#64)

/-! ## 4. `fmpz_poly` Contracts (`Flint/Src/FmpzPoly.lean`) -/

/-- `fmpz_poly_normalise(p)`: strips trailing `BI_ZERO` handles in place. -/
def fmpzPolyNormaliseSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧
    (FmpzPolyRawAt st pPtr cs ⋆ R) m ∧
    ∀ m', (FmpzPolyAt st pPtr (zPolyNormalise cs) ⋆ R) m' → Q () m'

/-- `fmpz_poly_zero(p)`: sets `p->length = 0`. -/
def fmpzPolyZeroSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧
    (FmpzPolySlot pPtr ⋆ R) m ∧
    ∀ m', (FmpzPolyAt st pPtr zPolyZero ⋆ R) m' → Q () m'

/-- `fmpz_poly_is_zero(p) -> 1` iff `P = []`. -/
def fmpzPolyIsZeroSpec : Spec [i64] [i64] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧
    (FmpzPolyAt st pPtr P ⋆ R) m ∧
    Q (if P = [] then 1#64 else 0#64, ()) m

/-- `fmpz_poly_equal(pool, a, b) -> 1` iff `A = B`. -/
def fmpzPolyEqualSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m

/-- `fmpz_poly_neg(ctx, res, a) -> {0, 1}`: sets `res = -A` when `rc = 1`. -/
def fmpzPolyNegSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆ FmpzPolyAt st aPtr A ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolyNeg A) ⋆
         FmpzPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
         FmpzPolyAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_add(ctx, res, a, b) -> {0, 1}`: sets `res = A + B` when `rc = 1`. -/
def fmpzPolyAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolyAdd A B) ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_sub(ctx, res, a, b) -> {0, 1}`: sets `res = A - B` when `rc = 1`. -/
def fmpzPolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolySub A B) ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_mul(ctx, res, a, b) -> {0, 1}`: sets `res = A * B` when `rc = 1`. -/
def fmpzPolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolyMul A B) ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_content(pool, p) -> h`: `BI_OOM` or handle denoting `(zPolyContent P : Int)`. -/
def fmpzPolyContentSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ FmpzPolyAt st pPtr P ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyContent P : Int)) →
      (BiPool.At poolPtr st' ⋆ FmpzPolyAt st' pPtr P ⋆ R) m' →
      Q (res, ()) m'

/-- `fmpz_poly_primitive_part(ctx, res, p) -> {0, 1}`: sets `res = zPolyPrimitivePart P`. -/
def fmpzPolyPrimitivePartSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆ FmpzPolyAt st pPtr P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolyPrimitivePart P) ⋆
           FmpzPolyAt st' pPtr P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' pPtr P ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_derivative(ctx, res, p) -> {0, 1}`: sets `res = zPolyDeriv P`. -/
def fmpzPolyDerivativeSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆ FmpzPolyAt st pPtr P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr (zPolyDeriv P) ⋆
           FmpzPolyAt st' pPtr P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' pPtr P ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_pseudo_rem(ctx, r, a, b) -> {0, 1}`: Cohen exact pseudo-remainder over `Z[x]`. -/
def fmpzPolyPseudoRemSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot rPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ P : FmpzPoly, zPolyPseudoRemSpec P A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' rPtr P ⋆
             FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot rPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_gcd(ctx, res, a, b) -> {0, 1}`: exact primitive-PRS GCD over `Z[x]`. -/
def fmpzPolyGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ G : FmpzPoly, zPolyIsGcd G A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr G ⋆
             FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_divexact(ctx, q, a, b) -> {0, 1}`: exact quotient `q * B = A` over `Z[x]`. -/
def fmpzPolyDivexactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot qPtr ⋆
       FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Qp : FmpzPoly, B ≠ [] → zPolyMul Qp B = A →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' qPtr Qp ⋆
             FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot qPtr ⋆
           FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_cyclotomic(ctx, res, n) -> {0, 1}`: exact `n`-th cyclotomic polynomial `Φ_n(x)`. -/
def fmpzPolyCyclotomicSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, n, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Phi : FmpzPoly, IsCyclotomic n.toNat Phi →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr Phi ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_evaluate_fmpq(pool, res, p, x) -> {0, 1}`: Horner evaluation `evalZPoly P x`. -/
def fmpzPolyEvaluateFmpqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzPoly) (x : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot resPtr ⋆
       FmpzPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' resPtr (evalZPoly P x) ⋆
           FmpzPolyAt st' pPtr P ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot resPtr ⋆
           FmpzPolyAt st' pPtr P ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_resultant(ctx, a, b) -> h`: `BI_OOM` or handle denoting `zPolyResultant A B`. -/
def fmpzPolyResultantSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (res = biOom ∨ BigInt.Denotes st' res (zPolyResultant A B)) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R) m' →
        Q (res, ()) m'

/-! ## 5. `fmpq_poly` Contracts (`Flint/Src/FmpqPoly.lean`) -/

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}`: canonicalizes `(cs, den)` to `FmpqPolyAt`. -/
def fmpqPolyCanonicaliseSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (den : Int) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ FmpqPolyRawAt st pPtr cs den ⋆ R) m ∧
    let P : FmpqPoly := qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ FmpqPolyAt st' pPtr P ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ FmpqPolySlot pPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_add(ctx, res, a, b) -> {0, 1}`: exact canonical sum `A + B` in `Q[x]`. -/
def fmpqPolyAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr (qPolyAdd A B) ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_sub(ctx, res, a, b) -> {0, 1}`: exact canonical difference `A - B` in `Q[x]`. -/
def fmpqPolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr (qPolySub A B) ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_mul(ctx, res, a, b) -> {0, 1}`: exact canonical product `A * B` in `Q[x]`. -/
def fmpqPolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr (qPolyMul A B) ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_divrem(ctx, q, r, a, b) -> {0, 1}`: exact Euclidean division `A = Qp * B + Rp`. -/
def fmpqPolyDivremSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot qPtr ⋆ FmpqPolyEmptySlot rPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Qp Rp : FmpqPoly, qPolyDivremSpec Qp Rp A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' qPtr Qp ⋆ FmpqPolyAt st' rPtr Rp ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot qPtr ⋆ FmpqPolySlot rPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}`: exact remainder `A mod B` over `Q[x]`. -/
def fmpqPolyRemSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot rPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Rp : FmpqPoly, (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp A B) →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' rPtr Rp ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot rPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_gcd(ctx, g, a, b) -> {0, 1}`: exact monic GCD over `Q[x]`. -/
def fmpqPolyGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot gPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ G : FmpqPoly, qPolyIsGcd G A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' gPtr G ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot gPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_xgcd(ctx, g, s, t, a, b) -> {0, 1}`: exact Bezout triple `S * A + T * B = G`. -/
def fmpqPolyXgcdSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, sPtr, tPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot gPtr ⋆ FmpqPolyEmptySlot sPtr ⋆
       FmpqPolyEmptySlot tPtr ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' gPtr G ⋆
             FmpqPolyAt st' sPtr S ⋆ FmpqPolyAt st' tPtr T ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot gPtr ⋆
           FmpqPolySlot sPtr ⋆ FmpqPolySlot tPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}`: modular inverse `A^{-1} mod B` in `Q[x]/(B)`. -/
def fmpqPolyInvmodSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Inv : FmpqPoly, qPolyInvmodSpec Inv A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr Inv ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-! ## 6. `fmpq_mat` Contracts (`Flint/Src/FmpqMat.lean`) -/

/-- `fmpq_mat_hilbert(pool, mat) -> {0, 1}`: fills `H_{i,j} = 1 / (i + j + 1)`. -/
def fmpqMatHilbertSpec : Spec [i64, i64] [i64] := fun (poolPtr, matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (r c : Nat) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ FmpqMatSlot matPtr r c ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ FmpqMatAt st' matPtr (qMatHilbert r c) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ FmpqMatSlot matPtr r c ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_mat_mul(ctx, res, a, b) -> {0, 1}`: exact rational matrix product `A * B`. -/
def fmpqMatMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqMat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.cols = B.rows ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqMatSlot resPtr A.rows B.cols ⋆
       FmpqMatAt st aPtr A ⋆ FmpqMatAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqMatAt st' resPtr (qMatMul A B) ⋆
           FmpqMatAt st' aPtr A ⋆ FmpqMatAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqMatSlot resPtr A.rows B.cols ⋆
           FmpqMatAt st' aPtr A ⋆ FmpqMatAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_mat_trace(ctx, res, mat) -> {0, 1}`: exact trace `qMatTrace M`. -/
def fmpqMatTraceSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (M : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.rows = M.cols ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ BigRat.Slot resPtr ⋆ FmpqMatAt st matPtr M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ BigRat.AtRat st' resPtr (qMatTrace M) ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ BigRat.Slot resPtr ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_mat_det(ctx, det, mat) -> {0, 1}`: exact determinant `qMatDet M`. -/
def fmpqMatDetSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, detPtr, matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (M : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.rows = M.cols ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ BigRat.Slot detPtr ⋆ FmpqMatAt st matPtr M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ BigRat.AtRat st' detPtr (qMatDet M) ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ BigRat.Slot detPtr ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_mat_charpoly(ctx, cp, mat) -> {0, 1}`: exact characteristic polynomial `charpoly M`. -/
def fmpqMatCharpolySpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, cpPtr, matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (M : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.rows = M.cols ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyEmptySlot cpPtr ⋆ FmpqMatAt st matPtr M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' cpPtr (charpoly M) ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot cpPtr ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (0#64, ()) m')

/-! ## 7. `fmpz_mpoly` & `fmpz_mpoly_q` Contracts (`Flint/Src/FmpzMpoly.lean`) -/

/-- `mpoly_exp_cmp(a, b, nvars) -> ordToBv64 (mpolyExpCmp ea eb)`. -/
def mpolyExpCmpSpec : Spec [i64, i64, i64] [i64] := fun (aPtr, bPtr, nvars, ()) m Q _ =>
  ∃ (ea eb : List (BitVec 32)) (R : Mem 64 → Prop),
    ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
    (array (t := i32) aPtr ea ⋆ array (t := i32) bPtr eb ⋆ R) m ∧
    Q (ordToBv64 (mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat)), ()) m

/-- `fmpz_mpoly_add(ctx, res, a, b) -> {0, 1}`: exact canonical sum `mpolyAdd A B`. -/
def fmpzMpolyAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyEmptySlot resPtr ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' resPtr (mpolyAdd A B) ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolySlot resPtr ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_sub(ctx, res, a, b) -> {0, 1}`: exact canonical difference `mpolySub A B`. -/
def fmpzMpolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyEmptySlot resPtr ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' resPtr (mpolySub A B) ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolySlot resPtr ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_mul(ctx, res, a, b) -> {0, 1}`: exact canonical product `mpolyMul A B`. -/
def fmpzMpolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyEmptySlot resPtr ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' resPtr (mpolyMul A B) ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolySlot resPtr ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_divrem_ideal_monic(ctx, q, r, f, gens, ngens) -> {0, 1}`: exact multivariate
reduction modulo monic generators `gens` (`q` may be `0#64` for remainder-only). -/
def fmpzMpolyDivremIdealMonicSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      Gs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g) ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ optFmpzMpolyEmptySlotsAt qPtr Gs.length ⋆
       FmpzMpolyEmptySlot rPtr ⋆ FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly), mpolyDivremIdealSpec Qs Rem F Gs →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ optFmpzMpolyArrayAt st' qPtr Qs ⋆
             FmpzMpolyAt st' rPtr Rem ⋆ FmpzMpolyAt st' fPtr F ⋆
             FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ optFmpzMpolySlotsAt qPtr Gs.length ⋆
           FmpzMpolySlot rPtr ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_canonicalise(ctx, x) -> {0, 1}`: canonicalizes `x` preserving fraction value. -/
def fmpzMpolyQCanonicaliseSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (X : FmpzMpolyQ) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQRawAt st xPtr X ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        ∀ X' : FmpzMpolyQ, mpolyQEquiv X' X →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' xPtr X' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot xPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_add(ctx, res, a, b) -> {0, 1}`: exact fraction sum `A + B`. -/
def fmpzMpolyQAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQEmptySlot resPtr ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' resPtr Out ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_sub(ctx, res, a, b) -> {0, 1}`: exact fraction difference `A - B`. -/
def fmpzMpolyQSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQEmptySlot resPtr ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' resPtr Out ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_mul(ctx, res, a, b) -> {0, 1}`: exact fraction product `A * B`. -/
def fmpzMpolyQMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQEmptySlot resPtr ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' resPtr Out ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_inv(ctx, res, a) -> {0, 1}`: exact fraction inverse `1 / A` for `A.num ≠ 0`. -/
def fmpzMpolyQInvSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQEmptySlot resPtr ⋆ FmpzMpolyQAt st aPtr A ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨A.den, A.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, A.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' resPtr Out ⋆
             FmpzMpolyQAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆
           FmpzMpolyQAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_div(ctx, res, a, b) -> {0, 1}`: fraction quotient `A / B` for `B.num ≠ 0`. -/
def fmpzMpolyQDivSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQEmptySlot resPtr ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, B.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQAt st' resPtr Out ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-! ## 8. Canonical `SpecEntry` Tables (`fmpzPoly`, `fmpqPoly`, `fmpqMat`, `fmpzMpoly`) -/

/-- `SpecEntry` table for key exported `fmpz_poly` functions (`17` rows). -/
def fmpzPolySpecs : List SpecEntry :=
  [ ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseSpec, false⟩
  , ⟨"fmpz_poly_zero", [i64], [], fmpzPolyZeroSpec, false⟩
  , ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩
  , ⟨"fmpz_poly_equal", [i64, i64, i64], [i64], fmpzPolyEqualSpec, false⟩
  , ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegSpec, false⟩
  , ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64], fmpzPolyAddSpec, false⟩
  , ⟨"fmpz_poly_sub", [i64, i64, i64, i64], [i64], fmpzPolySubSpec, false⟩
  , ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64], fmpzPolyMulSpec, false⟩
  , ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentSpec, false⟩
  , ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64], fmpzPolyPrimitivePartSpec, false⟩
  , ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64], fmpzPolyDerivativeSpec, false⟩
  , ⟨"fmpz_poly_pseudo_rem", [i64, i64, i64, i64], [i64], fmpzPolyPseudoRemSpec, false⟩
  , ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64], fmpzPolyGcdSpec, false⟩
  , ⟨"fmpz_poly_divexact", [i64, i64, i64, i64], [i64], fmpzPolyDivexactSpec, false⟩
  , ⟨"fmpz_poly_cyclotomic", [i64, i64, i64], [i64], fmpzPolyCyclotomicSpec, false⟩
  , ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64], fmpzPolyEvaluateFmpqSpec, false⟩
  , ⟨"fmpz_poly_resultant", [i64, i64, i64], [i64], fmpzPolyResultantSpec, false⟩
  ]

/-- `SpecEntry` table for key exported `fmpq_poly` functions (`9` rows). -/
def fmpqPolySpecs : List SpecEntry :=
  [ ⟨"fmpq_poly_canonicalise", [i64, i64], [i64], fmpqPolyCanonicaliseSpec, false⟩
  , ⟨"fmpq_poly_add", [i64, i64, i64, i64], [i64], fmpqPolyAddSpec, false⟩
  , ⟨"fmpq_poly_sub", [i64, i64, i64, i64], [i64], fmpqPolySubSpec, false⟩
  , ⟨"fmpq_poly_mul", [i64, i64, i64, i64], [i64], fmpqPolyMulSpec, false⟩
  , ⟨"fmpq_poly_divrem", [i64, i64, i64, i64, i64], [i64], fmpqPolyDivremSpec, false⟩
  , ⟨"fmpq_poly_rem", [i64, i64, i64, i64], [i64], fmpqPolyRemSpec, false⟩
  , ⟨"fmpq_poly_gcd", [i64, i64, i64, i64], [i64], fmpqPolyGcdSpec, false⟩
  , ⟨"fmpq_poly_xgcd", [i64, i64, i64, i64, i64, i64], [i64], fmpqPolyXgcdSpec, false⟩
  , ⟨"fmpq_poly_invmod", [i64, i64, i64, i64], [i64], fmpqPolyInvmodSpec, false⟩
  ]

/-- `SpecEntry` table for key exported `fmpq_mat` functions (`5` rows). -/
def fmpqMatSpecs : List SpecEntry :=
  [ ⟨"fmpq_mat_hilbert", [i64, i64], [i64], fmpqMatHilbertSpec, false⟩
  , ⟨"fmpq_mat_mul", [i64, i64, i64, i64], [i64], fmpqMatMulSpec, false⟩
  , ⟨"fmpq_mat_trace", [i64, i64, i64], [i64], fmpqMatTraceSpec, false⟩
  , ⟨"fmpq_mat_det", [i64, i64, i64], [i64], fmpqMatDetSpec, false⟩
  , ⟨"fmpq_mat_charpoly", [i64, i64, i64], [i64], fmpqMatCharpolySpec, false⟩
  ]

/-- `SpecEntry` table for key exported `fmpz_mpoly` & `fmpz_mpoly_q` functions (`11` rows). -/
def fmpzMpolySpecs : List SpecEntry :=
  [ ⟨"mpoly_exp_cmp", [i64, i64, i64], [i64], mpolyExpCmpSpec, false⟩
  , ⟨"fmpz_mpoly_add", [i64, i64, i64, i64], [i64], fmpzMpolyAddSpec, false⟩
  , ⟨"fmpz_mpoly_sub", [i64, i64, i64, i64], [i64], fmpzMpolySubSpec, false⟩
  , ⟨"fmpz_mpoly_mul", [i64, i64, i64, i64], [i64], fmpzMpolyMulSpec, false⟩
  , ⟨"fmpz_mpoly_divrem_ideal_monic", [i64, i64, i64, i64, i64, i64], [i64],
      fmpzMpolyDivremIdealMonicSpec, false⟩
  , ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64], fmpzMpolyQCanonicaliseSpec, false⟩
  , ⟨"fmpz_mpoly_q_add", [i64, i64, i64, i64], [i64], fmpzMpolyQAddSpec, false⟩
  , ⟨"fmpz_mpoly_q_sub", [i64, i64, i64, i64], [i64], fmpzMpolyQSubSpec, false⟩
  , ⟨"fmpz_mpoly_q_mul", [i64, i64, i64, i64], [i64], fmpzMpolyQMulSpec, false⟩
  , ⟨"fmpz_mpoly_q_inv", [i64, i64, i64], [i64], fmpzMpolyQInvSpec, false⟩
  , ⟨"fmpz_mpoly_q_div", [i64, i64, i64, i64], [i64], fmpzMpolyQDivSpec, false⟩
  ]

/-- Unified `42`-row specification table for FLINT `fmpz_poly`, `fmpq_poly`, `fmpq_mat`,
`fmpz_mpoly`, & `fmpz_mpoly_q`. -/
def flintPolySpecs : List SpecEntry :=
  fmpzPolySpecs ++ fmpqPolySpecs ++ fmpqMatSpecs ++ fmpzMpolySpecs

/-- Closed specification environment combining `bigNumSpecs` and `flintPolySpecs`. -/
abbrev flintPolyEnv : Env := Env.ofTable (bigNumSpecs ++ flintPolySpecs)

end

end LeanQbe.T.Examples.Flint.Spec
