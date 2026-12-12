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
* Exact-domain & bump-arena predicates: `inRange`, `MemDom`, `WithDom`, `ArenaState` (with
  `ArenaNonNull` + retired address set + `Conserves`), `FlintArenaAt`, `FlintPolyCtxAt`
* Data-structure predicates: `FmpzPoly{HdrSlot,BufAt,SlotCap,RawAtCap,AtCap,RawAt,At,Reads}`,
  aliasing-safe `FmpzPoly{Unary,Bin}*` bundles, `FmpqPoly*`, `FmpqMatAt`, `FmpzMpoly*`,
  `FmpzMpolyQ*`
* Contracts & `SpecEntry` tables (`fmpzPolySpecs`, `fmpqPolySpecs`, `fmpqMatSpecs`,
  `fmpzMpolySpecs`, `flintPolySpecs`) for all exported operations across the 4 C0 modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact-Domain Primitives, Bump Arena, & Packed Context (`FlintArena`, `FlintPolyCtx`) -/

/-- Half-open 64-bit byte range `[a, a + n)` (wrapping arithmetic, `n ≤ 2^64`). -/
def inRange (a : BitVec 64) (n : Nat) (k : BitVec 64) : Prop :=
  (k - a).toNat < n

/-- Arbitrary mapped memory whose exact domain is the address set `D`. -/
def MemDom (D : BitVec 64 → Prop) (m : Mem 64) : Prop :=
  ∀ k : BitVec 64, k ∈ m ↔ D k

/-- Attach an exact mapped-domain witness `D` to any spatial predicate `P` without changing `P`. -/
def WithDom (P : Mem 64 → Prop) (D : BitVec 64 → Prop) : Mem 64 → Prop :=
  fun m => P m ∧ MemDom D m

/-- Logical snapshot of a caller-supplied bump `FlintArena { buf, top, cap }` plus the exact
address set `retired` of abandoned/retired buffers owned by the arena. -/
structure ArenaState where
  bufPtr : BitVec 64
  top : Nat
  cap : Nat
  retired : BitVec 64 → Prop

/-- Fresh empty `ArenaState` at `buf` with capacity `cap` and no retired memory. -/
def ArenaState.empty (buf : BitVec 64) (cap : Nat) : ArenaState :=
  ⟨buf, 0, cap, fun _ => False⟩

/-- Advance arena bump pointer by `n` bytes without changing retired memory. -/
def ArenaState.bump (ar : ArenaState) (n : Nat) : ArenaState :=
  { ar with top := ar.top + n }

/-- Absorb an additional retired address set `D` into `ar`. -/
def ArenaState.retire (ar : ArenaState) (D : BitVec 64 → Prop) : ArenaState :=
  { ar with retired := fun k => ar.retired k ∨ D k }

/-- Clear `retired` (used when framing off outer retired memory on mark/release entry). -/
def ArenaState.clearRetired (ar : ArenaState) : ArenaState :=
  { ar with retired := fun _ => False }

/-- Structural well-formedness of an `ArenaState`: `8`-byte aligned `top ≤ cap < 2^58` plus
`ArenaNonNull` (`0 < bufPtr`, no 64-bit wraparound so bump pointers are guaranteed `≠ 0#64`). -/
def ArenaState.Wf (ar : ArenaState) : Prop :=
  ar.top ≤ ar.cap ∧ ar.cap < 2 ^ 58 ∧ ar.top % 8 = 0 ∧
  0 < ar.bufPtr.toNat ∧ ar.bufPtr.toNat + ar.cap < 2 ^ 64

/-- Monotonic arena extension: preserves base pointer and capacity, advances `top`, and grows
`retired` monotonically (`MonoState ArenaState`). -/
def ArenaState.Extends (ar ar' : ArenaState) : Prop :=
  ar'.bufPtr = ar.bufPtr ∧ ar'.cap = ar.cap ∧ ar.top ≤ ar'.top ∧
  (∀ k : BitVec 64, ar.retired k → ar'.retired k)

/-- Address set of bytes newly carved from the free tail between `ar.top` and `ar'.top`. -/
def ArenaState.Delta (ar ar' : ArenaState) (k : BitVec 64) : Prop :=
  inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar'.top - ar.top) k

/-- Exact byte-domain conservation across an arena operation mutating an output slot whose
mapped address set changes from `dOld` to `dNew`. Composes transitively and across mark/release
frames of arbitrary nesting depth. -/
def ArenaState.Conserves (ar ar' : ArenaState) (dOld dNew : BitVec 64 → Prop) : Prop :=
  ∀ k : BitVec 64, (dNew k ∨ ar'.retired k) ↔ (dOld k ∨ ar.retired k ∨ ar.Delta ar' k)

/-- 24-byte `FlintArena { buf@0, top@8, cap@16 }` header plus its unallocated tail `[top, cap)`
and retired/abandoned address set `MemDom ar.retired`. -/
def FlintArenaAt (p : BitVec 64) (ar : ArenaState) : Mem 64 → Prop :=
  cell64 p ar.bufPtr ⋆
  cell64 (p + 8#64) (BitVec.ofNat 64 ar.top) ⋆
  cell64 (p + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
  region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆
  MemDom ar.retired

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

/-- Raw uninitialized 24-byte `fmpz_poly_t` header (no backing array; input to `qqbar_init`). -/
def FmpzPolyHdrSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 w2 : BitVec 64,
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m

/-- Exact 24-byte `fmpz_poly_t` descriptor exposing `length = n`, backing words `ws`, and
soundness invariant `n ≤ ws.length` (required by `fmpz_poly_fit_length`'s copy loop). -/
def FmpzPolyBufAt (p : BitVec 64) (n : Nat) (ws : List (BitVec 64)) : Mem 64 → Prop :=
  fun m => ∃ cPtr : BitVec 64,
    n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆
     array64 cPtr ws) m

/-- Unnormalized 24-byte `fmpz_poly_t` at `p` denoting `cs` with exact backing capacity `alloc`. -/
def FmpzPolyRawAtCap (st : PoolState) (p : BitVec 64) (cs : FmpzPoly) (alloc : Nat) :
    Mem 64 → Prop :=
  fun m => ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
    hs.length = cs.length ∧
    hs.length + tail.length = alloc ∧
    alloc < 2 ^ 58 ∧
    BigIntListDenotes st hs cs ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
     array64 cPtr (hs ++ tail)) m

/-- Canonical normalized 24-byte `fmpz_poly_t` at `p` denoting `P` with exact capacity `alloc`. -/
def FmpzPolyAtCap (st : PoolState) (p : BitVec 64) (P : FmpzPoly) (alloc : Nat) : Mem 64 → Prop :=
  fun m => zPolyIsNormal P ∧ FmpzPolyRawAtCap st p P alloc m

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

/-- Empty 24-byte `fmpz_poly_t` descriptor (`length = 0`, `alloc = 0`; owns no backing buffer). -/
def FmpzPolyEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ cPtr : BitVec 64,
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) m

/-- Writable 24-byte `fmpz_poly_t` descriptor owning a backing array of exact capacity `alloc`
(with soundness invariant `length ≤ alloc`). -/
def FmpzPolySlotCap (p : BitVec 64) (alloc : Nat) : Mem 64 → Prop :=
  fun m => ∃ (n : Nat) (ws : List (BitVec 64)), ws.length = alloc ∧ FmpzPolyBufAt p n ws m

/-- Writable 24-byte `fmpz_poly_t` descriptor (either `{ cPtr, 0, 0 }` or owning `alloc` words
with `length ≤ alloc`). -/
def FmpzPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ alloc, FmpzPolySlotCap p alloc m

/-- Read-only non-owning snapshot of a normalized `fmpz_poly_t` at `p` in memory `m`. -/
def FmpzPolyReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (P : FmpzPoly) : Prop :=
  ∃ (cPtr : BitVec 64) (hs : List (BitVec 64)) (alloc : Nat),
    zPolyIsNormal P ∧ hs.length = P.length ∧ P.length ≤ alloc ∧ alloc < 2 ^ 58 ∧
    BigIntListDenotes st hs P ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 alloc) ∧
    ∀ (i : Nat) (hi : i < hs.length),
      loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some (hs[i]'hi)

/-- Read-only operand of a unary `fmpz_poly` op that does not alias `resPtr`. -/
def FmpzPolyUnaryRest (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly) : Mem 64 → Prop :=
  if resPtr = aPtr then emp else FmpzPolyAt st aPtr A

/-- Aliasing-safe unary `fmpz_poly` precondition bundle (`res = a` in-place or `res ≠ a`
disjoint), strictly `⋆`-separated from `FlintPolyCtxAt`. -/
def FmpzPolyUnaryPre (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then WithDom (FmpzPolyAtCap st resPtr A alloc) dRes
  else WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A

/-- Aliasing-safe unary `fmpz_poly` success postcondition bundle. -/
def FmpzPolyUnaryPost (st : PoolState) (resPtr aPtr : BitVec 64) (A Res : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyUnaryRest st resPtr aPtr A

/-- Aliasing-safe unary `fmpz_poly` failure postcondition bundle. -/
def FmpzPolyUnaryFail (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyUnaryRest st resPtr aPtr A

/-- Read-only operand(s) of a binary `fmpz_poly` op that do not alias `resPtr`. -/
def FmpzPolyBinRest (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly) :
    Mem 64 → Prop :=
  if resPtr = aPtr then (if resPtr = bPtr then emp else FmpzPolyAt st bPtr B)
  else if resPtr = bPtr then FmpzPolyAt st aPtr A
  else if aPtr = bPtr then FmpzPolyAt st aPtr A
  else FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B

/-- Aliasing-safe binary `fmpz_poly` precondition bundle covering all 5 pointer-equality modes
(`res=a=b`, `res=a`, `res=b`, `a=b`, pairwise distinct), strictly `⋆`-separated from context. -/
def FmpzPolyBinPre (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then fun m => A = B ∧ WithDom (FmpzPolyAtCap st resPtr A alloc) dRes m
    else WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆ FmpzPolyAt st bPtr B
  else if resPtr = bPtr then
    WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆ FmpzPolyAt st aPtr A
  else if aPtr = bPtr then
    fun m => A = B ∧ (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A) m
  else
    WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B

/-- Aliasing-safe binary `fmpz_poly` success postcondition bundle. -/
def FmpzPolyBinPost (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B Res : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆ FmpzPolyBinRest st resPtr aPtr bPtr A B

/-- Aliasing-safe binary `fmpz_poly` failure postcondition bundle. -/
def FmpzPolyBinFail (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly)
    (alloc : Nat) (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ FmpzPolyBinRest st resPtr aPtr bPtr A B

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

/-- Writable 32-byte `fmpq_poly_t` output descriptor with exact capacity `alloc` (`len ≤ alloc`). -/
def FmpqPolySlotCap (p : BitVec 64) (alloc : Nat) : Mem 64 → Prop :=
  fun m => ∃ (cPtr hd : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
    n ≤ ws.length ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) hd ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
     array64 cPtr ws) m

/-- Writable 32-byte `fmpq_poly_t` output descriptor (`length ≤ alloc`). -/
def FmpqPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ alloc, FmpqPolySlotCap p alloc m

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

/-- Writable 40-byte `fmpz_mpoly_t` output descriptor with exact capacity `alloc` (`n ≤ alloc`). -/
def FmpzMpolySlotCap (p : BitVec 64) (alloc : Nat) : Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr nv : BitVec 64) (n : Nat) (ws : List (BitVec 64)) (es : List (BitVec 32)),
    n ≤ ws.length ∧ ws.length = alloc ∧ alloc < 2 ^ 56 ∧
    es.length = alloc * nv.toNat ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
     cell64 (p + 32#64) nv ⋆
     array64 cPtr ws ⋆
     array (t := i32) ePtr es) m

/-- Writable 40-byte `fmpz_mpoly_t` output descriptor (`length ≤ alloc`). -/
def FmpzMpolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ alloc, FmpzMpolySlotCap p alloc m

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

/-- `fmpz_poly_arena_alloc(arena, bytes) -> ptr`: 8-byte aligned bump alloc from `FlintArena`. -/
def fmpzPolyArenaAllocSpec : Spec [i64, i64] [i64] := fun (arenaPtr, bytes, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let req := if bytes.toNat = 0 then 8 else bytes.toNat
    let al := ((req + 7) / 8) * 8
    ∀ (ret : BitVec 64) (m' : Mem 64),
      ((ret = 0#64 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧ al ≤ ar.cap - ar.top ∧
        (ar.bump al).Wf ∧ ar.Extends (ar.bump al) ∧
        (FlintArenaAt arenaPtr (ar.bump al) ⋆ region ret al ⋆ R) m')) →
      Q (ret, ()) m'

/-- `fmpz_poly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len` on ANY
`FmpzPolyBufAt`, preserving `ws.take n`, retiring old `coeffs` into `ar'.retired`, and conserving
exact byte domain. -/
def fmpzPolyFitLengthSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, pPtr, len, ()) m Q _ =>
  ∃ (ar : ArenaState) (n : Nat) (ws : List (BitVec 64)) (dOld : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    ar.Wf ∧ (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolyBufAt pPtr n ws) dOld ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (ws' : List (BitVec 64)) (dNew : BitVec 64 → Prop)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOld dNew →
      (len.toNat ≤ ws.length → ar' = ar ∧ dNew = dOld ∧ ws' = ws) →
      (rc = 1#64 → ws.length ≤ ws'.length → len.toNat ≤ ws'.length →
        ws'.take n = ws.take n →
        (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzPolyBufAt pPtr n ws') dNew ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → ar' = ar → dNew = dOld →
        (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolyBufAt pPtr n ws) dOld ⋆ R) m' →
        Q (0#64, ()) m')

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

/-- `fmpz_poly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`. -/
def fmpzPolySetSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (alloc : Nat)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzPolyUnaryPost st resPtr aPtr A A alloc' dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzPolyUnaryFail st resPtr aPtr A alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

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

/-- `fmpz_poly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A` when `rc = 1`. -/
def fmpzPolyNegSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (alloc : Nat)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         FmpzPolyUnaryPost st' resPtr aPtr A (zPolyNeg A) alloc' dRes' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         FmpzPolyUnaryFail st' resPtr aPtr A alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_add(ctx, res, a, b) -> {0, 1}`: aliasing-safe `res = A + B` when `rc = 1`. -/
def fmpzPolyAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinPost st' resPtr aPtr bPtr A B (zPolyAdd A B) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' resPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_sub(ctx, res, a, b) -> {0, 1}`: aliasing-safe `res = A - B` when `rc = 1`. -/
def fmpzPolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinPost st' resPtr aPtr bPtr A B (zPolySub A B) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' resPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_scalar_mul_fmpz(ctx, res, a, c) -> {0, 1}`: aliasing-safe `res = c * A`. -/
def fmpzPolyScalarMulFmpzSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, cH, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (c : Int) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st cH c ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryPost st' resPtr aPtr A (zPolyScale c A) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryFail st' resPtr aPtr A alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_scalar_divexact_fmpz(ctx, res, a, c) -> {0, 1}`: aliasing-safe `res = A / c`. -/
def fmpzPolyScalarDivexactFmpzSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, cH, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (c : Int) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st cH c ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 → c ≠ 0 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryPost st' resPtr aPtr A (zPolyNormalise (A.map fun x => x.ediv c))
             alloc' dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryFail st' resPtr aPtr A alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_mul(ctx, res, a, b) -> {0, 1}`: aliasing-safe `res = A * B` when `rc = 1`. -/
def fmpzPolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        ((zPolyMul A B).length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinPost st' resPtr aPtr bPtr A B (zPolyMul A B) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' resPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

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

/-- `fmpz_poly_primitive_part(ctx, res, p) -> {0, 1}`: aliasing-safe `zPolyPrimitivePart P`. -/
def fmpzPolyPrimitivePartSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyUnaryPre st resPtr pPtr P alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (P.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryPost st' resPtr pPtr P (zPolyPrimitivePart P) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryFail st' resPtr pPtr P alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_derivative(ctx, res, p) -> {0, 1}`: aliasing-safe `res = zPolyDeriv P`. -/
def fmpzPolyDerivativeSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyUnaryPre st resPtr pPtr P alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (P.length - 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryPost st' resPtr pPtr P (zPolyDeriv P) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyUnaryFail st' resPtr pPtr P alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_inflate(arena, res, a, n) -> {0, 1}`: aliasing-safe `res(x) = A(x^n)` (`n ≥ 1`). -/
def fmpzPolyInflateSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, resPtr, aPtr, n, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ n.toNat ∧
      (FlintArenaAt arenaPtr ar ⋆ FmpzPolyUnaryPre st resPtr aPtr A alloc dRes ⋆ R) m ∧
      let need := if A = [] then 0 else (A.length - 1) * n.toNat + 1
      ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           FmpzPolyUnaryPost st resPtr aPtr A (zPolyInflate A n.toNat) alloc' dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           FmpzPolyUnaryFail st resPtr aPtr A alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_pseudo_rem(ctx, r, a, b) -> {0, 1}`: aliasing-safe Cohen exact pseudo-remainder. -/
def fmpzPolyPseudoRemSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st rPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (min A.length (B.length - 1) ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ P : FmpzPoly, zPolyPseudoRemSpec P A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzPolyBinPost st' rPtr aPtr bPtr A B P alloc' dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' rPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_gcd(ctx, res, a, b) -> {0, 1}`: aliasing-safe primitive-PRS / Brown modular GCD. -/
def fmpzPolyGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st resPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      let need := if A = [] then B.length else if B = [] then A.length else min A.length B.length
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ G : FmpzPoly, zPolyIsGcd G A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzPolyBinPost st' resPtr aPtr bPtr A B G alloc' dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' resPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_divexact(ctx, q, a, b) -> {0, 1}`: aliasing-safe exact quotient `q * B = A`. -/
def fmpzPolyDivexactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyBinPre st qPtr aPtr bPtr A B alloc dRes ⋆ R) m ∧
      let need := if A = [] then 0 else A.length - B.length + 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ Qp : FmpzPoly, B ≠ [] → zPolyMul Qp B = A →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzPolyBinPost st' qPtr aPtr bPtr A B Qp alloc' dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzPolyBinFail st' qPtr aPtr bPtr A B alloc' dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_cyclotomic(ctx, res, n) -> {0, 1}`: exact `n`-th cyclotomic polynomial `Φ_n(x)`. -/
def fmpzPolyCyclotomicSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, n, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (alloc : Nat) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (n.toNat + 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ Phi : FmpzPoly, IsCyclotomic n.toNat Phi →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             WithDom (FmpzPolyAtCap st' resPtr Phi alloc') dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzPolySlotCap resPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')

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

/-- `fmpz_poly_resultant(ctx, a, b) -> h`: `BI_OOM` or handle denoting `zPolyResultant A B`
(reclaims all scratch via mark/release, preserving `ar' = ar`). -/
def fmpzPolyResultantSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun _ => False) (fun _ => False) →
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
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot resPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' resPtr (qPolyAdd A B)) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot resPtr) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_sub(ctx, res, a, b) -> {0, 1}`: exact canonical difference `A - B` in `Q[x]`. -/
def fmpqPolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot resPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' resPtr (qPolySub A B)) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot resPtr) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_mul(ctx, res, a, b) -> {0, 1}`: exact canonical product `A * B` in `Q[x]`. -/
def fmpqPolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot resPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' resPtr (qPolyMul A B)) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot resPtr) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_divrem(ctx, q, r, a, b) -> {0, 1}`: exact Euclidean division `A = Qp * B + Rp`. -/
def fmpqPolyDivremSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dQ dR : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       WithDom (FmpqPolySlot qPtr) dQ ⋆ WithDom (FmpqPolySlot rPtr) dR ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dQ' dR' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 →
          ∀ Qp Rp : FmpqPoly, qPolyDivremSpec Qp Rp A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             WithDom (FmpqPolyAt st' qPtr Qp) dQ' ⋆ WithDom (FmpqPolyAt st' rPtr Rp) dR' ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpqPolySlot qPtr) dQ' ⋆ WithDom (FmpqPolySlot rPtr) dR' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}`: exact remainder `A mod B` over `Q[x]`. -/
def fmpqPolyRemSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot rPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Rp : FmpqPoly, (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp A B) →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' rPtr Rp) dRes' ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot rPtr) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_gcd(ctx, g, a, b) -> {0, 1}`: exact monic GCD over `Q[x]`. -/
def fmpqPolyGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot gPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ G : FmpqPoly, qPolyIsGcd G A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' gPtr G) dRes' ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot gPtr) dRes' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_xgcd(ctx, g, s, t, a, b) -> {0, 1}`: exact Bezout triple `S * A + T * B = G`. -/
def fmpqPolyXgcdSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, sPtr, tPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dG dS dT : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot gPtr) dG ⋆
       WithDom (FmpqPolySlot sPtr) dS ⋆ WithDom (FmpqPolySlot tPtr) dT ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dG' dS' dT' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dG k ∨ dS k ∨ dT k) (fun k => dG' k ∨ dS' k ∨ dT' k) →
        (rc = 1#64 →
          ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' gPtr G) dG' ⋆
             WithDom (FmpqPolyAt st' sPtr S) dS' ⋆ WithDom (FmpqPolyAt st' tPtr T) dT' ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot gPtr) dG' ⋆
           WithDom (FmpqPolySlot sPtr) dS' ⋆ WithDom (FmpqPolySlot tPtr) dT' ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}`: modular inverse `A^{-1} mod B` in `Q[x]/(B)`. -/
def fmpqPolyInvmodSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpqPoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot resPtr) dRes ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Inv : FmpqPoly, qPolyInvmodSpec Inv A B →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' resPtr Inv) dRes' ⋆
             FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot resPtr) dRes' ⋆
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
  ∃ (st : PoolState) (ar : ArenaState) (M : FmpqMat) (dCp : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.rows = M.cols ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpqPolySlot cpPtr) dCp ⋆
     FmpqMatAt st matPtr M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCp' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dCp dCp' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolyAt st' cpPtr (charpoly M)) dCp' ⋆
         FmpqMatAt st' matPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpqPolySlot cpPtr) dCp' ⋆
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
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyAt st' resPtr (mpolyAdd A B)) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_sub(ctx, res, a, b) -> {0, 1}`: exact canonical difference `mpolySub A B`. -/
def fmpzMpolySubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyAt st' resPtr (mpolySub A B)) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_mul(ctx, res, a, b) -> {0, 1}`: exact canonical product `mpolyMul A B`. -/
def fmpzMpolyMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
       FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyAt st' resPtr (mpolyMul A B)) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyAt st' aPtr A ⋆ FmpzMpolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_divrem_ideal_monic(ctx, q, r, f, gens, ngens) -> {0, 1}`: exact multivariate
reduction modulo monic generators `gens` (`q` may be `0#64` for remainder-only). -/
def fmpzMpolyDivremIdealMonicSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
      (dQ dRem : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      Gs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g) ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dQ' dRem' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dRem k) (fun k => dQ' k ∨ dRem' k) →
        (rc = 1#64 →
          ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly), mpolyDivremIdealSpec Qs Rem F Gs →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (optFmpzMpolyArrayAt st' qPtr Qs) dQ' ⋆
             WithDom (FmpzMpolyAt st' rPtr Rem) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
             FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           WithDom (FmpzMpolySlot rPtr) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_canonicalise(ctx, x) -> {0, 1}`: canonicalizes `x` preserving fraction value. -/
def fmpzMpolyQCanonicaliseSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (X : FmpzMpolyQ) (dX : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQRawAt st xPtr X) dX ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dX' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
      (rc = 1#64 →
        ∀ X' : FmpzMpolyQ, mpolyQEquiv X' X →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' xPtr X') dX' ⋆ R) m' →
            Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpz_mpoly_q_add(ctx, res, a, b) -> {0, 1}`: exact fraction sum `A + B`. -/
def fmpzMpolyQAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' resPtr Out) dRes' ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes' ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_sub(ctx, res, a, b) -> {0, 1}`: exact fraction difference `A - B`. -/
def fmpzMpolyQSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' resPtr Out) dRes' ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes' ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_mul(ctx, res, a, b) -> {0, 1}`: exact fraction product `A * B`. -/
def fmpzMpolyQMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' resPtr Out) dRes' ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes' ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_inv(ctx, res, a) -> {0, 1}`: exact fraction inverse `1 / A` for `A.num ≠ 0`. -/
def fmpzMpolyQInvSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
       FmpzMpolyQAt st aPtr A ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨A.den, A.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, A.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' resPtr Out) dRes' ⋆
             FmpzMpolyQAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes' ⋆
           FmpzMpolyQAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_q_div(ctx, res, a, b) -> {0, 1}`: fraction quotient `A / B` for `B.num ≠ 0`. -/
def fmpzMpolyQDivSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
       FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, B.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQAt st' resPtr Out) dRes' ⋆
             FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes' ⋆
           FmpzMpolyQAt st' aPtr A ⋆ FmpzMpolyQAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-! ## 8. Canonical `SpecEntry` Tables (`fmpzPoly`, `fmpqPoly`, `fmpqMat`, `fmpzMpoly`) -/

/-- `SpecEntry` table for key exported `fmpz_poly` functions (`23` rows). -/
def fmpzPolySpecs : List SpecEntry :=
  [ ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩
  , ⟨"fmpz_poly_fit_length", [i64, i64, i64], [i64], fmpzPolyFitLengthSpec, false⟩
  , ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseSpec, false⟩
  , ⟨"fmpz_poly_zero", [i64], [], fmpzPolyZeroSpec, false⟩
  , ⟨"fmpz_poly_set", [i64, i64, i64], [i64], fmpzPolySetSpec, false⟩
  , ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩
  , ⟨"fmpz_poly_equal", [i64, i64, i64], [i64], fmpzPolyEqualSpec, false⟩
  , ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegSpec, false⟩
  , ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64], fmpzPolyAddSpec, false⟩
  , ⟨"fmpz_poly_sub", [i64, i64, i64, i64], [i64], fmpzPolySubSpec, false⟩
  , ⟨"fmpz_poly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64], fmpzPolyScalarMulFmpzSpec, false⟩
  , ⟨"fmpz_poly_scalar_divexact_fmpz", [i64, i64, i64, i64], [i64],
      fmpzPolyScalarDivexactFmpzSpec, false⟩
  , ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64], fmpzPolyMulSpec, false⟩
  , ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentSpec, false⟩
  , ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64], fmpzPolyPrimitivePartSpec, false⟩
  , ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64], fmpzPolyDerivativeSpec, false⟩
  , ⟨"fmpz_poly_inflate", [i64, i64, i64, i64], [i64], fmpzPolyInflateSpec, false⟩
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

/-- Unified `48`-row specification table for FLINT `fmpz_poly`, `fmpq_poly`, `fmpq_mat`,
`fmpz_mpoly`, & `fmpz_mpoly_q`. -/
def flintPolySpecs : List SpecEntry :=
  fmpzPolySpecs ++ fmpqPolySpecs ++ fmpqMatSpecs ++ fmpzMpolySpecs

/-- Closed specification environment combining `bigNumSpecs` and `flintPolySpecs`. -/
abbrev flintPolyEnv : Env := Env.ofTable (bigNumSpecs ++ flintPolySpecs)

end

end LeanQbe.T.Examples.Flint.Spec
