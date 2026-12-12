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

/-!
# Full WP Specifications for FLINT `fmpz_mpoly` & `fmpz_mpoly_q` (`Flint/Spec/FmpzMpolyFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic contracts for all `43` functions in
`Flint/Src/FmpzMpoly.lean`:
* Reuses `Spec/Poly.lean`'s `ArenaState`, `WithDom`, `FmpzMpoly*`, `FmpzMpolyQ*`, and all `11`
  exported `fmpzMpolySpecs` verbatim (`sat_fmpzMpolySpecs_of_full`).
* Adds exact buffer/raw/capacity-indexed predicates (`FmpzMpolyBufAt`, `FmpzMpolyRawAtCap`,
  `FmpzMpolyAtCap`, `FmpzMpolySlotCapNv`, `FmpzMpolyQSlotNv`, `MpolyCtxPtrs`) and aliasing-safe
  `Spec.or` bundles covering every internal and Calcium (`CaField`, `Ca`, `CaMat`) call site.
* Exports the exact `43`-row `flintFmpzMpolyFullSpecs` table aligned 1-to-1 with
  `flintFmpzMpoly_fns`, `flintFmpzMpolyFullEnv`, `flintFmpzMpolyFullSpecs_nodup`,
  `sat_fmpzMpolySpecs_of_full`, and `has_*` capability accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Spec Helpers & Extended `fmpz_mpoly` / `fmpz_mpoly_q` Heap Predicates -/

/-- Explicit-pointer form of `FlintPolyCtxAt` preserving `poolPtr` and `arenaPtr` across calls. -/
def MpolyCtxPtrs (ctxPtr poolPtr arenaPtr : BitVec 64) (st : PoolState)
    (ar : ArenaState) : Mem 64 → Prop :=
  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
  BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar

/-- Pure spec copy of `mpolyConst` (zero `Proofs` import). -/
def mpolyConstSpec (nv : Nat) (c : Int) : FmpzMpoly :=
  if c = 0 then ⟨nv, []⟩ else ⟨nv, [⟨c, List.replicate nv 0⟩]⟩

/-- Pure spec copy of `mpolyScale` (zero `Proofs` import). -/
def mpolyScaleSpec (c : Int) (p : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨c * t.coeff, t.exp⟩⟩

/-- Pure spec copy of `mpolyMulTerm` (zero `Proofs` import). -/
def mpolyMulTermSpec (p : FmpzMpoly) (c : Int) (e : MpolyExp) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩

/-- Pure spec copy of `mpolyContent` (zero `Proofs` import). -/
def mpolyContentSpec (p : FmpzMpoly) : Nat :=
  p.terms.foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0

/-- Pure spec copy of `mpolyScalarDiv` (zero `Proofs` import). -/
def mpolyScalarDivSpec (p : FmpzMpoly) (c : Int) : FmpzMpoly :=
  ⟨p.nvars, p.terms.map fun t => ⟨t.coeff.ediv c, t.exp⟩⟩

/-- Optional `u32[nv]` exponent array (`emp` when `nv = 0`, even if `p = 0#64`). -/
def optExpArrayAt (p : BitVec 64) (nv : Nat) (es : List (BitVec 32)) : Mem 64 → Prop :=
  if nv = 0 then emp else array (t := i32) p es

/-- Exact 40-byte `fmpz_mpoly_t` buffer descriptor exposing `nvars = nv`, `length = n`,
backing `coeffs` words `cs`, and packed `u32` `exps` words `es`. -/
def FmpzMpolyBufAt (p : BitVec 64) (nv n : Nat) (cs : List (BitVec 64))
    (es : List (BitVec 32)) : Mem 64 → Prop :=
  fun m => ∃ cPtr ePtr : BitVec 64,
    n ≤ cs.length ∧ cs.length < 2 ^ 56 ∧ nv < 2 ^ 64 ∧
    es.length = cs.length * nv ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
     array64 cPtr cs ⋆
     array (t := i32) ePtr es) m

/-- Uncanonicalized 40-byte `fmpz_mpoly_t` at `p` denoting arbitrary term list `P` with exact
capacity `alloc` (`∀ t ∈ P.terms, t.exp.length = P.nvars` and `u32` exponents). -/
def FmpzMpolyRawAtCap (st : PoolState) (p : BitVec 64) (P : FmpzMpoly) (alloc : Nat) :
    Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr : BitVec 64) (hs cTail : List (BitVec 64)) (eTail : List (BitVec 32)),
    (∀ t ∈ P.terms, t.exp.length = P.nvars) ∧
    mpolyExpsU32 P.terms ∧
    P.nvars < 2 ^ 64 ∧
    hs.length = P.terms.length ∧
    hs.length + cTail.length = alloc ∧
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

/-- Canonical 40-byte `fmpz_mpoly_t` at `p` denoting `P` with exact backing capacity `alloc`. -/
def FmpzMpolyAtCap (st : PoolState) (p : BitVec 64) (P : FmpzMpoly) (alloc : Nat) :
    Mem 64 → Prop :=
  fun m => mpolyIsCanonical P ∧ FmpzMpolyRawAtCap st p P alloc m

/-- Writable 40-byte `fmpz_mpoly_t` descriptor with known `nvars = nv` and capacity `alloc`. -/
def FmpzMpolySlotCapNv (p : BitVec 64) (nv alloc : Nat) : Mem 64 → Prop :=
  fun m => ∃ (n : Nat) (cs : List (BitVec 64)) (es : List (BitVec 32)),
    cs.length = alloc ∧ FmpzMpolyBufAt p nv n cs es m

/-- Writable 40-byte `fmpz_mpoly_t` descriptor with known `nvars = nv` (arbitrary `alloc`). -/
def FmpzMpolySlotNv (p : BitVec 64) (nv : Nat) : Mem 64 → Prop :=
  fun m => ∃ alloc, FmpzMpolySlotCapNv p nv alloc m

/-- Empty 80-byte `fmpz_mpoly_q_t` descriptor with `num.nvars = den.nvars = nv` and `alloc = 0`. -/
def FmpzMpolyQEmptySlotNv (p : BitVec 64) (nv : Nat) : Mem 64 → Prop :=
  fun m => nv < 2 ^ 64 ∧
    (FmpzMpolyBufAt p nv 0 [] [] ⋆ FmpzMpolyBufAt (p + 40#64) nv 0 [] []) m

/-- Writable 80-byte `fmpz_mpoly_q_t` descriptor with `num.nvars = nv` (arbitrary `den` slot). -/
def FmpzMpolyQSlotNv (p : BitVec 64) (nv : Nat) : Mem 64 → Prop :=
  FmpzMpolySlotNv p nv ⋆ FmpzMpolySlot (p + 40#64)

/-! ### Aliasing-Safe Unary & Binary Bundles (`fmpz_mpoly` & `fmpz_mpoly_q`) -/

/-- Capacity-and-domain-preserving read-only operand of a unary `fmpz_mpoly` op (`res ≠ a`). -/
def FmpzMpolyUnaryCapRest (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpoly)
    (allocA : Nat) (dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then emp else WithDom (FmpzMpolyAtCap st aPtr A allocA) dA

/-- Aliasing-safe unary `fmpz_mpoly` precondition bundle (`res = a` or `res ≠ a`). -/
def FmpzMpolyUnaryCapPre (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpoly)
    (nvRes allocRes allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    fun m => nvRes = A.nvars ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m
  else
    WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
    WithDom (FmpzMpolyAtCap st aPtr A allocA) dA

/-- Aliasing-safe unary `fmpz_mpoly` success postcondition bundle. -/
def FmpzMpolyUnaryCapPost (st : PoolState) (resPtr aPtr : BitVec 64) (A Res : FmpzMpoly)
    (allocRes allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyAtCap st resPtr Res allocRes) dRes ⋆
  FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Aliasing-safe unary `fmpz_mpoly` failure postcondition bundle. -/
def FmpzMpolyUnaryCapFail (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpoly)
    (allocRes allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
  FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Capacity-and-domain-preserving read-only operands of a binary `fmpz_mpoly` op. -/
def FmpzMpolyBinCapRest (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpoly)
    (allocA allocB : Nat) (dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then emp else WithDom (FmpzMpolyAtCap st bPtr B allocB) dB
  else if resPtr = bPtr then WithDom (FmpzMpolyAtCap st aPtr A allocA) dA
  else if aPtr = bPtr then WithDom (FmpzMpolyAtCap st aPtr A allocA) dA
  else WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ WithDom (FmpzMpolyAtCap st bPtr B allocB) dB

/-- Aliasing-safe binary `fmpz_mpoly` precondition bundle covering all 5 pointer-equality modes. -/
def FmpzMpolyBinCapPre (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpoly)
    (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then fun m => A = B ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m
    else WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆
      WithDom (FmpzMpolyAtCap st bPtr B allocB) dB
  else if resPtr = bPtr then
    WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes ⋆
    WithDom (FmpzMpolyAtCap st aPtr A allocA) dA
  else if aPtr = bPtr then
    fun m => A = B ∧
      (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA) m
  else
    WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
    WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
    WithDom (FmpzMpolyAtCap st bPtr B allocB) dB

/-- Aliasing-safe binary `fmpz_mpoly` success postcondition bundle. -/
def FmpzMpolyBinCapPost (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B Res : FmpzMpoly)
    (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyAtCap st resPtr Res allocRes) dRes ⋆
  FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB

/-- Aliasing-safe binary `fmpz_mpoly` failure postcondition bundle. -/
def FmpzMpolyBinCapFail (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpoly)
    (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
  FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB

/-- Read-only operand of a unary `fmpz_mpoly_q` op (`res ≠ a`). -/
def FmpzMpolyQUnaryRest (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpolyQ)
    (dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then emp else WithDom (FmpzMpolyQAt st aPtr A) dA

/-- Aliasing-safe unary `fmpz_mpoly_q` precondition bundle (`res = a` or `res ≠ a`). -/
def FmpzMpolyQUnaryPre (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpolyQ)
    (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then WithDom (FmpzMpolyQAt st resPtr A) dRes
  else WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ WithDom (FmpzMpolyQAt st aPtr A) dA

/-- Aliasing-safe unary `fmpz_mpoly_q` success postcondition bundle. -/
def FmpzMpolyQUnaryPost (st : PoolState) (resPtr aPtr : BitVec 64) (A Res : FmpzMpolyQ)
    (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyQAt st resPtr Res) dRes ⋆ FmpzMpolyQUnaryRest st resPtr aPtr A dA

/-- Aliasing-safe unary `fmpz_mpoly_q` failure postcondition bundle. -/
def FmpzMpolyQUnaryFail (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzMpolyQ)
    (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQUnaryRest st resPtr aPtr A dA

/-- Read-only operands of a binary `fmpz_mpoly_q` op. -/
def FmpzMpolyQBinRest (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpolyQ) :
    Mem 64 → Prop :=
  if resPtr = aPtr then (if resPtr = bPtr then emp else FmpzMpolyQAt st bPtr B)
  else if resPtr = bPtr then FmpzMpolyQAt st aPtr A
  else if aPtr = bPtr then FmpzMpolyQAt st aPtr A
  else FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B

/-- Aliasing-safe binary `fmpz_mpoly_q` precondition bundle covering all 5 pointer modes. -/
def FmpzMpolyQBinPre (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpolyQ)
    (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then fun m => A = B ∧ WithDom (FmpzMpolyQAt st resPtr A) dRes m
    else WithDom (FmpzMpolyQAt st resPtr A) dRes ⋆ FmpzMpolyQAt st bPtr B
  else if resPtr = bPtr then
    WithDom (FmpzMpolyQAt st resPtr B) dRes ⋆ FmpzMpolyQAt st aPtr A
  else if aPtr = bPtr then
    fun m => A = B ∧ (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQAt st aPtr A) m
  else
    WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQAt st aPtr A ⋆ FmpzMpolyQAt st bPtr B

/-- Aliasing-safe binary `fmpz_mpoly_q` success postcondition bundle. -/
def FmpzMpolyQBinPost (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B Res : FmpzMpolyQ)
    (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyQAt st resPtr Res) dRes ⋆ FmpzMpolyQBinRest st resPtr aPtr bPtr A B

/-- Aliasing-safe binary `fmpz_mpoly_q` failure postcondition bundle. -/
def FmpzMpolyQBinFail (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzMpolyQ)
    (dRes : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQBinRest st resPtr aPtr bPtr A B

/-! ## 2. Monomial Exponent Vector Contracts (`2`–`8`) -/

/-- `mpoly_exp_cmp(a, a, nvars) -> 0` (aliased self-comparison mode). -/
def mpolyExpCmpSelfSpec : Spec [i64, i64, i64] [i64] := fun (aPtr, bPtr, nvars, ()) m Q _ =>
  ∃ (ea : List (BitVec 32)) (R : Mem 64 → Prop),
    aPtr = bPtr ∧ ea.length = nvars.toNat ∧
    (array (t := i32) aPtr ea ⋆ R) m ∧
    Q (0#64, ()) m

/-- Dual-mode `mpoly_exp_cmp` contract (`Spec/Poly.lean` disjoint ∨ aliased `a = b`). -/
def mpolyExpCmpFullSpec : Spec [i64, i64, i64] [i64] :=
  mpolyExpCmpSpec.or mpolyExpCmpSelfSpec

/-- `mpoly_exp_copy(dst, src, nvars)` (disjoint `dst ≠ src`). -/
def mpolyExpCopyDisjSpec : Spec [i64, i64, i64] [] := fun (dstPtr, srcPtr, nvars, ()) m Q _ =>
  ∃ (ds ss : List (BitVec 32)) (R : Mem 64 → Prop),
    ds.length = nvars.toNat ∧ ss.length = nvars.toNat ∧
    (array (t := i32) dstPtr ds ⋆ array (t := i32) srcPtr ss ⋆ R) m ∧
    ∀ m', (array (t := i32) dstPtr ss ⋆ array (t := i32) srcPtr ss ⋆ R) m' → Q () m'

/-- `mpoly_exp_copy(dst, dst, nvars)` (in-place self-copy `dst = src`). -/
def mpolyExpCopySelfSpec : Spec [i64, i64, i64] [] := fun (dstPtr, srcPtr, nvars, ()) m Q _ =>
  ∃ (ss : List (BitVec 32)) (R : Mem 64 → Prop),
    dstPtr = srcPtr ∧ ss.length = nvars.toNat ∧
    (array (t := i32) dstPtr ss ⋆ R) m ∧
    ∀ m', (array (t := i32) dstPtr ss ⋆ R) m' → Q () m'

/-- Dual-mode `mpoly_exp_copy` contract (disjoint ∨ self-copy). -/
def mpolyExpCopySpec : Spec [i64, i64, i64] [] :=
  mpolyExpCopyDisjSpec.or mpolyExpCopySelfSpec

/-- `mpoly_exp_zero(dst, nvars)`: zeroes `dst[0..nvars)`. -/
def mpolyExpZeroSpec : Spec [i64, i64] [] := fun (dstPtr, nvars, ()) m Q _ =>
  ∃ (ds : List (BitVec 32)) (R : Mem 64 → Prop),
    ds.length = nvars.toNat ∧
    (array (t := i32) dstPtr ds ⋆ R) m ∧
    ∀ m', (array (t := i32) dstPtr (List.replicate nvars.toNat 0#32) ⋆ R) m' → Q () m'

/-- `mpoly_exp_is_zero(e, nvars) -> 1` iff all `e[0..nvars)` equal `0`. -/
def mpolyExpIsZeroSpec : Spec [i64, i64] [i64] := fun (ePtr, nvars, ()) m Q _ =>
  ∃ (es : List (BitVec 32)) (R : Mem 64 → Prop),
    es.length = nvars.toNat ∧
    (array (t := i32) ePtr es ⋆ R) m ∧
    Q (if ∀ x ∈ es, x = 0#32 then 1#64 else 0#64, ()) m

/-- `mpoly_exp_divides(a, b, nvars) -> 1` iff `∀ v < nvars, b[v] ≤ a[v]`. -/
def mpolyExpDividesSpec : Spec [i64, i64, i64] [i64] := fun (aPtr, bPtr, nvars, ()) m Q _ =>
  ∃ (ea eb : List (BitVec 32)) (R : Mem 64 → Prop),
    ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
    (array (t := i32) aPtr ea ⋆ array (t := i32) bPtr eb ⋆ R) m ∧
    Q (if mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) then 1#64 else 0#64, ()) m

/-- `mpoly_exp_add(dst, a, b, nvars) -> {0, 1}` (distinct `dst, a, b`). -/
def mpolyExpAddDisjSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, aPtr, bPtr, nvars, ()) m Q _ =>
    ∃ (ds ea eb : List (BitVec 32)) (R : Mem 64 → Prop),
      ds.length = nvars.toNat ∧ ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
      (array (t := i32) dstPtr ds ⋆ array (t := i32) aPtr ea ⋆ array (t := i32) bPtr eb ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ds' : List (BitVec 32)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ds'.length = nvars.toNat →
        (rc = 1#64 →
          (∀ (i : Nat) (h1 : i < ea.length) (h2 : i < eb.length),
            (ea[i]'h1).toNat + (eb[i]'h2).toNat < 2 ^ 32) →
          ds'.map BitVec.toNat = mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) →
          (array (t := i32) dstPtr ds' ⋆ array (t := i32) aPtr ea ⋆
           array (t := i32) bPtr eb ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (array (t := i32) dstPtr ds' ⋆ array (t := i32) aPtr ea ⋆
           array (t := i32) bPtr eb ⋆ R) m' → Q (0#64, ()) m')

/-- `mpoly_exp_add(dst, a, a, nvars) -> {0, 1}` (`a = b` aliased, disjoint `dst`). -/
def mpolyExpAddSameABSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, aPtr, bPtr, nvars, ()) m Q _ =>
    ∃ (ds ea : List (BitVec 32)) (R : Mem 64 → Prop),
      aPtr = bPtr ∧ ds.length = nvars.toNat ∧ ea.length = nvars.toNat ∧
      (array (t := i32) dstPtr ds ⋆ array (t := i32) aPtr ea ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ds' : List (BitVec 32)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ds'.length = nvars.toNat →
        (rc = 1#64 →
          (∀ (i : Nat) (h1 : i < ea.length), (ea[i]'h1).toNat + (ea[i]'h1).toNat < 2 ^ 32) →
          ds'.map BitVec.toNat = mpolyExpAdd (ea.map BitVec.toNat) (ea.map BitVec.toNat) →
          (array (t := i32) dstPtr ds' ⋆ array (t := i32) aPtr ea ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (array (t := i32) dstPtr ds' ⋆ array (t := i32) aPtr ea ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `mpoly_exp_add` contract (`a ≠ b` ∨ `a = b`, disjoint `dst`). -/
def mpolyExpAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  mpolyExpAddDisjSpec.or mpolyExpAddSameABSpec

/-- `mpoly_exp_sub(dst, a, b, nvars)`: exact componentwise subtraction `a - b` (`b ∣ a`). -/
def mpolyExpSubSpec : Spec [i64, i64, i64, i64] [] :=
  fun (dstPtr, aPtr, bPtr, nvars, ()) m Q _ =>
    ∃ (ds ea eb : List (BitVec 32)) (R : Mem 64 → Prop),
      ds.length = nvars.toNat ∧ ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
      mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) = true ∧
      (array (t := i32) dstPtr ds ⋆ array (t := i32) aPtr ea ⋆ array (t := i32) bPtr eb ⋆ R) m ∧
      ∀ (ds' : List (BitVec 32)) (m' : Mem 64),
        ds'.length = nvars.toNat →
        ds'.map BitVec.toNat = mpolyExpSub (ea.map BitVec.toNat) (eb.map BitVec.toNat) →
        (array (t := i32) dstPtr ds' ⋆ array (t := i32) aPtr ea ⋆
         array (t := i32) bPtr eb ⋆ R) m' → Q () m'

/-! ## 3. Core `fmpz_mpoly` Buffer, Constructor, Predicate, & Content Contracts (`9`–`21`) -/

/-- `fmpz_mpoly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len`, preserving
`cs.take n` and `es.take (n * nv)`, retiring old buffers, and conserving exact byte domain. -/
def fmpzMpolyFitLengthSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, len, ()) m Q _ =>
    ∃ (ar : ArenaState) (nv n : Nat) (cs : List (BitVec 64)) (es : List (BitVec 32))
      (dOld : BitVec 64 → Prop) (R : Mem 64 → Prop),
      ar.Wf ∧
      (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs es) dOld ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (cs' : List (BitVec 64)) (es' : List (BitVec 32))
        (dNew : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOld dNew →
        (len.toNat ≤ cs.length → rc = 1#64 ∧ ar' = ar ∧ dNew = dOld ∧ cs' = cs ∧ es' = es) →
        (rc = 1#64 → cs.length ≤ cs'.length → len.toNat ≤ cs'.length →
          cs'.take n = cs.take n → es'.take (n * nv) = es.take (n * nv) →
          (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs' es') dNew ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → dNew = dOld →
          (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs es) dOld ⋆ R) m' →
            Q (0#64, ()) m')

/-- `fmpz_mpoly_alloc_temp(arena, cap, nvars) -> ptr`: allocates fresh zero-length temp with
exact capacity `cap`, conserving byte domain across bump/retire. -/
def fmpzMpolyAllocTempSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, cap, nvars, ()) m Q _ =>
    ∃ (ar : ArenaState) (R : Mem 64 → Prop),
      ar.Wf ∧
      (FlintArenaAt arenaPtr ar ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ar' : ArenaState) (dP : BitVec 64 → Prop)
        (cs : List (BitVec 64)) (es : List (BitVec 32)) (m' : Mem 64),
        ar'.Wf → ar.Extends ar' →
        (ret = 0#64 → ar.Conserves ar' (fun _ => False) (fun _ => False) →
          (FlintArenaAt arenaPtr ar' ⋆ R) m' → Q (0#64, ()) m') ∧
        (ret ≠ 0#64 → cap.toNat ≤ cs.length → es.length = cs.length * nvars.toNat →
          ar.Conserves ar' (fun _ => False) dP →
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzMpolyBufAt ret nvars.toNat 0 cs es) dP ⋆ R) m' → Q (ret, ()) m')

/-- `fmpz_mpoly_push_term(arena, p, coeff, exp) -> {0, 1}`: appends `(coeff, exp)` to raw `p`. -/
def fmpzMpolyPushTermSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, coeffH, expPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzMpoly) (c : Int) (alloc : Nat)
      (expWs : List (BitVec 32)) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st coeffH c ∧ expWs.length = P.nvars ∧
      (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolyRawAtCap st pPtr P alloc) dP ⋆
       optExpArrayAt expPtr P.nvars expWs ⋆ R) m ∧
      let P' : FmpzMpoly := ⟨P.nvars, P.terms ++ [⟨c, expWs.map BitVec.toNat⟩]⟩
      ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyRawAtCap st pPtr P' alloc') dP' ⋆
           optExpArrayAt expPtr P.nvars expWs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → dP' = dP →
          (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyRawAtCap st pPtr P alloc) dP ⋆
           optExpArrayAt expPtr P.nvars expWs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_zero(p)`: sets `p->length = 0`, preserving `nvars`, `alloc`, and domain. -/
def fmpzMpolyZeroSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (nv alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧
    (WithDom (FmpzMpolySlotCapNv pPtr nv alloc) dP ⋆ R) m ∧
    ∀ m', (WithDom (FmpzMpolyAtCap st pPtr (mpolyZero nv) alloc) dP ⋆ R) m' → Q () m'

/-- `fmpz_mpoly_one(arena, p) -> {0, 1}`: sets `p = 1` (preserving `p->nvars`, zero-realloc when
`1 ≤ alloc`). -/
def fmpzMpolyOneSpec : Spec [i64, i64] [i64] := fun (arenaPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (nv alloc : Nat) (dP : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolySlotCapNv pPtr nv alloc) dP ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
      (1 ≤ alloc → rc = 1#64 ∧ ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzMpolyAtCap st pPtr (mpolyOne nv) alloc') dP' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzMpolySlotCapNv pPtr nv alloc') dP' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_set_si(ctx, p, v) -> {0, 1}`: sets `p = v` (constant polynomial). -/
def fmpzMpolySetSiSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, pPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (nv alloc : Nat) (dP : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolySlotCapNv pPtr nv alloc) dP ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dP' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         WithDom (FmpzMpolyAtCap st' pPtr (mpolyConstSpec nv v.toInt) alloc') dP' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         WithDom (FmpzMpolySlotCapNv pPtr nv alloc') dP' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`, zero-realloc when
`res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
def fmpzMpolySetSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (nvRes allocRes allocA : Nat)
    (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆
     FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      ((resPtr = aPtr ∨ (nvRes = A.nvars ∧ A.terms.length ≤ allocRes)) →
        rc = 1#64 ∧ ar' = ar ∧ dRes' = dRes ∧ allocRes' = allocRes) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzMpolyUnaryCapPost st resPtr aPtr A A allocRes' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzMpolyUnaryCapFail st resPtr aPtr A allocRes' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpz_mpoly_is_zero(p) -> 1` iff `P.terms = []`. -/
def fmpzMpolyIsZeroSpec : Spec [i64] [i64] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpzMpolyAt st pPtr P ⋆ R) m ∧
    Q (if P.terms = [] then 1#64 else 0#64, ()) m

/-- `fmpz_mpoly_is_one(pool, p) -> 1` iff `P = mpolyOne P.nvars`. -/
def fmpzMpolyIsOneSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ FmpzMpolyAt st pPtr P ⋆ R) m ∧
    Q (if P = mpolyOne P.nvars then 1#64 else 0#64, ()) m

/-- `fmpz_mpoly_equal(pool, a, b) -> 1` iff `A = B` (disjoint `a ≠ b`). -/
def fmpzMpolyEqualDisjSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ A.nvars < 2 ^ 64 ∧ B.nvars < 2 ^ 64 ∧
    (BiPool.At poolPtr st ⋆ FmpzMpolyAt st aPtr A ⋆ FmpzMpolyAt st bPtr B ⋆ R) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m

/-- `fmpz_mpoly_equal(pool, a, a) -> 1` (aliased `a = b`). -/
def fmpzMpolyEqualSelfSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (st : PoolState) (A : FmpzMpoly) (R : Mem 64 → Prop),
    aPtr = bPtr ∧ st.Wf ∧ A.nvars < 2 ^ 64 ∧
    (BiPool.At poolPtr st ⋆ FmpzMpolyAt st aPtr A ⋆ R) m ∧
    Q (1#64, ()) m

/-- Dual-mode `fmpz_mpoly_equal` contract (`a ≠ b` ∨ `a = b`). -/
def fmpzMpolyEqualSpec : Spec [i64, i64, i64] [i64] :=
  fmpzMpolyEqualDisjSpec.or fmpzMpolyEqualSelfSpec

/-- `fmpz_mpoly_content(pool, p) -> h`: `BI_OOM` or handle denoting `(mpolyContentSpec P : Int)`,
preserving exact backing capacity `alloc` and byte domain `dP`. -/
def fmpzMpolyContentSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzMpoly) (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ WithDom (FmpzMpolyAtCap st pPtr P alloc) dP ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (mpolyContentSpec P : Int)) →
      (BiPool.At poolPtr st' ⋆ WithDom (FmpzMpolyAtCap st' pPtr P alloc) dP ⋆ R) m' →
        Q (res, ()) m'

/-- `fmpz_mpoly_scalar_divexact_fmpz(pool, p, c) -> {0, 1}`: in-place exact division by `c ≠ 0`. -/
def fmpzMpolyScalarDivexactFmpzSpec : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, pPtr, cH, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzMpoly) (c : Int) (alloc : Nat) (dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st cH c ∧ (c ≠ 0 → ∀ t ∈ P.terms, c ∣ t.coeff) ∧
      (BiPool.At poolPtr st ⋆ WithDom (FmpzMpolyAtCap st pPtr P alloc) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → c ≠ 0 →
          (BiPool.At poolPtr st' ⋆
           WithDom (FmpzMpolyAtCap st' pPtr (mpolyScalarDivSpec P c) alloc) dP ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆
           WithDom (FmpzMpolySlotCapNv pPtr P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_sort_combine(ctx, p) -> {0, 1}`: in-place merge-sort + combine + zero-strip
producing `mpolyCanon P` while reclaiming all scratch (`ar' = ar`, `dP' = dP`, `alloc' = alloc`). -/
def fmpzMpolySortCombineSpec : Spec [i64, i64] [i64] := fun (ctxPtr, pPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzMpoly)
    (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     WithDom (FmpzMpolyRawAtCap st pPtr P alloc) dP ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpzMpolyAtCap st' pPtr (mpolyCanon P) alloc) dP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpzMpolySlotCapNv pPtr P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Ring Arithmetic & Algebraic `fmpz_mpoly` Contracts (`22`–`31`) -/

/-- `fmpz_mpoly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A` (`res = a` or `res ≠ a`),
zero-realloc when `res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
def fmpzMpolyNegSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
    (nvRes allocRes allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      ((resPtr = aPtr ∨ (nvRes = A.nvars ∧ A.terms.length ≤ allocRes)) →
        ar' = ar ∧ dRes' = dRes ∧ allocRes' = allocRes) →
      (rc = 1#64 →
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpzMpolyUnaryCapPost st' resPtr aPtr A (mpolyNeg A) allocRes' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpzMpolyUnaryCapFail st' resPtr aPtr A allocRes' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpz_mpoly_addsub(ctx, res, a, b, is_sub) -> {0, 1}`: aliasing-safe `A + B` / `A - B`. -/
def fmpzMpolyAddsubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, isSub, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m ∧
      let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe `MpolyCtxPtrs` + `BinCap` mode of `fmpz_mpoly_add`. -/
def fmpzMpolyAddCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B (mpolyAdd A B) allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- Disjoint `fmpz_mpoly_add` contract (`A.nvars < 2 ^ 64`). -/
def fmpzMpolyAddDisjSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧ A.nvars < 2 ^ 64 ∧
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

/-- Dual-mode `fmpz_mpoly_add` contract (disjoint ∨ aliasing-safe `BinCap`). -/
def fmpzMpolyAddFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyAddDisjSpec.or fmpzMpolyAddCapSpec

/-- Aliasing-safe `MpolyCtxPtrs` + `BinCap` mode of `fmpz_mpoly_sub`. -/
def fmpzMpolySubCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B (mpolySub A B) allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- Disjoint `fmpz_mpoly_sub` contract (`A.nvars < 2 ^ 64`). -/
def fmpzMpolySubDisjSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧ A.nvars < 2 ^ 64 ∧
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

/-- Dual-mode `fmpz_mpoly_sub` contract (disjoint ∨ aliasing-safe `BinCap`). -/
def fmpzMpolySubFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolySubDisjSpec.or fmpzMpolySubCapSpec

/-- Aliasing-safe `MpolyCtxPtrs` + `BinCap` mode of `fmpz_mpoly_mul`. -/
def fmpzMpolyMulCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B (mpolyMul A B) allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB
             dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- Disjoint `fmpz_mpoly_mul` contract (`A.nvars < 2 ^ 64`). -/
def fmpzMpolyMulDisjSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧ A.nvars < 2 ^ 64 ∧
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

/-- Dual-mode `fmpz_mpoly_mul` contract (disjoint ∨ aliasing-safe `BinCap`). -/
def fmpzMpolyMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyMulDisjSpec.or fmpzMpolyMulCapSpec

/-- `fmpz_mpoly_mul_term(ctx, res, a, coeff, exp) -> {0, 1}`: multiplies `A` by `(c * x^exp)`. -/
def fmpzMpolyMulTermSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, coeffH, expPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (c : Int)
      (allocRes allocA : Nat) (expWs : List (BitVec 32))
      (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st coeffH c ∧ expWs.length = A.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R) m ∧
      let Res := mpolyMulTermSpec A c (expWs.map BitVec.toNat)
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolyAtCap st' resPtr Res allocRes') dRes' ⋆
           WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
           optExpArrayAt expPtr A.nvars expWs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolySlotCap resPtr allocRes') dRes' ⋆
           WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
           optExpArrayAt expPtr A.nvars expWs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_divexact(ctx, q, a, b) -> {0, 1}`: aliasing-safe exact division `Qp * B = A`. -/
def fmpzMpolyDivexactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocQ allocA allocB : Nat) (dQ dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocQ' : Nat)
        (dQ' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dQ dQ' →
        (rc = 1#64 →
          ∀ Qp : FmpzMpoly, B.terms ≠ [] → Qp.nvars = A.nvars → mpolyMul Qp B = A →
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzMpolyBinCapPost st' qPtr aPtr bPtr A B Qp allocQ' allocA allocB
               dQ' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyBinCapFail st' qPtr aPtr bPtr A B allocQ' allocA allocB
             dQ' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- Disjoint `fmpz_mpoly_divrem_ideal_monic` contract (`F.nvars < 2 ^ 64`). -/
def fmpzMpolyDivremIdealDisjSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
      (dQ dRem : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars < 2 ^ 64 ∧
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

/-- In-place (`r = f`, `q = NULL`) mode of `fmpz_mpoly_divrem_ideal_monic` (used by `CaField`). -/
def fmpzMpolyDivremIdealInplaceSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
      (dF : BitVec 64 → Prop) (R : Mem 64 → Prop),
      qPtr = 0#64 ∧ rPtr = fPtr ∧ st.Wf ∧ ar.Wf ∧ F.nvars < 2 ^ 64 ∧
      Gs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g) ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzMpolyAt st fPtr F) dF ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dF' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dF dF' →
        (rc = 1#64 →
          ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly), mpolyDivremIdealSpec Qs Rem F Gs →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolyAt st' fPtr Rem) dF' ⋆
             FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ WithDom (FmpzMpolySlot fPtr) dF' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_divrem_ideal_monic` contract (disjoint ∨ in-place `r = f`). -/
def fmpzMpolyDivremIdealMonicFullSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fmpzMpolyDivremIdealDisjSpec.or fmpzMpolyDivremIdealInplaceSpec

/-- `fmpz_mpoly_primitive_part_inplace(pool, p) -> {0, 1}`: in-place positive-lead primitive
part (`k * P' = P` for nonzero `k`). -/
def fmpzMpolyPrimitivePartInplaceSpec : Spec [i64, i64] [i64] :=
  fun (poolPtr, pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzMpoly) (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ WithDom (FmpzMpolyAtCap st pPtr P alloc) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ P' : FmpzMpoly,
            P'.nvars = P.nvars →
            (P.terms = [] → P' = P) →
            (P.terms ≠ [] → P'.terms ≠ [] ∧
              (match P'.terms with | t :: _ => 0 < t.coeff | [] => False)) →
            (∃ k : Int, k ≠ 0 ∧ mpolyScaleSpec k P' = P) →
            (BiPool.At poolPtr st' ⋆ WithDom (FmpzMpolyAtCap st' pPtr P' alloc) dP ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆
           WithDom (FmpzMpolySlotCapNv pPtr P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_gcd_univar(ctx, g, a, b) -> {0, 1}`: heuristic univariate PRS GCD candidate
(checked by exact `fmpz_mpoly_divexact` in `fmpz_mpoly_q_canonicalise`). -/
def fmpzMpolyGcdUnivarSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, gPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (allocG allocA allocB : Nat) (dG dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocG' : Nat)
        (dG' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dG dG' →
        (rc = 1#64 →
          ∀ G : FmpzMpoly,
            G.nvars = 1 → G.terms ≠ [] →
            (match G.terms with | t :: _ => 0 < t.coeff | [] => False) →
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpzMpolyAtCap st' gPtr G allocG') dG' ⋆
             WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
             WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolySlotCap gPtr allocG') dG' ⋆
           WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. Multivariate Rational Function (`fmpz_mpoly_q`) Contracts (`32`–`43`) -/

/-- `fmpz_mpoly_q_is_zero(x) -> 1` iff `X.num.terms = []`. -/
def fmpzMpolyQIsZeroSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (X : FmpzMpolyQ) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpzMpolyQAt st xPtr X ⋆ R) m ∧
    Q (if X.num.terms = [] then 1#64 else 0#64, ()) m

/-- `fmpz_mpoly_q_zero(arena, x) -> {0, 1}`: sets `x = 0 / 1` (preserving `x->num.nvars`). -/
def fmpzMpolyQZeroSpec : Spec [i64, i64] [i64] := fun (arenaPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (nv : Nat) (dX : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolyQSlotNv xPtr nv) dX ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dX' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzMpolyQAt st xPtr ⟨mpolyZero nv, mpolyOne nv⟩) dX' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpz_mpoly_q_one(arena, x) -> {0, 1}`: sets `x = 1 / 1` (preserving `x->num.nvars`). -/
def fmpzMpolyQOneSpec : Spec [i64, i64] [i64] := fun (arenaPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (nv : Nat) (dX : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolyQSlotNv xPtr nv) dX ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dX' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzMpolyQAt st xPtr ⟨mpolyOne nv, mpolyOne nv⟩) dX' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpz_mpoly_q_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`. -/
def fmpzMpolyQSetSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ) (dRes dA : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ FmpzMpolyQUnaryPre st resPtr aPtr A dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzMpolyQUnaryPost st resPtr aPtr A A dRes' dA ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzMpolyQUnaryFail st resPtr aPtr A dRes' dA ⋆ R) m' → Q (0#64, ()) m')

/-- `MpolyCtxPtrs` mode of `fmpz_mpoly_q_canonicalise`. -/
def fmpzMpolyQCanonicalisePtrsSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (X : FmpzMpolyQ)
    (dX : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ WithDom (FmpzMpolyQRawAt st xPtr X) dX ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dX' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
      (rc = 1#64 →
        ∀ X' : FmpzMpolyQ, mpolyQEquiv X' X →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolyQAt st' xPtr X') dX' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_canonicalise` contract (`Spec/Poly.lean` ∨ `MpolyCtxPtrs`). -/
def fmpzMpolyQCanonicaliseFullSpec : Spec [i64, i64] [i64] :=
  fmpzMpolyQCanonicaliseSpec.or fmpzMpolyQCanonicalisePtrsSpec

/-- `fmpz_mpoly_q_alloc_temp(arena, nvars) -> ptr`: allocates fresh empty `fmpz_mpoly_q_t`. -/
def fmpzMpolyQAllocTempSpec : Spec [i64, i64] [i64] := fun (arenaPtr, nvars, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    ∀ (ret : BitVec 64) (ar' : ArenaState) (dQ : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (ret = 0#64 → ar' = ar → (FlintArenaAt arenaPtr ar ⋆ R) m' → Q (0#64, ()) m') ∧
      (ret ≠ 0#64 → ar.Conserves ar' (fun _ => False) dQ →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzMpolyQEmptySlotNv ret nvars.toNat) dQ ⋆ R) m' → Q (ret, ()) m')

/-- `fmpz_mpoly_q_addsub(ctx, res, a, b, is_sub) -> {0, 1}`: aliasing-safe `A ± B`. -/
def fmpzMpolyQAddsubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, isSub, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        if isSub = 0#64 then
          ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
        else
          ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe mode of `fmpz_mpoly_q_add` (all 5 pointer-equality modes). -/
def fmpzMpolyQAddAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_add` contract (`Spec/Poly.lean` ∨ aliasing-safe). -/
def fmpzMpolyQAddFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyQAddSpec.or fmpzMpolyQAddAliasSpec

/-- Aliasing-safe mode of `fmpz_mpoly_q_sub` (all 5 pointer-equality modes). -/
def fmpzMpolyQSubAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m ∧
      let raw : FmpzMpolyQ :=
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_sub` contract (`Spec/Poly.lean` ∨ aliasing-safe). -/
def fmpzMpolyQSubFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyQSubSpec.or fmpzMpolyQSubAliasSpec

/-- Aliasing-safe mode of `fmpz_mpoly_q_mul` (all 5 pointer-equality modes). -/
def fmpzMpolyQMulAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_mul` contract (`Spec/Poly.lean` ∨ aliasing-safe). -/
def fmpzMpolyQMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyQMulSpec.or fmpzMpolyQMulAliasSpec

/-- Aliasing-safe mode of `fmpz_mpoly_q_inv` (`res = a` or `res ≠ a`). -/
def fmpzMpolyQInvAliasSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ) (dRes dA : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQUnaryPre st resPtr aPtr A dRes dA ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨A.den, A.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, A.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQUnaryPost st' resPtr aPtr A Out dRes' dA ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQUnaryFail st' resPtr aPtr A dRes' dA ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_inv` contract (`Spec/Poly.lean` ∨ aliasing-safe). -/
def fmpzMpolyQInvFullSpec : Spec [i64, i64, i64] [i64] :=
  fmpzMpolyQInvSpec.or fmpzMpolyQInvAliasSpec

/-- Aliasing-safe mode of `fmpz_mpoly_q_div` (all 5 pointer-equality modes). -/
def fmpzMpolyQDivAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m ∧
      let raw : FmpzMpolyQ := ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Out : FmpzMpolyQ, B.num.terms ≠ [] → mpolyQEquiv Out raw →
            (FlintPolyCtxAt ctxPtr st' ar' ⋆
             FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_mpoly_q_div` contract (`Spec/Poly.lean` ∨ aliasing-safe). -/
def fmpzMpolyQDivFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzMpolyQDivSpec.or fmpzMpolyQDivAliasSpec

/-! ## 6. Exact `43`-Row `flintFmpzMpolyFullSpecs` Table & Capability Accessors -/

/-- Full `43`-row `SpecEntry` table matching `flintFmpzMpoly_fns` declaration order verbatim. -/
def flintFmpzMpolyFullSpecs : List SpecEntry :=
  [ ⟨"fmpz_mpoly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩
  , ⟨"mpoly_exp_cmp", [i64, i64, i64], [i64], mpolyExpCmpFullSpec, false⟩
  , ⟨"mpoly_exp_copy", [i64, i64, i64], [], mpolyExpCopySpec, false⟩
  , ⟨"mpoly_exp_zero", [i64, i64], [], mpolyExpZeroSpec, false⟩
  , ⟨"mpoly_exp_is_zero", [i64, i64], [i64], mpolyExpIsZeroSpec, false⟩
  , ⟨"mpoly_exp_divides", [i64, i64, i64], [i64], mpolyExpDividesSpec, false⟩
  , ⟨"mpoly_exp_add", [i64, i64, i64, i64], [i64], mpolyExpAddSpec, false⟩
  , ⟨"mpoly_exp_sub", [i64, i64, i64, i64], [], mpolyExpSubSpec, false⟩
  , ⟨"fmpz_mpoly_fit_length", [i64, i64, i64], [i64], fmpzMpolyFitLengthSpec, false⟩
  , ⟨"fmpz_mpoly_alloc_temp", [i64, i64, i64], [i64], fmpzMpolyAllocTempSpec, false⟩
  , ⟨"fmpz_mpoly_push_term", [i64, i64, i64, i64], [i64], fmpzMpolyPushTermSpec, false⟩
  , ⟨"fmpz_mpoly_zero", [i64], [], fmpzMpolyZeroSpec, false⟩
  , ⟨"fmpz_mpoly_one", [i64, i64], [i64], fmpzMpolyOneSpec, false⟩
  , ⟨"fmpz_mpoly_set_si", [i64, i64, i64], [i64], fmpzMpolySetSiSpec, false⟩
  , ⟨"fmpz_mpoly_set", [i64, i64, i64], [i64], fmpzMpolySetSpec, false⟩
  , ⟨"fmpz_mpoly_is_zero", [i64], [i64], fmpzMpolyIsZeroSpec, false⟩
  , ⟨"fmpz_mpoly_is_one", [i64, i64], [i64], fmpzMpolyIsOneSpec, false⟩
  , ⟨"fmpz_mpoly_equal", [i64, i64, i64], [i64], fmpzMpolyEqualSpec, false⟩
  , ⟨"fmpz_mpoly_content", [i64, i64], [i64], fmpzMpolyContentSpec, false⟩
  , ⟨"fmpz_mpoly_scalar_divexact_fmpz", [i64, i64, i64], [i64],
      fmpzMpolyScalarDivexactFmpzSpec, false⟩
  , ⟨"fmpz_mpoly_sort_combine", [i64, i64], [i64], fmpzMpolySortCombineSpec, false⟩
  , ⟨"fmpz_mpoly_neg", [i64, i64, i64], [i64], fmpzMpolyNegSpec, false⟩
  , ⟨"fmpz_mpoly_addsub", [i64, i64, i64, i64, i64], [i64], fmpzMpolyAddsubSpec, false⟩
  , ⟨"fmpz_mpoly_add", [i64, i64, i64, i64], [i64], fmpzMpolyAddFullSpec, false⟩
  , ⟨"fmpz_mpoly_sub", [i64, i64, i64, i64], [i64], fmpzMpolySubFullSpec, false⟩
  , ⟨"fmpz_mpoly_mul", [i64, i64, i64, i64], [i64], fmpzMpolyMulFullSpec, false⟩
  , ⟨"fmpz_mpoly_mul_term", [i64, i64, i64, i64, i64], [i64], fmpzMpolyMulTermSpec, false⟩
  , ⟨"fmpz_mpoly_divexact", [i64, i64, i64, i64], [i64], fmpzMpolyDivexactSpec, false⟩
  , ⟨"fmpz_mpoly_divrem_ideal_monic", [i64, i64, i64, i64, i64, i64], [i64],
      fmpzMpolyDivremIdealMonicFullSpec, false⟩
  , ⟨"fmpz_mpoly_primitive_part_inplace", [i64, i64], [i64],
      fmpzMpolyPrimitivePartInplaceSpec, false⟩
  , ⟨"fmpz_mpoly_gcd_univar", [i64, i64, i64, i64], [i64], fmpzMpolyGcdUnivarSpec, false⟩
  , ⟨"fmpz_mpoly_q_is_zero", [i64], [i64], fmpzMpolyQIsZeroSpec, false⟩
  , ⟨"fmpz_mpoly_q_zero", [i64, i64], [i64], fmpzMpolyQZeroSpec, false⟩
  , ⟨"fmpz_mpoly_q_one", [i64, i64], [i64], fmpzMpolyQOneSpec, false⟩
  , ⟨"fmpz_mpoly_q_set", [i64, i64, i64], [i64], fmpzMpolyQSetSpec, false⟩
  , ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64], fmpzMpolyQCanonicaliseFullSpec, false⟩
  , ⟨"fmpz_mpoly_q_alloc_temp", [i64, i64], [i64], fmpzMpolyQAllocTempSpec, false⟩
  , ⟨"fmpz_mpoly_q_addsub", [i64, i64, i64, i64, i64], [i64], fmpzMpolyQAddsubSpec, false⟩
  , ⟨"fmpz_mpoly_q_add", [i64, i64, i64, i64], [i64], fmpzMpolyQAddFullSpec, false⟩
  , ⟨"fmpz_mpoly_q_sub", [i64, i64, i64, i64], [i64], fmpzMpolyQSubFullSpec, false⟩
  , ⟨"fmpz_mpoly_q_mul", [i64, i64, i64, i64], [i64], fmpzMpolyQMulFullSpec, false⟩
  , ⟨"fmpz_mpoly_q_inv", [i64, i64, i64], [i64], fmpzMpolyQInvFullSpec, false⟩
  , ⟨"fmpz_mpoly_q_div", [i64, i64, i64, i64], [i64], fmpzMpolyQDivFullSpec, false⟩
  ]

/-- Closed specification environment for `flintFmpzMpolyMod` (`44` BigNum OOM + `43` mpoly). -/
abbrev flintFmpzMpolyFullEnv : Env := Env.ofTable (bigNumOomSpecs ++ flintFmpzMpolyFullSpecs)

end

public section

theorem flintFmpzMpolyFullSpecs_nodup :
    ((bigNumOomSpecs ++ flintFmpzMpolyFullSpecs).map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem has_fmpz_mpoly_q_canonicalise_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicaliseSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64], fmpzMpolyQCanonicaliseFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_q_add_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_add" fmpzMpolyQAddSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_add", [i64, i64, i64, i64], [i64], fmpzMpolyQAddFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_q_sub_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_sub" fmpzMpolyQSubSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_sub", [i64, i64, i64, i64], [i64], fmpzMpolyQSubFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_q_mul_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_mul" fmpzMpolyQMulSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_mul", [i64, i64, i64, i64], [i64], fmpzMpolyQMulFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_q_inv_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_inv" fmpzMpolyQInvSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_inv", [i64, i64, i64], [i64], fmpzMpolyQInvFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_q_div_poly {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_div" fmpzMpolyQDivSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_div", [i64, i64, i64, i64], [i64], fmpzMpolyQDivFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_left

theorem has_fmpz_mpoly_arena_alloc {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_cmp_full {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_cmp" mpolyExpCmpFullSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_cmp", [i64, i64, i64], [i64], mpolyExpCmpFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_cmp {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec :=
  (has_mpoly_exp_cmp_full h).of_le Spec.le_or_left

theorem has_mpoly_exp_cmp_self {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_cmp" mpolyExpCmpSelfSpec :=
  (has_mpoly_exp_cmp_full h).of_le Spec.le_or_right

theorem has_mpoly_exp_copy_full {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_copy" mpolyExpCopySpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_copy", [i64, i64, i64], [], mpolyExpCopySpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_copy_disj {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
  (has_mpoly_exp_copy_full h).of_le Spec.le_or_left

theorem has_mpoly_exp_copy_self {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_copy" mpolyExpCopySelfSpec :=
  (has_mpoly_exp_copy_full h).of_le Spec.le_or_right

theorem has_mpoly_exp_zero {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_zero", [i64, i64], [], mpolyExpZeroSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_is_zero {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_is_zero", [i64, i64], [i64], mpolyExpIsZeroSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_divides {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_divides", [i64, i64, i64], [i64], mpolyExpDividesSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_add_full {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_add" mpolyExpAddSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_add", [i64, i64, i64, i64], [i64], mpolyExpAddSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_mpoly_exp_add_disj {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_add" mpolyExpAddDisjSpec :=
  (has_mpoly_exp_add_full h).of_le Spec.le_or_left

theorem has_mpoly_exp_add_same_ab {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_add" mpolyExpAddSameABSpec :=
  (has_mpoly_exp_add_full h).of_le Spec.le_or_right

theorem has_mpoly_exp_sub {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "mpoly_exp_sub" mpolyExpSubSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"mpoly_exp_sub", [i64, i64, i64, i64], [], mpolyExpSubSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_fit_length {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_fit_length", [i64, i64, i64], [i64], fmpzMpolyFitLengthSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_alloc_temp {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_alloc_temp", [i64, i64, i64], [i64], fmpzMpolyAllocTempSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_push_term {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_push_term", [i64, i64, i64, i64], [i64], fmpzMpolyPushTermSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_one {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_one", [i64, i64], [i64], fmpzMpolyOneSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_set {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_set", [i64, i64, i64], [i64], fmpzMpolySetSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_is_one {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_is_one", [i64, i64], [i64], fmpzMpolyIsOneSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_equal_full {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_equal", [i64, i64, i64], [i64], fmpzMpolyEqualSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_equal_disj {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualDisjSpec :=
  (has_fmpz_mpoly_equal_full h).of_le Spec.le_or_left

theorem has_fmpz_mpoly_equal_self {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualSelfSpec :=
  (has_fmpz_mpoly_equal_full h).of_le Spec.le_or_right

theorem has_fmpz_mpoly_content {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_content", [i64, i64], [i64], fmpzMpolyContentSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_scalar_divexact_fmpz {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_scalar_divexact_fmpz", [i64, i64, i64], [i64],
        fmpzMpolyScalarDivexactFmpzSpec, false⟩ ∈ flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_sort_combine {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_sort_combine", [i64, i64], [i64], fmpzMpolySortCombineSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_neg {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_neg", [i64, i64, i64], [i64], fmpzMpolyNegSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_addsub {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_addsub", [i64, i64, i64, i64, i64], [i64], fmpzMpolyAddsubSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_add_cap {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_add" fmpzMpolyAddCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_add", [i64, i64, i64, i64], [i64], fmpzMpolyAddFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_mpoly_sub_cap {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_sub", [i64, i64, i64, i64], [i64], fmpzMpolySubFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_mpoly_mul_cap {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_mul", [i64, i64, i64, i64], [i64], fmpzMpolyMulFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_mpoly_mul_term {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_mul_term", [i64, i64, i64, i64, i64], [i64], fmpzMpolyMulTermSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_divexact {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_divexact", [i64, i64, i64, i64], [i64], fmpzMpolyDivexactSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_primitive_part_inplace {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_primitive_part_inplace" fmpzMpolyPrimitivePartInplaceSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_primitive_part_inplace", [i64, i64], [i64],
        fmpzMpolyPrimitivePartInplaceSpec, false⟩ ∈ flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_gcd_univar {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_gcd_univar", [i64, i64, i64, i64], [i64], fmpzMpolyGcdUnivarSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_q_zero {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_zero", [i64, i64], [i64], fmpzMpolyQZeroSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_q_set {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_set", [i64, i64, i64], [i64], fmpzMpolyQSetSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_q_canonicalise_ptrs {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64], fmpzMpolyQCanonicaliseFullSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_mpoly_q_alloc_temp {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_alloc_temp", [i64, i64], [i64], fmpzMpolyQAllocTempSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

theorem has_fmpz_mpoly_q_addsub {Γ : Env} (h : Γ.Sat flintFmpzMpolyFullSpecs) :
    Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzMpolyFullSpecs] :
      ⟨"fmpz_mpoly_q_addsub", [i64, i64, i64, i64, i64], [i64], fmpzMpolyQAddsubSpec, false⟩ ∈
        flintFmpzMpolyFullSpecs) rfl

end

end LeanQbe.T.Examples.Flint.Spec
