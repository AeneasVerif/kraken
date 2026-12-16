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
# Full WP Specifications for FLINT `fmpz_poly` (`Flint/Spec/FmpzPolyFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic contracts for all `36` functions in
`Flint/Src/FmpzPoly.lean`:
* Reuses `Spec/Poly.lean`'s `ArenaState`, `WithDom`, `FmpzPoly{BufAt,SlotCap,RawAtCap,AtCap}` and
  all `23` exported `fmpzPolySpecs` verbatim.
* Adds capacity-and-domain-preserving read-only operand modes (`FmpzPolyUnaryCap*`,
  `FmpzPolyBinCap*`, `Spec.or` dual-mode wrappers) so internal mark/release frames in `gcd`,
  `gcd_modular`, `cyclotomic`, and `resultant` preserve exact backing capacity and byte domains.
* Adds exact contracts for the `13` additional `fmpz_poly` functions (`pow_bi`, `one`, `set_si`,
  `nmod_pow`, `is_prime31`, `bi_mod_p`, `nmod_gcd`, `gcd_modular`, `power_sums_naive`,
  `power_sums_to_poly`, `mulmod_monic`, `composed_pow_monic`, `composed_op_monic`).
* Exports the exact `36`-row `flintFmpzPolyFullSpecs` table aligned 1-to-1 with
  `flintFmpzPoly_fns`, `flintFmpzPolyFullEnv`, `sat_fmpzPolySpecs_of_full`, and `has_*` accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Newton–Girard Spec Helpers & Capacity-Preserving Aliasing Bundles -/

/-- Explicit-pointer form of `FlintPolyCtxAt` preserving `poolPtr` and `arenaPtr` across calls
(required whenever callers cache `pool = ctx->pool; arena = ctx->arena;` across `ctx` callees). -/
def FlintPolyCtxPtrs (ctxPtr poolPtr arenaPtr : BitVec 64) (st : PoolState)
    (ar : ArenaState) : Mem 64 → Prop :=
  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
  BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar

/-- Exact integer sum `∑_{k < n} f k` (pure spec copy, zero `Proofs` import). -/
def zPolyIntSumSpec (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => zPolyIntSumSpec f n + f n

/-- Structural fuel-indexed helper for `zPolyPowerSumSpec` (avoids WF `_unsafe_rec`). -/
def zPolyPowerSumSpecAux (p : FmpzPoly) : Nat → Nat → Int
  | 0, _ => ((p.length - 1 : Nat) : Int)
  | _, 0 => ((p.length - 1 : Nat) : Int)
  | fuel + 1, k + 1 =>
    let d := p.length - 1
    let jLim := min k d
    let s := zPolyIntSumSpec
      (fun j => p.getD (d - (j + 1)) 0 * zPolyPowerSumSpecAux p fuel (k - j)) jLim
    let extra : Int := if k + 1 ≤ d then ((k + 1 : Nat) : Int) * p.getD (d - (k + 1)) 0 else 0
    Int.neg (s + extra)

/-- Pure-integer Newton–Girard power sums of a monic integer polynomial `p`. -/
def zPolyPowerSumSpec (p : FmpzPoly) (k : Nat) : Int :=
  zPolyPowerSumSpecAux p k k

/-- Companion matrix `C_A` of monic `A ∈ Q[x]` (pure spec copy matching `companionMat`). -/
def companionMatSpec (A : FmpqPoly) : FmpqMat :=
  let m := A.length - 1
  FmpqMat.ofFn m m fun i j =>
    if i + 1 < m then (if j = i + 1 then 1 else 0)
    else -(A.getD j 0)

/-- Rational matrix power `M^e` (pure spec copy matching `qMatPow`). -/
def qMatPowSpec (M : FmpqMat) : Nat → FmpqMat
  | 0 => qMatOne M.rows
  | k + 1 => qMatMul M (qMatPowSpec M k)

/-- Kronecker sum `A ⊕ B = A ⊗ I_n + I_m ⊗ B` (pure spec copy matching `kroneckerSum`). -/
def kroneckerSumSpec (A B : FmpqMat) : FmpqMat :=
  let m := A.rows; let n := B.rows
  FmpqMat.ofFn (m * n) (m * n) fun r c =>
    let i1 := r / n; let i2 := r % n
    let j1 := c / n; let j2 := c % n
    (if i2 = j2 then A.get i1 j1 else 0) + (if i1 = j1 then B.get i2 j2 else 0)

/-- Kronecker product `A ⊗ B` (pure spec copy matching `kroneckerProd`). -/
def kroneckerProdSpec (A B : FmpqMat) : FmpqMat :=
  let m := A.rows; let n := B.rows
  FmpqMat.ofFn (m * n) (m * n) fun r c =>
    A.get (r / n) (c / n) * B.get (r % n) (c % n)

/-- Capacity-and-domain-preserving read-only operand of a unary `fmpz_poly` op (`res ≠ a`). -/
def FmpzPolyUnaryCapRest (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly)
    (allocA : Nat) (dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then emp else WithDom (FmpzPolyAtCap st aPtr A allocA) dA

/-- Capacity-and-domain-preserving aliasing-safe unary `fmpz_poly` precondition bundle. -/
def FmpzPolyUnaryCapPre (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then WithDom (FmpzPolyAtCap st resPtr A alloc) dRes
  else WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA

/-- Capacity-and-domain-preserving aliasing-safe unary `fmpz_poly` success postcondition bundle. -/
def FmpzPolyUnaryCapPost (st : PoolState) (resPtr aPtr : BitVec 64) (A Res : FmpzPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆
  FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Capacity-and-domain-preserving aliasing-safe unary `fmpz_poly` failure postcondition bundle. -/
def FmpzPolyUnaryCapFail (st : PoolState) (resPtr aPtr : BitVec 64) (A : FmpzPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
  FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA

/-- Capacity-and-domain-preserving read-only operands of a binary `fmpz_poly` op. -/
def FmpzPolyBinCapRest (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly)
    (allocA allocB : Nat) (dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then emp else WithDom (FmpzPolyAtCap st bPtr B allocB) dB
  else if resPtr = bPtr then WithDom (FmpzPolyAtCap st aPtr A allocA) dA
  else if aPtr = bPtr then WithDom (FmpzPolyAtCap st aPtr A allocA) dA
  else WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ WithDom (FmpzPolyAtCap st bPtr B allocB) dB

/-- Capacity-and-domain-preserving aliasing-safe binary `fmpz_poly` precondition bundle. -/
def FmpzPolyBinCapPre (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly)
    (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = aPtr then
    if resPtr = bPtr then fun m => A = B ∧ WithDom (FmpzPolyAtCap st resPtr A alloc) dRes m
    else WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB
  else if resPtr = bPtr then
    WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆
    WithDom (FmpzPolyAtCap st aPtr A allocA) dA
  else if aPtr = bPtr then
    fun m => A = B ∧
      (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
       WithDom (FmpzPolyAtCap st aPtr A allocA) dA) m
  else
    WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
    WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
    WithDom (FmpzPolyAtCap st bPtr B allocB) dB

/-- Capacity-and-domain-preserving aliasing-safe binary `fmpz_poly` success postcondition bundle. -/
def FmpzPolyBinCapPost (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B Res : FmpzPoly)
    (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolyAtCap st resPtr Res alloc) dRes ⋆
  FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB

/-- Capacity-and-domain-preserving aliasing-safe binary `fmpz_poly` failure postcondition bundle. -/
def FmpzPolyBinCapFail (st : PoolState) (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly)
    (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
  FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB

/-! ## 2. Capacity-Preserving Dual-Mode Extensions of Exported `fmpz_poly` Specs -/

/-- `fmpz_poly_normalise(p)` preserving exact backing capacity `alloc` and domain `dP`. -/
def fmpzPolyNormaliseCapSpec : Spec [i64] [] := fun (pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧
    (WithDom (FmpzPolyRawAtCap st pPtr cs alloc) dP ⋆ R) m ∧
    ∀ m', (WithDom (FmpzPolyAtCap st pPtr (zPolyNormalise cs) alloc) dP ⋆ R) m' → Q () m'

/-- Dual-mode `fmpz_poly_normalise` contract (`Spec/Poly.lean` + `Cap`/`WithDom`). -/
def fmpzPolyNormaliseFullSpec : Spec [i64] [] :=
  fmpzPolyNormaliseSpec.or fmpzPolyNormaliseCapSpec

/-- `fmpz_poly_set(arena, res, a)` preserving `a`'s capacity and domain (`FmpzPolyUnaryCap*`). -/
def fmpzPolySetCapSpec : Spec [i64, i64, i64] [i64] := fun (arenaPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (alloc allocA : Nat)
    (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆
     FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzPolyUnaryCapPost st resPtr aPtr A A alloc' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         FmpzPolyUnaryCapFail st resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_set` contract. -/
def fmpzPolySetFullSpec : Spec [i64, i64, i64] [i64] :=
  fmpzPolySetSpec.or fmpzPolySetCapSpec

/-- `fmpz_poly_neg(ctx, res, a)` preserving `a`'s capacity/domain & `ctx` pointers. -/
def fmpzPolyNegCapSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzPoly)
    (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpzPolyUnaryCapPost st' resPtr aPtr A (zPolyNeg A) alloc' allocA dRes' dA ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         FmpzPolyUnaryCapFail st' resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
          Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_neg` contract. -/
def fmpzPolyNegFullSpec : Spec [i64, i64, i64] [i64] :=
  fmpzPolyNegSpec.or fmpzPolyNegCapSpec

/-- `fmpz_poly_scalar_mul_fmpz(ctx, res, a, c)` preserving `a`'s capacity/domain & `ctx` ptrs. -/
def fmpzPolyScalarMulFmpzCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, cH, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (c : Int)
      (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st cH c ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapPost st' resPtr aPtr A (zPolyScale c A) alloc' allocA dRes' dA ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
            Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_scalar_mul_fmpz` contract. -/
def fmpzPolyScalarMulFmpzFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzPolyScalarMulFmpzSpec.or fmpzPolyScalarMulFmpzCapSpec

/-- `fmpz_poly_scalar_divexact_fmpz(ctx, res, a, c)` preserving `a`'s capacity/domain, `ctx` ptrs,
AND certifying exact divisibility `zPolyScale c res = A` on `rc = 1`. -/
def fmpzPolyScalarDivexactFmpzCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, cH, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (c : Int)
      (alloc allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st cH c ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 → c ≠ 0 →
          let Qp := zPolyNormalise (A.map fun x => x.ediv c)
          zPolyScale c Qp = A →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapPost st' resPtr aPtr A Qp alloc' allocA dRes' dA ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
            Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_scalar_divexact_fmpz` contract. -/
def fmpzPolyScalarDivexactFmpzFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzPolyScalarDivexactFmpzSpec.or fmpzPolyScalarDivexactFmpzCapSpec

/-- `fmpz_poly_content(pool, p)` preserving exact backing capacity `alloc` and domain `dP`. -/
def fmpzPolyContentCapSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzPoly) (alloc : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At poolPtr st ⋆ WithDom (FmpzPolyAtCap st pPtr P alloc) dP ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyContent P : Int)) →
      (BiPool.At poolPtr st' ⋆ WithDom (FmpzPolyAtCap st' pPtr P alloc) dP ⋆ R) m' →
      Q (res, ()) m'

/-- Dual-mode `fmpz_poly_content` contract. -/
def fmpzPolyContentFullSpec : Spec [i64, i64] [i64] :=
  fmpzPolyContentSpec.or fmpzPolyContentCapSpec

/-- `fmpz_poly_primitive_part(ctx, res, p)` preserving `p`'s capacity/domain & `ctx` ptrs. -/
def fmpzPolyPrimitivePartCapSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
      (alloc allocP : Nat) (dRes dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st resPtr pPtr P alloc allocP dRes dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (P.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapPost st' resPtr pPtr P (zPolyPrimitivePart P)
             alloc' allocP dRes' dP ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' resPtr pPtr P alloc' allocP dRes' dP ⋆ R) m' →
            Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_primitive_part` contract. -/
def fmpzPolyPrimitivePartFullSpec : Spec [i64, i64, i64] [i64] :=
  fmpzPolyPrimitivePartSpec.or fmpzPolyPrimitivePartCapSpec

/-- `fmpz_poly_pseudo_rem(ctx, r, a, b)` preserving `a, b`'s capacities/domains & `ctx` ptrs. -/
def fmpzPolyPseudoRemCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st rPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (min A.length (B.length - 1) ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ P : FmpzPoly, zPolyPseudoRemSpec P A B →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzPolyBinCapPost st' rPtr aPtr bPtr A B P alloc' allocA allocB dRes' dA dB ⋆
             R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' rPtr aPtr bPtr A B alloc' allocA allocB dRes' dA dB ⋆
           R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_pseudo_rem` contract. -/
def fmpzPolyPseudoRemFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzPolyPseudoRemSpec.or fmpzPolyPseudoRemCapSpec

/-- `fmpz_poly_divexact(ctx, q, a, b)` preserving `a, b`'s capacities/domains & `ctx` ptrs. -/
def fmpzPolyDivexactCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, qPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st qPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      let need := if A = [] then 0 else A.length - B.length + 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ Qp : FmpzPoly, B ≠ [] → zPolyMul Qp B = A →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzPolyBinCapPost st' qPtr aPtr bPtr A B Qp alloc' allocA allocB dRes' dA dB ⋆
             R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' qPtr aPtr bPtr A B alloc' allocA allocB dRes' dA dB ⋆
           R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_divexact` contract. -/
def fmpzPolyDivexactFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzPolyDivexactSpec.or fmpzPolyDivexactCapSpec

/-- `fmpz_poly_inflate(arena, res, a, n)` preserving `a`'s capacity and domain. -/
def fmpzPolyInflateCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, resPtr, aPtr, n, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (alloc allocA : Nat)
      (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ n.toNat ∧
      (FlintArenaAt arenaPtr ar ⋆
       FmpzPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m ∧
      let need := if A = [] then 0 else (A.length - 1) * n.toNat + 1
      ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           FmpzPolyUnaryCapPost st resPtr aPtr A (zPolyInflate A n.toNat)
             alloc' allocA dRes' dA ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           FmpzPolyUnaryCapFail st resPtr aPtr A alloc' allocA dRes' dA ⋆ R) m' →
            Q (0#64, ()) m')

/-- Dual-mode `fmpz_poly_inflate` contract. -/
def fmpzPolyInflateFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpzPolyInflateSpec.or fmpzPolyInflateCapSpec

/-! ## 3. Scalar Powering & Constant Constructor Contracts (`pow_bi`, `one`, `set_si`) -/

/-- `fmpz_poly_pow_bi(pool, base, exp) -> h`: `BI_OOM` or handle denoting `zb ^ exp.toNat`. -/
def fmpzPolyPowBiSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, base, exp, ()) m Q _ =>
  ∃ (st : PoolState) (zb : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st base zb ∧
    (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (polyIntPow zb exp.toNat)) →
      (BiPool.At poolPtr st' ⋆ R) m' → Q (res, ()) m'

/-- `fmpz_poly_one(arena, p) -> {0, 1}`: sets `p = 1` with `WithDom`, `Conserves`, and
zero-realloc when `1 ≤ alloc`. -/
def fmpzPolyOneSpec : Spec [i64, i64] [i64] := fun (arenaPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (alloc : Nat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap pPtr alloc) dRes ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzPolyAtCap st pPtr zPolyOne alloc') dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpzPolySlotCap pPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_set_si(ctx, p, v) -> {0, 1}`: sets `p = v` with `WithDom`, `Conserves`, and
zero-realloc when `(if v = 0 then 0 else 1) ≤ alloc`. -/
def fmpzPolySetSiSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, pPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (alloc : Nat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintPolyCtxAt ctxPtr st ar ⋆ WithDom (FmpzPolySlotCap pPtr alloc) dRes ⋆ R) m ∧
    let need := if v = 0#64 then 0 else 1
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
      (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         WithDom (FmpzPolyAtCap st' pPtr (zPolyConst v.toInt) alloc') dRes' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         WithDom (FmpzPolySlotCap pPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Modular Arithmetic & Brown Modular GCD Contracts -/

/-- `fmpz_poly_nmod_pow(base, exp, p) -> base^exp mod p` for `1 < p < 2^32`. -/
def fmpzPolyNmodPowSpec : Spec [i64, i64, i64] [i64] := fun (base, exp, p, ()) m Q _ =>
  1 < p.toNat ∧ p.toNat < 2 ^ 32 ∧
  Q (BitVec.ofNat 64 ((base.toNat ^ exp.toNat) % p.toNat), ()) m

/-- `fmpz_poly_is_prime31(n) -> {0, 1}` (pure read-only predicate for `n < 2^32`). -/
def fmpzPolyIsPrime31Spec : Spec [i64] [i64] := fun (n, ()) m Q _ =>
  n.toNat < 2 ^ 32 ∧ ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m

/-- `fmpz_poly_bi_mod_p(pool, rem_slot, z, p, p_bi) -> r`: `p` on OOM, else `z mod p ∈ [0, p)`. -/
def fmpzPolyBiModPSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, remPtr, z, p, pBi, ()) m Q _ =>
    ∃ (st : PoolState) (zv : Int) (oldRem : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ remPtr ≠ 0#64 ∧ 1 < p.toNat ∧ p.toNat < 2 ^ 31 ∧
      BigInt.Denotes st z zv ∧ BigInt.Denotes st pBi (p.toNat : Int) ∧
      (BiPool.At poolPtr st ⋆ cell64 remPtr oldRem ⋆ R) m ∧
      ∀ (res newRem : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (res = p ∨ (res.toNat < p.toNat ∧ (res.toNat : Int) = zv.emod (p.toNat : Int))) →
        (BiPool.At poolPtr st' ⋆ cell64 remPtr newRem ⋆ R) m' → Q (res, ()) m'

/-- `fmpz_poly_nmod_gcd(a, la, b, lb, p) -> glen`: monic linear combination `g ≡ S*A + T*B (mod p)`
in `(Z/pZ)[x]` (returns `0` if any leading-coeff unit check fails). -/
def fmpzPolyNmodGcdSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, la, bPtr, lb, p, ()) m Q _ =>
    ∃ (aWs bWs : List (BitVec 64)) (R : Mem 64 → Prop),
      1 < p.toNat ∧ p.toNat < 2 ^ 32 ∧
      la.toNat = aWs.length ∧ lb.toNat = bWs.length ∧ lb.toNat ≤ la.toNat ∧ la.toNat < 2 ^ 58 ∧
      (∀ w ∈ aWs, w.toNat < p.toNat) ∧ (∀ w ∈ bWs, w.toNat < p.toNat) ∧
      (array64 aPtr aWs ⋆ array64 bPtr bWs ⋆ R) m ∧
      let A0 : FmpzPoly := aWs.map fun w => (w.toNat : Int)
      let B0 : FmpzPoly := bWs.map fun w => (w.toNat : Int)
      ∀ (glen : BitVec 64) (aWs' bWs' : List (BitVec 64)) (m' : Mem 64),
        aWs'.length = aWs.length → bWs'.length = bWs.length →
        glen.toNat ≤ la.toNat →
        (0 < bWs.length → bWs[bWs.length - 1]! ≠ 0#64 → glen.toNat ≤ bWs.length) →
        (0 < glen.toNat →
          (∀ w ∈ aWs'.take glen.toNat, w.toNat < p.toNat) ∧
          (aWs'.take glen.toNat)[glen.toNat - 1]! = 1#64 ∧
          ∃ S T : FmpzPoly, ∀ i : Nat,
            (((aWs'.take glen.toNat).map fun w => (w.toNat : Int)).getD i 0).emod (p.toNat : Int) =
              ((zPolyAdd (zPolyMul S A0) (zPolyMul T B0)).getD i 0).emod (p.toNat : Int)) →
        (array64 aPtr aWs' ⋆ array64 bPtr bWs' ⋆ R) m' → Q (glen, ()) m'

/-- `fmpz_poly_gcd_modular(ctx, out, u, v) -> {0, 1}`: check-the-witness Brown modular GCD on
primitive positive-lc `U, V`, reclaiming all scratch (`ar' = ar`) and preserving exact capacities,
domains, and `ctx` pointers. -/
def fmpzPolyGcdModularSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, uPtr, vPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (U V : FmpzPoly)
      (cap allocU allocV : Nat) (dOut dU dV : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      U ≠ [] ∧ V ≠ [] ∧ zPolyContent U = 1 ∧ zPolyContent V = 1 ∧
      0 < zPolyLead U ∧ 0 < zPolyLead V ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
       WithDom (FmpzPolyAtCap st uPtr U allocU) dU ⋆
       WithDom (FmpzPolyAtCap st vPtr V allocV) dV ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ G : FmpzPoly, zPolyIsGcd G U V → G.length ≤ V.length →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
             WithDom (FmpzPolyAtCap st' outPtr G cap) dOut ⋆
             WithDom (FmpzPolyAtCap st' uPtr U allocU) dU ⋆
             WithDom (FmpzPolyAtCap st' vPtr V allocV) dV ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
           WithDom (FmpzPolyAtCap st' uPtr U allocU) dU ⋆
           WithDom (FmpzPolyAtCap st' vPtr V allocV) dV ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. Pure-Integer Newton–Girard Power-Sum & Composed-Op Contracts -/

/-- `fmpz_poly_power_sums_naive(pool, ps, monic, max_k) -> {0, 1}`: writes exact power sums
`ps[0..max_k]` matching `zPolyPowerSumSpec M k`. -/
def fmpzPolyPowerSumsNaiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, psPtr, monicPtr, maxK, ()) m Q _ =>
    ∃ (st : PoolState) (M : FmpzPoly) (psWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ maxK.toNat + 1 ≤ psWs.length ∧ psWs.length < 2 ^ 58 ∧
      (BiPool.At poolPtr st ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st monicPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (psWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → psWs'.length = psWs.length →
        (rc = 1#64 →
          2 ≤ M.length →
          ∀ psZs : List Int,
            psZs.length = maxK.toNat + 1 →
            BigIntListDenotes st' (psWs'.take (maxK.toNat + 1)) psZs →
            (∀ k, k ≤ maxK.toNat → psZs.getD k 0 = zPolyPowerSumSpec M k) →
            (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' →
            Q (0#64, ()) m')

/-- `fmpz_poly_power_sums_to_poly(pool, out, ps, deg) -> {0, 1}`: inverse Newton–Girard recovery
of monic degree-`deg` integer polynomial `Out` from `ps[0..deg]`. -/
def fmpzPolyPowerSumsToPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, psPtr, deg, ()) m Q _ =>
    ∃ (st : PoolState) (psHs : List (BitVec 64)) (psZs : List Int) (cap : Nat)
      (R : Mem 64 → Prop),
      st.Wf ∧ 1 ≤ deg.toNat ∧ deg.toNat + 1 ≤ psHs.length ∧ psHs.length < 2 ^ 58 ∧
      psZs.length = deg.toNat + 1 ∧ BigIntListDenotes st (psHs.take (deg.toNat + 1)) psZs ∧
      (BiPool.At poolPtr st ⋆ FmpzPolySlotCap outPtr cap ⋆ array64 psPtr psHs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Out : FmpzPoly,
            Out.length = deg.toNat + 1 →
            Out.getD deg.toNat 0 = 1 →
            (∀ k, 1 ≤ k → k ≤ deg.toNat →
              let acc := psZs.getD k 0 +
                zPolyIntSumSpec (fun j =>
                  Out.getD (deg.toNat - (j + 1)) 0 * psZs.getD (k - (j + 1)) 0) (k - 1)
              Out.getD (deg.toNat - k) 0 = (-acc).ediv (k : Int)) →
            (BiPool.At poolPtr st' ⋆ FmpzPolyAtCap st' outPtr Out cap ⋆
             array64 psPtr psHs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ FmpzPolySlotCap outPtr cap ⋆
           array64 psPtr psHs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_mulmod_monic(ctx, res, a, b, monic) -> {0, 1}` (distinct `res, a, b`). -/
def fmpzPolyMulmodMonicDisjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M A B : FmpzPoly)
      (resWs aHs bHs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      resWs.length = d ∧ aHs.length = d ∧ bHs.length = d ∧
      A.length = d ∧ B.length = d ∧
      BigIntListDenotes st aHs A ∧ BigIntListDenotes st bHs B ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 resPtr resWs ⋆
       array64 aPtr aHs ⋆ array64 bPtr bHs ⋆ FmpzPolyAt st monicPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (resWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → resWs'.length = d →
        (rc = 1#64 →
          ∀ Res Qp : FmpzPoly,
            Res.length = d → BigIntListDenotes st' resWs' Res →
            zPolyMul A B = zPolyAdd (zPolyMul Qp M) Res →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 resPtr resWs' ⋆
             array64 aPtr aHs ⋆ array64 bPtr bHs ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 resPtr resWs' ⋆
           array64 aPtr aHs ⋆ array64 bPtr bHs ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' →
            Q (0#64, ()) m')

/-- `fmpz_poly_mulmod_monic(ctx, a, a, b, monic) -> {0, 1}` (in-place `res = a`, distinct `b`). -/
def fmpzPolyMulmodMonicInplaceASpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M A B : FmpzPoly)
      (aHs bHs : List (BitVec 64)) (R : Mem 64 → Prop),
      resPtr = aPtr ∧ st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      aHs.length = d ∧ bHs.length = d ∧ A.length = d ∧ B.length = d ∧
      BigIntListDenotes st aHs A ∧ BigIntListDenotes st bHs B ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 aPtr aHs ⋆
       array64 bPtr bHs ⋆ FmpzPolyAt st monicPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (aHs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → aHs'.length = d →
        (rc = 1#64 →
          ∀ Res Qp : FmpzPoly,
            Res.length = d → BigIntListDenotes st' aHs' Res →
            zPolyMul A B = zPolyAdd (zPolyMul Qp M) Res →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
             array64 bPtr bHs ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
           array64 bPtr bHs ⋆ FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_mulmod_monic(ctx, a, a, a, monic) -> {0, 1}` (in-place squaring `res = a = b`). -/
def fmpzPolyMulmodMonicSqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M A : FmpzPoly)
      (aHs : List (BitVec 64)) (R : Mem 64 → Prop),
      resPtr = aPtr ∧ bPtr = aPtr ∧ st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      aHs.length = d ∧ A.length = d ∧ BigIntListDenotes st aHs A ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 aPtr aHs ⋆
       FmpzPolyAt st monicPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (aHs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → aHs'.length = d →
        (rc = 1#64 →
          ∀ Res Qp : FmpzPoly,
            Res.length = d → BigIntListDenotes st' aHs' Res →
            zPolyMul A A = zPolyAdd (zPolyMul Qp M) Res →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
             FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
           FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (0#64, ()) m')

/-- Combined 3-mode aliasing-safe contract for `fmpz_poly_mulmod_monic`. -/
def fmpzPolyMulmodMonicSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fmpzPolyMulmodMonicDisjSpec.or (fmpzPolyMulmodMonicInplaceASpec.or fmpzPolyMulmodMonicSqSpec)

/-- `fmpz_poly_composed_pow_monic(ctx, rz, monic, e) -> {0, 1}`: exact monic integer polynomial
matching `charpoly (C_monic ^ e)` (`ar' = ar`). -/
def fmpzPolyComposedPowMonicSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rzPtr, monicPtr, e, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (M : FmpzPoly) (cap : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlotCap rzPtr cap ⋆
       FmpzPolyAt st monicPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Rz : FmpzPoly,
            1 ≤ e.toNat →
            Rz.length = M.length → zPolyLead Rz = 1 →
            (Rz.map (fun c : Int => (c : Rat))) =
              charpoly (qMatPowSpec (companionMatSpec (M.map (fun c : Int => (c : Rat)))) e.toNat) →
            (FlintPolyCtxAt ctxPtr st' ar ⋆ FmpzPolyAtCap st' rzPtr Rz cap ⋆
             FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar ⋆ FmpzPolySlotCap rzPtr cap ⋆
           FmpzPolyAt st' monicPtr M ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_composed_op_monic(ctx, rz, pa, pb, is_mul) -> {0, 1}`: exact Newton–Girard
composed sum (`is_mul = 0`) or composed product (`is_mul ≠ 0`) of monic integer polynomials
`PA, PB` (`ar' = ar`). -/
def fmpzPolyComposedOpMonicSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rzPtr, paPtr, pbPtr, isMul, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (PA PB : FmpzPoly) (cap : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      2 ≤ PA.length ∧ 2 ≤ PB.length ∧ zPolyLead PA = 1 ∧ zPolyLead PB = 1 ∧
      (PA.length - 1) * (PB.length - 1) < 2 ^ 56 ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlotCap rzPtr cap ⋆
       FmpzPolyAt st paPtr PA ⋆ FmpzPolyAt st pbPtr PB ⋆ R) m ∧
      let cA := companionMatSpec (PA.map (fun c : Int => (c : Rat)))
      let cB := companionMatSpec (PB.map (fun c : Int => (c : Rat)))
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Rz : FmpzPoly,
            Rz.length = (PA.length - 1) * (PB.length - 1) + 1 →
            zPolyLead Rz = 1 →
            (Rz.map (fun c : Int => (c : Rat))) =
              charpoly (if isMul = 0#64 then kroneckerSumSpec cA cB
                        else kroneckerProdSpec cA cB) →
            (FlintPolyCtxAt ctxPtr st' ar ⋆ FmpzPolyAtCap st' rzPtr Rz cap ⋆
             FmpzPolyAt st' paPtr PA ⋆ FmpzPolyAt st' pbPtr PB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar ⋆ FmpzPolySlotCap rzPtr cap ⋆
           FmpzPolyAt st' paPtr PA ⋆ FmpzPolyAt st' pbPtr PB ⋆ R) m' → Q (0#64, ()) m')

/-! ## 6. Exact `36`-Row `flintFmpzPolyFullSpecs` Table & Lookup Lemmas -/

/-- Full `36`-row `SpecEntry` table matching `flintFmpzPoly_fns` declaration order verbatim. -/
def flintFmpzPolyFullSpecs : List SpecEntry :=
  [ ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩
  , ⟨"fmpz_poly_fit_length", [i64, i64, i64], [i64], fmpzPolyFitLengthSpec, false⟩
  , ⟨"fmpz_poly_pow_bi", [i64, i64, i64], [i64], fmpzPolyPowBiSpec, false⟩
  , ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseFullSpec, false⟩
  , ⟨"fmpz_poly_zero", [i64], [], fmpzPolyZeroSpec, false⟩
  , ⟨"fmpz_poly_one", [i64, i64], [i64], fmpzPolyOneSpec, false⟩
  , ⟨"fmpz_poly_set_si", [i64, i64, i64], [i64], fmpzPolySetSiSpec, false⟩
  , ⟨"fmpz_poly_set", [i64, i64, i64], [i64], fmpzPolySetFullSpec, false⟩
  , ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩
  , ⟨"fmpz_poly_equal", [i64, i64, i64], [i64], fmpzPolyEqualSpec, false⟩
  , ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegFullSpec, false⟩
  , ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64], fmpzPolyAddSpec, false⟩
  , ⟨"fmpz_poly_sub", [i64, i64, i64, i64], [i64], fmpzPolySubSpec, false⟩
  , ⟨"fmpz_poly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64],
      fmpzPolyScalarMulFmpzFullSpec, false⟩
  , ⟨"fmpz_poly_scalar_divexact_fmpz", [i64, i64, i64, i64], [i64],
      fmpzPolyScalarDivexactFmpzFullSpec, false⟩
  , ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64], fmpzPolyMulSpec, false⟩
  , ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentFullSpec, false⟩
  , ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64], fmpzPolyPrimitivePartFullSpec, false⟩
  , ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64], fmpzPolyDerivativeSpec, false⟩
  , ⟨"fmpz_poly_pseudo_rem", [i64, i64, i64, i64], [i64], fmpzPolyPseudoRemFullSpec, false⟩
  , ⟨"fmpz_poly_divexact", [i64, i64, i64, i64], [i64], fmpzPolyDivexactFullSpec, false⟩
  , ⟨"fmpz_poly_nmod_pow", [i64, i64, i64], [i64], fmpzPolyNmodPowSpec, false⟩
  , ⟨"fmpz_poly_is_prime31", [i64], [i64], fmpzPolyIsPrime31Spec, false⟩
  , ⟨"fmpz_poly_bi_mod_p", [i64, i64, i64, i64, i64], [i64], fmpzPolyBiModPSpec, false⟩
  , ⟨"fmpz_poly_nmod_gcd", [i64, i64, i64, i64, i64], [i64], fmpzPolyNmodGcdSpec, false⟩
  , ⟨"fmpz_poly_gcd_modular", [i64, i64, i64, i64], [i64], fmpzPolyGcdModularSpec, false⟩
  , ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64], fmpzPolyGcdSpec, false⟩
  , ⟨"fmpz_poly_inflate", [i64, i64, i64, i64], [i64], fmpzPolyInflateFullSpec, false⟩
  , ⟨"fmpz_poly_cyclotomic", [i64, i64, i64], [i64], fmpzPolyCyclotomicSpec, false⟩
  , ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64], fmpzPolyEvaluateFmpqSpec, false⟩
  , ⟨"fmpz_poly_resultant", [i64, i64, i64], [i64], fmpzPolyResultantSpec, false⟩
  , ⟨"fmpz_poly_power_sums_naive", [i64, i64, i64, i64], [i64],
      fmpzPolyPowerSumsNaiveSpec, false⟩
  , ⟨"fmpz_poly_power_sums_to_poly", [i64, i64, i64, i64], [i64],
      fmpzPolyPowerSumsToPolySpec, false⟩
  , ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64], fmpzPolyMulmodMonicSpec, false⟩
  , ⟨"fmpz_poly_composed_pow_monic", [i64, i64, i64, i64], [i64],
      fmpzPolyComposedPowMonicSpec, false⟩
  , ⟨"fmpz_poly_composed_op_monic", [i64, i64, i64, i64, i64], [i64],
      fmpzPolyComposedOpMonicSpec, false⟩
  ]

/-- Closed specification environment for `flintFmpzPolyMod` (`44` BigNum OOM + `36` `fmpz_poly`). -/
abbrev flintFmpzPolyFullEnv : Env := Env.ofTable (bigNumOomSpecs ++ flintFmpzPolyFullSpecs)

end

public section

theorem flintFmpzPolyFullSpecs_nodup :
    ((bigNumOomSpecs ++ flintFmpzPolyFullSpecs).map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem sat_fmpzPolySpecs_of_full {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Sat fmpzPolySpecs := by
  intro e he
  simp only [fmpzPolySpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_set", [i64, i64, i64], [i64], fmpzPolySetFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64],
          fmpzPolyScalarMulFmpzFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_scalar_divexact_fmpz", [i64, i64, i64, i64], [i64],
          fmpzPolyScalarDivexactFmpzFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le
      Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64], fmpzPolyPrimitivePartFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_inflate", [i64, i64, i64, i64], [i64], fmpzPolyInflateFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_pseudo_rem", [i64, i64, i64, i64], [i64], fmpzPolyPseudoRemFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_divexact", [i64, i64, i64, i64], [i64], fmpzPolyDivexactFullSpec, false⟩ ∈
          flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact h _ (by simp [flintFmpzPolyFullSpecs])
  · exact h _ (by simp [flintFmpzPolyFullSpecs])

theorem has_fmpz_poly_arena_alloc {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_fit_length {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_fit_length", [i64, i64, i64], [i64], fmpzPolyFitLengthSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_pow_bi {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_pow_bi", [i64, i64, i64], [i64], fmpzPolyPowBiSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_normalise_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseFullSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_one {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_one" fmpzPolyOneSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_one", [i64, i64], [i64], fmpzPolyOneSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_set_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_set", [i64, i64, i64], [i64], fmpzPolySetFullSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_neg_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegFullSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_scalar_mul_fmpz_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64],
        fmpzPolyScalarMulFmpzFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_scalar_divexact_fmpz_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_scalar_divexact_fmpz", [i64, i64, i64, i64], [i64],
        fmpzPolyScalarDivexactFmpzFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le
    Spec.le_or_right

theorem has_fmpz_poly_content_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentFullSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_primitive_part_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64],
        fmpzPolyPrimitivePartFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_pseudo_rem_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_pseudo_rem", [i64, i64, i64, i64], [i64],
        fmpzPolyPseudoRemFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_divexact_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_divexact", [i64, i64, i64, i64], [i64],
        fmpzPolyDivexactFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_nmod_pow {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_nmod_pow", [i64, i64, i64], [i64], fmpzPolyNmodPowSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_is_prime31 {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_is_prime31" fmpzPolyIsPrime31Spec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_is_prime31", [i64], [i64], fmpzPolyIsPrime31Spec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_bi_mod_p {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_bi_mod_p", [i64, i64, i64, i64, i64], [i64], fmpzPolyBiModPSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_nmod_gcd {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_nmod_gcd" fmpzPolyNmodGcdSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_nmod_gcd", [i64, i64, i64, i64, i64], [i64], fmpzPolyNmodGcdSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_gcd_modular {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_gcd_modular" fmpzPolyGcdModularSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_gcd_modular", [i64, i64, i64, i64], [i64], fmpzPolyGcdModularSpec, false⟩ ∈
        flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_inflate_cap {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_inflate", [i64, i64, i64, i64], [i64],
        fmpzPolyInflateFullSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl).of_le Spec.le_or_right

theorem has_fmpz_poly_power_sums_naive {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_power_sums_naive", [i64, i64, i64, i64], [i64],
        fmpzPolyPowerSumsNaiveSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_power_sums_to_poly {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolySpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_power_sums_to_poly", [i64, i64, i64, i64], [i64],
        fmpzPolyPowerSumsToPolySpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_mulmod_monic {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSpec :=
  Env.Sat.has_of_noExit_false h
    (by simp [flintFmpzPolyFullSpecs] :
      ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64],
        fmpzPolyMulmodMonicSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl

theorem has_fmpz_poly_mulmod_monic_disj {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicDisjSpec :=
  (has_fmpz_poly_mulmod_monic h).of_le Spec.le_or_left

theorem has_fmpz_poly_mulmod_monic_inplace_a {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceASpec :=
  ((has_fmpz_poly_mulmod_monic h).of_le Spec.le_or_right).of_le Spec.le_or_left

theorem has_fmpz_poly_mulmod_monic_sq {Γ : Env} (h : Γ.Sat flintFmpzPolyFullSpecs) :
    Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqSpec :=
  ((has_fmpz_poly_mulmod_monic h).of_le Spec.le_or_right).of_le Spec.le_or_right

end

end LeanQbe.T.Examples.Flint.Spec
