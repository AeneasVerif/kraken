/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# Arch-Free `Spec.XFree` Contracts for Exact Stereographic `(1,1,2)` Quadrics & 2-ULP Guard
  (`BRep/Spec/QuadricSurf.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `4` functions in
`BRep/Src/QuadricSurf.lean`:
* `brep_f64_ulp_within_2`: pure-GPR dual-arch exact 2-ULP IEEE-754 fingerprint guard.
* `brep_stereo_arc90_eval_rat`: exact rational quarter-circle `x^2 + y^2 = r^2`.
* `brep_plane_eval_rat`: exact rational plane frame evaluation `O + u*U + v*V`.
* `brep_torus_inv_rho_rat`: exact pure-rational torus major-radius pullback (0 square roots!).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Pure Helpers & Heap Predicates -/

/-- Close the `0x7FFFFFFFFFFFFFFF` order-key gap by mapping negative finite keys
(`k < 0x8000000000000000`) to `k + 1`, making `-DBL_TRUE_MIN` adjacent to `±0.0`. -/
@[expose] public def f64KeyNormZero (u : BitVec 64) : BitVec 64 :=
  let k := f64BitsToKey u
  if k < 0x8000000000000000#64 then k + 1#64 else k

/-- Pure predicate: both IEEE-754 bit patterns are finite and within 2 ULPs. -/
@[expose] public def f64BitsWithin2Ulp (a b : BitVec 64) : Bool :=
  f64BitsIsFinite a && f64BitsIsFinite b &&
  let ka := f64KeyNormZero a
  let kb := f64KeyNormZero b
  let diff := if ka ≥ kb then ka - kb else kb - ka
  decide (diff ≤ 2#64)

/-- 48-byte `BrepVec3Rat` at `p` denoting `(x, y, z) : BigRat × BigRat × BigRat`. -/
@[expose] public def Vec3RatAt (st : PoolState) (p : BitVec 64)
    (v : BigRat × BigRat × BigRat) : Mem 64 → Prop :=
  BigRat.At st p v.1 ⋆ BigRat.At st (p + 16#64) v.2.1 ⋆ BigRat.At st (p + 32#64) v.2.2

/-- Writable 48-byte `BrepVec3Rat` output slot. -/
@[expose] public def Vec3RatSlot (p : BitVec 64) : Mem 64 → Prop :=
  BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64)

/-- 144-byte `BrepPlaneFrameRat` at `p`. -/
@[expose] public def PlaneFrameRatAt (st : PoolState) (p : BitVec 64)
    (orig axU axV : BigRat × BigRat × BigRat) : Mem 64 → Prop :=
  Vec3RatAt st p orig ⋆ Vec3RatAt st (p + 48#64) axU ⋆ Vec3RatAt st (p + 96#64) axV

/-- 80-byte `BrepTorusGeomRat` at `p`. -/
@[expose] public def TorusGeomRatAt (st : PoolState) (p : BitVec 64)
    (center : BigRat × BigRat × BigRat) (rMaj rMin : BigRat) : Mem 64 → Prop :=
  Vec3RatAt st p center ⋆ BigRat.At st (p + 48#64) rMaj ⋆ BigRat.At st (p + 64#64) rMin

/-! ## 2. Exact Quadric & 2-ULP Contracts (`1`–`4`) -/

@[expose] public def brepF64UlpWithin2Spec : Spec [i64, i64] [i64] :=
  fun (aBits, bBits, ()) m Q _ =>
    Q (if f64BitsWithin2Ulp aBits bBits then 1#64 else 0#64, ()) m

@[expose] public def brepStereoArc90EvalRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, xPtr, yPtr, rPtr, tPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (r t : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
       BigRat.At st rPtr r ⋆ BigRat.At st tPtr t ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m ∧
      let t2 := BigRat.mul t t
      let den := BigRat.add (BigRat.ofInt 1) t2
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ hden : den.num ≠ 0,
            (BiPool.At poolPtr st' ⋆
             BigRat.At st' xPtr
               (BigRat.div (BigRat.mul r (BigRat.sub (BigRat.ofInt 1) t2)) den hden) ⋆
             BigRat.At st' yPtr
               (BigRat.div (BigRat.mul r (BigRat.mul (BigRat.ofInt 2) t)) den hden) ⋆
             BigRat.At st' rPtr r ⋆ BigRat.At st' tPtr t ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
           BigRat.At st' rPtr r ⋆ BigRat.At st' tPtr t ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
          Q (0#64, ()) m')

@[expose] public def brepPlaneEvalRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, framePtr, uPtr, vPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (orig axU axV : BigRat × BigRat × BigRat)
      (u v : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ Vec3RatSlot outPtr ⋆ PlaneFrameRatAt st framePtr orig axU axV ⋆
       BigRat.At st uPtr u ⋆ BigRat.At st vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m ∧
      let px := BigRat.add (BigRat.add orig.1 (BigRat.mul u axU.1)) (BigRat.mul v axV.1)
      let py := BigRat.add (BigRat.add orig.2.1 (BigRat.mul u axU.2.1)) (BigRat.mul v axV.2.1)
      let pz := BigRat.add (BigRat.add orig.2.2 (BigRat.mul u axU.2.2)) (BigRat.mul v axV.2.2)
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ Vec3RatAt st' outPtr (px, py, pz) ⋆
           PlaneFrameRatAt st' framePtr orig axU axV ⋆
           BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ Vec3RatSlot outPtr ⋆
           PlaneFrameRatAt st' framePtr orig axU axV ⋆
           BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m' →
          Q (0#64, ()) m')

@[expose] public def brepTorusInvRhoRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, rhoPtr, torPtr, ptPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (center pt : BigRat × BigRat × BigRat)
      (rMaj rMin : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot rhoPtr ⋆
       TorusGeomRatAt st torPtr center rMaj rMin ⋆ Vec3RatAt st ptPtr pt ⋆
       BigRatSlotsAt scrPtr 6 ⋆ R) m ∧
      let dx := BigRat.sub pt.1 center.1
      let dy := BigRat.sub pt.2.1 center.2.1
      let dz := BigRat.sub pt.2.2 center.2.2
      let dist2 := BigRat.add (BigRat.add (BigRat.mul dx dx) (BigRat.mul dy dy)) (BigRat.mul dz dz)
      let num := BigRat.sub (BigRat.add dist2 (BigRat.mul rMaj rMaj)) (BigRat.mul rMin rMin)
      let den := BigRat.mul (BigRat.ofInt 2) rMaj
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 3#64 ↔ rMaj.num = 0) →
        (rc = 1#64 →
          ∀ hden : den.num ≠ 0,
            (BiPool.At poolPtr st' ⋆ BigRat.At st' rhoPtr (BigRat.div num den hden) ⋆
             TorusGeomRatAt st' torPtr center rMaj rMin ⋆ Vec3RatAt st' ptPtr pt ⋆
             BigRatSlotsAt scrPtr 6 ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆
           TorusGeomRatAt st' torPtr center rMaj rMin ⋆ Vec3RatAt st' ptPtr pt ⋆
           BigRatSlotsAt scrPtr 6 ⋆ R) m' →
          Q (rc, ()) m')

@[expose] public def brepQuadricSurfSpecs : List SpecEntry :=
  [ { name := "brep_f64_ulp_within_2", as := [i64, i64], rs := [i64],
      spec := brepF64UlpWithin2Spec }
  , { name := "brep_stereo_arc90_eval_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStereoArc90EvalRatSpec }
  , { name := "brep_plane_eval_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPlaneEvalRatSpec }
  , { name := "brep_torus_inv_rho_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepTorusInvRhoRatSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
