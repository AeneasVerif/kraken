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
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.PointInFace

/-!
# Arch-Free `Spec.XFree` Contracts for 2D UV Point-in-Polygon & Exact Moment-Curve Ray Predicates
  (`BRep/Spec/PointInFace.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `3` functions in
`BRep/Src/PointInFace.lean`:
* `brep_point_in_poly_uv_i128`: exact zero-bignum 2D winding-number point-in-polygon
  (`0 = OUTSIDE`, `1 = INSIDE`, `2 = ON_BOUNDARY`, `6 = CERT_FAIL`, dual-arch pure-GPR!).
* `brep_ray_poly_is_simple`: exact ray-surface tangency & coplanar-generator guard
  (`*simple_out = 1` certifies `H ≠ []` and squarefree `deg gcd(H, H') = 0`!).
* `brep_ray_plane_exact`: exact rational ray-plane intersection along moment-curve ray
  `d_k = (1, k+1, (k+1)^2)`, certifying exact hit parameter `t` and normal sign `sgn(n · d_k)`!

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Exact 2D UV Winding-Number Point-in-Polygon (`1`) -/

/-- `brep_point_in_poly_uv_i128(px, py, vx, vy, n_verts) -> {0, 1, 2, 6}`:
exact 3-way point-in-polygon classification over 60-bit signed integer coordinates.
Runtime-checks `|coord| < 2^60` on `(px, py)` and all vertices so pairwise deltas fit `< 2^61`
for `brep_orient2d_i128`, returning `6` (`BREP_ERR_CERT_FAIL`) otherwise. -/
@[expose] public def brepPointInPolyUvI128Spec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (px, py, vxPtr, vyPtr, nVerts, ()) m Q _ =>
    ∃ (vx vy : List (BitVec 64)) (R : Mem 64 → Prop),
      vx.length = nVerts.toNat ∧ vy.length = nVerts.toNat ∧ nVerts.toNat < 2 ^ 56 ∧
      (array64 vxPtr vx ⋆ array64 vyPtr vy ⋆ R) m ∧
      let inRange : Bool :=
        decide (px.toInt.natAbs < 2 ^ 60) &&
        decide (py.toInt.natAbs < 2 ^ 60) &&
        vx.all (fun w => decide (w.toInt.natAbs < 2 ^ 60)) &&
        vy.all (fun w => decide (w.toInt.natAbs < 2 ^ 60))
      let cls : Nat :=
        if inRange then
          polyClassify2D px.toInt py.toInt (vx.map BitVec.toInt) (vy.map BitVec.toInt)
        else 6
      Q (BitVec.ofNat 64 cls, ()) m

/-! ## 2. Exact Ray-Surface Tangency & Coplanar-Generator Guard (`2`) -/

/-- `brep_ray_poly_is_simple(ctx, simpleOut, h) -> {0, 1}`:
on `rc = 1` and `*simpleOut = 1`, `H ≠ []` and either `H.length ≤ 2` or
`∃ G, zPolyIsGcd G H (zPolyDeriv H) ∧ G.length = 1`. -/
@[expose] public def brepRayPolyIsSimpleSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, simplePtr, hPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (oldS : BitVec 64) (H : FmpzPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ cell64 simplePtr oldS ⋆ FmpzPolyAt st hPtr H ⋆ R) m ∧
      ∀ (rc simpleVal : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (simpleVal = 0#64 ∨ simpleVal = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → simpleVal = 1#64 →
          H ≠ [] ∧
          (H.length ≤ 2 ∨ ∃ G : FmpzPoly, zPolyIsGcd G H (zPolyDeriv H) ∧ G.length = 1)) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ cell64 simplePtr simpleVal ⋆
         FmpzPolyAt st' hPtr H ⋆ R) m' →
        Q (rc, ()) m'

/-! ## 3. Exact Rational Moment-Curve Ray-Plane Hit (`3`) -/

/-- Exact signed ray-plane denominator `n · d_k` along moment-curve ray
`d_k = (1, k+1, (k+1)^2)`. -/
@[expose] public def rayPlaneDenRat (a b c : BigRat) (k : Nat) : BigRat :=
  let kf : BigRat := BigRat.ofInt (Int.ofNat (k + 1))
  let kf2 : BigRat := BigRat.ofInt (Int.ofNat ((k + 1) * (k + 1)))
  BigRat.add (BigRat.add a (BigRat.mul b kf)) (BigRat.mul c kf2)

/-- Exact signed plane evaluation `a*ox + b*oy + c*oz + d` at rational origin `(ox, oy, oz)`. -/
@[expose] public def rayPlaneOrigEvalRat (a b c d ox oy oz : BigRat) : BigRat :=
  BigRat.add (BigRat.add (BigRat.add (BigRat.mul a ox) (BigRat.mul b oy)) (BigRat.mul c oz)) d

/-- `brep_ray_plane_exact(pool, tOut, sgnOut, plane4, orig3, scr) -> {0, 1, 3, 6}`:
`scr[7].num = k` (runtime-checked `< 2^28`, returning `6` (`BREP_ERR_CERT_FAIL`) iff `k ≥ 2^28`);
returns `3` on `n · d_k = 0`, `0` on OOM, else `1` with
`tOut = -eval(orig) / (n · d_k)` and `sgnOut = sgn(n · d_k) ∈ {-1, 1}`! -/
@[expose] public def brepRayPlaneExactSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, tPtr, sgnPtr, planePtr, origPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (oldSgn kBv scr7Den : BitVec 64)
      (a b c d ox oy oz : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr oldSgn ⋆
       BigRat.At st planePtr a ⋆ BigRat.At st (planePtr + 16#64) b ⋆
       BigRat.At st (planePtr + 32#64) c ⋆ BigRat.At st (planePtr + 48#64) d ⋆
       BigRat.At st origPtr ox ⋆ BigRat.At st (origPtr + 16#64) oy ⋆
       BigRat.At st (origPtr + 32#64) oz ⋆
       BigRatSlotsAt scrPtr 7 ⋆
       cell64 (scrPtr + 112#64) kBv ⋆ cell64 (scrPtr + 120#64) scr7Den ⋆ R) m ∧
      let den := rayPlaneDenRat a b c kBv.toNat
      let eval0 := rayPlaneOrigEvalRat a b c d ox oy oz
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ 2 ^ 28 ≤ kBv.toNat) →
        (rc = 3#64 → den.num = 0 ∧ sgn = 0#64) →
        (rc = 1#64 →
          ∀ (hden : den.num ≠ 0),
            sgn = (if den.num < 0 then BitVec.ofInt 64 (-1) else 1#64) →
            (BiPool.At poolPtr st' ⋆
              BigRat.At st' tPtr
                (BigRat.div (BigRat.sub (BigRat.ofInt 0) eval0) den hden) ⋆
              cell64 sgnPtr sgn ⋆
              BigRat.At st' planePtr a ⋆ BigRat.At st' (planePtr + 16#64) b ⋆
              BigRat.At st' (planePtr + 32#64) c ⋆ BigRat.At st' (planePtr + 48#64) d ⋆
              BigRat.At st' origPtr ox ⋆ BigRat.At st' (origPtr + 16#64) oy ⋆
              BigRat.At st' (origPtr + 32#64) oz ⋆
              BigRatSlotsAt scrPtr 7 ⋆
              cell64 (scrPtr + 112#64) kBv ⋆ cell64 (scrPtr + 120#64) scr7Den ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot tPtr ⋆ cell64 sgnPtr sgn ⋆
           BigRat.At st' planePtr a ⋆ BigRat.At st' (planePtr + 16#64) b ⋆
           BigRat.At st' (planePtr + 32#64) c ⋆ BigRat.At st' (planePtr + 48#64) d ⋆
           BigRat.At st' origPtr ox ⋆ BigRat.At st' (origPtr + 16#64) oy ⋆
           BigRat.At st' (origPtr + 32#64) oz ⋆
           BigRatSlotsAt scrPtr 7 ⋆
           cell64 (scrPtr + 112#64) kBv ⋆ cell64 (scrPtr + 120#64) scr7Den ⋆ R) m' →
          Q (rc, ()) m')

@[expose] public def brepPointInFaceSpecs : List SpecEntry :=
  [ { name := "brep_point_in_poly_uv_i128", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPointInPolyUvI128Spec }
  , { name := "brep_ray_poly_is_simple", as := [i64, i64, i64], rs := [i64],
      spec := brepRayPolyIsSimpleSpec }
  , { name := "brep_ray_plane_exact", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRayPlaneExactSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
