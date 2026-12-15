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
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Arch-Free `Spec.XFree` Contracts for Universal `Arb`-Filtered `Qqbar` Geometry
  (`BRep/Spec/QqbarGeom.lean`)

Exit-insensitive (`Spec.XFree`), `[P-Spec]`-clean separation-logic contracts and exact `CReal`
geometric specifications for all `23` Extended C0 functions in `BRep/Src/QqbarGeom.lean`:
* Exact `CReal` geometric semantics: `Pt2`, `SectorJetReal`, `cRealSgn`, `vec2Sub`, `vec3Sub`,
  `dot2dVal`, `dot3dVal`, `cross2dVal`, `cross2dSgn`, `cross3dVal`, `orient2dVal`, `orient2dSgn`,
  `det3Val`, `det3Sgn`, `orient3dVal`, `orient3dSgn`, `halfPlane`, `radialCmp`, `sectorJetCmp`.
* LP64 heap predicates: `GeomArbCtxAt`, `GeomQqbarCtxAt`, `QqbarRealAt`, `QqbarVec2At` (`208` B),
  `QqbarVec3At` (`312` B), `QqbarSectorJetAt` (`312` B), domain-preserving aliasing-safe
  `*CmpPairDom`, and 3-slot `ArbVec3{At,Slot}`.
* Full fail-closed contracts for all `23` functions, preserving `PoolState.Extends` and
  `ArenaState.Extends` / `ArenaState.Conserves` (with exact `ar` & byte-domain preservation on
  every read-only and mark/release predicate).

Strictly `[P-Spec]`-clean (`0` proofs/theorems/tactics, `0` `Proof.*` imports, `0` `meta import`,
`0` blanket `public section`, `100%` `@[expose]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Pure `CReal` Exact Geometric Semantics -/

/-- Exact 2D point / vector over constructive reals `CReal`. -/
public abbrev Pt2 : Type := CReal × CReal

/-- Exact 2D knife-edge sector jet: outward cross-section normal ray + signed normal curvature. -/
public structure SectorJetReal where
  normal : Pt2
  kappa  : CReal

/-- Exact trichotomous sign `cRealSgn x ∈ {-1, 0, +1}` on `CReal`. -/
@[expose] public noncomputable def cRealSgn (x : CReal) : Int :=
  haveI := Classical.propDecidable
  if (0 : CReal) < x then 1 else if x < (0 : CReal) then -1 else 0

/-- Exact 2D vector difference `p - q`. -/
@[expose] public noncomputable def vec2Sub (p q : Pt2) : Pt2 :=
  (p.1 - q.1, p.2 - q.2)

/-- Exact 3D vector difference `p - q`. -/
@[expose] public noncomputable def vec3Sub (p q : Pt3) : Pt3 :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

/-- Exact 2D inner product `a · b`. -/
@[expose] public noncomputable def dot2dVal (a b : Pt2) : CReal :=
  a.1 * b.1 + a.2 * b.2

/-- Exact 3D inner product `a · b`. -/
@[expose] public noncomputable def dot3dVal (a b : Pt3) : CReal :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Exact 2D determinant / scalar cross product `u × v = u.x * v.y - u.y * v.x`. -/
@[expose] public noncomputable def cross2dVal (u v : Pt2) : CReal :=
  u.1 * v.2 - u.2 * v.1

/-- Exact 2D cross-product sign in `{-1, 0, +1}`. -/
@[expose] public noncomputable def cross2dSgn (u v : Pt2) : Int :=
  cRealSgn (cross2dVal u v)

/-- Exact 3D cross product `v × w`. -/
@[expose] public noncomputable def cross3dVal (v w : Pt3) : Pt3 :=
  (v.2.1 * w.2.2 - v.2.2 * w.2.1,
   v.2.2 * w.1 - v.1 * w.2.2,
   v.1 * w.2.1 - v.2.1 * w.1)

/-- Exact 2D orientation determinant `(b.x - a.x)(c.y - a.y) - (b.y - a.y)(c.x - a.x)`. -/
@[expose] public noncomputable def orient2dVal (a b c : Pt2) : CReal :=
  cross2dVal (vec2Sub b a) (vec2Sub c a)

/-- Exact 2D orientation sign in `{-1, 0, +1}`. -/
@[expose] public noncomputable def orient2dSgn (a b c : Pt2) : Int :=
  cRealSgn (orient2dVal a b c)

/-- Exact 3×3 determinant `det[u, v, w] = u · (v × w)`. -/
@[expose] public noncomputable def det3Val (u v w : Pt3) : CReal :=
  dot3dVal u (cross3dVal v w)

/-- Exact 3×3 determinant sign in `{-1, 0, +1}`. -/
@[expose] public noncomputable def det3Sgn (u v w : Pt3) : Int :=
  cRealSgn (det3Val u v w)

/-- Exact 3D orientation determinant `det[b - a, c - a, d - a]`. -/
@[expose] public noncomputable def orient3dVal (a b c d : Pt3) : CReal :=
  det3Val (vec3Sub b a) (vec3Sub c a) (vec3Sub d a)

/-- Exact 3D orientation sign in `{-1, 0, +1}`. -/
@[expose] public noncomputable def orient3dSgn (a b c d : Pt3) : Int :=
  cRealSgn (orient3dVal a b c d)

/-- Exact upper/lower half-plane index (`0` for `θ ∈ [0, π)`, `1` for `θ ∈ [π, 2π)`). -/
@[expose] public noncomputable def halfPlane (r : Pt2) : Nat :=
  haveI := Classical.propDecidable
  if (0 : CReal) < r.2 then 0
  else if r.2 < (0 : CReal) then 1
  else if (0 : CReal) < r.1 then 0
  else 1

/-- Exact algebraic cyclic angular comparator on `CReal² \ {(0, 0)}` (ZERO `atan2`, ZERO trig):
orders rays CCW from `+x` (`[0, 2π)`) by `(halfPlane, -cross2dSgn)`. -/
@[expose] public noncomputable def radialCmp (r1 r2 : Pt2) : Int :=
  let h1 := halfPlane r1
  let h2 := halfPlane r2
  if h1 < h2 then -1
  else if h2 < h1 then 1
  else -(cross2dSgn r1 r2)

/-- Exact algebraic knife-edge sector jet comparator: orders by exact outward normal ray
`radialCmp`, tie-breaking tangential faces (`radialCmp = 0`) by exact curvature `κ₁ - κ₂`. -/
@[expose] public noncomputable def sectorJetCmp (j1 j2 : SectorJetReal) : Int :=
  let rc := radialCmp j1.normal j2.normal
  if rc ≠ 0 then rc else cRealSgn (j1.kappa - j2.kappa)

/-! ## 2. LP64 Heap Predicates for `ArbCtx`, `QqbarCtx`, `QqbarVec{2,3}`, & `SectorJet` -/

/-- Explicit-pointer `ArbCtx` heap predicate (definitionally equal to `ArbCtxPtrs`). -/
@[expose] public def GeomArbCtxAt (ctxPtr poolPtr : BitVec 64) (st : PoolState)
    (scrPtr : BitVec 64) (scrCap : Nat) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 ctxPtr poolPtr ⋆
     cell64 (ctxPtr + 8#64) scrPtr ⋆
     cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     region scrPtr scrCap) m

/-- Explicit-pointer `QqbarCtx` heap predicate (definitionally equal to `QqbarCtxPtrs`). -/
@[expose] public def GeomQqbarCtxAt (ctxPtr polyPtr arbPtr poolPtr arenaPtr : BitVec 64)
    (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 ctxPtr polyPtr ⋆
     cell64 (ctxPtr + 8#64) arbPtr ⋆
     cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆
     cell64 arbPtr poolPtr ⋆
     cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar ⋆
     region scrPtr scrCap) m

/-- Three contiguous `arb_t` values (`120` B) at `p`, `p + 40`, `p + 80`. -/
@[expose] public def ArbVec3At (st : PoolState) (p : BitVec 64)
    (v0 v1 v2 : ArbVal) : Mem 64 → Prop :=
  ArbAt st p v0 ⋆ ArbAt st (p + 40#64) v1 ⋆ ArbAt st (p + 80#64) v2

/-- Three contiguous writable `arb_t` slots (`120` B). -/
@[expose] public def ArbVec3Slot (p : BitVec 64) : Mem 64 → Prop :=
  ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64)

/-- Componentwise ball containment of a 3D real vector `v : Pt3` in an `Arb` triple. -/
@[expose] public def arbVec3Contains (v : Pt3) (b0 b1 b2 : ArbVal) : Prop :=
  b0.contains v.1 ∧ b1.contains v.2.1 ∧ b2.contains v.2.2

/-- 104-byte real algebraic `qqbar_t` at `p` denoting exact real `x : CReal` (isolated root
with `Im = 0`, arbitrary degree). -/
@[expose] public def QqbarRealAt (st : PoolState) (p : BitVec 64) (x : CReal) : Mem 64 → Prop :=
  fun m => ∃ P : FmpzPoly, QqbarIsoAt st p P (x, (0 : CReal)) m

/-- Aliasing-safe domain-preserving pair of read-only real `qqbar_t` operands. -/
@[expose] public def QqbarRealCmpPairDom (st : PoolState) (xPtr yPtr : BitVec 64) (x y : CReal)
    (dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  if xPtr = yPtr then fun m => x = y ∧ WithDom (QqbarRealAt st xPtr x) dX m
  else WithDom (QqbarRealAt st xPtr x) dX ⋆ WithDom (QqbarRealAt st yPtr y) dY

/-- 208-byte `BrepQqbarVec2 { x@0, y@104 }` denoting exact 2D real algebraic vector `v : Pt2`. -/
@[expose] public def QqbarVec2At (st : PoolState) (p : BitVec 64) (v : Pt2) : Mem 64 → Prop :=
  QqbarRealAt st p v.1 ⋆ QqbarRealAt st (p + 104#64) v.2

/-- Aliasing-safe domain-preserving pair of read-only `BrepQqbarVec2` operands. -/
@[expose] public def QqbarVec2CmpPairDom (st : PoolState) (aPtr bPtr : BitVec 64) (va vb : Pt2)
    (dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if aPtr = bPtr then fun m => va = vb ∧ WithDom (QqbarVec2At st aPtr va) dA m
  else WithDom (QqbarVec2At st aPtr va) dA ⋆ WithDom (QqbarVec2At st bPtr vb) dB

/-- 312-byte `BrepQqbarVec3 { x@0, y@104, z@208 }` denoting exact 3D real algebraic `v : Pt3`. -/
@[expose] public def QqbarVec3At (st : PoolState) (p : BitVec 64) (v : Pt3) : Mem 64 → Prop :=
  QqbarRealAt st p v.1 ⋆ QqbarRealAt st (p + 104#64) v.2.1 ⋆ QqbarRealAt st (p + 208#64) v.2.2

/-- Raw uninitialized 312-byte `BrepQqbarVec3` header slot (input to `brep_qqbar_vec3_init`). -/
@[expose] public def QqbarVec3HdrSlot (p : BitVec 64) : Mem 64 → Prop :=
  QqbarHdrSlot p ⋆ QqbarHdrSlot (p + 104#64) ⋆ QqbarHdrSlot (p + 208#64)

/-- Empty initialized 312-byte `BrepQqbarVec3` slot (output of `brep_qqbar_vec3_init`). -/
@[expose] public def QqbarVec3EmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  QqbarEmptySlot p ⋆ QqbarEmptySlot (p + 104#64) ⋆ QqbarEmptySlot (p + 208#64)

/-- Writable 312-byte `BrepQqbarVec3` slot. -/
@[expose] public def QqbarVec3Slot (p : BitVec 64) : Mem 64 → Prop :=
  QqbarSlot p ⋆ QqbarSlot (p + 104#64) ⋆ QqbarSlot (p + 208#64)

/-- Aliasing-safe domain-preserving pair of read-only `BrepQqbarVec3` operands. -/
@[expose] public def QqbarVec3CmpPairDom (st : PoolState) (aPtr bPtr : BitVec 64) (va vb : Pt3)
    (dA dB : BitVec 64 → Prop) : Mem 64 → Prop :=
  if aPtr = bPtr then fun m => va = vb ∧ WithDom (QqbarVec3At st aPtr va) dA m
  else WithDom (QqbarVec3At st aPtr va) dA ⋆ WithDom (QqbarVec3At st bPtr vb) dB

/-- 312-byte `BrepQqbarSectorJet { normal@0, kappa@208 }` denoting `j : SectorJetReal`. -/
@[expose] public def QqbarSectorJetAt (st : PoolState) (p : BitVec 64) (j : SectorJetReal) :
    Mem 64 → Prop :=
  QqbarVec2At st p j.normal ⋆ QqbarRealAt st (p + 208#64) j.kappa

/-! ## 3. Layer 1: Certified `Arb` Interval Filter Contracts (`1`–`5`) -/

/-- `brep_arb_sgn_filter(pool, sgn_out, x) -> {0, 1}`:
on `rc = 1`, certifies exact `cRealSgn r` for every `r ∈ vx`. -/
@[expose] public def brepArbSgnFilterSpec : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, sgnPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (oldSgn : BitVec 64) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (BiPool.At poolPtr st ⋆ cell64 sgnPtr oldSgn ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ∀ r : CReal, vx.contains r → sgn = BitVec.ofInt 64 (cRealSgn r)) →
        (BiPool.At poolPtr st ⋆ cell64 sgnPtr sgn ⋆ ArbAt st xPtr vx ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_arb_det2(ac, out, a, b, c, d) -> {0, 1}`: certified `Arb` enclosure of `a*d - b*c`. -/
@[expose] public def brepArbDet2Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, outPtr, aPtr, bPtr, cPtr, dPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (va vb vc vd : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (GeomArbCtxAt acPtr poolPtr st scrPtr scrCap ⋆ ArbSlot outPtr ⋆
       ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ ArbAt st cPtr vc ⋆ ArbAt st dPtr vd ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vout : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ ra rb rc' rd : CReal, va.contains ra → vb.contains rb →
            vc.contains rc' → vd.contains rd → vout.contains (ra * rd - rb * rc')) →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' outPtr vout ⋆
           ArbAt st' aPtr va ⋆ ArbAt st' bPtr vb ⋆
           ArbAt st' cPtr vc ⋆ ArbAt st' dPtr vd ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot outPtr ⋆
           ArbAt st' aPtr va ⋆ ArbAt st' bPtr vb ⋆
           ArbAt st' cPtr vc ⋆ ArbAt st' dPtr vd ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_arb_dot3(ac, out, u0, u1, u2, v3) -> {0, 1}`:
certified `Arb` enclosure of `u0*v3[0] + u1*v3[1] + u2*v3[2]`. -/
@[expose] public def brepArbDot3Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, outPtr, u0Ptr, u1Ptr, u2Ptr, v3Ptr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat)
      (vu0 vu1 vu2 vv0 vv1 vv2 : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (GeomArbCtxAt acPtr poolPtr st scrPtr scrCap ⋆ ArbSlot outPtr ⋆
       ArbAt st u0Ptr vu0 ⋆ ArbAt st u1Ptr vu1 ⋆ ArbAt st u2Ptr vu2 ⋆
       ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vout : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : Pt3, arbVec3Contains u vu0 vu1 vu2 → arbVec3Contains v vv0 vv1 vv2 →
            vout.contains (dot3dVal u v)) →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' outPtr vout ⋆
           ArbAt st' u0Ptr vu0 ⋆ ArbAt st' u1Ptr vu1 ⋆ ArbAt st' u2Ptr vu2 ⋆
           ArbVec3At st' v3Ptr vv0 vv1 vv2 ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot outPtr ⋆
           ArbAt st' u0Ptr vu0 ⋆ ArbAt st' u1Ptr vu1 ⋆ ArbAt st' u2Ptr vu2 ⋆
           ArbVec3At st' v3Ptr vv0 vv1 vv2 ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_arb_det3(ac, out, u3, v3, w3) -> {0, 1}`:
certified `Arb` enclosure of `det3Val u v w = u · (v × w)`. -/
@[expose] public def brepArbDet3Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, outPtr, u3Ptr, v3Ptr, w3Ptr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat)
      (vu0 vu1 vu2 vv0 vv1 vv2 vw0 vw1 vw2 : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (GeomArbCtxAt acPtr poolPtr st scrPtr scrCap ⋆ ArbSlot outPtr ⋆
       ArbVec3At st u3Ptr vu0 vu1 vu2 ⋆ ArbVec3At st v3Ptr vv0 vv1 vv2 ⋆
       ArbVec3At st w3Ptr vw0 vw1 vw2 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vout : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v w : Pt3, arbVec3Contains u vu0 vu1 vu2 →
            arbVec3Contains v vv0 vv1 vv2 → arbVec3Contains w vw0 vw1 vw2 →
            vout.contains (det3Val u v w)) →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' outPtr vout ⋆
           ArbVec3At st' u3Ptr vu0 vu1 vu2 ⋆ ArbVec3At st' v3Ptr vv0 vv1 vv2 ⋆
           ArbVec3At st' w3Ptr vw0 vw1 vw2 ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot outPtr ⋆
           ArbVec3At st' u3Ptr vu0 vu1 vu2 ⋆ ArbVec3At st' v3Ptr vv0 vv1 vv2 ⋆
           ArbVec3At st' w3Ptr vw0 vw1 vw2 ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_arb_vec3_sub(ac, out3, p, q) -> {0, 1}`:
certified componentwise `Arb` enclosure of `vec3Sub vp vq` preserving `WithDom` on `p, q`. -/
@[expose] public def brepArbVec3SubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (acPtr, out3Ptr, pPtr, qPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) (vp vq : Pt3)
      (dP dQ : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧
      (GeomArbCtxAt acPtr poolPtr st scrPtr scrCap ⋆ ArbVec3Slot out3Ptr ⋆
       WithDom (QqbarVec3At st pPtr vp) dP ⋆ WithDom (QqbarVec3At st qPtr vq) dQ ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (b0 b1 b2 : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          arbVec3Contains (vec3Sub vp vq) b0 b1 b2 →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbVec3At st' out3Ptr b0 b1 b2 ⋆
           WithDom (QqbarVec3At st' pPtr vp) dP ⋆ WithDom (QqbarVec3At st' qPtr vq) dQ ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomArbCtxAt acPtr poolPtr st' scrPtr scrCap ⋆ ArbVec3Slot out3Ptr ⋆
           WithDom (QqbarVec3At st' pPtr vp) dP ⋆ WithDom (QqbarVec3At st' qPtr vq) dQ ⋆ R) m' →
          Q (0#64, ()) m')

/-! ## 4. Layer 2: Certified Fail-Closed Scalar & Vector Order / Equality (`6`–`11`) -/

/-- `brep_qqbar_vec3_init(v)`: initializes all 3 `qqbar_t` headers in a raw 312-byte slot. -/
@[expose] public def brepQqbarVec3InitSpec : Spec [i64] [] :=
  fun (vPtr, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (QqbarVec3HdrSlot vPtr ⋆ R) m ∧
      ∀ m' : Mem 64, (QqbarVec3EmptySlot vPtr ⋆ R) m' → Q () m'

/-- `brep_qqbar_cmp_re_cert(ctx, sgn_out, x, y) -> {0, 1, 2}`:
aliasing-safe certified real comparison (`rc = 1 → sgn = cRealSgn (x - y)`), `ar` unchanged. -/
@[expose] public def brepQqbarCmpReCertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (x y : CReal) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (cRealSgn (x - y))) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ QqbarRealCmpPairDom st' xPtr yPtr x y dX dY ⋆ R) m' → Q (rc, ()) m'

/-- `brep_qqbar_sgn(ctx, sgn_out, x) -> {0, 1, 2}`:
`Arb`-filtered certified exact sign (`rc = 1 → sgn = cRealSgn x`), `ar` unchanged. -/
@[expose] public def brepQqbarSgnSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (x : CReal) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (QqbarRealAt st xPtr x) dX ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (cRealSgn x)) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ WithDom (QqbarRealAt st' xPtr x) dX ⋆ R) m' → Q (rc, ()) m'

/-- `brep_qqbar_eq_re(ctx, x, y) -> {0, 1, 2}`:
`Arb`-filtered certified real equality (`0 → x ≠ y`, `1 → x = y`, `2` fail-closed). -/
@[expose] public def brepQqbarEqReSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (x y : CReal) (dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarRealCmpPairDom st xPtr yPtr x y dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 0#64 → x ≠ y) → (rc = 1#64 → x = y) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarRealCmpPairDom st' xPtr yPtr x y dX dY ⋆ R) m' → Q (rc, ()) m'

/-- `brep_qqbar_vec2_eq(ctx, a, b) -> {0, 1, 2}`:
fast `Arb` disjointness filter → exact `qqbar` fallback (`0 → va ≠ vb`, `1 → va = vb`, `2` err). -/
@[expose] public def brepQqbarVec2EqSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (va vb : Pt2) (dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarVec2CmpPairDom st aPtr bPtr va vb dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 0#64 → va ≠ vb) → (rc = 1#64 → va = vb) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarVec2CmpPairDom st' aPtr bPtr va vb dA dB ⋆ R) m' → Q (rc, ()) m'

/-- `brep_qqbar_vec3_eq(ctx, a, b) -> {0, 1, 2}`:
fast `Arb` disjointness filter → exact `qqbar` fallback (`0 → va ≠ vb`, `1 → va = vb`, `2` err). -/
@[expose] public def brepQqbarVec3EqSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (va vb : Pt3) (dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarVec3CmpPairDom st aPtr bPtr va vb dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 0#64 → va ≠ vb) → (rc = 1#64 → va = vb) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarVec3CmpPairDom st' aPtr bPtr va vb dA dB ⋆ R) m' → Q (rc, ()) m'

/-! ## 5. Layer 3: Exact Algebraic Dot / Cross / Det & Orientation Predicates (`12`–`20`) -/

/-- `brep_qqbar_dot2d(ctx, res, a, b) -> {0, 1}`:
exact 2D algebraic inner product `dot2dVal va vb` committed into `res` with zero temp leak. -/
@[expose] public def brepQqbarDot2dSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (va vb : Pt2) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆
       WithDom (QqbarVec2At st aPtr va) dA ⋆ WithDom (QqbarVec2At st bPtr vb) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarRealAt st' resPtr (dot2dVal va vb)) dRes' ⋆
           WithDom (QqbarVec2At st' aPtr va) dA ⋆
           WithDom (QqbarVec2At st' bPtr vb) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆
           WithDom (QqbarVec2At st' aPtr va) dA ⋆
           WithDom (QqbarVec2At st' bPtr vb) dB ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qqbar_dot3d(ctx, res, a, b) -> {0, 1}`:
exact 3D algebraic inner product `dot3dVal va vb` committed into `res` with zero temp leak. -/
@[expose] public def brepQqbarDot3dSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (va vb : Pt3) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆
       WithDom (QqbarVec3At st aPtr va) dA ⋆ WithDom (QqbarVec3At st bPtr vb) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarRealAt st' resPtr (dot3dVal va vb)) dRes' ⋆
           WithDom (QqbarVec3At st' aPtr va) dA ⋆
           WithDom (QqbarVec3At st' bPtr vb) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆
           WithDom (QqbarVec3At st' aPtr va) dA ⋆
           WithDom (QqbarVec3At st' bPtr vb) dB ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qqbar_det2(ctx, res, a, b, c, d) -> {0, 1}`:
exact algebraic 2×2 determinant `va * vd - vb * vc` committed into `res`. -/
@[expose] public def brepQqbarDet2Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, cPtr, dPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (va vb vc vd : CReal) (dRes dA dB dC dD : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆
       WithDom (QqbarRealAt st aPtr va) dA ⋆ WithDom (QqbarRealAt st bPtr vb) dB ⋆
       WithDom (QqbarRealAt st cPtr vc) dC ⋆ WithDom (QqbarRealAt st dPtr vd) dD ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarRealAt st' resPtr (va * vd - vb * vc)) dRes' ⋆
           WithDom (QqbarRealAt st' aPtr va) dA ⋆ WithDom (QqbarRealAt st' bPtr vb) dB ⋆
           WithDom (QqbarRealAt st' cPtr vc) dC ⋆ WithDom (QqbarRealAt st' dPtr vd) dD ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆
           WithDom (QqbarRealAt st' aPtr va) dA ⋆ WithDom (QqbarRealAt st' bPtr vb) dB ⋆
           WithDom (QqbarRealAt st' cPtr vc) dC ⋆ WithDom (QqbarRealAt st' dPtr vd) dD ⋆ R) m' →
          Q (0#64, ()) m')

/-- `brep_qqbar_cross3d(ctx, out, v, w) -> {0, 1}`:
exact 3D algebraic cross product `cross3dVal vv vw`. -/
@[expose] public def brepQqbarCross3dSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, vPtr, wPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (vv vw : Pt3) (dOut dV dW : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarVec3Slot outPtr) dOut ⋆
       WithDom (QqbarVec3At st vPtr vv) dV ⋆ WithDom (QqbarVec3At st wPtr vw) dW ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dOut' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (rc = 1#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarVec3At st' outPtr (cross3dVal vv vw)) dOut' ⋆
           WithDom (QqbarVec3At st' vPtr vv) dV ⋆
           WithDom (QqbarVec3At st' wPtr vw) dW ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarVec3Slot outPtr) dOut' ⋆
           WithDom (QqbarVec3At st' vPtr vv) dV ⋆
           WithDom (QqbarVec3At st' wPtr vw) dW ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qqbar_vec3_sub(ctx, out, p, q) -> {0, 1}`:
exact 3D algebraic vector difference `vec3Sub vp vq`. -/
@[expose] public def brepQqbarVec3SubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, pPtr, qPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (vp vq : Pt3) (dOut dP dQ : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarVec3Slot outPtr) dOut ⋆
       WithDom (QqbarVec3At st pPtr vp) dP ⋆ WithDom (QqbarVec3At st qPtr vq) dQ ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dOut' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (rc = 1#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarVec3At st' outPtr (vec3Sub vp vq)) dOut' ⋆
           WithDom (QqbarVec3At st' pPtr vp) dP ⋆
           WithDom (QqbarVec3At st' qPtr vq) dQ ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarVec3Slot outPtr) dOut' ⋆
           WithDom (QqbarVec3At st' pPtr vp) dP ⋆
           WithDom (QqbarVec3At st' qPtr vq) dQ ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qqbar_cross2d_sgn(ctx, sgn_out, u, v) -> {0, 1, 2}`:
`Arb`-filtered exact 2D cross-product sign (`rc = 1 → sgn = cross2dSgn vu vv`), `ar` unchanged. -/
@[expose] public def brepQqbarCross2dSgnSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, uPtr, vPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (vu vv : Pt2) (dU dV : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆
       WithDom (QqbarVec2At st uPtr vu) dU ⋆ WithDom (QqbarVec2At st vPtr vv) dV ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (cross2dSgn vu vv)) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆
         WithDom (QqbarVec2At st' uPtr vu) dU ⋆ WithDom (QqbarVec2At st' vPtr vv) dV ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_qqbar_orient2d(ctx, sgn_out, a, b, c) -> {0, 1, 2}`:
`Arb`-filtered exact 2D orientation (`rc = 1 → sgn = orient2dSgn va vb vc`), `ar` unchanged. -/
@[expose] public def brepQqbarOrient2dSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, aPtr, bPtr, cPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (va vb vc : Pt2) (dA dB dC : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec2At st aPtr va) dA ⋆
       WithDom (QqbarVec2At st bPtr vb) dB ⋆ WithDom (QqbarVec2At st cPtr vc) dC ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (orient2dSgn va vb vc)) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ WithDom (QqbarVec2At st' aPtr va) dA ⋆
         WithDom (QqbarVec2At st' bPtr vb) dB ⋆ WithDom (QqbarVec2At st' cPtr vc) dC ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_qqbar_det3_sgn(ctx, sgn_out, u, v, w) -> {0, 1, 2}`:
`Arb`-filtered exact 3×3 determinant sign (`rc = 1 → sgn = det3Sgn vu vv vw`), `ar` unchanged. -/
@[expose] public def brepQqbarDet3SgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, uPtr, vPtr, wPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (vu vv vw : Pt3) (dU dV dW : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec3At st uPtr vu) dU ⋆
       WithDom (QqbarVec3At st vPtr vv) dV ⋆ WithDom (QqbarVec3At st wPtr vw) dW ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (det3Sgn vu vv vw)) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ WithDom (QqbarVec3At st' uPtr vu) dU ⋆
         WithDom (QqbarVec3At st' vPtr vv) dV ⋆ WithDom (QqbarVec3At st' wPtr vw) dW ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_qqbar_orient3d(ctx, sgn_out, a, b, c, d) -> {0, 1, 2}`:
`Arb`-filtered exact 3D orientation (`rc = 1 → sgn = orient3dSgn va vb vc vd`), `ar` unchanged. -/
@[expose] public def brepQqbarOrient3dSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, aPtr, bPtr, cPtr, dPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (va vb vc vd : Pt3)
      (dA dB dC dD : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (QqbarVec3At st aPtr va) dA ⋆
       WithDom (QqbarVec3At st bPtr vb) dB ⋆ WithDom (QqbarVec3At st cPtr vc) dC ⋆
       WithDom (QqbarVec3At st dPtr vd) dD ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → sgn = BitVec.ofInt 64 (orient3dSgn va vb vc vd)) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ WithDom (QqbarVec3At st' aPtr va) dA ⋆
         WithDom (QqbarVec3At st' bPtr vb) dB ⋆ WithDom (QqbarVec3At st' cPtr vc) dC ⋆
         WithDom (QqbarVec3At st' dPtr vd) dD ⋆ R) m' → Q (rc, ()) m'

/-! ## 6. Layer 4: Exact Knife-Edge Radial & Curvature-Jet Sector Ordering (`21`–`23`) -/

/-- `brep_qqbar_halfplane(ctx, sgn_tmp, r) -> {0, 1, 2, 3}`:
exact half-plane classification (`0`: upper, `1`: lower, `2`: degenerate `(0, 0)`, `3`: err). -/
@[expose] public def brepQqbarHalfplaneSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, tmpPtr, rPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldTmp : BitVec 64) (vr : Pt2) (dR : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 tmpPtr oldTmp ⋆ WithDom (QqbarVec2At st rPtr vr) dR ⋆ R) m ∧
      ∀ (rc newTmp : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 0#64 → vr ≠ ((0 : CReal), (0 : CReal)) ∧ halfPlane vr = 0) →
        (rc = 1#64 → vr ≠ ((0 : CReal), (0 : CReal)) ∧ halfPlane vr = 1) →
        (rc = 2#64 → vr = ((0 : CReal), (0 : CReal))) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 tmpPtr newTmp ⋆ WithDom (QqbarVec2At st' rPtr vr) dR ⋆ R) m' → Q (rc, ()) m'

/-- `brep_qqbar_radial_cmp(ctx, sgn_out, r1, r2) -> {0, 1, 2, 3}`:
exact cyclic angular order (`rc = 1` certifies non-zero rays & `sgn = radialCmp r1 r2`;
`rc = 3` certifies degenerate zero ray `r1 = (0, 0) ∨ r2 = (0, 0)`). -/
@[expose] public def brepQqbarRadialCmpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, r1Ptr, r2Ptr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (vr1 vr2 : Pt2) (d1 d2 : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆
       WithDom (QqbarVec2At st r1Ptr vr1) d1 ⋆ WithDom (QqbarVec2At st r2Ptr vr2) d2 ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vr1 ≠ ((0 : CReal), (0 : CReal)) ∧ vr2 ≠ ((0 : CReal), (0 : CReal)) ∧
          sgn = BitVec.ofInt 64 (radialCmp vr1 vr2)) →
        (rc = 3#64 → vr1 = ((0 : CReal), (0 : CReal)) ∨ vr2 = ((0 : CReal), (0 : CReal))) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆
         WithDom (QqbarVec2At st' r1Ptr vr1) d1 ⋆ WithDom (QqbarVec2At st' r2Ptr vr2) d2 ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_qqbar_sector_jet_cmp(ctx, sgn_out, j1, j2) -> {0, 1, 2, 3}`:
exact knife-edge sector jet order (`radialCmp` on outward normals, exact signed normal-curvature
`κ₁` vs `κ₂` tie-break on tangential faces, zero `atan2` / zero `0.01` nudges). -/
@[expose] public def brepQqbarSectorJetCmpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sgnPtr, j1Ptr, j2Ptr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (oldSgn : BitVec 64) (vj1 vj2 : SectorJetReal) (d1 d2 : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (QqbarSectorJetAt st j1Ptr vj1) d1 ⋆
       WithDom (QqbarSectorJetAt st j2Ptr vj2) d2 ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vj1.normal ≠ ((0 : CReal), (0 : CReal)) ∧
          vj2.normal ≠ ((0 : CReal), (0 : CReal)) ∧
          sgn = BitVec.ofInt 64 (sectorJetCmp vj1 vj2)) →
        (rc = 3#64 → vj1.normal = ((0 : CReal), (0 : CReal)) ∨
          vj2.normal = ((0 : CReal), (0 : CReal))) →
        (GeomQqbarCtxAt ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         cell64 sgnPtr sgn ⋆ WithDom (QqbarSectorJetAt st' j1Ptr vj1) d1 ⋆
         WithDom (QqbarSectorJetAt st' j2Ptr vj2) d2 ⋆ R) m' → Q (rc, ()) m'

/-! ## 7. Exact `23`-Row Specification Table Aligned 1-to-1 with `brepQqbarGeom_fns` -/

/-- Closed `23`-row specification table for `BRep/Src/QqbarGeom.lean`. -/
@[expose] public def brepQqbarGeomSpecs : List SpecEntry :=
  [ { name := "brep_arb_sgn_filter", as := [i64, i64, i64], rs := [i64],
      spec := brepArbSgnFilterSpec }
  , { name := "brep_arb_det2", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepArbDet2Spec }
  , { name := "brep_arb_dot3", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepArbDot3Spec }
  , { name := "brep_arb_det3", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepArbDet3Spec }
  , { name := "brep_arb_vec3_sub", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepArbVec3SubSpec }
  , { name := "brep_qqbar_vec3_init", as := [i64], rs := [],
      spec := brepQqbarVec3InitSpec }
  , { name := "brep_qqbar_cmp_re_cert", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarCmpReCertSpec }
  , { name := "brep_qqbar_sgn", as := [i64, i64, i64], rs := [i64],
      spec := brepQqbarSgnSpec }
  , { name := "brep_qqbar_eq_re", as := [i64, i64, i64], rs := [i64],
      spec := brepQqbarEqReSpec }
  , { name := "brep_qqbar_vec2_eq", as := [i64, i64, i64], rs := [i64],
      spec := brepQqbarVec2EqSpec }
  , { name := "brep_qqbar_vec3_eq", as := [i64, i64, i64], rs := [i64],
      spec := brepQqbarVec3EqSpec }
  , { name := "brep_qqbar_dot2d", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarDot2dSpec }
  , { name := "brep_qqbar_dot3d", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarDot3dSpec }
  , { name := "brep_qqbar_det2", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarDet2Spec }
  , { name := "brep_qqbar_cross3d", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarCross3dSpec }
  , { name := "brep_qqbar_vec3_sub", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarVec3SubSpec }
  , { name := "brep_qqbar_cross2d_sgn", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarCross2dSgnSpec }
  , { name := "brep_qqbar_orient2d", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarOrient2dSpec }
  , { name := "brep_qqbar_det3_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarDet3SgnSpec }
  , { name := "brep_qqbar_orient3d", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarOrient3dSpec }
  , { name := "brep_qqbar_halfplane", as := [i64, i64, i64], rs := [i64],
      spec := brepQqbarHalfplaneSpec }
  , { name := "brep_qqbar_radial_cmp", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarRadialCmpSpec }
  , { name := "brep_qqbar_sector_jet_cmp", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarSectorJetCmpSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
