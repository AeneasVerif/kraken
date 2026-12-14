/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.BezierCert

/-!
# Arch-Free `Spec.XFree` Contracts for Phase-2 Rational Bézier, Pinch & Helix-Guard Certificates
  (`BRep/Spec/BezierCert.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `5` pure-GPR dual-arch
Phase-2 Bézier certificate-checking functions in `BRep/Src/BezierCert.lean`:
* `brep_bezier_check_ctrl_net_box`: returns `1` iff `CtrlNetBoxCertOk pts box`, else `0`.
* `brep_bezier_check_de_casteljau_mid`: returns `1` iff `DeCasteljauMidCertOk c0 c1 c2 c3 midPt`,
  else `0`.
* `brep_bezier_check_c1_join`: returns `1` iff `BezierC1JoinCertOk a2 a3 b0 b1`, else `0`.
* `brep_lathe_check_pinch_guard`: exact 3-way classifier returning `1` iff
  `LatheProfileRegular pts`, `2` iff `LatheProfilePinch pts`, and `0` otherwise.
* `brep_helix_check_rational_guard`: fail-closed `R03` gate returning `0` iff
  `IsTranscendentalHelix h` and `1` iff `IsAlgebraicAdmissible h`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Signed Range & Read-Only Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def bezierInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 32-byte `BrepRatCtrlPt` at `p`. -/
@[expose] public def RatCtrlPtAt (p : BitVec 64) (pt : RatCtrlPtModel) (m : Mem 64) : Prop :=
  bezierInI64Range pt.wx ∧ bezierInI64Range pt.wy ∧
  bezierInI64Range pt.wz ∧ bezierInI64Range pt.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.wx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.wy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.wz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pt.w)

/-- Contiguous read-only array of `BrepRatCtrlPt` records (stride `32`). -/
@[expose] public def RatCtrlPtArrayAt (base : BitVec 64) (pts : List RatCtrlPtModel)
    (m : Mem 64) : Prop :=
  pts.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < pts.length),
    RatCtrlPtAt (base + BitVec.ofNat 64 (32 * i)) (pts[i]'hi) m

/-- Contiguous read-only 4-point cubic Bézier segment `c[0..3]` (128 bytes) at `p`. -/
@[expose] public def RatCtrlPtCubicAt (p : BitVec 64) (c0 c1 c2 c3 : RatCtrlPtModel)
    (m : Mem 64) : Prop :=
  RatCtrlPtAt p c0 m ∧
  RatCtrlPtAt (p + 32#64) c1 m ∧
  RatCtrlPtAt (p + 64#64) c2 m ∧
  RatCtrlPtAt (p + 96#64) c3 m

/-- Exact read-only layout of one 64-byte `BrepBezierBox3` at `p`. -/
@[expose] public def BezierBox3At (p : BitVec 64) (b : BezierBox3Model) (m : Mem 64) : Prop :=
  bezierInI64Range b.xmin ∧ bezierInI64Range b.xmax ∧
  bezierInI64Range b.ymin ∧ bezierInI64Range b.ymax ∧
  bezierInI64Range b.zmin ∧ bezierInI64Range b.zmax ∧
  bezierInI64Range b.scaleDen ∧ bezierInI64Range b.pad ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.xmin) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.xmax) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.ymin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.ymax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.zmin) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.zmax) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 b.scaleDen) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 b.pad)

/-- Exact read-only layout of one 32-byte `BrepHelixGuardView` at `p`. -/
@[expose] public def HelixGuardViewAt (p : BitVec 64) (h : HelixGuardModel) (m : Mem 64) : Prop :=
  bezierInI64Range h.sweepNz ∧ bezierInI64Range h.pitchNz ∧
  bezierInI64Range h.radiusPos ∧ bezierInI64Range h.constPitch ∧
  loadVal m i64 p = some (BitVec.ofInt 64 h.sweepNz) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 h.pitchNz) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 h.radiusPos) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 h.constPitch)

/-! ## 2. Phase-2 Bézier Certificate `Spec.XFree` Contracts -/

/-- 1. `brep_bezier_check_ctrl_net_box(pts, n_pts, box) -> {0, 1}` certifies
`CtrlNetBoxCertOk pts box`. -/
@[expose] public def brepBezierCheckCtrlNetBoxSpec : Spec [i64, i64, i64] [i64] :=
  fun (ptsPtr, nBv, boxPtr, ()) m Q _ =>
    ∃ (pts : List RatCtrlPtModel) (box : BezierBox3Model),
      nBv = BitVec.ofNat 64 pts.length ∧
      RatCtrlPtArrayAt ptsPtr pts m ∧
      BezierBox3At boxPtr box m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ CtrlNetBoxCertOk pts box) →
        Q (rc, ()) m

/-- 2. `brep_bezier_check_de_casteljau_mid(c4, mid_pt) -> {0, 1}` certifies
`DeCasteljauMidCertOk c0 c1 c2 c3 midPt`. -/
@[expose] public def brepBezierCheckDeCasteljauMidSpec : Spec [i64, i64] [i64] :=
  fun (c4Ptr, midPtr, ()) m Q _ =>
    ∃ (c0 c1 c2 c3 midPt : RatCtrlPtModel),
      RatCtrlPtCubicAt c4Ptr c0 c1 c2 c3 m ∧
      RatCtrlPtAt midPtr midPt m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ DeCasteljauMidCertOk c0 c1 c2 c3 midPt) →
        Q (rc, ()) m

/-- 3. `brep_bezier_check_c1_join(seg_a, seg_b) -> {0, 1}` certifies
`BezierC1JoinCertOk a2 a3 b0 b1`. -/
@[expose] public def brepBezierCheckC1JoinSpec : Spec [i64, i64] [i64] :=
  fun (segAPtr, segBPtr, ()) m Q _ =>
    ∃ (a0 a1 a2 a3 b0 b1 b2 b3 : RatCtrlPtModel),
      RatCtrlPtCubicAt segAPtr a0 a1 a2 a3 m ∧
      RatCtrlPtCubicAt segBPtr b0 b1 b2 b3 m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ BezierC1JoinCertOk a2 a3 b0 b1) →
        Q (rc, ()) m

/-- 4. `brep_lathe_check_pinch_guard(profile, n_pts) -> {0, 1, 2}` classifies `R08` lathe
profiles (`1` = regular, `2` = interior `r = 0` pinch detected, `0` = invalid/negative). -/
@[expose] public def brepLatheCheckPinchGuardSpec : Spec [i64, i64] [i64] :=
  fun (profPtr, nBv, ()) m Q _ =>
    ∃ (pts : List RatCtrlPtModel),
      nBv = BitVec.ofNat 64 pts.length ∧
      RatCtrlPtArrayAt profPtr pts m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        (rc = 1#64 ↔ LatheProfileRegular pts) →
        (rc = 2#64 ↔ LatheProfilePinch pts) →
        (rc = 0#64 ↔ ¬ LatheProfileValid pts) →
        Q (rc, ()) m

/-- 5. `brep_helix_check_rational_guard(sweep_nz, pitch_nz, radius_pos, const_pitch) -> {0, 1}`
enforces fail-closed `R03` transcendental constant-pitch helix rejection. -/
@[expose] public def brepHelixCheckRationalGuardSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (swBv, piBv, raBv, cpBv, ()) m Q _ =>
    let h : HelixGuardModel := ⟨swBv.toInt, piBv.toInt, raBv.toInt, cpBv.toInt⟩
    ∀ (rc : BitVec 64),
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 ↔ IsTranscendentalHelix h) →
      (rc = 1#64 ↔ IsAlgebraicAdmissible h) →
      Q (rc, ()) m

@[expose] public def brepBezierCertSpecs : List SpecEntry :=
  [ { name := "brep_bezier_check_ctrl_net_box", as := [i64, i64, i64], rs := [i64],
      spec := brepBezierCheckCtrlNetBoxSpec }
  , { name := "brep_bezier_check_de_casteljau_mid", as := [i64, i64], rs := [i64],
      spec := brepBezierCheckDeCasteljauMidSpec }
  , { name := "brep_bezier_check_c1_join", as := [i64, i64], rs := [i64],
      spec := brepBezierCheckC1JoinSpec }
  , { name := "brep_lathe_check_pinch_guard", as := [i64, i64], rs := [i64],
      spec := brepLatheCheckPinchGuardSpec }
  , { name := "brep_helix_check_rational_guard", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepHelixCheckRationalGuardSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
