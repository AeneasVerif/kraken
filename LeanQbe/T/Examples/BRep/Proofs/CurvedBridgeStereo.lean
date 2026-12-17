/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeRays
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeBvh
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeUv
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Stereographic `(1, 1, 2)` Algebra, Ray Parity, & Curved UV Trimming Loops
  (`BRep/Proofs/CurvedBridgeStereo.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) shared foundation
for curved witness-bridge discharges (`CurvedBridgeCyl`, `CurvedBridgeCylSphere`,
`CurvedBridgeTorus`):
* Exact pure-`ℚ` stereographic circle parametrization (`stereoCos`, `stereoSin`), quadrant
  surjectivity (zero `sqrt`), arc injectivity, and quadratic ray-crossing parity.
* Real curved UV-loop non-crossing proofs (`stereoCircle4Arcs_noCross`,
  `stereoConcentricHole_noCross`) populating `UvNoCrossCert.curvedDisjoint` + `CertifiedUvFaceSpec`.
* Shared polar/periodic watertightness topology checker (`polarSheetTopoCheck`,
  `sheetIsWatertight_of_polarCheck`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (at_mul_lt_of_pos_left at_mul_lt_of_pos_right
  ball_coord_diff_ab cSqrt_pos_dcel mp_sq_le_implies_abs_le sq_lt_sq_bounds_loc)

/-! ## 0. Pure-Kernel `CReal` Micro-Kit -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem c_two_eq : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat (2 : Rat) = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])

private theorem c_two_pos : (0 : CReal) < 2 := cReal_ofRat_lt_iff.mpr (by decide)

private theorem c_lt_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩

private theorem c_le_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩

private theorem c_lt_tr {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c := c_lt_le h1 h2.1

private theorem c_not_le_of_lt {a b : CReal} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (CReal.le_antisymm h.1 hba)

private theorem c_le_of_not_lt {a b : CReal} (h : ¬ (b < a)) : a ≤ b :=
  (CReal.le_total a b).elim id fun hba =>
    Classical.byContradiction fun hnab => h ⟨hba, fun heq => hnab (heq ▸ CReal.le_refl _)⟩

private theorem c_add_lt_r {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1)⟩

private theorem c_add_lt_l {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact c_add_lt_r c h

private theorem c_add_le_lt {a b c d : CReal} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  c_le_lt (CReal.add_le_add_right c h1) (c_add_lt_l b h2)

private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := c_add_lt_r (-a) h; rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem c_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b := by
  have h1 := c_add_lt_r a h
  rwa [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
    CReal.add_zero] at h1

private theorem c_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => by
    have h1 := congrArg Neg.neg heq; rw [CReal.neg_neg, CReal.neg_neg] at h1; exact h.2 h1.symm⟩

private theorem c_neg_pos {a : CReal} (h : a < 0) : (0 : CReal) < -a := by
  have h1 := c_neg_lt_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_lt_zero {a : CReal} (h : (0 : CReal) < a) : -a < (0 : CReal) := by
  have h1 := c_neg_lt_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]

private theorem c_sum2_eq_zero {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := CReal.le_antisymm
    (by have := CReal.add_le_add_left a hb; rwa [CReal.add_zero, h] at this) ha
  rw [ha0, CReal.zero_add] at h; exact ⟨ha0, h⟩

private theorem c_diff_sq (a b : CReal) : (a - b) * (a + b) = a * a - b * b := by
  rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm b a]
  simp only [CReal.sub_eq_add_neg, CReal.neg_add]
  calc a * a + a * b + (-(a * b) + -(b * b))
      = (a * b + -(a * b)) + (a * a + -(b * b)) := by ac_rfl
    _ = a * a + -(b * b) := by rw [CReal.add_neg_cancel, CReal.zero_add]

private theorem c_quad_complete (A B C t : CReal) :
    A * (A * t * t + (2 : CReal) * B * t + C) = (A * t + B) * (A * t + B) - (B * B - A * C) := by
  rw [c_two_eq]
  simp only [CReal.add_mul, CReal.mul_add, CReal.one_mul, CReal.sub_eq_add_neg, CReal.neg_add,
    CReal.neg_neg]
  calc A * (A * t * t) + (A * (B * t) + A * (B * t)) + A * C
      = (B * B + -(B * B)) + (A * (A * t * t) + (A * (B * t) + A * (B * t)) + A * C) := by
          rw [CReal.add_neg_cancel, CReal.zero_add]
    _ = A * t * (A * t) + B * (A * t) + (A * t * B + B * B) + (-(B * B) + A * C) := by ac_rfl

private theorem c_stereo_circle_num (t : CReal) :
    ((1 : CReal) - t * t) * ((1 : CReal) - t * t) + ((2 : CReal) * t) * ((2 : CReal) * t) =
      ((1 : CReal) + t * t) * ((1 : CReal) + t * t) := by
  have h4 : (2 : CReal) * t * ((2 : CReal) * t) = t * t + t * t + t * t + t * t := by
    rw [c_two_eq, CReal.add_mul, CReal.one_mul, CReal.add_mul, CReal.mul_add]; ac_rfl
  rw [h4, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.add_mul, CReal.mul_add, CReal.mul_add]
  simp only [CReal.one_mul, CReal.mul_one, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
  calc 1 + -(t * t) + (-(t * t) + t * t * (t * t)) + (t * t + t * t + t * t + t * t)
      = (t * t + -(t * t)) + (t * t + -(t * t)) +
        (1 + t * t + (t * t + t * t * (t * t))) := by ac_rfl
    _ = 1 + t * t + (t * t + t * t * (t * t)) := by
        rw [CReal.add_neg_cancel, CReal.zero_add, CReal.zero_add]

/-! ## 1. Shared Stereographic `(1, 1, 2)` Algebra & Quadratic Ray-Crossing Parity -/

/-- Exact pure-rational stereographic cosine `(1 - t²) / (1 + t²)` on `CReal`. -/
@[expose] public noncomputable def stereoCos (t : CReal) : CReal :=
  ((1 : CReal) - t * t) / ((1 : CReal) + t * t)

/-- Exact pure-rational stereographic sine `2t / (1 + t²)` on `CReal`. -/
@[expose] public noncomputable def stereoSin (t : CReal) : CReal :=
  ((2 : CReal) * t) / ((1 : CReal) + t * t)

public theorem cReal_div_cancel_right {a b : CReal} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
    CReal.mul_inv_cancel hb, CReal.mul_one]

public theorem cReal_sq_le_sq_of_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b :=
  CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hab ha)
    (CReal.mul_le_mul_of_nonneg_right hab (CReal.le_trans ha hab))

public theorem cReal_sq_lt_sq_of_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a < b) :
    a * a < b * b := by
  have hb : (0 : CReal) < b := c_le_lt ha hab
  have h1 : a * a ≤ a * b := CReal.mul_le_mul_of_nonneg_left hab.1 ha
  have h2 : a * b < b * b := at_mul_lt_of_pos_right hab hb
  exact c_le_lt h1 h2

public theorem cReal_le_of_sq_le_sq {a b : CReal} (hb : (0 : CReal) ≤ b) (hsq : a * a ≤ b * b) :
    -b ≤ a ∧ a ≤ b :=
  mp_sq_le_implies_abs_le hb hsq

public theorem cReal_lt_of_sq_lt_sq {a b : CReal} (hb : (0 : CReal) < b) (hsq : a * a < b * b) :
    -b < a ∧ a < b :=
  sq_lt_sq_bounds_loc hb hsq

public theorem cSqrt_pos_of_pos_cb {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x :=
  cSqrt_pos_dcel hx

public theorem cSqrt_sq_eq_self {x : CReal} (hx : (0 : CReal) ≤ x) :
    cSqrt (x * x) = x :=
  CReal.eq_of_sq_eq (cSqrt_nonneg (x * x)) hx (cSqrt_mul_self (CReal.sq_nonneg x))

public theorem exists_min2_pos_cb {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl a, h⟩
  · exact ⟨b, hb, h, CReal.le_refl b⟩

public theorem ball_coord_bounds_cb {p q : Pt3} {r : CReal} (hr : (0 : CReal) < r)
    (hb : Ball p r q) :
    p.1 - r < q.1 ∧ q.1 < p.1 + r ∧
    p.2.1 - r < q.2.1 ∧ q.2.1 < p.2.1 + r ∧
    p.2.2 - r < q.2.2 ∧ q.2.2 < p.2.2 + r := by
  have hdiff : ∀ {a b : CReal}, (-r < a - b ∧ a - b < r) → a - r < b ∧ b < a + r :=
    fun {a b} h =>
      ⟨by have h1 := c_add_lt_r b h.2; rw [c_sub_add_cancel] at h1
          have h2 := c_add_lt_r (-r) h1
          rwa [CReal.add_comm r b, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
            ← CReal.sub_eq_add_neg] at h2,
       by have h1 := c_add_lt_r b h.1; rw [c_sub_add_cancel] at h1
          have h2 := c_add_lt_l r h1
          rwa [← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add, CReal.add_comm r a] at h2⟩
  have ⟨hx, hy, hz⟩ := ball_coord_diff_ab hr hb
  have ⟨hx1, hx2⟩ := hdiff hx; have ⟨hy1, hy2⟩ := hdiff hy; have ⟨hz1, hz2⟩ := hdiff hz
  exact ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩

public theorem bernstein_2_0_cb (t : CReal) :
    bernstein 2 0 t = ((1 : CReal) - t) * ((1 : CReal) - t) := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * ((1 - t) * 1)) = _
  rw [Rat.intCast_one, CReal.ofRat_one, CReal.one_mul, CReal.one_mul, CReal.mul_one]

public theorem bernstein_2_1_cb (t : CReal) :
    bernstein 2 1 t = (2 : CReal) * t * ((1 : CReal) - t) := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((2 : Int) : Rat) * (t * 1) * ((1 - t) * 1) = _
  rw [Rat.intCast_ofNat, CReal.mul_one, CReal.mul_one]; rfl

public theorem bernstein_2_2_cb (t : CReal) : bernstein 2 2 t = t * t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * (t * (t * 1)) * 1 = _
  rw [Rat.intCast_one, CReal.ofRat_one, CReal.one_mul, CReal.mul_one, CReal.mul_one]

public theorem bernstein_1_0_cb (t : CReal) : bernstein 1 0 t = (1 : CReal) - t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * 1) = _
  rw [Rat.intCast_one, CReal.ofRat_one, CReal.one_mul, CReal.one_mul, CReal.mul_one]

public theorem bernstein_1_1_cb (t : CReal) : bernstein 1 1 t = t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * (t * 1) * 1 = _
  rw [Rat.intCast_one, CReal.ofRat_one, CReal.one_mul, CReal.mul_one, CReal.mul_one]

/-- Strictly positive stereographic denominator `1 + t² > 0`. -/
public theorem stereo_den_pos (t : CReal) : (0 : CReal) < (1 : CReal) + t * t := by
  have h := c_add_le_lt (CReal.sq_nonneg t) cReal_zero_lt_one
  rwa [CReal.zero_add, CReal.add_comm] at h

/-- Exact unit circle identity `stereoCos(t)² + stereoSin(t)² = 1` over `CReal`. -/
public theorem stereo_unit_circle (t : CReal) :
    stereoCos t * stereoCos t + stereoSin t * stereoSin t = 1 := by
  unfold stereoCos stereoSin
  have hW : (0 : CReal) < (1 : CReal) + t * t := stereo_den_pos t
  have hcan : ((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹ = 1 :=
    CReal.mul_inv_cancel hW.2.symm
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  calc
    (1 - t * t) * (1 + t * t)⁻¹ * ((1 - t * t) * (1 + t * t)⁻¹) +
        (2 : CReal) * t * (1 + t * t)⁻¹ * ((2 : CReal) * t * (1 + t * t)⁻¹)
        = (((1 : CReal) - t * t) * ((1 : CReal) - t * t) + ((2 : CReal) * t) * ((2 : CReal) * t)) *
            (((1 : CReal) + t * t)⁻¹ * ((1 : CReal) + t * t)⁻¹) := by
            rw [CReal.add_mul]; congr 1 <;> ac_rfl
    _ = (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) *
            (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) := by
            rw [c_stereo_circle_num]; ac_rfl
    _ = 1 := by rw [hcan, CReal.one_mul]

/-- On `[0, 1]`, `(stereoCos t, stereoSin t)` lies in the closed first quadrant `[0, 1]²`. -/
public theorem stereo_first_quadrant_bounds {t : CReal} (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) :
    (0 : CReal) ≤ stereoCos t ∧ stereoCos t ≤ 1 ∧
    (0 : CReal) ≤ stereoSin t ∧ stereoSin t ≤ 1 := by
  have hW := stereo_den_pos t
  have ht2 : t * t ≤ 1 := by
    have h := cReal_sq_le_sq_of_nonneg ht0 ht1; rwa [CReal.one_mul] at h
  have ht2nn := CReal.sq_nonneg t
  have hsq1 := CReal.sq_nonneg (1 - t)
  have h2t_le : (2 : CReal) * t ≤ (1 : CReal) + t * t := by
    have hid : (1 : CReal) + t * t - (2 : CReal) * t = (1 - t) * (1 - t) := by
      rw [c_two_eq, CReal.add_mul, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
      simp only [CReal.one_mul, CReal.mul_one, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      ac_rfl
    exact CReal.sub_nonneg_iff.mp (hid ▸ hsq1)
  have h1mt2_le : (1 : CReal) - t * t ≤ (1 : CReal) + t * t := by
    have h1 := CReal.add_le_add_left (1 : CReal) (CReal.neg_le_neg ht2nn)
    rw [CReal.neg_zero, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1
    have h2 := CReal.add_le_add_left (1 : CReal) ht2nn
    rw [CReal.add_zero] at h2
    exact CReal.le_trans h1 h2
  unfold stereoCos stereoSin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cReal_le_div_iff hW, CReal.zero_mul]; exact CReal.sub_nonneg_iff.mpr ht2
  · rw [cReal_div_le_iff hW, CReal.one_mul]; exact h1mt2_le
  · rw [cReal_le_div_iff hW, CReal.zero_mul]; exact CReal.mul_nonneg c_two_pos.1 ht0
  · rw [cReal_div_le_iff hW, CReal.one_mul]; exact h2t_le

/-- **Zero-`sqrt` Stereographic First-Quadrant Surjectivity:** every `(x, y)` with `x ≥ 0, y ≥ 0`
and `x² + y² = R²` (`R > 0`) is hit by `t = y / (R + x) ∈ [0, 1]`! -/
public theorem stereo_first_quadrant_surj {R x y : CReal}
    (hR : (0 : CReal) < R) (hx : (0 : CReal) ≤ x) (hy : (0 : CReal) ≤ y)
    (heq : x * x + y * y = R * R) :
    ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ 1 ∧
      R * stereoCos t = x ∧ R * stereoSin t = y := by
  have hRx : (0 : CReal) < R + x := by
    have h := c_add_le_lt hx hR; rwa [CReal.zero_add, CReal.add_comm] at h
  have hRxNe : R + x ≠ 0 := hRx.2.symm
  let t : CReal := y / (R + x)
  have ht0 : (0 : CReal) ≤ t := by
    dsimp only [t]; rw [cReal_le_div_iff hRx, CReal.zero_mul]; exact hy
  have hyLeR : y ≤ R := (cReal_le_of_sq_le_sq hR.1 (by
    rw [← heq]; have h := CReal.add_le_add_right (y * y) (CReal.sq_nonneg x)
    rwa [CReal.zero_add] at h)).2
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [cReal_div_le_iff hRx, CReal.one_mul]
    have h := CReal.add_le_add_left R hx; rw [CReal.add_zero] at h
    exact CReal.le_trans hyLeR h
  have hW := stereo_den_pos t
  have htMul : t * (R + x) = y := cReal_div_cancel_right hRxNe
  have hdenScale : (1 + t * t) * ((R + x) * (R + x)) = (2 : CReal) * R * (R + x) := by
    calc
      (1 + t * t) * ((R + x) * (R + x))
          = (R + x) * (R + x) + (t * (R + x)) * (t * (R + x)) := by
              rw [CReal.add_mul, CReal.one_mul]; congr 1; ac_rfl
      _ = (R + x) * (R + x) + y * y := by rw [htMul]
      _ = (R * R + (x * x + y * y)) + (R * x + R * x) := by
              simp only [CReal.add_mul, CReal.mul_add]; ac_rfl
      _ = (R * R + R * R) + (R * x + R * x) := by rw [heq]
      _ = (2 : CReal) * R * (R + x) := by
              rw [c_two_eq]; simp only [CReal.add_mul, CReal.mul_add, CReal.one_mul]
  have hnumCScale : (1 - t * t) * ((R + x) * (R + x)) = (2 : CReal) * x * (R + x) := by
    have hy2 : y * y = R * R - x * x := by
      have h := congrArg (· + -(x * x)) heq
      rwa [CReal.add_comm (x * x), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
        ← CReal.sub_eq_add_neg] at h
    calc
      (1 - t * t) * ((R + x) * (R + x))
          = (R + x) * (R + x) - (t * (R + x)) * (t * (R + x)) := by
              rw [CReal.sub_mul, CReal.one_mul]; congr 1; ac_rfl
      _ = (R + x) * (R + x) - y * y := by rw [htMul]
      _ = (R + x) * (R + x) - (R * R - x * x) := by rw [hy2]
      _ = (R * R + -(R * R)) + ((R * x + R * x) + (x * x + x * x)) := by
              simp only [CReal.add_mul, CReal.mul_add, CReal.sub_eq_add_neg,
                CReal.neg_add, CReal.neg_neg]; ac_rfl
      _ = (2 : CReal) * x * (R + x) := by
              rw [CReal.add_neg_cancel, CReal.zero_add, c_two_eq]
              simp only [CReal.add_mul, CReal.mul_add, CReal.one_mul]; ac_rfl
  have hnumSScale : ((2 : CReal) * t) * ((R + x) * (R + x)) = (2 : CReal) * y * (R + x) := by
    calc
      ((2 : CReal) * t) * ((R + x) * (R + x))
          = (2 : CReal) * (t * (R + x)) * (R + x) := by ac_rfl
      _ = (2 : CReal) * y * (R + x) := by rw [htMul]
  have hCosEq : R * stereoCos t = x := by
    unfold stereoCos
    have hmul : (R * ((1 - t * t) / (1 + t * t)) - x) *
        ((1 + t * t) * ((R + x) * (R + x))) = 0 := by
      have hcan : ((1 - t * t) / (1 + t * t)) * (1 + t * t) = 1 - t * t :=
        cReal_div_cancel_right hW.2.symm
      calc
        (R * ((1 - t * t) / (1 + t * t)) - x) * ((1 + t * t) * ((R + x) * (R + x)))
            = R * (((1 - t * t) / (1 + t * t)) * (1 + t * t)) * ((R + x) * (R + x)) -
                x * ((1 + t * t) * ((R + x) * (R + x))) := by
                rw [CReal.sub_mul]; congr 1; ac_rfl
        _ = R * ((1 - t * t) * ((R + x) * (R + x))) -
              x * ((1 + t * t) * ((R + x) * (R + x))) := by rw [hcan]; congr 1; ac_rfl
        _ = R * ((2 : CReal) * x * (R + x)) - x * ((2 : CReal) * R * (R + x)) := by
              rw [hnumCScale, hdenScale]
        _ = 0 := by
              have hsame : R * ((2 : CReal) * x * (R + x)) = x * ((2 : CReal) * R * (R + x)) := by
                ac_rfl
              rw [hsame, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exact absurd h0 (cReal_mul_pos hW (cReal_mul_pos hRx hRx)).2.symm
  have hSinEq : R * stereoSin t = y := by
    unfold stereoSin
    have hmul : (R * (((2 : CReal) * t) / (1 + t * t)) - y) *
        ((1 + t * t) * ((R + x) * (R + x))) = 0 := by
      have hcan : (((2 : CReal) * t) / (1 + t * t)) * (1 + t * t) = (2 : CReal) * t :=
        cReal_div_cancel_right hW.2.symm
      calc
        (R * (((2 : CReal) * t) / (1 + t * t)) - y) * ((1 + t * t) * ((R + x) * (R + x)))
            = R * ((((2 : CReal) * t) / (1 + t * t)) * (1 + t * t)) * ((R + x) * (R + x)) -
                y * ((1 + t * t) * ((R + x) * (R + x))) := by
                rw [CReal.sub_mul]; congr 1; ac_rfl
        _ = R * (((2 : CReal) * t) * ((R + x) * (R + x))) -
              y * ((1 + t * t) * ((R + x) * (R + x))) := by rw [hcan]; congr 1; ac_rfl
        _ = R * ((2 : CReal) * y * (R + x)) - y * ((2 : CReal) * R * (R + x)) := by
              rw [hnumSScale, hdenScale]
        _ = 0 := by
              have hsame : R * ((2 : CReal) * y * (R + x)) = y * ((2 : CReal) * R * (R + x)) := by
                ac_rfl
              rw [hsame, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exact absurd h0 (cReal_mul_pos hW (cReal_mul_pos hRx hRx)).2.symm
  exact ⟨t, ht0, ht1, hCosEq, hSinEq⟩

/-- **Injectivity of Stereographic 90° Arc:** `t ↦ (stereoCos t, stereoSin t)` is injective on
`[0, 1]` (zero self-crossings!). -/
public theorem stereo_quadrant_inj {t1 t2 : CReal}
    (h10 : (0 : CReal) ≤ t1) (_h11 : t1 ≤ 1) (h20 : (0 : CReal) ≤ t2) (_h21 : t2 ≤ 1)
    (hc : stereoCos t1 = stereoCos t2) :
    t1 = t2 := by
  unfold stereoCos at hc
  have hW1 := stereo_den_pos t1
  have hW2 := stereo_den_pos t2
  have hcross : (1 - t1 * t1) * (1 + t2 * t2) = (1 - t2 * t2) * (1 + t1 * t1) := by
    have h1 := cReal_div_cancel_right (a := 1 - t1 * t1) hW1.2.symm
    have h2 := cReal_div_cancel_right (a := 1 - t2 * t2) hW2.2.symm
    calc
      (1 - t1 * t1) * (1 + t2 * t2)
          = ((1 - t1 * t1) / (1 + t1 * t1)) * (1 + t1 * t1) * (1 + t2 * t2) := by rw [h1]
      _ = ((1 - t2 * t2) / (1 + t2 * t2)) * (1 + t2 * t2) * (1 + t1 * t1) := by rw [hc]; ac_rfl
      _ = (1 - t2 * t2) * (1 + t1 * t1) := by rw [h2]
  have hsqEq : t1 * t1 = t2 * t2 := by
    have hsub : (2 : CReal) * (t2 * t2 - t1 * t1) = 0 := by
      have h0 : (1 - t1 * t1) * (1 + t2 * t2) - (1 - t2 * t2) * (1 + t1 * t1) = 0 := by
        rw [hcross, CReal.sub_self]
      have hid : (1 - t1 * t1) * (1 + t2 * t2) - (1 - t2 * t2) * (1 + t1 * t1) =
          (2 : CReal) * (t2 * t2 - t1 * t1) := by
        rw [c_two_eq, CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.sub_mul, CReal.mul_add,
          CReal.mul_add, CReal.add_mul, CReal.mul_sub]
        simp only [CReal.one_mul, CReal.mul_one, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc 1 + t2 * t2 + (-(t1 * t1) + -(t1 * t1 * (t2 * t2))) +
              (-1 + -(t1 * t1) + (t2 * t2 + t2 * t2 * (t1 * t1)))
            = (1 + -1) + (t2 * t2 * (t1 * t1) + -(t2 * t2 * (t1 * t1))) +
              (t2 * t2 + -(t1 * t1) + (t2 * t2 + -(t1 * t1))) := by
                rw [CReal.mul_comm (t1 * t1) (t2 * t2)]; ac_rfl
          _ = t2 * t2 + -(t1 * t1) + (t2 * t2 + -(t1 * t1)) := by
                rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add, CReal.zero_add]
      rwa [hid] at h0
    rcases CReal.mul_eq_zero_iff.mp hsub with h2 | h0
    · exact absurd h2 c_two_pos.2.symm
    · exact (CReal.sub_eq_zero_iff.mp h0).symm
  exact CReal.eq_of_sq_eq h10 h20 hsqEq

/-- **Quadratic Ray-Crossing Parity — Inside Case (`C < 0`):** any convex quadratic ray polynomial
`Q(t) = A t² + 2 B t + C` with `A > 0` and `C < 0` has a **UNIQUE** positive root `t_+ > 0`, and
its derivative `2 A t_+ + 2 B > 0` is strictly transverse (odd crossing count = `1`)! -/
public theorem quadRay_inside_unique_hit {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : C < 0) :
    ∃ t0 : CReal, (0 : CReal) < t0 ∧
      A * t0 * t0 + (2 : CReal) * B * t0 + C = 0 ∧
      (0 : CReal) < (2 : CReal) * A * t0 + (2 : CReal) * B ∧
      ∀ t : CReal, (0 : CReal) < t → A * t * t + (2 : CReal) * B * t + C = 0 → t = t0 := by
  let disc := B * B - A * C
  have hnegAC : (0 : CReal) < -(A * C) := by
    have h := cReal_mul_pos hA (c_neg_pos hC); rwa [CReal.mul_neg] at h
  have hDiscPos : (0 : CReal) < disc := by
    dsimp only [disc]; rw [CReal.sub_eq_add_neg]
    have h := c_add_le_lt (CReal.sq_nonneg B) hnegAC; rwa [CReal.zero_add] at h
  let s := cSqrt disc
  have hsPos : (0 : CReal) < s := cSqrt_pos_of_pos_cb hDiscPos
  have hsSq : s * s = disc := cSqrt_mul_self hDiscPos.1
  have hB_lt_s : B < s ∧ -B < s := by
    have hsq : B * B < s * s := by
      rw [hsSq]; dsimp only [disc]; rw [CReal.sub_eq_add_neg]
      have h := c_add_lt_l (B * B) hnegAC; rwa [CReal.add_zero] at h
    have hb := cReal_lt_of_sq_lt_sq hsPos hsq
    exact ⟨hb.2, by have h := c_neg_lt_neg hb.1; rwa [CReal.neg_neg] at h⟩
  let t0 := (-B + s) / A
  have ht0Pos : (0 : CReal) < t0 := cReal_div_pos (by
    have h := c_sub_pos hB_lt_s.1; rwa [CReal.sub_eq_add_neg, CReal.add_comm] at h) hA
  have hAt0 : A * t0 = -B + s := by
    dsimp only [t0]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hRoot : A * t0 * t0 + (2 : CReal) * B * t0 + C = 0 := by
    have hmul : A * (A * t0 * t0 + (2 : CReal) * B * t0 + C) = 0 := by
      calc
        A * (A * t0 * t0 + (2 : CReal) * B * t0 + C)
            = (A * t0 + B) * (A * t0 + B) - disc := c_quad_complete A B C t0
        _ = s * s - disc := by
              rw [hAt0, CReal.add_comm (-B) s, CReal.add_assoc, CReal.neg_add_cancel,
                CReal.add_zero]
        _ = 0 := by rw [hsSq, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  have hTrans : (0 : CReal) < (2 : CReal) * A * t0 + (2 : CReal) * B := by
    have h2s : (0 : CReal) < (2 : CReal) * s := cReal_mul_pos c_two_pos hsPos
    have heq : (2 : CReal) * s = (2 : CReal) * A * t0 + (2 : CReal) * B := by
      rw [CReal.mul_assoc (2 : CReal) A t0, hAt0, CReal.mul_add, CReal.mul_neg,
        CReal.add_comm (-((2 : CReal) * B)), CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
    exact heq ▸ h2s
  refine ⟨t0, ht0Pos, hRoot, hTrans, fun t htPos hQ => ?_⟩
  have hAtSq : (A * t + B) * (A * t + B) = s * s := by
    rw [hsSq]
    have hmul : (A * t + B) * (A * t + B) - disc = 0 := by
      rw [← c_quad_complete A B C t, hQ, CReal.mul_zero]
    exact CReal.sub_eq_zero_iff.mp hmul
  have hfac : (A * t + B - s) * (A * t + B + s) = 0 := by
    rw [c_diff_sq, hAtSq, CReal.sub_self]
  have hAtPos : (0 : CReal) < A * t := cReal_mul_pos hA htPos
  rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
  · have hAt : A * t = A * t0 := by
      rw [hAt0]
      have h' := CReal.sub_eq_zero_iff.mp h1
      have h'' := congrArg (· + -B) h'
      rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.add_comm s (-B)] at h''
    have hsub : A * (t - t0) = 0 := by rw [CReal.mul_sub, hAt, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact CReal.sub_eq_zero_iff.mp h0
  · exfalso
    have hBs : (0 : CReal) < B + s := by
      have h := c_sub_pos hB_lt_s.2; rwa [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm] at h
    have hpos : (0 : CReal) < A * t + B + s := by
      rw [CReal.add_assoc]; exact cReal_add_pos hAtPos hBs
    exact hpos.2 h2.symm

/-- **Quadratic Ray-Crossing Parity — Outside Miss Case (`C > 0`, `B² - AC < 0` or `B ≥ 0`):**
strictly `0` positive roots (even crossing count = `0`)! -/
public theorem quadRay_outside_zero_hits {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : (0 : CReal) < C)
    (hMiss : B * B - A * C < 0 ∨ (0 : CReal) ≤ B) :
    ∀ t : CReal, (0 : CReal) ≤ t → (0 : CReal) < A * t * t + (2 : CReal) * B * t + C := by
  intro t ht
  rcases hMiss with hNegDisc | hBnn
  · have hmul : (0 : CReal) < A * (A * t * t + (2 : CReal) * B * t + C) := by
      rw [c_quad_complete, CReal.sub_eq_add_neg]
      have h := c_add_le_lt (CReal.sq_nonneg (A * t + B)) (c_neg_pos hNegDisc)
      rwa [CReal.zero_add] at h
    apply Classical.byContradiction; intro hle
    have hqle : A * t * t + (2 : CReal) * B * t + C ≤ 0 := c_le_of_not_lt hle
    have hnp : A * (A * t * t + (2 : CReal) * B * t + C) ≤ 0 := by
      have h := CReal.mul_le_mul_of_nonneg_left hqle hA.1; rwa [CReal.mul_zero] at h
    exact c_not_le_of_lt hmul hnp
  · have h1 : (0 : CReal) ≤ A * t * t := by
      rw [CReal.mul_assoc]; exact CReal.mul_nonneg hA.1 (CReal.sq_nonneg t)
    have h2 : (0 : CReal) ≤ (2 : CReal) * B * t :=
      CReal.mul_nonneg (CReal.mul_nonneg c_two_pos.1 hBnn) ht
    have h := c_add_le_lt (CReal.add_nonneg h1 h2) hC; rwa [CReal.zero_add] at h

/-- **Quadratic Ray-Crossing Parity — Outside Secant Case (`C > 0`, `B < 0`, `B² - AC > 0`):**
exactly **2** distinct positive transverse roots `0 < t1 < t2` (even crossing count = `2`)! -/
public theorem quadRay_outside_two_hits {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : (0 : CReal) < C) (hB : B < 0)
    (hDisc : (0 : CReal) < B * B - A * C) :
    ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
      (∀ t : CReal, ((0 : CReal) < t ∧ A * t * t + (2 : CReal) * B * t + C = 0) ↔
        t = t1 ∨ t = t2) ∧
      (2 : CReal) * A * t1 + (2 : CReal) * B < 0 ∧
      (0 : CReal) < (2 : CReal) * A * t2 + (2 : CReal) * B := by
  let disc := B * B - A * C
  let s := cSqrt disc
  have hsPos : (0 : CReal) < s := cSqrt_pos_of_pos_cb hDisc
  have hsSq : s * s = disc := cSqrt_mul_self hDisc.1
  have hACpos : (0 : CReal) < A * C := cReal_mul_pos hA hC
  have hs_lt_negB : s < -B := by
    have hsq : s * s < (-B) * (-B) := by
      rw [hsSq, c_neg_mul_neg]; dsimp only [disc]; rw [CReal.sub_eq_add_neg]
      have h := c_add_lt_l (B * B) (c_neg_lt_zero hACpos); rwa [CReal.add_zero] at h
    exact (cReal_lt_of_sq_lt_sq (c_neg_pos hB) hsq).2
  let t1 := (-B - s) / A
  let t2 := (-B + s) / A
  have ht1Pos : (0 : CReal) < t1 := cReal_div_pos (c_sub_pos hs_lt_negB) hA
  have ht1_lt_t2 : t1 < t2 := by
    dsimp only [t1, t2]
    have hdiff : (-B + s) / A - (-B - s) / A = ((2 : CReal) * s) / A := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, ← CReal.sub_mul]
      congr 1
      rw [c_two_eq, CReal.add_mul, CReal.one_mul]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      calc -B + s + (B + s) = (B + -B) + (s + s) := by ac_rfl
        _ = s + s := by rw [CReal.add_neg_cancel, CReal.zero_add]
    have hpos := cReal_div_pos (cReal_mul_pos c_two_pos hsPos) hA
    exact c_lt_of_sub_pos (hdiff ▸ hpos)
  have hAt1 : A * t1 = -B - s := by
    dsimp only [t1]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hAt2 : A * t2 = -B + s := by
    dsimp only [t2]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hR1 : A * t1 * t1 + (2 : CReal) * B * t1 + C = 0 := by
    have hmul : A * (A * t1 * t1 + (2 : CReal) * B * t1 + C) = 0 := by
      calc
        A * (A * t1 * t1 + (2 : CReal) * B * t1 + C)
            = (A * t1 + B) * (A * t1 + B) - disc := c_quad_complete A B C t1
        _ = (-s) * (-s) - disc := by
              have h1 : A * t1 + B = -s := by
                rw [hAt1, CReal.sub_eq_add_neg, CReal.add_comm (-B) (-s), CReal.add_assoc,
                  CReal.neg_add_cancel, CReal.add_zero]
              rw [h1]
        _ = 0 := by rw [c_neg_mul_neg, hsSq, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  have hR2 : A * t2 * t2 + (2 : CReal) * B * t2 + C = 0 := by
    have hmul : A * (A * t2 * t2 + (2 : CReal) * B * t2 + C) = 0 := by
      calc
        A * (A * t2 * t2 + (2 : CReal) * B * t2 + C)
            = (A * t2 + B) * (A * t2 + B) - disc := c_quad_complete A B C t2
        _ = s * s - disc := by
              rw [hAt2, CReal.add_comm (-B) s, CReal.add_assoc, CReal.neg_add_cancel,
                CReal.add_zero]
        _ = 0 := by rw [hsSq, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  refine ⟨t1, t2, ht1Pos, ht1_lt_t2, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, hQ⟩
    have hAtSq : (A * t + B) * (A * t + B) = s * s := by
      rw [hsSq]
      have hmul : (A * t + B) * (A * t + B) - disc = 0 := by
        rw [← c_quad_complete A B C t, hQ, CReal.mul_zero]
      exact CReal.sub_eq_zero_iff.mp hmul
    have hfac : (A * t + B + s) * (A * t + B - s) = 0 := by
      rw [CReal.mul_comm, c_diff_sq, hAtSq, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
    · left
      have hsub : A * (t - t1) = 0 := by
        rw [CReal.mul_sub, hAt1, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.neg_add, CReal.neg_neg, CReal.neg_neg, ← CReal.add_assoc]
        exact h1
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hA.2.symm
      · exact CReal.sub_eq_zero_iff.mp h0
    · right
      have hsub : A * (t - t2) = 0 := by
        rw [CReal.mul_sub, hAt2, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
          ← CReal.add_assoc, ← CReal.sub_eq_add_neg]
        exact h2
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hA.2.symm
      · exact CReal.sub_eq_zero_iff.mp h0
  · rintro (rfl | rfl)
    · exact ⟨ht1Pos, hR1⟩
    · exact ⟨c_lt_tr ht1Pos ht1_lt_t2, hR2⟩
  · have h2s : -((2 : CReal) * s) < 0 := c_neg_lt_zero (cReal_mul_pos c_two_pos hsPos)
    have heq : (2 : CReal) * A * t1 + (2 : CReal) * B = -((2 : CReal) * s) := by
      rw [CReal.mul_assoc (2 : CReal) A t1, hAt1, CReal.mul_sub, CReal.mul_neg,
        CReal.sub_eq_add_neg, CReal.add_comm (-((2 : CReal) * B)), CReal.add_assoc,
        CReal.neg_add_cancel, CReal.add_zero]
    exact heq ▸ h2s
  · have h2s : (0 : CReal) < (2 : CReal) * s := cReal_mul_pos c_two_pos hsPos
    have heq : (2 : CReal) * s = (2 : CReal) * A * t2 + (2 : CReal) * B := by
      rw [CReal.mul_assoc (2 : CReal) A t2, hAt2, CReal.mul_add, CReal.mul_neg,
        CReal.add_comm (-((2 : CReal) * B)), CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
    exact heq ▸ h2s

/-! ## 2. Curved Stereographic UV Trimming-Loop Non-Crossing (`UvNoCrossCert.curvedDisjoint`) -/

/-- Exact 2D stereographic 90° circular arc point in quadrant `(sx, sy) ∈ {±1}²`. -/
@[expose] public noncomputable def stereoArcPt2 (R sx sy t : CReal) : CReal × CReal :=
  (sx * R * stereoCos t, sy * R * stereoSin t)

/-- Semantic non-crossing proposition for a 4-arc stereographic circular UV loop of radius `R`:
every quadrant arc is injective, opposite arcs are strictly disjoint, and adjacent arcs intersect
ONLY at their shared axis vertex! -/
@[expose] public def StereoCircle4NoCross (R : CReal) : Prop :=
  -- 1. All 4 quadrant arcs are injective on [0, 1] (no self-crossings)
  (∀ sx sy t1 t2 : CReal, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
    (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    stereoArcPt2 R sx sy t1 = stereoArcPt2 R sx sy t2 → t1 = t2) ∧
  -- 2. Opposite arcs are strictly disjoint
  (∀ t1 t2 : CReal, (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    stereoArcPt2 R 1 1 t1 ≠ stereoArcPt2 R (-1) (-1) t2 ∧
    stereoArcPt2 R (-1) 1 t1 ≠ stereoArcPt2 R 1 (-1) t2) ∧
  -- 3. Adjacent arcs meet ONLY at their shared axis endpoint
  (∀ t1 t2 : CReal, (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    (stereoArcPt2 R 1 1 t1 = stereoArcPt2 R (-1) 1 t2 → t1 = 1 ∧ t2 = 1) ∧
    (stereoArcPt2 R (-1) 1 t1 = stereoArcPt2 R (-1) (-1) t2 → t1 = 0 ∧ t2 = 0) ∧
    (stereoArcPt2 R (-1) (-1) t1 = stereoArcPt2 R 1 (-1) t2 → t1 = 1 ∧ t2 = 1) ∧
    (stereoArcPt2 R 1 (-1) t1 = stereoArcPt2 R 1 1 t2 → t1 = 0 ∧ t2 = 0))

/-- Semantic non-crossing proposition for a concentric annular curved UV trim face (`R_in < R_out`):
both outer and inner 4-arc circular loops satisfy `StereoCircle4NoCross`, and EVERY inner arc is
strictly disjoint from EVERY outer arc! -/
@[expose] public def StereoAnnulusNoCross (R_in R_out : CReal) : Prop :=
  StereoCircle4NoCross R_out ∧
  StereoCircle4NoCross R_in ∧
  ∀ sx1 sy1 sx2 sy2 t1 t2 : CReal,
    (sx1 = 1 ∨ sx1 = -1) → (sy1 = 1 ∨ sy1 = -1) →
    (sx2 = 1 ∨ sx2 = -1) → (sy2 = 1 ∨ sy2 = -1) →
    stereoArcPt2 R_in sx1 sy1 t1 ≠ stereoArcPt2 R_out sx2 sy2 t2

public theorem stereoArcPt2_normSq {R sx sy t : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    let p := stereoArcPt2 R sx sy t
    p.1 * p.1 + p.2 * p.2 = R * R := by
  have hx2 : sx * sx = 1 := by
    rcases hsx with rfl | rfl
    · exact CReal.one_mul 1
    · rw [c_neg_mul_neg, CReal.one_mul]
  have hy2 : sy * sy = 1 := by
    rcases hsy with rfl | rfl
    · exact CReal.one_mul 1
    · rw [c_neg_mul_neg, CReal.one_mul]
  have hu := stereo_unit_circle t
  dsimp only [stereoArcPt2]
  calc
    sx * R * stereoCos t * (sx * R * stereoCos t) +
        sy * R * stereoSin t * (sy * R * stereoSin t)
        = (R * R) * ((sx * sx) * (stereoCos t * stereoCos t) +
            (sy * sy) * (stereoSin t * stereoSin t)) := by
            rw [CReal.mul_add]; congr 1 <;> ac_rfl
    _ = (R * R) * (stereoCos t * stereoCos t + stereoSin t * stereoSin t) := by
            rw [hx2, hy2, CReal.one_mul, CReal.one_mul]
    _ = R * R := by rw [hu, CReal.mul_one]

private theorem stereoCos_eq_zero_iff {t : CReal} (ht0 : (0 : CReal) ≤ t) :
    stereoCos t = 0 ↔ t = 1 := by
  unfold stereoCos
  have hW := stereo_den_pos t
  constructor
  · intro h
    have hmul : ((1 - t * t) / (1 + t * t)) * (1 + t * t) = 0 := by rw [h, CReal.zero_mul]
    rw [cReal_div_cancel_right hW.2.symm] at hmul
    have hsq : t * t = 1 * 1 := by rw [CReal.one_mul]; exact (CReal.sub_eq_zero_iff.mp hmul).symm
    exact CReal.eq_of_sq_eq ht0 cReal_zero_lt_one.1 hsq
  · intro h; subst h
    rw [CReal.one_mul, CReal.sub_self, CReal.div_eq_mul_inv, CReal.zero_mul]

private theorem stereoSin_eq_zero_iff {t : CReal} :
    stereoSin t = 0 ↔ t = 0 := by
  unfold stereoSin
  have hW := stereo_den_pos t
  constructor
  · intro h
    have hmul : (((2 : CReal) * t) / (1 + t * t)) * (1 + t * t) = 0 := by rw [h, CReal.zero_mul]
    rw [cReal_div_cancel_right hW.2.symm] at hmul
    rcases CReal.mul_eq_zero_iff.mp hmul with h2 | ht
    · exact absurd h2 c_two_pos.2.symm
    · exact ht
  · intro h; subst h
    rw [CReal.mul_zero, CReal.div_eq_mul_inv, CReal.zero_mul]

/-- **Curved Circular 4-Arc UV Loop Non-Crossing Discharge (`<= std3`):** genuine geometric proof
of injectivity, opposite-arc strict disjointness, and adjacent-arc shared-endpoint intersection! -/
public theorem stereoCircle4Arcs_noCross {R : CReal} (hR : (0 : CReal) < R) :
    StereoCircle4NoCross R := by
  have hRne : R ≠ 0 := hR.2.symm
  have hOppZero : ∀ {a b : CReal}, (0 : CReal) ≤ a → (0 : CReal) ≤ b →
      1 * R * a = -1 * R * b → a = 0 ∧ b = 0 := fun {a b} ha hb heq => by
    rw [CReal.one_mul, CReal.neg_mul, CReal.one_mul, CReal.neg_mul] at heq
    have h1 : R * (a + b) = 0 := by
      rw [CReal.mul_add, heq, CReal.neg_add_cancel]
    rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
    · exact absurd h0 hRne
    · exact c_sum2_eq_zero ha hb h0
  have hOppZero' : ∀ {a b : CReal}, (0 : CReal) ≤ a → (0 : CReal) ≤ b →
      -1 * R * a = 1 * R * b → a = 0 ∧ b = 0 := fun ha hb heq =>
    (hOppZero hb ha heq.symm).symm
  refine ⟨?_, ?_, ?_⟩
  · intro sx sy t1 t2 hsx _ h10 h11 h20 h21 heq
    have hxEq : sx * R * stereoCos t1 = sx * R * stereoCos t2 := congrArg Prod.fst heq
    have hCosEq : stereoCos t1 = stereoCos t2 := by
      have hsub : (sx * R) * (stereoCos t1 - stereoCos t2) = 0 := by
        rw [CReal.mul_sub, hxEq, CReal.sub_self]
      have hne : sx * R ≠ 0 := by
        rcases hsx with rfl | rfl
        · rwa [CReal.one_mul]
        · rw [CReal.neg_mul, CReal.one_mul]
          intro h0; have := congrArg Neg.neg h0; rw [CReal.neg_neg, CReal.neg_zero] at this
          exact hRne this
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hne
      · exact CReal.sub_eq_zero_iff.mp h0
    exact stereo_quadrant_inj h10 h11 h20 h21 hCosEq
  · intro t1 t2 h10 h11 h20 h21
    have hb1 := stereo_first_quadrant_bounds h10 h11
    have hb2 := stereo_first_quadrant_bounds h20 h21
    constructor
    · intro heq
      have hc0 := (hOppZero hb1.1 hb2.1 (congrArg Prod.fst heq)).1
      have hs0 := (hOppZero hb1.2.2.1 hb2.2.2.1 (congrArg Prod.snd heq)).1
      have hu := stereo_unit_circle t1
      rw [hc0, hs0, CReal.mul_zero, CReal.add_zero] at hu
      exact CReal.one_ne_zero hu.symm
    · intro heq
      have hc0 := (hOppZero' hb1.1 hb2.1 (congrArg Prod.fst heq)).1
      have hs0 := (hOppZero hb1.2.2.1 hb2.2.2.1 (congrArg Prod.snd heq)).1
      have hu := stereo_unit_circle t1
      rw [hc0, hs0, CReal.mul_zero, CReal.add_zero] at hu
      exact CReal.one_ne_zero hu.symm
  · intro t1 t2 h10 h11 h20 h21
    have hb1 := stereo_first_quadrant_bounds h10 h11
    have hb2 := stereo_first_quadrant_bounds h20 h21
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ⟨h1, h2⟩ := hOppZero hb1.1 hb2.1 (congrArg Prod.fst heq)
      exact ⟨(stereoCos_eq_zero_iff h10).mp h1, (stereoCos_eq_zero_iff h20).mp h2⟩
    · intro heq
      have ⟨h1, h2⟩ := hOppZero hb1.2.2.1 hb2.2.2.1 (congrArg Prod.snd heq)
      exact ⟨stereoSin_eq_zero_iff.mp h1, stereoSin_eq_zero_iff.mp h2⟩
    · intro heq
      have ⟨h1, h2⟩ := hOppZero' hb1.1 hb2.1 (congrArg Prod.fst heq)
      exact ⟨(stereoCos_eq_zero_iff h10).mp h1, (stereoCos_eq_zero_iff h20).mp h2⟩
    · intro heq
      have ⟨h1, h2⟩ := hOppZero' hb1.2.2.1 hb2.2.2.1 (congrArg Prod.snd heq)
      exact ⟨stereoSin_eq_zero_iff.mp h1, stereoSin_eq_zero_iff.mp h2⟩

/-- **Curved Annular UV Loop Non-Crossing Discharge (`<= std3`):** outer circle `R_out` and inner
circular hole `R_in < R_out` satisfy `StereoCircle4NoCross` individually and are strictly disjoint
across all 16 inner/outer arc pairs! -/
public theorem stereoConcentricHole_noCross {R_in R_out : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) :
    StereoAnnulusNoCross R_in R_out := by
  have hOut : (0 : CReal) < R_out := c_lt_tr hIn hLt
  refine ⟨stereoCircle4Arcs_noCross hOut, stereoCircle4Arcs_noCross hIn,
    fun sx1 sy1 sx2 sy2 t1 t2 hsx1 hsy1 hsx2 hsy2 heq => ?_⟩
  have hn1 := stereoArcPt2_normSq (R := R_in) (t := t1) hsx1 hsy1
  have hn2 := stereoArcPt2_normSq (R := R_out) (t := t2) hsx2 hsy2
  rw [heq] at hn1
  have hsqLt := cReal_sq_lt_sq_of_nonneg hIn.1 hLt
  exact hsqLt.2 (hn1.symm.trans hn2)

/-- Build a curved quadric CW inner-hole loop (`flags = uvLoopCurvedFlag`, `enclosingLoop = 0`,
`edgeCnt ≥ 2`). -/
@[expose] public def mkCurvedHoleLoop (faceId firstHe edgeCnt : Nat) : UvLoopDescModel :=
  { faceId := faceId
    orient := uvLoopCwOrient
    enclosingLoop := 0
    firstHe := firstHe
    edgeCnt := edgeCnt
    flags := uvLoopCurvedFlag
    probeHe := firstHe
    minVert := 0 }

/-- **2-Loop Curved Annulus `FaceNestingValid` Discharge:** outer CCW 4-arc stereographic circle
(`firstHe = 0, edgeCnt = 4`) plus inner CW 4-arc circular hole (`firstHe = 4, edgeCnt = 4`,
`enclosingLoop = 0`, `faceHeCnt = 8`). -/
public theorem faceNestingValid_curved_annulus (faceId : Nat) :
    FaceNestingValid [mkCurvedOuterLoop faceId 4, mkCurvedHoleLoop faceId 4 4] faceId 8 := by
  have hMin : (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4 := by decide
  refine ⟨by simp, by simp, by decide,
    by simp [uvLoopEdgeSum, mkCurvedOuterLoop, mkCurvedHoleLoop], ?_,
    0, by simp, rfl, rfl, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero, mkCurvedOuterLoop, List.take_zero, uvLoopEdgeSum,
        List.foldl_nil, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      exact ⟨trivial, hMin, trivial⟩
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, mkCurvedHoleLoop,
        List.take_succ_cons, List.take_zero, uvLoopEdgeSum, List.foldl_cons, List.foldl_nil,
        mkCurvedOuterLoop, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      exact ⟨trivial, hMin, trivial⟩
    | _ + 2 =>
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero _)
  · intro i hi hne
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact absurd rfl hne
    | 1 => exact ⟨rfl, rfl⟩
    | _ + 2 =>
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero _)

/-- Certified `UvNoCrossCert.curvedDisjoint` backed by `stereoCircle4Arcs_noCross` (non-trivial
geometric non-crossing proof over `CReal`!). -/
@[expose] public noncomputable def mkCurvedCircleUvNoCrossCert
    (faceId : Nat) {R : CReal} (hR : (0 : CReal) < R) :
    UvNoCrossCert :=
  .curvedDisjoint [mkCurvedOuterLoop faceId 4]
    (fun l hl => by
      simp only [List.mem_singleton] at hl; subst hl
      change (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4
      decide)
    (StereoCircle4NoCross R) (stereoCircle4Arcs_noCross hR)

/-- Certified 2-loop `UvNoCrossCert.curvedDisjoint` backed by `stereoConcentricHole_noCross` for
an annular face with BOTH an outer CCW 4-arc circle AND a concentric inner CW 4-arc hole! -/
@[expose] public noncomputable def mkCurvedAnnulusUvNoCrossCert (faceId : Nat) {R_in R_out : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) : UvNoCrossCert :=
  .curvedDisjoint [mkCurvedOuterLoop faceId 4, mkCurvedHoleLoop faceId 4 4]
    (fun l hl => by
      have hMin : (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4 := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact hMin)
    (StereoAnnulusNoCross R_in R_out) (stereoConcentricHole_noCross hIn hLt)

/-- Build a `CertifiedUvFaceSpec` for a curved quadric/torus face backed by BOTH
`faceNestingValid_curved_two_arc` (`uvLoopsOk = 1`) AND a genuine `StereoCircle4NoCross` proof
(`noCrossOk = 1`). -/
@[expose] public noncomputable def mkCurvedCircleUvFaceSpec (originShell originFace inOther : Nat)
    (hShell : originShell ≤ 1) (hClass : inOther ≤ 3)
    {R : CReal} (hR : (0 : CReal) < R) : CertifiedUvFaceSpec :=
  { originShell := originShell
    originFace := originFace
    inOther := inOther
    loops := [mkCurvedOuterLoop originFace 4]
    faceHeCnt := 4
    hShell := hShell
    hClass := hClass
    hNesting := faceNestingValid_curved_two_arc originFace 4 (by decide) (by decide)
    noCrossCert := mkCurvedCircleUvNoCrossCert originFace hR }

/-- Build a 2-loop `CertifiedUvFaceSpec` for an annular curved cap face (`faceHeCnt = 8`:
4-arc CCW outer circle + 4-arc CW inner hole) backed by BOTH `faceNestingValid_curved_annulus`
AND `StereoAnnulusNoCross`! -/
@[expose] public noncomputable def mkCurvedAnnulusUvFaceSpec (originShell originFace inOther : Nat)
    (hShell : originShell ≤ 1) (hClass : inOther ≤ 3)
    {R_in R_out : CReal} (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) : CertifiedUvFaceSpec :=
  { originShell := originShell
    originFace := originFace
    inOther := inOther
    loops := [mkCurvedOuterLoop originFace 4, mkCurvedHoleLoop originFace 4 4]
    faceHeCnt := 8
    hShell := hShell
    hClass := hClass
    hNesting := faceNestingValid_curved_annulus originFace
    noCrossCert := mkCurvedAnnulusUvNoCrossCert originFace hIn hLt }


/-- 1D stereographic `(1, 1, 2)` weight table `(1, 1, 2)`. -/
@[expose] public noncomputable def stereoW : Nat → CReal
  | 0 => 1
  | 1 => 1
  | _ => 2

/-- 1D stereographic `(1, 1, 2)` cosine control coordinates `(1, 1, 0)`. -/
@[expose] public noncomputable def stereoCx : Nat → CReal
  | 0 => 1
  | 1 => 1
  | _ => 0

/-- 1D stereographic `(1, 1, 2)` sine control coordinates `(0, 1, 1)`. -/
@[expose] public noncomputable def stereoSy : Nat → CReal
  | 0 => 0
  | 1 => 1
  | _ => 1


/-! ## 3. Shared Polar / Periodic Watertightness Topology Checker -/

@[expose] public def polarSheetTopoCheck (hes : List HalfEdgeRef) (nV nE nF : Nat) : Bool :=
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  let n := hes.length
  (List.range n).all fun i =>
    let h := hes.getD i d
    let hn := hes.getD h.next d
    let hp := hes.getD h.prev d
    let tw := hes.getD h.twin d
    decide (h.srcVert < nV) && decide (h.dstVert < nV) &&
    decide (h.topoEdge < nE) && decide (h.faceIdx < nF) &&
    decide (h.next < n) && decide (h.prev < n) &&
    decide (h.next ≠ i) && decide (h.prev ≠ i) &&
    decide (hn.prev = i) && decide (hp.next = i) &&
    decide (hn.srcVert = h.dstVert) && decide (hn.geomVertS = h.geomVertD) &&
    decide (hn.faceIdx = h.faceIdx) &&
    if h.isPoleEdge then
      decide (h.geomVertS = h.geomVertD)
    else
      decide (h.twin < n) && decide (h.twin ≠ i) &&
      decide (tw.isPoleEdge = false) && decide (tw.twin = i) &&
      decide (tw.srcVert = h.dstVert) && decide (tw.dstVert = h.srcVert) &&
      decide (tw.geomVertS = h.geomVertD) && decide (tw.geomVertD = h.geomVertS) &&
      decide (tw.topoEdge = h.topoEdge) && decide (tw.geomCurve = h.geomCurve) &&
      (List.range n).all fun j =>
        let hj := hes.getD j d
        if j = i ∨ j = h.twin ∨ hj.isPoleEdge then true
        else decide (hj.topoEdge ≠ h.topoEdge)

public theorem sheetIsWatertight_of_polarCheck {s : SheetRef}
    (hLenPos : 0 < s.halfEdges.length) (hLenMax : s.halfEdges.length ≤ 0x1FFFFFFF)
    (hV : 0 < s.numTopoVerts) (hE : 0 < s.numTopoEdges) (hF : 0 < s.faces.length)
    (hFilt : (s.halfEdges.filter fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges)
    (hChk : polarSheetTopoCheck s.halfEdges s.numTopoVerts s.numTopoEdges s.faces.length = true)
    (hEulLe : s.eulerChar ≤ 2) (hEulEv : s.eulerChar % 2 = 0) :
    s.IsWatertight := by
  refine ⟨hLenPos, hLenMax, hV, hE, hF, hFilt, fun i hi => ?_, hEulLe, hEulEv⟩
  unfold polarSheetTopoCheck at hChk
  have hall := (List.all_eq_true.mp hChk) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, hPole⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun hp => ?_, fun hnp => ?_⟩
  · simp only [hp, ↓reduceIte, decide_eq_true_eq] at hPole; exact hPole
  · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at hPole
    rcases hPole with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h14, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩
    refine ⟨h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, fun j hj hji hjtw hjp => ?_⟩
    have hjj := h24 j hj
    simp only [hji, hjtw, hjp, Bool.false_eq_true, or_self, ↓reduceIte, decide_eq_true_eq] at hjj
    exact hjj

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 stereoCos
#assert_std3 stereoSin
#assert_std3 cReal_div_cancel_right
#assert_std3 cReal_sq_le_sq_of_nonneg
#assert_std3 cReal_sq_lt_sq_of_nonneg
#assert_std3 cReal_le_of_sq_le_sq
#assert_std3 cReal_lt_of_sq_lt_sq
#assert_std3 cSqrt_pos_of_pos_cb
#assert_std3 cSqrt_sq_eq_self
#assert_std3 exists_min2_pos_cb
#assert_std3 ball_coord_bounds_cb
#assert_std3 bernstein_2_0_cb
#assert_std3 bernstein_2_1_cb
#assert_std3 bernstein_2_2_cb
#assert_std3 bernstein_1_0_cb
#assert_std3 bernstein_1_1_cb
#assert_std3 stereo_den_pos
#assert_std3 stereo_unit_circle
#assert_std3 stereo_first_quadrant_bounds
#assert_std3 stereo_first_quadrant_surj
#assert_std3 stereo_quadrant_inj
#assert_std3 quadRay_inside_unique_hit
#assert_std3 quadRay_outside_zero_hits
#assert_std3 quadRay_outside_two_hits
#assert_std3 stereoArcPt2
#assert_std3 StereoCircle4NoCross
#assert_std3 StereoAnnulusNoCross
#assert_std3 stereoArcPt2_normSq
#assert_std3 stereoCircle4Arcs_noCross
#assert_std3 stereoConcentricHole_noCross
#assert_std3 mkCurvedHoleLoop
#assert_std3 faceNestingValid_curved_annulus
#assert_std3 mkCurvedCircleUvNoCrossCert
#assert_std3 mkCurvedAnnulusUvNoCrossCert
#assert_std3 mkCurvedCircleUvFaceSpec
#assert_std3 mkCurvedAnnulusUvFaceSpec
#assert_std3 stereoW
#assert_std3 stereoCx
#assert_std3 stereoSy
#assert_std3 polarSheetTopoCheck
#assert_std3 sheetIsWatertight_of_polarCheck

end LeanQbe.T.Examples.BRep.Proofs
