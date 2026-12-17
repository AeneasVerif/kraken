/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
public import LeanQbe.T.Examples.BRep.Ref.Set3
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field

/-!
# `ArchimedeanField CReal` & Pure-Algebra `Pt3` / `Ball` Bridge (`BRep/Proofs/CRealBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) bridge equipping `Flint.Ref.CReal` with
`NumOpt.Spec.ArchimedeanField` plus pure ordered-field lemmas on `CReal`, `distSq`, and `Ball`
(including triangle-half and open-ball sub-ball inclusion proved purely algebraically
without `sqrt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Private Rational & `CReal` Archimedean Helpers -/

private theorem twoPowInv_zero_eq : twoPowInv 0 = 1 := by
  unfold twoPowInv
  rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem rat_le_natAbs_num (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  rw [Rat.le_iff]
  simp only [Rat.num_natCast, Rat.den_natCast]
  have hd : (1 : Int) ≤ q.den := by have := q.den_pos; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ q.num.natAbs by omega)
  omega

public theorem cReal_archimedean (x : CReal) : ∃ n : Nat, x < CReal.ofRat (n : Rat) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have h0 : (0 : Rat) ≤ twoPowInv 0 := by rw [twoPowInv_zero_eq]; decide
  have hball : CReal.inBall x ⟨u.approx 0, twoPowInv 0, h0⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u ⟨u.approx 0, twoPowInv 0, h0⟩ fun n => by
      rw [Rat.add_comm]
      exact u.regular n 0
  have hle : x ≤ CReal.ofRat (u.approx 0 + 1) := by
    have h2 := hball.2
    simpa [twoPowInv_zero_eq] using h2
  let q := u.approx 0 + 1
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hq : q < ((q.num.natAbs + 1 : Nat) : Rat) := by
    have h1 := rat_le_natAbs_num q
    have h2 : ((q.num.natAbs + 1 : Nat) : Rat) = (q.num.natAbs : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [h2]; grind
  have hlt : CReal.ofRat q < CReal.ofRat ((q.num.natAbs + 1 : Nat) : Rat) :=
    (CReal.ofRat_lt_iff q _).mpr hq
  exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

/-! ## 2. `CReal` Core Order Theorems & `ArchimedeanField CReal` Instance -/

public theorem cReal_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  CReal.lt_iff a b

public theorem cReal_zero_lt_one : (0 : CReal) < CReal.ofRat 1 :=
  CReal.zero_lt_one

public noncomputable instance instArchimedeanFieldCReal : ArchimedeanField CReal where
  ofRat := CReal.ofRat
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  zero_add := CReal.zero_add
  add_neg_cancel := CReal.add_neg_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  mul_div_cancel a b hb := by
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
      CReal.mul_inv_cancel hb, CReal.mul_one]
  le_refl := CReal.le_refl
  le_trans := CReal.le_trans
  le_antisymm := CReal.le_antisymm
  le_total := CReal.le_total
  lt_iff_le_not_le := cReal_lt_iff
  add_le_add_left h c := CReal.add_le_add_left c h
  mul_nonneg := CReal.mul_nonneg
  ofRat_zero := rfl
  ofRat_add := CReal.ofRat_add
  ofRat_mul := CReal.ofRat_mul
  ofRat_le h := (CReal.ofRat_le_iff _ _).mpr h
  zero_lt_one := cReal_zero_lt_one
  archimedean := cReal_archimedean

/-! ## 3. `CReal` Order, Positivity, & Algebra Lemmas -/

public theorem cReal_add_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a + b := by
  grind

public theorem cReal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := CReal.mul_lt_mul_of_pos_right ha hb
  grind

public theorem cReal_half_pos {r : CReal} (hr : (0 : CReal) < r) :
    (0 : CReal) < r / (2 : CReal) := by
  grind

public theorem cReal_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x :=
  CReal.sq_nonneg x

public theorem cReal_ofRat_lt_iff {p q : Rat} : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  CReal.ofRat_lt_iff p q

public theorem cReal_ofRat_le_iff {p q : Rat} : CReal.ofRat p ≤ CReal.ofRat q ↔ p ≤ q :=
  CReal.ofRat_le_iff p q

public theorem cReal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
  rw [CReal.div_eq_mul_inv]
  exact cReal_mul_pos ha hinv

public theorem cReal_div_le_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hne : b ≠ 0 := hb.2.symm
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hne, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
    have hm := CReal.mul_le_mul_of_nonneg_right h hinv.1
    have hne : b ≠ 0 := hb.2.symm
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one, ← CReal.div_eq_mul_inv] at hm
    exact hm

public theorem cReal_le_div_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hne : b ≠ 0 := hb.2.symm
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hne, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
    have hm := CReal.mul_le_mul_of_nonneg_right h hinv.1
    have hne : b ≠ 0 := hb.2.symm
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one, ← CReal.div_eq_mul_inv] at hm
    exact hm

/-! ## 4. Pure-Algebra `distSq` & Open `Ball` Lemmas (Zero `sqrt`) -/

private theorem cReal_add_sq_le_two (a b : CReal) :
    (a + b) * (a + b) ≤ (2 : CReal) * (a * a) + (2 : CReal) * (b * b) := by
  have h := CReal.sq_nonneg (a - b)
  grind

private theorem cReal_add_sq_weighted {lam : CReal} (hlam : (0 : CReal) < lam) (a b : CReal) :
    (a + b) * (a + b) ≤ (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) := by
  have hsq : (0 : CReal) ≤ (lam * a - b) * (lam * a - b) := CReal.sq_nonneg (lam * a - b)
  have hinv : (0 : CReal) < lam⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := lam)).mpr hlam
  have hdiv : (0 : CReal) ≤ (lam * a - b) * (lam * a - b) * lam⁻¹ :=
    CReal.mul_nonneg hsq hinv.1
  have hne : lam ≠ 0 := hlam.2.symm
  have hcan : lam * lam⁻¹ = 1 := CReal.mul_inv_cancel hne
  have hid : (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) - (a + b) * (a + b) =
      (lam * a - b) * (lam * a - b) * lam⁻¹ := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]
    calc
      (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
          = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
              (b * b) * lam⁻¹ := by rw [hcan]; grind
      _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
  grind

public theorem cReal_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have h1 := CReal.sq_nonneg (p.1 - q.1)
  have h2 := CReal.sq_nonneg (p.2.1 - q.2.1)
  have h3 := CReal.sq_nonneg (p.2.2 - q.2.2)
  grind

public theorem cReal_distSq_self (p : Pt3) : distSq p p = 0 := by
  unfold distSq; grind

public theorem cReal_distSq_symm (p q : Pt3) : distSq p q = distSq q p := by
  unfold distSq; grind

public theorem cReal_distSq_eq_zero_iff {p q : Pt3} : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold distSq at h
    have h1 := CReal.sq_nonneg (p.1 - q.1)
    have h2 := CReal.sq_nonneg (p.2.1 - q.2.1)
    have h3 := CReal.sq_nonneg (p.2.2 - q.2.2)
    have hx : (p.1 - q.1) * (p.1 - q.1) = 0 := by grind
    have hy : (p.2.1 - q.2.1) * (p.2.1 - q.2.1) = 0 := by grind
    have hz : (p.2.2 - q.2.2) * (p.2.2 - q.2.2) = 0 := by grind
    have hxe : p.1 = q.1 := by
      have := (CReal.mul_eq_zero_iff.mp hx).elim id id; grind
    have hye : p.2.1 = q.2.1 := by
      have := (CReal.mul_eq_zero_iff.mp hy).elim id id; grind
    have hze : p.2.2 = q.2.2 := by
      have := (CReal.mul_eq_zero_iff.mp hz).elim id id; grind
    rcases p with ⟨px, py, pz⟩
    rcases q with ⟨qx, qy, qz⟩
    simp only at hxe hye hze
    rw [hxe, hye, hze]
  · intro h; rw [h]; exact cReal_distSq_self q

public theorem cReal_distSq_triangle_two (p q z : Pt3) :
    distSq p z ≤ (2 : CReal) * distSq p q + (2 : CReal) * distSq q z := by
  unfold distSq
  have hx := cReal_add_sq_le_two (p.1 - q.1) (q.1 - z.1)
  have hy := cReal_add_sq_le_two (p.2.1 - q.2.1) (q.2.1 - z.2.1)
  have hz := cReal_add_sq_le_two (p.2.2 - q.2.2) (q.2.2 - z.2.2)
  have h1 : p.1 - z.1 = (p.1 - q.1) + (q.1 - z.1) := by grind
  have h2 : p.2.1 - z.2.1 = (p.2.1 - q.2.1) + (q.2.1 - z.2.1) := by grind
  have h3 : p.2.2 - z.2.2 = (p.2.2 - q.2.2) + (q.2.2 - z.2.2) := by grind
  rw [h1, h2, h3]; grind

public theorem cReal_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball
  rw [cReal_distSq_self]
  exact cReal_mul_pos hr hr

public theorem cReal_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have hsq : r1 * r1 ≤ r2 * r2 := by
    have hr2 : (0 : CReal) ≤ r2 := CReal.le_trans hr1 hle
    exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
      (CReal.mul_le_mul_of_nonneg_right hle hr2)
  grind

public theorem cReal_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball at hpq hqz ⊢
  have htri := cReal_distSq_triangle_two p q z
  have hqsq : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / (4 : CReal) := by
    have h2 : (2 : CReal) ≠ 0 := by grind
    have h4 : (4 : CReal) ≠ 0 := by grind
    have h1 := CReal.mul_inv_cancel h2
    have h3 := CReal.mul_inv_cancel h4
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    have hinv : (2 : CReal)⁻¹ * (2 : CReal)⁻¹ = (4 : CReal)⁻¹ := by
      have hmul : (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹) = 1 := by
        calc
          (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹)
              = ((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹) := by grind
          _ = 1 := by rw [h1]; grind
      have hsub : (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹ - (4 : CReal)⁻¹) = 0 := by
        rw [CReal.mul_sub, hmul, h3, CReal.sub_self]
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 h4
      · exact CReal.sub_eq_zero_iff.mp h0
    calc
      r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹)
          = (r * r) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹) := by grind
      _ = (r * r) * (4 : CReal)⁻¹ := by rw [hinv]
  rw [hqsq] at hpq hqz
  have h4 : (4 : CReal) * (4 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel (by grind)
  rw [CReal.div_eq_mul_inv] at hpq hqz
  have hsum : (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) + (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) =
      r * r := by
    calc
      (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) + (2 : CReal) * ((r * r) * (4 : CReal)⁻¹)
          = (r * r) * ((4 : CReal) * (4 : CReal)⁻¹) := by grind
      _ = r * r := by rw [h4]; grind
  grind

public theorem cReal_ball_sub_ball {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3, Ball q δ z → Ball p r z := by
  unfold Ball at hq ⊢
  by_cases hd0 : distSq p q = 0
  · have hpq : p = q := cReal_distSq_eq_zero_iff.mp hd0
    subst hpq
    exact ⟨r, hr, fun _ hz => hz⟩
  · have hdpos : (0 : CReal) < distSq p q :=
      ⟨cReal_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q
    let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := cReal_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := cReal_div_pos hgap h2d
    have hlam_d : lam * d = gap / (2 : CReal) := by
      have h2d_ne : (2 : CReal) * d ≠ 0 := h2d.2.symm
      have hd_ne : d ≠ 0 := hdpos.2.symm
      have h2_ne : (2 : CReal) ≠ 0 := by grind
      have hmul : ((2 : CReal) * d) * (lam * d - gap / (2 : CReal)) = 0 := by
        have hcan1 : lam * ((2 : CReal) * d) = gap := by
          dsimp only [lam]
          rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ ((2 : CReal) * d),
            CReal.mul_inv_cancel h2d_ne, CReal.mul_one]
        have hcan2 : (gap / (2 : CReal)) * (2 : CReal) = gap := by
          rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ (2 : CReal),
            CReal.mul_inv_cancel h2_ne, CReal.mul_one]
        calc
          ((2 : CReal) * d) * (lam * d - gap / (2 : CReal))
              = (lam * ((2 : CReal) * d)) * d - ((gap / (2 : CReal)) * (2 : CReal)) * d := by grind
          _ = gap * d - gap * d := by rw [hcan1, hcan2]
          _ = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
      · exact absurd h0 h2d_ne
      · exact CReal.sub_eq_zero_iff.mp h0
    let c2 := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have : (0 : CReal) < 1 / lam := cReal_div_pos CReal.zero_lt_one hlam
      dsimp only [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := cReal_div_pos (cReal_half_pos hgap) hc2
    have hex_delta : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1
        rwa [CReal.one_mul] at this
      · refine ⟨1, CReal.zero_lt_one, ?_⟩
        rwa [CReal.one_mul]
    obtain ⟨δ, hδpos, hδsq⟩ := hex_delta
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d, c2]
      unfold distSq
      have hx := cReal_add_sq_weighted hlam (p.1 - q.1) (q.1 - z.1)
      have hy := cReal_add_sq_weighted hlam (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have hz' := cReal_add_sq_weighted hlam (p.2.2 - q.2.2) (q.2.2 - z.2.2)
      have h1 : p.1 - z.1 = (p.1 - q.1) + (q.1 - z.1) := by grind
      have h2 : p.2.1 - z.2.1 = (p.2.1 - q.2.1) + (q.2.1 - z.2.1) := by grind
      have h3 : p.2.2 - z.2.2 = (p.2.2 - q.2.2) + (q.2.2 - z.2.2) := by grind
      rw [h1, h2, h3]; grind
    have hqlt : distSq q z < K := by grind
    have hmul : c2 * distSq q z < c2 * K := CReal.mul_lt_mul_of_pos_left hqlt hc2
    have hc2K : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]
      rw [CReal.mul_comm, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm c2⁻¹ c2,
        CReal.mul_inv_cancel hc2.2.symm, CReal.mul_one]
    rw [hc2K] at hmul
    have hhalf2 : gap / (2 : CReal) + gap / (2 : CReal) = gap := by
      have h2_ne : (2 : CReal) ≠ 0 := by grind
      have hcan : (gap / (2 : CReal)) * (2 : CReal) = gap := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ (2 : CReal),
          CReal.mul_inv_cancel h2_ne, CReal.mul_one]
      grind
    have h1lam : (1 + lam) * d = d + gap / (2 : CReal) := by
      rw [CReal.add_mul, CReal.one_mul, hlam_d]
    rw [h1lam] at htri
    dsimp only [gap] at hhalf2 htri hmul ⊢
    grind

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 instArchimedeanFieldCReal
#assert_std3 cReal_archimedean
#assert_std3 cReal_lt_iff
#assert_std3 cReal_zero_lt_one
#assert_std3 cReal_add_pos
#assert_std3 cReal_mul_pos
#assert_std3 cReal_half_pos
#assert_std3 cReal_sq_nonneg
#assert_std3 cReal_ofRat_le_iff
#assert_std3 cReal_ofRat_lt_iff
#assert_std3 cReal_div_pos
#assert_std3 cReal_div_le_iff
#assert_std3 cReal_le_div_iff
#assert_std3 cReal_distSq_nonneg
#assert_std3 cReal_distSq_self
#assert_std3 cReal_distSq_symm
#assert_std3 cReal_distSq_eq_zero_iff
#assert_std3 cReal_distSq_triangle_two
#assert_std3 cReal_ball_self
#assert_std3 cReal_ball_mono
#assert_std3 cReal_ball_triangle_half
#assert_std3 cReal_ball_sub_ball

namespace CRealBridgeKit

open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.BRep.Ref

public theorem at_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  grind
public theorem at_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball distSq at hpq hqz ⊢
  have := CReal.sq_nonneg ((p.1 - q.1) - (q.1 - z.1))
  have := CReal.sq_nonneg ((p.2.1 - q.2.1) - (q.2.1 - z.2.1))
  have := CReal.sq_nonneg ((p.2.2 - q.2.2) - (q.2.2 - z.2.2)); grind
public theorem at_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1); have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
public theorem at_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b, CReal.mul_inv_cancel hb,
    CReal.mul_one]
public theorem at_exists_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b :=
  (CReal.le_total a b).elim (fun h => ⟨a, ha, CReal.le_refl a, h⟩)
    (fun h => ⟨b, hb, h, CReal.le_refl b⟩)
public theorem at_half_pos {r : CReal} (hr : (0 : CReal) < r) : (0 : CReal) < r / (2 : CReal) := by
  grind
public theorem at_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ :=
  (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
public theorem at_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩
public theorem at_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
public theorem bsp_distSq_self (p : Pt3) : distSq p p = 0 := by unfold distSq; grind
public theorem bsp_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
public theorem bsp_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero; rwa [CReal.one_mul] at h
public theorem bsp_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  cReal_ofRat_lt_iff
public theorem cReal_sq_eq_iff_dcel {u v : CReal} :
    u * u = v * v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have h0 : (u - v) * (u + v) = (0 : CReal) := by grind
    rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  · rintro (rfl | rfl)
    · rfl
    · grind
public theorem cSqrt_pos_dcel {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  refine ⟨cSqrt_nonneg x, fun h0 => ?_⟩
  have hsq : cSqrt x * cSqrt x = x := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hx.2 hsq
public theorem creal_mul_eq_zero_left {a b : CReal} (hm : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have h1 := congrArg (· * b⁻¹) hm
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.mul_one] at h1
  have h0 : (0 : CReal) * b⁻¹ = 0 := by grind
  exact h1.trans h0
public theorem creal_mul_zero (x : CReal) : x * (0 : CReal) = (0 : CReal) := by
  have h1 : x * 0 + x * 0 = x * 0 := by rw [← CReal.mul_add, CReal.add_zero]
  have h2 := congrArg (· + -(x * 0)) h1
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h2
public theorem creal_ne_of_lt {x y : CReal} (h : x < y) : x ≠ y := fun heq =>
  ((CReal.lt_iff x y).mp h).2 (heq ▸ CReal.le_refl _)
public theorem int_mul_abs_bound {a x B : Int}
    (ha : -B ≤ a ∧ a ≤ B) (hx : -B ≤ x ∧ x ≤ B) :
    -(B * B) ≤ a * x ∧ a * x ≤ B * B := by
  have h1 : 0 ≤ (B - a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B - a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B + a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind
public theorem int_mul_le_mul_abs {a b ba bb : Int} (ha : -ba ≤ a ∧ a ≤ ba) (hb : -bb ≤ b ∧ b
  ≤ bb) :
    -(ba * bb) ≤ a * b ∧ a * b ≤ ba * bb := by
  have := Int.mul_nonneg (a := ba - a) (b := bb - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba + a) (b := bb + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba - a) (b := bb + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := ba + a) (b := bb - b) (by omega) (by omega)
  grind
public theorem lb_zero_lt_one : (0 : CReal) < 1 := cReal_zero_lt_one
public theorem list_getD_eq {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by simp [List.getD, hi]
public theorem mp_ofRat_int_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]
public theorem mp_ofRat_int_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]
public theorem mp_ofRat_int_neg (a : Int) :
    CReal.ofRat ((-a : Int) : Rat) = -CReal.ofRat (a : Rat) := by
  rw [Rat.intCast_neg, CReal.ofRat_neg]
public theorem mp_ofRat_int_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]
public theorem mp_ofRat_one : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
public theorem ofRat_pos_ne0 {d : Int} (hd : 0 < d) : CReal.ofRat (d : Rat) ≠ (0 : CReal) := by
  intro h; have hq : (d : Rat) = 0 := CReal.ofRat_inj.mp h
  have hp : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
  rw [hq] at hp; exact absurd hp (by decide)
public theorem pbt_ofInt_pos {s : Int} (hs : 0 < s) : (0 : CReal) < CReal.ofRat (s : Rat) :=
  (cReal_ofRat_lt_iff (p := (0 : Rat)) (q := (s : Rat))).mpr (Rat.intCast_pos.mpr hs)
public theorem rat_div_eq_of_cross {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat) := by
  have hb0 : (b : Rat) ≠ 0 := by
    intro h0; exact Int.ne_of_gt hb (by simpa using congrArg Rat.num h0)
  have hd0 : (d : Rat) ≠ 0 := by
    intro h0; exact Int.ne_of_gt hd (by simpa using congrArg Rat.num h0)
  have hcast : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, h]
  grind
public theorem rat_intCast_pos {a : Int} (h : 0 < a) : (0 : Rat) < (a : Rat) := by
  exact Rat.intCast_lt_intCast.mpr h
public theorem rs_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega
public theorem rs_ofRat_inv (q : Rat) : CReal.ofRat q⁻¹ = (CReal.ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero, CReal.ofRat_zero, CReal.inv_zero]
  · have hne : CReal.ofRat q ≠ 0 := fun h => hq (CReal.ofRat_inj.mp h)
    have hmul : CReal.ofRat q * CReal.ofRat q⁻¹ = 1 := by
      rw [← CReal.ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    have h2 : CReal.ofRat q * (CReal.ofRat q⁻¹ - (CReal.ofRat q)⁻¹) = 0 := by
      rw [CReal.mul_sub, hmul, CReal.mul_inv_cancel hne, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp h2 with h0 | hsub
    · exact absurd h0 hne
    · exact CReal.sub_eq_zero_iff.mp hsub
public theorem rs_rat_abs_le_iff {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs; split <;> grind
public theorem rs_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
public theorem rs_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ]; grind
public theorem sq_lt_sq_bounds_loc {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by grind
    have hsq : r * r ≤ (-x) * (-x) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := by grind
    have hsq : r * r ≤ x * x :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind
public theorem twoPowInv_zero_eq : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
public theorem bsp_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.mul_comm, at_div_mul_cancel hb]
public theorem unit_interp_cb {lo hi x : CReal} (h : lo < hi) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ 1 ∧ x = lo + t * (hi - lo) := by
  have hd : (0 : CReal) < hi - lo := by grind
  constructor
  · rintro ⟨hlo, hhi⟩
    let t := (x - lo) / (hi - lo)
    have h0 : (0 : CReal) ≤ t := by dsimp only [t]; rw [cReal_le_div_iff hd]; grind
    have h1 : t ≤ 1 := by dsimp only [t]; rw [cReal_div_le_iff hd]; grind
    have heq := at_div_mul_cancel (a := x - lo) hd.2.symm
    exact ⟨t, h0, h1, by dsimp only [t]; grind⟩
  · rintro ⟨t, h0, h1, rfl⟩
    have hmul0 : (0 : CReal) ≤ t * (hi - lo) := CReal.mul_nonneg h0 hd.1
    have hmul1 : t * (hi - lo) ≤ 1 * (hi - lo) := by
      have : (0 : CReal) ≤ (1 - t) * (hi - lo) := CReal.mul_nonneg (by grind) hd.1; grind
    grind
public theorem at_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact at_mul_lt_of_pos_left h hc
public theorem creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := at_mul_lt_of_pos_left hb ha; rwa [CReal.mul_zero] at this
public theorem creal_mul_eq_zero_right {a b : CReal} (hm : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  rw [CReal.mul_comm] at hm
  exact creal_mul_eq_zero_left hm ha
public theorem rat_le_two_pow_of_nonneg (r : Rat) (hr : 0 ≤ r) :
    ∃ s : Nat, r ≤ (2 : Rat) ^ s := by
  refine ⟨r.num.natAbs + 1, Rat.le_trans (b := (r.num.natAbs : Rat)) ?_ ?_⟩
  · have hden : (1 : Rat) ≤ (r.den : Rat) := Rat.natCast_le_natCast.mpr r.den_pos
    have hmul : r * (r.den : Rat) = (r.num : Rat) := by
      conv => lhs; arg 1; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos))
    have := Rat.mul_le_mul_of_nonneg_left hden hr; rw [Rat.mul_one] at this
    have : (r.num : Rat) ≤ (r.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
    grind
  · have := rs_nat_lt_two_pow (r.num.natAbs + 1)
    simpa [Rat.natCast_pow] using
      Rat.natCast_le_natCast.mpr (show r.num.natAbs ≤ 2 ^ (r.num.natAbs + 1) by omega)
public theorem rs_ofRat_div (p q : Rat) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  rw [Rat.div_def, CReal.ofRat_mul, rs_ofRat_inv, CReal.div_eq_mul_inv]
public theorem rs_twoPowInv_nonneg (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (rs_twoPowInv_pos n)
public theorem twoPowInv_mul_pow_loc (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, rs_twoPowInv_succ, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by grind
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]
public theorem ball_coord_diff_ab {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    (-r < p.1 - q.1 ∧ p.1 - q.1 < r) ∧
    (-r < p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 < r) ∧
    (-r < p.2.2 - q.2.2 ∧ p.2.2 - q.2.2 < r) := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  exact ⟨sq_lt_sq_bounds_loc hr (by grind),
         sq_lt_sq_bounds_loc hr (by grind),
         sq_lt_sq_bounds_loc hr (by grind)⟩
public theorem mp_sq_le_implies_abs_le {x r : CReal} (hr : (0 : CReal) ≤ r)
    (hsq : x * x ≤ r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt : r < -x := by grind
    have hnxPos : (0 : CReal) < -x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := at_mul_lt_of_pos_right hlt hnxPos
    have hsq2 : (-x) * (-x) = x * x := by grind
    rw [hsq2] at h2; grind
  · apply Classical.byContradiction; intro hnot
    have hlt : r < x := by grind
    have hxPos : (0 : CReal) < x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := at_mul_lt_of_pos_right hlt hxPos
    grind
public theorem at_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball; rw [bsp_distSq_self]; exact creal_mul_pos hr hr
public theorem cReal_abs_le_of_sq_lt {x r : CReal} (hr : (0 : CReal) < r)
    (hsq : x * x < r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < -x - r := by grind
    have h2 : (0 : CReal) < -x + r := by grind
    have hm := creal_mul_pos h1 h2; grind
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < x - r := by grind
    have h2 : (0 : CReal) < x + r := by grind
    have hm := creal_mul_pos h1 h2; grind
public theorem creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by rw [CReal.div_eq_mul_inv]; exact creal_mul_pos ha (at_inv_pos hb)
public theorem creal_lt_of_mul_pos {a b : CReal} (ha : (0 : CReal) < a)
    (hab : (0 : CReal) < a * b) : (0 : CReal) < b := by
  have h1 := creal_mul_pos (at_inv_pos ha) hab
  have hne : a ≠ 0 := ha.2.symm
  have hcan : a⁻¹ * (a * b) = b := by
    rw [← CReal.mul_assoc, CReal.mul_comm a⁻¹ a, CReal.mul_inv_cancel hne, CReal.one_mul]
  rwa [hcan] at h1
public theorem rs_exists_twoPowInv_creal_lt {ε : CReal} (hε : (0 : CReal) < ε) :
    ∃ k : Nat, CReal.ofRat (twoPowInv k) < ε := by
  obtain ⟨N, hN⟩ := cReal_archimedean ((1 : CReal) / ε)
  refine ⟨N, ?_⟩
  have hltPow : (N : Rat) < (2 : Rat) ^ N := by
    simpa [Rat.natCast_pow] using Rat.natCast_lt_natCast.mpr (rs_nat_lt_two_pow N)
  have h2Pos : (0 : CReal) < CReal.ofRat ((2 : Rat) ^ N) :=
    cReal_ofRat_lt_iff.mpr (Rat.pow_pos (by decide))
  have h2 : (1 : CReal) < CReal.ofRat ((2 : Rat) ^ N) * ε := by
    have hlt : (1 : CReal) / ε < CReal.ofRat ((2 : Rat) ^ N) :=
      ⟨CReal.le_trans hN.1 (cReal_ofRat_lt_iff.mpr hltPow).1, fun heq =>
        (cReal_ofRat_lt_iff.mpr hltPow).2 (CReal.le_antisymm
          (cReal_ofRat_lt_iff.mpr hltPow).1 (heq ▸ hN.1))⟩
    have hm := at_mul_lt_of_pos_right hlt hε
    rwa [at_div_mul_cancel hε.2.symm] at hm
  have hm := at_mul_lt_of_pos_left h2 (at_inv_pos h2Pos)
  rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat _), CReal.mul_inv_cancel h2Pos.2.symm,
    CReal.one_mul, CReal.mul_one] at hm
  unfold twoPowInv; rwa [rs_ofRat_div, CReal.ofRat_one, CReal.div_eq_mul_inv, CReal.one_mul]
public theorem at_ball_sub_ball {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3, Ball q δ z → Ball p r z := by
  unfold Ball at hq ⊢
  by_cases hd0 : distSq p q = 0
  · have hpq : p = q := by
      unfold distSq at hd0
      have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2)
      have sq0 : ∀ x : CReal, x * x = 0 → x = 0 := fun x hx =>
        (CReal.mul_eq_zero_iff.mp hx).elim id id
      have h1 := sq0 (p.1 - q.1) (by grind)
      have h2 := sq0 (p.2.1 - q.2.1) (by grind)
      have h3 := sq0 (p.2.2 - q.2.2) (by grind)
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
      simp only at h1 h2 h3
      rw [show px = qx by grind, show py = qy by grind, show pz = qz by grind]
    subst hpq; exact ⟨r, hr, fun _ hz => hz⟩
  · have hdpos : (0 : CReal) < distSq p q := ⟨at_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q; let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := creal_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := creal_div_pos hgap h2d
    let c2 := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have := creal_div_pos cReal_zero_lt_one hlam; dsimp [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := creal_div_pos (at_half_pos hgap) hc2
    obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
      · exact ⟨1, cReal_zero_lt_one, by rwa [CReal.one_mul]⟩
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have hwt : ∀ a b : CReal,
        (a + b) * (a + b) ≤ (1 + lam) * (a * a) + c2 * (b * b) := fun a b => by
      have hinv := at_inv_pos hlam
      have hnn := CReal.mul_nonneg (CReal.sq_nonneg (lam * a - b)) hinv.1
      have hcan : lam * lam⁻¹ = 1 := CReal.mul_inv_cancel hlam.2.symm
      dsimp only [c2]; rw [CReal.div_eq_mul_inv, CReal.one_mul]
      have hid : (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b) =
          (lam * a - b) * (lam * a - b) * lam⁻¹ := by
        calc
          (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
              = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
                (b * b) * lam⁻¹ := by rw [hcan]; grind
          _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
      grind
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d]; unfold distSq
      have hx := hwt (p.1 - q.1) (q.1 - z.1)
      have hy := hwt (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have hz' := hwt (p.2.2 - q.2.2) (q.2.2 - z.2.2)
      have h1 : p.1 - z.1 = (p.1 - q.1) + (q.1 - z.1) := by grind
      have h2 : p.2.1 - z.2.1 = (p.2.1 - q.2.1) + (q.2.1 - z.2.1) := by grind
      have h3 : p.2.2 - z.2.2 = (p.2.2 - q.2.2) + (q.2.2 - z.2.2) := by grind
      rw [h1, h2, h3]; grind
    have hlam_d : lam * d = gap / (2 : CReal) := by
      have hcan := at_div_mul_cancel (a := gap) h2d.2.symm
      dsimp only [lam] at hcan ⊢; grind
    have hqlt : distSq q z < K := by grind
    have hmul : c2 * distSq q z < c2 * K := at_mul_lt_of_pos_left hqlt hc2
    have hc2K : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]; exact bsp_mul_div_cancel hc2.2.symm
    rw [hc2K] at hmul
    dsimp only [gap] at hlam_d hmul ⊢
    grind

end CRealBridgeKit

end LeanQbe.T.Examples.BRep.Proofs
