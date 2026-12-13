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

end LeanQbe.T.Examples.BRep.Proofs
