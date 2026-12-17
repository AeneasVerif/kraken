/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
public import LeanQbe.T.Examples.BRep.Ref.Set3
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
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

/-! ## 0. Pure-Kernel `CReal` / `Rat` / `Int` Micro-Kit -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private local instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩
private local instance : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
private local instance : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

private theorem c_two_eq : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat (2 : Rat) = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
    rw [← Rat.natCast_add])

private theorem c_four_eq : (4 : CReal) = (2 : CReal) * 2 := by
  change CReal.ofRat (4 : Rat) = CReal.ofRat 2 * CReal.ofRat 2
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by
    change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
    rw [← Rat.natCast_mul])

private theorem c_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem c_zero_lt_one : (0 : CReal) < CReal.ofRat 1 :=
  (c_ofRat_lt_iff 0 1).mpr (by decide)

private theorem c_two_pos : (0 : CReal) < 2 :=
  (c_ofRat_lt_iff 0 2).mpr (by decide)

private theorem c_four_pos : (0 : CReal) < 4 :=
  (c_ofRat_lt_iff 0 4).mpr (by decide)

private theorem c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)

private theorem c_lt_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩

private theorem c_le_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩

private theorem c_not_le_of_lt {a b : CReal} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (CReal.le_antisymm h.1 hba)

private theorem c_lt_of_not_le {a b : CReal} (h : ¬ (b ≤ a)) : a < b :=
  (CReal.le_total a b).elim (fun hab => ⟨hab, fun heq => h (heq ▸ CReal.le_refl _)⟩)
    (fun hba => absurd hba h)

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

private theorem c_add_lt {a b c d : CReal} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  c_lt_le (c_add_lt_r c h1) (CReal.add_le_add_left b h2.1)

private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := c_add_lt_r (-a) h
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem c_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => by
    have h1 := congrArg Neg.neg heq
    rw [CReal.neg_neg, CReal.neg_neg] at h1
    exact h.2 h1.symm⟩

private theorem c_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem c_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ := by
  have h1 : b * b⁻¹ = 1 := CReal.mul_inv_cancel hb.2.symm
  rcases CReal.le_total 0 b⁻¹ with hnn | hnp
  · exact ⟨hnn, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have hle : b * b⁻¹ ≤ b * 0 := CReal.mul_le_mul_of_nonneg_left hnp hb.1
    rw [h1, CReal.mul_zero] at hle
    exact absurd hle (c_not_le_of_lt c_zero_lt_one)

private theorem c_mul_lt_l {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) : c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem c_mul_lt_r {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) : a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact c_mul_lt_l h hc

private theorem c_sub_add_sub (a b c : CReal) : a - c = (a - b) + (b - c) := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    CReal.add_assoc, ← CReal.add_assoc (-b) b, CReal.neg_add_cancel, CReal.zero_add]

private theorem c_sum2_eq_zero {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := CReal.le_antisymm
    (by have := CReal.add_le_add_left a hb; rwa [CReal.add_zero, h] at this) ha
  rw [ha0, CReal.zero_add] at h
  exact ⟨ha0, h⟩

private theorem c_sum3_eq_zero {a b c : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (hc : (0 : CReal) ≤ c) (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ⟨hab, hc0⟩ := c_sum2_eq_zero (CReal.add_nonneg ha hb) hc h
  have ⟨ha0, hb0⟩ := c_sum2_eq_zero ha hb hab
  exact ⟨ha0, hb0, hc0⟩

/-! ## 1. Private Rational & `CReal` Archimedean Helpers -/

private theorem twoPowInv_zero_eq : twoPowInv 0 = 1 := by
  unfold twoPowInv
  rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem rat_le_natAbs_num (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  rw [Rat.le_iff]
  simp only [Rat.num_natCast, Rat.den_natCast]
  have hd : (1 : Int) ≤ (q.den : Int) := Int.ofNat_le.mpr q.den_pos
  have h1 : (q.num.natAbs : Int) * 1 ≤ (q.num.natAbs : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)
  rw [Int.mul_one] at h1
  have h2 : q.num ≤ (q.num.natAbs : Int) := by
    cases h : q.num with
    | ofNat n => exact Int.le_refl _
    | negSucc n =>
      exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg _)
  rw [Int.ofNat_one, Int.mul_one]
  exact Int.le_trans h2 h1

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
    rw [h2]
    have h3 : (q.num.natAbs : Rat) < (q.num.natAbs : Rat) + 1 := by
      have := Rat.add_lt_add_left (c := (q.num.natAbs : Rat)) |>.mpr (by decide : (0 : Rat) < 1)
      rwa [Rat.add_zero] at this
    exact Rat.not_le.mp fun hba => Rat.not_le.mpr h3 (Rat.le_trans hba h1)
  have hlt : CReal.ofRat q < CReal.ofRat ((q.num.natAbs + 1 : Nat) : Rat) :=
    (c_ofRat_lt_iff q _).mpr hq
  exact c_le_lt hle hlt

/-! ## 2. `CReal` Core Order Theorems & `ArchimedeanField CReal` Instance -/

public theorem cReal_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

public theorem cReal_zero_lt_one : (0 : CReal) < CReal.ofRat 1 :=
  c_zero_lt_one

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
  have h := c_add_lt ha hb
  rwa [CReal.zero_add] at h

public theorem cReal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := c_mul_lt_r ha hb
  rwa [CReal.zero_mul] at h

public theorem cReal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  exact cReal_mul_pos ha (c_inv_pos hb)

public theorem cReal_half_pos {r : CReal} (hr : (0 : CReal) < r) :
    (0 : CReal) < r / (2 : CReal) :=
  cReal_div_pos hr c_two_pos

public theorem cReal_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x :=
  CReal.sq_nonneg x

public theorem cReal_ofRat_lt_iff {p q : Rat} : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  c_ofRat_lt_iff p q

public theorem cReal_ofRat_le_iff {p q : Rat} : CReal.ofRat p ≤ CReal.ofRat q ↔ p ≤ q :=
  CReal.ofRat_le_iff p q

public theorem cReal_div_le_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hb.2.symm, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h (c_inv_pos hb).1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hm
    exact hm

public theorem cReal_le_div_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hcan : a / b * b = a := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
        CReal.mul_inv_cancel hb.2.symm, CReal.mul_one]
    rwa [hcan] at hm
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h (c_inv_pos hb).1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hm
    exact hm

/-! ## 4. Pure-Algebra `distSq` & Open `Ball` Lemmas (Zero `sqrt`) -/

private theorem cReal_add_sq_le_two (a b : CReal) :
    (a + b) * (a + b) ≤ (2 : CReal) * (a * a) + (2 : CReal) * (b * b) := by
  have h := CReal.sq_nonneg (a - b)
  have hid : (2 : CReal) * (a * a) + (2 : CReal) * (b * b) - (a + b) * (a + b) =
      (a - b) * (a - b) := by
    rw [c_two_eq, CReal.add_mul, CReal.add_mul, CReal.one_mul, CReal.one_mul,
      CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    have hba : b * a = a * b := CReal.mul_comm b a
    rw [hba]
    have hcancel : ∀ x y z : CReal,
        (x + x + (y + y)) + (-x + -z + (-z + -y)) = x + -z + (-z + y) := fun x y z => by
      calc (x + x + (y + y)) + (-x + -z + (-z + -y))
          = (x + -x) + (y + -y) + (x + -z + (-z + y)) := by ac_rfl
        _ = x + -z + (-z + y) := by rw [CReal.add_neg_cancel, CReal.add_neg_cancel,
            CReal.zero_add, CReal.zero_add]
    exact hcancel (a * a) (b * b) (a * b)
  exact CReal.sub_nonneg_iff.mp (hid ▸ h)

private theorem cReal_add_sq_weighted {lam : CReal} (hlam : (0 : CReal) < lam) (a b : CReal) :
    (a + b) * (a + b) ≤ (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) := by
  have hsq : (0 : CReal) ≤ (lam * a - b) * (lam * a - b) := CReal.sq_nonneg (lam * a - b)
  have hinv : (0 : CReal) < lam⁻¹ := c_inv_pos hlam
  have hdiv : (0 : CReal) ≤ (lam * a - b) * (lam * a - b) * lam⁻¹ :=
    CReal.mul_nonneg hsq hinv.1
  have hcan : lam * lam⁻¹ = 1 := CReal.mul_inv_cancel hlam.2.symm
  have hid : (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) - (a + b) * (a + b) =
      (lam * a - b) * (lam * a - b) * lam⁻¹ := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]
    have h1 : (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b) =
        lam * (a * a) + -(a * b) + -(a * b) + lam⁻¹ * (b * b) := by
      rw [CReal.add_mul, CReal.one_mul, CReal.add_mul, CReal.one_mul,
        CReal.add_mul, CReal.mul_add, CReal.mul_add]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      rw [CReal.mul_comm b a]
      calc (a * a + lam * (a * a) + (b * b + lam⁻¹ * (b * b))) +
              (-((a * a)) + -(a * b) + (-(a * b) + -(b * b)))
          = (a * a + -(a * a)) + (b * b + -(b * b)) +
              (lam * (a * a) + -(a * b) + -(a * b) + lam⁻¹ * (b * b)) := by ac_rfl
        _ = lam * (a * a) + -(a * b) + -(a * b) + lam⁻¹ * (b * b) := by
            rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add, CReal.zero_add]
    have h2 : (lam * a - b) * (lam * a - b) * lam⁻¹ =
        lam * (a * a) + -(a * b) + -(a * b) + lam⁻¹ * (b * b) := by
      rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.sub_mul, CReal.sub_mul, CReal.sub_mul]
      simp only [CReal.sub_eq_add_neg]
      have t1 : lam * a * (lam * a) * lam⁻¹ = lam * (a * a) := by
        calc lam * a * (lam * a) * lam⁻¹ = (lam * lam⁻¹) * (lam * (a * a)) := by ac_rfl
          _ = lam * (a * a) := by rw [hcan, CReal.one_mul]
      have t2 : lam * a * b * lam⁻¹ = a * b := by
        calc lam * a * b * lam⁻¹ = (lam * lam⁻¹) * (a * b) := by ac_rfl
          _ = a * b := by rw [hcan, CReal.one_mul]
      have t3 : b * (lam * a) * lam⁻¹ = a * b := by
        calc b * (lam * a) * lam⁻¹ = (lam * lam⁻¹) * (a * b) := by ac_rfl
          _ = a * b := by rw [hcan, CReal.one_mul]
      have t4 : b * b * lam⁻¹ = lam⁻¹ * (b * b) := CReal.mul_comm _ _
      rw [t1, t2, t3, t4, CReal.neg_add, CReal.neg_neg]
      ac_rfl
    rw [h1, h2]
  exact CReal.sub_nonneg_iff.mp (hid ▸ hdiv)

public theorem cReal_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  exact CReal.add_nonneg
    (CReal.add_nonneg (CReal.sq_nonneg (p.1 - q.1)) (CReal.sq_nonneg (p.2.1 - q.2.1)))
    (CReal.sq_nonneg (p.2.2 - q.2.2))

public theorem cReal_distSq_self (p : Pt3) : distSq p p = 0 := by
  dsimp only [distSq]
  rw [CReal.sub_self, CReal.sub_self, CReal.sub_self, CReal.mul_zero,
    CReal.add_zero, CReal.add_zero]

public theorem cReal_distSq_symm (p q : Pt3) : distSq p q = distSq q p := by
  dsimp only [distSq]
  have hsym : ∀ a b : CReal, (a - b) * (a - b) = (b - a) * (b - a) := fun a b => by
    have hneg : a - b = -(b - a) := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm]
    rw [hneg, c_neg_mul_neg]
  rw [hsym p.1 q.1, hsym p.2.1 q.2.1, hsym p.2.2 q.2.2]

public theorem cReal_distSq_eq_zero_iff {p q : Pt3} : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold distSq at h
    have ⟨hx, hy, hz⟩ := c_sum3_eq_zero
      (CReal.sq_nonneg (p.1 - q.1)) (CReal.sq_nonneg (p.2.1 - q.2.1))
      (CReal.sq_nonneg (p.2.2 - q.2.2)) h
    have hxe : p.1 = q.1 := CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp hx).elim id id)
    have hye : p.2.1 = q.2.1 := CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp hy).elim id id)
    have hze : p.2.2 = q.2.2 := CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp hz).elim id id)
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
  rw [c_sub_add_sub p.1 q.1 z.1, c_sub_add_sub p.2.1 q.2.1 z.2.1, c_sub_add_sub p.2.2 q.2.2 z.2.2]
  have hsum := c_add_le (c_add_le hx hy) hz
  have hrhs :
      (2 : CReal) * ((p.1 - q.1) * (p.1 - q.1)) + (2 : CReal) * ((q.1 - z.1) * (q.1 - z.1)) +
        ((2 : CReal) * ((p.2.1 - q.2.1) * (p.2.1 - q.2.1)) +
          (2 : CReal) * ((q.2.1 - z.2.1) * (q.2.1 - z.2.1))) +
        ((2 : CReal) * ((p.2.2 - q.2.2) * (p.2.2 - q.2.2)) +
          (2 : CReal) * ((q.2.2 - z.2.2) * (q.2.2 - z.2.2))) =
      (2 : CReal) *
          ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1) +
            (p.2.2 - q.2.2) * (p.2.2 - q.2.2)) +
        (2 : CReal) *
          ((q.1 - z.1) * (q.1 - z.1) + (q.2.1 - z.2.1) * (q.2.1 - z.2.1) +
            (q.2.2 - z.2.2) * (q.2.2 - z.2.2)) := by
    simp only [CReal.mul_add]; ac_rfl
  exact hrhs ▸ hsum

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
  exact c_lt_le h hsq

public theorem cReal_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball at hpq hqz ⊢
  have htri := cReal_distSq_triangle_two p q z
  have h2 : (2 : CReal) ≠ 0 := c_two_pos.2.symm
  have h4 : (4 : CReal) ≠ 0 := c_four_pos.2.symm
  have h1 := CReal.mul_inv_cancel h2
  have h3 := CReal.mul_inv_cancel h4
  have hqsq : (r / (2 : CReal)) * (r / (2 : CReal)) = (r * r) / (4 : CReal) := by
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    have hinv : (2 : CReal)⁻¹ * (2 : CReal)⁻¹ = (4 : CReal)⁻¹ := by
      have hmul : (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹) = 1 := by
        calc
          (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹)
              = ((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹) := by
                  rw [c_four_eq]; ac_rfl
          _ = 1 := by rw [h1, CReal.one_mul]
      have hsub : (4 : CReal) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹ - (4 : CReal)⁻¹) = 0 := by
        rw [CReal.mul_sub, hmul, h3, CReal.sub_self]
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 h4
      · exact CReal.sub_eq_zero_iff.mp h0
    calc
      r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹)
          = (r * r) * ((2 : CReal)⁻¹ * (2 : CReal)⁻¹) := by ac_rfl
      _ = (r * r) * (4 : CReal)⁻¹ := by rw [hinv]
  rw [hqsq, CReal.div_eq_mul_inv] at hpq hqz
  have hsum : (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) + (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) =
      r * r := by
    calc
      (2 : CReal) * ((r * r) * (4 : CReal)⁻¹) + (2 : CReal) * ((r * r) * (4 : CReal)⁻¹)
          = ((2 : CReal) + 2) * ((r * r) * (4 : CReal)⁻¹) := by rw [CReal.add_mul]
      _ = (r * r) * ((4 : CReal) * (4 : CReal)⁻¹) := by
            have h22 : (2 : CReal) + 2 = 4 := by
              rw [c_four_eq, c_two_eq, CReal.mul_add, CReal.mul_one]
            rw [h22]; ac_rfl
      _ = r * r := by rw [h3, CReal.mul_one]
  have h1lt := c_mul_lt_l hpq c_two_pos
  have h2lt := c_mul_lt_l hqz c_two_pos
  have hlt := c_add_lt h1lt h2lt
  rw [hsum] at hlt
  exact c_le_lt htri hlt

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
    have hgap : (0 : CReal) < gap := c_sub_pos hq
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := cReal_mul_pos c_two_pos hdpos
    have hlam : (0 : CReal) < lam := cReal_div_pos hgap h2d
    have hlam_d : lam * d = gap / (2 : CReal) := by
      have h2d_ne : (2 : CReal) * d ≠ 0 := h2d.2.symm
      have h2_ne : (2 : CReal) ≠ 0 := c_two_pos.2.symm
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
              = (lam * ((2 : CReal) * d)) * d - ((gap / (2 : CReal)) * (2 : CReal)) * d := by
                  rw [CReal.mul_sub]; congr 1 <;> ac_rfl
          _ = gap * d - gap * d := by rw [hcan1, hcan2]
          _ = 0 := CReal.sub_self _
      rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
      · exact absurd h0 h2d_ne
      · exact CReal.sub_eq_zero_iff.mp h0
    let c2 := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 :=
      cReal_add_pos c_zero_lt_one (cReal_div_pos c_zero_lt_one hlam)
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := cReal_div_pos (cReal_half_pos hgap) hc2
    have hex_delta : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1
        rwa [CReal.one_mul] at this
      · refine ⟨1, c_zero_lt_one, ?_⟩
        rwa [CReal.one_mul]
    obtain ⟨δ, hδpos, hδsq⟩ := hex_delta
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d, c2]
      unfold distSq
      have hx := cReal_add_sq_weighted hlam (p.1 - q.1) (q.1 - z.1)
      have hy := cReal_add_sq_weighted hlam (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have hz' := cReal_add_sq_weighted hlam (p.2.2 - q.2.2) (q.2.2 - z.2.2)
      rw [c_sub_add_sub p.1 q.1 z.1, c_sub_add_sub p.2.1 q.2.1 z.2.1,
        c_sub_add_sub p.2.2 q.2.2 z.2.2]
      have hsum := c_add_le (c_add_le hx hy) hz'
      have hrhs :
          (1 + lam) * ((p.1 - q.1) * (p.1 - q.1)) +
              (1 + 1 / lam) * ((q.1 - z.1) * (q.1 - z.1)) +
            ((1 + lam) * ((p.2.1 - q.2.1) * (p.2.1 - q.2.1)) +
              (1 + 1 / lam) * ((q.2.1 - z.2.1) * (q.2.1 - z.2.1))) +
            ((1 + lam) * ((p.2.2 - q.2.2) * (p.2.2 - q.2.2)) +
              (1 + 1 / lam) * ((q.2.2 - z.2.2) * (q.2.2 - z.2.2))) =
          (1 + lam) *
              ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1) +
                (p.2.2 - q.2.2) * (p.2.2 - q.2.2)) +
            (1 + 1 / lam) *
              ((q.1 - z.1) * (q.1 - z.1) + (q.2.1 - z.2.1) * (q.2.1 - z.2.1) +
                (q.2.2 - z.2.2) * (q.2.2 - z.2.2)) := by
        simp only [CReal.mul_add]; ac_rfl
      exact hrhs ▸ hsum
    have hqlt : distSq q z < K := c_lt_le hz hδsq
    have hmul : c2 * distSq q z < c2 * K := c_mul_lt_l hqlt hc2
    have hc2K : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]
      rw [CReal.mul_comm, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm c2⁻¹ c2,
        CReal.mul_inv_cancel hc2.2.symm, CReal.mul_one]
    rw [hc2K] at hmul
    have hhalf2 : gap / (2 : CReal) + gap / (2 : CReal) = gap := by
      have hcan : (gap / (2 : CReal)) * (2 : CReal) = gap := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ (2 : CReal),
          CReal.mul_inv_cancel c_two_pos.2.symm, CReal.mul_one]
      calc gap / (2 : CReal) + gap / (2 : CReal)
          = (gap / (2 : CReal)) * (1 + 1) := by rw [CReal.mul_add, CReal.mul_one]
        _ = (gap / (2 : CReal)) * (2 : CReal) := by rw [← c_two_eq]
        _ = gap := hcan
    have h1lam : (1 + lam) * d = d + gap / (2 : CReal) := by
      rw [CReal.add_mul, CReal.one_mul, hlam_d]
    rw [h1lam] at htri
    have hstep : d + gap / (2 : CReal) + c2 * distSq q z <
        d + gap / (2 : CReal) + gap / (2 : CReal) := c_add_lt_l _ hmul
    have hfin : d + gap / (2 : CReal) + gap / (2 : CReal) = r * r := by
      rw [CReal.add_assoc, hhalf2]
      dsimp only [gap]
      rw [CReal.sub_eq_add_neg, CReal.add_comm (r * r), ← CReal.add_assoc,
        CReal.add_neg_cancel, CReal.zero_add]
    rw [hfin] at hstep
    exact c_le_lt htri hstep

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
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q :=
  cReal_ball_mono hr1 hle h
public theorem at_ball_triangle_half {p q z : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z :=
  cReal_ball_triangle_half hr hpq hqz
public theorem at_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q :=
  cReal_distSq_nonneg p q
public theorem at_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b, CReal.mul_inv_cancel hb,
    CReal.mul_one]
public theorem at_exists_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b :=
  (CReal.le_total a b).elim (fun h => ⟨a, ha, CReal.le_refl a, h⟩)
    (fun h => ⟨b, hb, h, CReal.le_refl b⟩)
public theorem at_half_pos {r : CReal} (hr : (0 : CReal) < r) : (0 : CReal) < r / (2 : CReal) :=
  cReal_half_pos hr
public theorem at_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ :=
  c_inv_pos hb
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
public theorem bsp_distSq_self (p : Pt3) : distSq p p = 0 := cReal_distSq_self p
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
    have h0 : (u - v) * (u + v) = (0 : CReal) := by
      rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, h, CReal.mul_comm v u]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      calc v * v + u * v + (-(u * v) + -(v * v))
          = (v * v + -(v * v)) + (u * v + -(u * v)) := by ac_rfl
        _ = 0 := by rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add]
    rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
    · exact Or.inl (CReal.sub_eq_zero_iff.mp h1)
    · right
      have h3 := congrArg (· + -v) h2
      rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] at h3
  · rintro (rfl | rfl)
    · rfl
    · exact c_neg_mul_neg v v
public theorem cSqrt_pos_dcel {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  refine ⟨cSqrt_nonneg x, fun h0 => ?_⟩
  have hsq : cSqrt x * cSqrt x = x := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hx.2 hsq
public theorem creal_mul_eq_zero_left {a b : CReal} (hm : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have h1 := congrArg (· * b⁻¹) hm
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.mul_one, CReal.zero_mul] at h1
  exact h1
public theorem creal_mul_zero (x : CReal) : x * (0 : CReal) = (0 : CReal) := CReal.mul_zero x
public theorem creal_ne_of_lt {x y : CReal} (h : x < y) : x ≠ y := fun heq =>
  (cReal_lt_iff.mp h).2 (heq ▸ CReal.le_refl _)
public theorem int_mul_le_mul_abs {a b ba bb : Int} (ha : -ba ≤ a ∧ a ≤ ba) (hb : -bb ≤ b ∧ b
  ≤ bb) :
    -(ba * bb) ≤ a * b ∧ a * b ≤ ba * bb := by
  have hbb_nn : (0 : Int) ≤ bb := by
    have h := Int.le_trans hb.1 hb.2
    have h2 := Int.add_le_add_left h bb
    rw [Int.add_comm bb (-bb), Int.add_left_neg, ← Int.two_mul] at h2
    exact Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) (by decide : (0 : Int) < 2)
  constructor
  · rcases Int.le_total 0 a with ha0 | ha0
    · have h1 := Int.mul_le_mul_of_nonneg_left hb.1 ha0
      have h3 : -(ba * bb) ≤ -(a * bb) :=
        Int.neg_le_neg (Int.mul_le_mul_of_nonneg_right ha.2 hbb_nn)
      rw [← Int.mul_neg a bb] at h3
      exact Int.le_trans h3 h1
    · have hna : 0 ≤ -a := Int.neg_nonneg_of_nonpos ha0
      have hna_le : -a ≤ ba := by
        have := Int.neg_le_neg ha.1; rwa [Int.neg_neg] at this
      have h1 : (-a) * b ≤ (-a) * bb := Int.mul_le_mul_of_nonneg_left hb.2 hna
      have h2 : (-a) * bb ≤ ba * bb := Int.mul_le_mul_of_nonneg_right hna_le hbb_nn
      have h3 := Int.neg_le_neg (Int.le_trans h1 h2)
      rwa [Int.neg_mul, Int.neg_neg] at h3
  · rcases Int.le_total 0 a with ha0 | ha0
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb.2 ha0)
        (Int.mul_le_mul_of_nonneg_right ha.2 hbb_nn)
    · have hna : 0 ≤ -a := Int.neg_nonneg_of_nonpos ha0
      have hna_le : -a ≤ ba := by
        have := Int.neg_le_neg ha.1; rwa [Int.neg_neg] at this
      have hnb_le : -b ≤ bb := by
        have := Int.neg_le_neg hb.1; rwa [Int.neg_neg] at this
      have h1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left hnb_le hna)
        (Int.mul_le_mul_of_nonneg_right hna_le hbb_nn)
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1
public theorem int_mul_abs_bound {a x B : Int}
    (ha : -B ≤ a ∧ a ≤ B) (hx : -B ≤ x ∧ x ≤ B) :
    -(B * B) ≤ a * x ∧ a * x ≤ B * B :=
  int_mul_le_mul_abs ha hx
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
  have hb0 : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.mpr hb)
  have hd0 : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.mpr hd)
  have hcast : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, h]
  have hmul : (a : Rat) / (b : Rat) * ((b : Rat) * (d : Rat)) =
      (c : Rat) / (d : Rat) * ((b : Rat) * (d : Rat)) := by
    calc (a : Rat) / (b : Rat) * ((b : Rat) * (d : Rat))
        = (a : Rat) / (b : Rat) * (b : Rat) * (d : Rat) := by ac_rfl
      _ = (a : Rat) * (d : Rat) := by rw [Rat.div_mul_cancel hb0]
      _ = (c : Rat) * (b : Rat) := hcast
      _ = (c : Rat) / (d : Rat) * (d : Rat) * (b : Rat) := by rw [Rat.div_mul_cancel hd0]
      _ = (c : Rat) / (d : Rat) * ((b : Rat) * (d : Rat)) := by ac_rfl
  have hbd0 : (b : Rat) * (d : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (Rat.intCast_pos.mpr hb) (Rat.intCast_pos.mpr hd))
  have hcan := congrArg (· * ((b : Rat) * (d : Rat))⁻¹) hmul
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hbd0, Rat.mul_one,
    Rat.mul_assoc, Rat.mul_inv_cancel _ hbd0, Rat.mul_one] at hcan
public theorem rat_intCast_pos {a : Int} (h : 0 < a) : (0 : Rat) < (a : Rat) :=
  Rat.intCast_lt_intCast.mpr h
public theorem rs_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_of_lt_of_le ih h1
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
  have rneg : ∀ {x y : Rat}, x ≤ y → -y ≤ -x := fun {x y} h => by
    have h1 := (Rat.add_le_add_left (c := -x)).mpr h
    rw [Rat.add_comm (-x) x, Rat.add_neg_cancel] at h1
    have h2 := (Rat.add_le_add_right (c := -y)).mpr h1
    rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
  unfold Rat.abs
  split
  · next hnn =>
    constructor
    · intro hle
      have hnb : -b ≤ 0 := by have := rneg (Rat.le_trans hnn hle); rwa [Rat.neg_zero] at this
      exact ⟨Rat.le_trans hnb hnn, hle⟩
    · exact And.right
  · next hlt =>
    have hneg : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hlt)
    have hna : 0 ≤ -a := by have := rneg hneg; rwa [Rat.neg_zero] at this
    constructor
    · intro hle
      have h1 : -b ≤ a := by have := rneg hle; rwa [Rat.neg_neg] at this
      exact ⟨h1, Rat.le_trans hneg (Rat.le_trans hna hle)⟩
    · intro ⟨h1, _⟩
      have := rneg h1; rwa [Rat.neg_neg] at this
public theorem rs_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
public theorem rs_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv
  rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hp : (2 : Rat) ^ n ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have h2 : (2 : Rat) ≠ 0 := by decide
  have hp2 : (2 : Rat) ^ n * 2 ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (Rat.pow_pos (by decide)) (by decide))
  have hmul : ((2 : Rat) ^ n * 2) * ((2 : Rat) ^ n * 2)⁻¹ =
      ((2 : Rat) ^ n * 2) * (((2 : Rat) ^ n)⁻¹ * 2⁻¹) := by
    rw [Rat.mul_inv_cancel _ hp2]
    calc (1 : Rat) = ((2 : Rat) ^ n * ((2 : Rat) ^ n)⁻¹) * (2 * 2⁻¹) := by
            rw [Rat.mul_inv_cancel _ hp, Rat.mul_inv_cancel _ h2, Rat.mul_one]
      _ = ((2 : Rat) ^ n * 2) * (((2 : Rat) ^ n)⁻¹ * 2⁻¹) := by ac_rfl
  have hcan := congrArg (((2 : Rat) ^ n * 2)⁻¹ * ·) hmul
  rwa [← Rat.mul_assoc, Rat.mul_comm _ ((2 : Rat) ^ n * 2), Rat.mul_inv_cancel _ hp2,
    Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm _ ((2 : Rat) ^ n * 2), Rat.mul_inv_cancel _ hp2,
    Rat.one_mul] at hcan
public theorem sq_lt_sq_bounds_loc {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by
      have h1 := c_le_of_not_lt hle
      have h2 := CReal.neg_le_neg h1
      rwa [CReal.neg_neg] at h2
    have hsq : r * r ≤ (-x) * (-x) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    rw [c_neg_mul_neg] at hsq
    exact c_not_le_of_lt h hsq
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := c_le_of_not_lt hle
    have hsq : r * r ≤ x * x :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    exact c_not_le_of_lt h hsq
public theorem twoPowInv_zero_eq : twoPowInv 0 = 1 :=
  _root_.LeanQbe.T.Examples.BRep.Proofs.twoPowInv_zero_eq
public theorem bsp_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.mul_comm, at_div_mul_cancel hb]
public theorem unit_interp_cb {lo hi x : CReal} (h : lo < hi) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ 1 ∧ x = lo + t * (hi - lo) := by
  have hd : (0 : CReal) < hi - lo := c_sub_pos h
  constructor
  · rintro ⟨hlo, hhi⟩
    let t := (x - lo) / (hi - lo)
    have h0 : (0 : CReal) ≤ t := by
      dsimp only [t]; rw [cReal_le_div_iff hd, CReal.zero_mul]; exact CReal.sub_nonneg_iff.mpr hlo
    have h1 : t ≤ 1 := by
      dsimp only [t]; rw [cReal_div_le_iff hd, CReal.one_mul]
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact CReal.add_le_add_right (-lo) hhi
    have heq := at_div_mul_cancel (a := x - lo) hd.2.symm
    refine ⟨t, h0, h1, ?_⟩
    dsimp only [t]
    rw [heq, CReal.sub_eq_add_neg, CReal.add_comm x, ← CReal.add_assoc,
      CReal.add_neg_cancel, CReal.zero_add]
  · rintro ⟨t, h0, h1, rfl⟩
    have hmul0 : (0 : CReal) ≤ t * (hi - lo) := CReal.mul_nonneg h0 hd.1
    have hmul1 : t * (hi - lo) ≤ hi - lo := by
      have h := CReal.mul_le_mul_of_nonneg_right h1 hd.1
      rwa [CReal.one_mul] at h
    refine ⟨by have := CReal.add_le_add_left lo hmul0; rwa [CReal.add_zero] at this, ?_⟩
    have h2 := CReal.add_le_add_left lo hmul1
    have hhi : lo + (hi - lo) = hi := by
      rw [CReal.sub_eq_add_neg, CReal.add_comm hi, ← CReal.add_assoc,
        CReal.add_neg_cancel, CReal.zero_add]
    rwa [hhi] at h2
public theorem at_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact at_mul_lt_of_pos_left h hc
public theorem creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b :=
  cReal_mul_pos ha hb
public theorem creal_mul_eq_zero_right {a b : CReal} (hm : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  rw [CReal.mul_comm] at hm
  exact creal_mul_eq_zero_left hm ha
public theorem rat_le_two_pow_of_nonneg (r : Rat) (_hr : 0 ≤ r) :
    ∃ s : Nat, r ≤ (2 : Rat) ^ s := by
  refine ⟨r.num.natAbs + 1, Rat.le_trans (b := (r.num.natAbs : Rat)) ?_ ?_⟩
  · exact rat_le_natAbs_num r
  · have hlt := rs_nat_lt_two_pow (r.num.natAbs + 1)
    have hle : r.num.natAbs ≤ 2 ^ (r.num.natAbs + 1) :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt hlt)
    simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hle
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
    rw [← Nat.add_assoc, rs_twoPowInv_succ, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by ac_rfl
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
  have hxlt : (p.1 - q.1) * (p.1 - q.1) < r * r :=
    c_le_lt (by
      have h := CReal.add_le_add_left ((p.1 - q.1) * (p.1 - q.1)) (CReal.add_nonneg hy hz)
      rw [CReal.add_zero, ← CReal.add_assoc] at h; exact h) hq
  have hylt : (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r :=
    c_le_lt (by
      have h := CReal.add_le_add_left ((p.2.1 - q.2.1) * (p.2.1 - q.2.1)) (CReal.add_nonneg hx hz)
      rw [CReal.add_zero] at h
      have heq : (p.2.1 - q.2.1) * (p.2.1 - q.2.1) +
          ((p.1 - q.1) * (p.1 - q.1) + (p.2.2 - q.2.2) * (p.2.2 - q.2.2)) =
          (p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1) +
          (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by ac_rfl
      rwa [heq] at h) hq
  have hzlt : (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r :=
    c_le_lt (by
      have h := CReal.add_le_add_right ((p.2.2 - q.2.2) * (p.2.2 - q.2.2)) (CReal.add_nonneg hx hy)
      rwa [CReal.zero_add] at h) hq
  exact ⟨sq_lt_sq_bounds_loc hr hxlt, sq_lt_sq_bounds_loc hr hylt, sq_lt_sq_bounds_loc hr hzlt⟩
public theorem mp_sq_le_implies_abs_le {x r : CReal} (hr : (0 : CReal) ≤ r)
    (hsq : x * x ≤ r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt : r < -x := by
      have h1 := c_lt_of_not_le hnot
      have h2 := c_neg_lt_neg h1
      rwa [CReal.neg_neg] at h2
    have hnxPos : (0 : CReal) < -x := c_le_lt hr hlt
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := at_mul_lt_of_pos_right hlt hnxPos
    rw [c_neg_mul_neg] at h2
    exact c_not_le_of_lt (c_le_lt h1 h2) hsq
  · apply Classical.byContradiction; intro hnot
    have hlt : r < x := c_lt_of_not_le hnot
    have hxPos : (0 : CReal) < x := c_le_lt hr hlt
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := at_mul_lt_of_pos_right hlt hxPos
    exact c_not_le_of_lt (c_le_lt h1 h2) hsq
public theorem at_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p :=
  cReal_ball_self hr
public theorem cReal_abs_le_of_sq_lt {x r : CReal} (hr : (0 : CReal) < r)
    (hsq : x * x < r * r) : -r ≤ x ∧ x ≤ r :=
  mp_sq_le_implies_abs_le hr.1 hsq.1
public theorem creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b :=
  cReal_div_pos ha hb
public theorem creal_lt_of_mul_pos {a b : CReal} (ha : (0 : CReal) < a)
    (hab : (0 : CReal) < a * b) : (0 : CReal) < b := by
  have h1 := creal_mul_pos (at_inv_pos ha) hab
  have hcan : a⁻¹ * (a * b) = b := by
    rw [← CReal.mul_assoc, CReal.mul_comm a⁻¹ a, CReal.mul_inv_cancel ha.2.symm, CReal.one_mul]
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
      c_lt_le hN (cReal_ofRat_lt_iff.mpr hltPow).1
    have hm := at_mul_lt_of_pos_right hlt hε
    rwa [at_div_mul_cancel hε.2.symm] at hm
  have hm := at_mul_lt_of_pos_left h2 (at_inv_pos h2Pos)
  rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat _), CReal.mul_inv_cancel h2Pos.2.symm,
    CReal.one_mul, CReal.mul_one] at hm
  unfold twoPowInv; rwa [rs_ofRat_div, CReal.ofRat_one, CReal.div_eq_mul_inv, CReal.one_mul]
public theorem at_ball_sub_ball {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3, Ball q δ z → Ball p r z :=
  cReal_ball_sub_ball hr hq

end CRealBridgeKit

end LeanQbe.T.Examples.BRep.Proofs
