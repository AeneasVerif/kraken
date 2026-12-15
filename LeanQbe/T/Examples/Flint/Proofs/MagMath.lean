/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
import Init.Data.Rat.Lemmas

/-!
# Pure Arithmetic & Directed-Rounding Math for FLINT / Arb `mag` (`Flint/Proofs/MagMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical soundness lemmas supporting all `30`
FrameCalc WP proofs in `Flint/Proofs/Mag.lean`:
* Exact `dyadicVal` algebra (`dyadicVal_zero`, `dyadicVal_nonneg`, `dyadicVal_add`,
  `dyadicVal_mul`, `dyadicVal_shift`, `dyadicVal_mono_mant`, `dyadicVal_mono_exp`)
* `MagWord.Wf` & `MagWord.val` properties (`magVal_nonneg`, `magVal_zero_iff`, `magVal_none_iff`,
  `magCmpVal_eq` exact 3-way total order characterization)
* Upward & downward 30-bit normalization soundness (`magNormUp_sound`, `magNormDown_sound`)
* Exact directed-rounding soundness for `mag_mul_2exp_si`, `mag_add_raw`, `mag_sub_lower_raw`,
  `mag_mul_raw`, `mag_div_raw`, `mag_isqrt_ceil`, `mag_sqrt`, `mag_pow_ui_raw`, `mag_geom_series`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 0. Pure-Kernel Micro-Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem int_eq_neg_toNat {e : Int} (h : ¬ 0 ≤ e) : e = -((-e).toNat : Int) := by
  rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr (Int.not_le.mp h))), Int.neg_neg]
private theorem int_add_sub_cancel_left (k e : Int) : k + (e - k) = e := by
  rw [Int.add_comm, Int.sub_add_cancel]
private theorem int_sub_add_eq (a b c : Int) : a - b + c = a + c - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]
private theorem int_sub_sub_eq (a b c : Int) : a - b - c = a - (b + c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.neg_add]
private theorem int_eq_add_sub_toNat {e1 e2 : Int} (h : e1 ≤ e2) :
    e2 = e1 + ((e2 - e1).toNat : Int) := by
  rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr h), int_add_sub_cancel_left]
private theorem int_add_lt_of_le {a b ua ub u : Int}
    (ha : a ≤ ua) (hb : b ≤ ub) (hu : ua + ub < u) : a + b < u :=
  Int.lt_of_le_of_lt (Int.add_le_add ha hb) hu
private theorem int_ge_add_of_ge {a b la lb l : Int}
    (ha : la ≤ a) (hb : lb ≤ b) (hl : l ≤ la + lb) : l ≤ a + b :=
  Int.le_trans hl (Int.add_le_add ha hb)
private theorem int_sub_le_of_le {a b ua lb u : Int}
    (ha : a ≤ ua) (hb : lb ≤ b) (hu : ua - lb ≤ u) : a - b ≤ u :=
  Int.le_trans (Int.sub_le_sub ha hb) hu
private theorem int_sub_lt_of_le {a b ua lb u : Int}
    (ha : a ≤ ua) (hb : lb ≤ b) (hu : ua - lb < u) : a - b < u :=
  Int.lt_of_le_of_lt (Int.sub_le_sub ha hb) hu
private theorem int_ge_sub_of_ge {a b la ub l : Int}
    (ha : la ≤ a) (hb : b ≤ ub) (hl : l ≤ la - ub) : l ≤ a - b :=
  Int.le_trans hl (Int.sub_le_sub ha hb)
private theorem bmod64_eq {x : Int} (hlo : -(2 ^ 62 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (Int.le_trans (d_true rfl) hlo) hhi
private theorem rat_not_lt_of_lt {a b : Rat} (h : a < b) : ¬ b < a :=
  Rat.not_lt.mpr (Rat.le_of_lt h)
private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Decidable.byContradiction fun h => Rat.not_lt.mpr (Rat.le_trans h2 (Rat.not_lt.mp h)) h1
private theorem rat_add_le_add_left {a b c : Rat} (h : b ≤ c) : a + b ≤ a + c := by
  rw [Rat.add_comm a b, Rat.add_comm a c]; exact Rat.add_le_add_right.mpr h
private theorem rat_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
private theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem rat_pos_of_nonneg_ne {a : Rat} (h0 : 0 ≤ a) (hne : a ≠ 0) : 0 < a :=
  Rat.lt_of_le_of_ne h0 hne.symm
private theorem rat_eq_zero_of_le_zero {a : Rat} (h0 : 0 ≤ a) (hle : a ≤ 0) : a = 0 :=
  Rat.le_antisymm hle h0
private theorem nat_two_mul_lt_p64 {n : Nat} (h : n < 2 ^ 63) : 2 * n < 2 ^ 64 :=
  Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
private theorem bv64_toNat_eq_toInt_toNat {x : BitVec 64} (hlo : 0 ≤ x.toInt) :
    x.toNat = x.toInt.toNat := by
  have hcond := x.toInt_eq_toNat_cond
  by_cases h : 2 * x.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte] at hcond; rw [hcond]; rfl
  · simp only [h, ↓reduceIte] at hcond
    have hlt := Int.sub_lt_sub_right (Int.ofNat_lt.mpr x.isLt) ((2 ^ 64 : Nat) : Int)
    rw [Int.sub_self, ← hcond] at hlt; exact absurd hlo (Int.not_le.mpr hlt)
private theorem nat_div_ceil_ge {a b : Nat} (hb : 0 < b) :
    a ≤ (a / b + if a % b ≠ 0 then 1 else 0) * b := by
  have hdiv := Nat.div_add_mod a b; have hlt := Nat.mod_lt a hb
  by_cases hr : a % b = 0
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    rw [hr, Nat.add_zero] at hdiv; rw [Nat.mul_comm, hdiv]; exact Nat.le_refl _
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (a / b)]
    exact Nat.le_trans (Nat.le_of_eq hdiv.symm) (Nat.add_le_add_left (Nat.le_of_lt hlt) _)
private theorem ite_one_zero_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  by_cases h : p <;> simp only [h, ↓reduceIte]
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1
private theorem int_sub30_eq_add1_sub1 (e : Int) : e - 30 = (e + 1 - 30) - (1 : Nat) := by
  rw [Int.natCast_one, ← int_sub_add_eq, Int.add_sub_cancel]

/-! ## 1. `dyadicVal` Exact Algebra -/

public theorem dyadicVal_eq_mul_zpow (m e : Int) : dyadicVal m e = (m : Rat) * (2 : Rat) ^ e := by
  unfold dyadicVal
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]; have h1 : e = (e.toNat : Int) := (Int.toNat_of_nonneg he).symm
    conv => rhs; rw [h1, Rat.zpow_natCast]
  · simp only [he, ↓reduceIte]; have h1 : e = -((-e).toNat : Int) := int_eq_neg_toNat he
    conv => rhs; rw [h1, Rat.zpow_neg, Rat.zpow_natCast]
    rw [Rat.div_def]

public theorem dyadicVal_zero_mant (e : Int) : dyadicVal 0 e = 0 := by
  rw [dyadicVal_eq_mul_zpow, Rat.intCast_zero, Rat.zero_mul]
public theorem dyadicVal_zero_exp (m : Int) : dyadicVal m 0 = (m : Rat) := by
  rw [dyadicVal_eq_mul_zpow, Rat.zpow_zero, Rat.mul_one]
public theorem dyadicVal_one_zero : dyadicVal 1 0 = 1 := by rw [dyadicVal_zero_exp]; rfl
public theorem dyadicVal_nonneg {m : Int} (hm : 0 ≤ m) (e : Int) : 0 ≤ dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt (Rat.zpow_pos (d_true rfl)))
public theorem dyadicVal_pos {m : Int} (hm : 0 < m) (e : Int) : 0 < dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow]; exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.zpow_pos (d_true rfl))
public theorem dyadicVal_mul_zpow (m e d : Int) :
    dyadicVal m e * (2 : Rat) ^ d = dyadicVal m (e + d) := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.mul_assoc, ← Rat.zpow_add (d_true rfl)]

public theorem dyadicVal_mul (m1 e1 m2 e2 : Int) :
    dyadicVal m1 e1 * dyadicVal m2 e2 = dyadicVal (m1 * m2) (e1 + e2) := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.intCast_mul, Rat.zpow_add (d_true rfl), Rat.mul_assoc, ← Rat.mul_assoc ((2 : Rat) ^ e1),
    Rat.mul_comm ((2 : Rat) ^ e1) (m2 : Rat), Rat.mul_assoc (m2 : Rat), ← Rat.mul_assoc]

public theorem dyadicVal_shift_left (m : Nat) (k : Nat) (e : Int) :
    dyadicVal ((m * 2 ^ k : Nat) : Int) (e - (k : Int)) = dyadicVal (m : Int) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_natCast, Rat.natCast_mul,
    Rat.natCast_pow, Rat.intCast_natCast]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.mul_assoc, ← Rat.zpow_add (d_true rfl), int_add_sub_cancel_left]

public theorem dyadicVal_mono_mant {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (d_true rfl)))

public theorem dyadicVal_mono_exp {m : Int} (hm : 0 ≤ m) {e1 e2 : Int} (he : e1 ≤ e2) :
    dyadicVal m e1 ≤ dyadicVal m e2 := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  have hz : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
    rw [int_eq_add_sub_toNat he, Rat.zpow_add (d_true rfl), Rat.zpow_natCast]
    have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (e2 - e1).toNat := by
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := _))
    have := Rat.mul_le_mul_of_nonneg_left hge1
      (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (d_true rfl) (n := e1)))
    rwa [Rat.mul_one] at this
  exact Rat.mul_le_mul_of_nonneg_left hz (Rat.intCast_nonneg.mpr hm)

public theorem dyadicVal_add_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e + dyadicVal m2 e = dyadicVal (m1 + m2) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.intCast_add, Rat.add_mul]

public theorem dyadicVal_one_eq : dyadicVal (magLimbMin : Int) (1 - 30) = 1 := by
  have h1 : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := d_true rfl
  rw [h1, show (1 : Int) - 30 = 0 - (29 : Nat) from rfl, dyadicVal_shift_left 1 29 0]
  exact dyadicVal_one_zero

/-! ## 2. `MagWord` & `magLe` Algebraic Properties -/

public theorem magLe_refl (a : Option Rat) : magLe a a := by
  cases a with | none => trivial | some _ => exact Rat.le_refl
public theorem magLe_trans {a b c : Option Rat} (h1 : magLe a b) (h2 : magLe b c) : magLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [magLe] at h1 h2 ⊢; exact Rat.le_trans h1 h2
public theorem magLe_none (a : Option Rat) : magLe a none := by cases a <;> trivial

public theorem magVal_nonneg {man exp : BitVec 64} (_hwf : MagWord.Wf man exp) {q : Rat}
    (hv : MagWord.val man exp = some q) : 0 ≤ q := by
  unfold MagWord.val at hv
  by_cases h1 : man = magInfMan
  · simp only [h1, ↓reduceIte] at hv; cases hv
  · simp only [h1, ↓reduceIte] at hv
    by_cases h2 : man = 0#64
    · simp only [h2, ↓reduceIte] at hv; cases hv; exact Rat.le_refl
    · simp only [h2, ↓reduceIte] at hv; cases hv; exact dyadicVal_nonneg (Int.natCast_nonneg _) _

public theorem magVal_pos_of_norm {man exp : BitVec 64}
    (hlo : magLimbMin ≤ man.toNat) (_hhi : man.toNat < magLimbTop) :
    0 < dyadicVal (man.toNat : Int) (exp.toInt - 30) :=
  dyadicVal_pos (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (d_true (p := 0 < magLimbMin) rfl) hlo)) _

public theorem magWord_wf_zero : MagWord.Wf 0#64 0#64 := Or.inl ⟨rfl, rfl⟩
public theorem magWord_wf_inf : MagWord.Wf magInfMan 0#64 := Or.inr (Or.inl ⟨rfl, rfl⟩)
public theorem magWord_wf_one : MagWord.Wf (BitVec.ofNat 64 magLimbMin) 1#64 :=
  Or.inr (Or.inr ⟨d_true rfl, d_true rfl, d_true rfl, d_true rfl⟩)
public theorem magWord_val_zero : MagWord.val 0#64 0#64 = some 0 := d_true rfl
public theorem magWord_val_inf : MagWord.val magInfMan 0#64 = none := d_true rfl

public theorem magWord_val_one : MagWord.val (BitVec.ofNat 64 magLimbMin) 1#64 = some 1 := by
  unfold MagWord.val; have h1 : BitVec.ofNat 64 magLimbMin ≠ magInfMan := d_true rfl
  have h2 : BitVec.ofNat 64 magLimbMin ≠ 0#64 := d_true rfl
  have h3 : (BitVec.ofNat 64 magLimbMin).toNat = magLimbMin := d_true rfl
  have h4 : (1#64 : BitVec 64).toInt = 1 := d_true rfl
  simp only [h1, h2, ↓reduceIte, h3, h4, dyadicVal_one_eq]

private theorem mag_norm_ne_inf {man : BitVec 64} (hhi : man.toNat < magLimbTop) :
    man ≠ magInfMan := fun h =>
  Nat.not_lt.mpr (d_true (p := magLimbTop ≤ magInfMan.toNat) rfl) (h ▸ hhi)

private theorem mag_norm_ne_zero {man : BitVec 64} (hlo : magLimbMin ≤ man.toNat) :
    man ≠ 0#64 := fun h =>
  Nat.not_le.mpr (d_true (p := (0#64 : BitVec 64).toNat < magLimbMin) rfl) (h ▸ hlo)

public theorem magWord_val_is_zero_iff {man exp : BitVec 64} (hwf : MagWord.Wf man exp) :
    MagWord.val man exp = some 0 ↔ man = 0#64 := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · simp [magWord_val_zero]
  · simp [magWord_val_inf]; exact d_true rfl
  · have hni := mag_norm_ne_inf hhi; have hnz := mag_norm_ne_zero hlo
    unfold MagWord.val; simp only [hni, hnz, ↓reduceIte]
    exact ⟨fun h => absurd (Option.some.inj h) (Rat.ne_of_gt (magVal_pos_of_norm hlo hhi)),
      False.elim⟩

public theorem magWord_val_is_inf_iff {man exp : BitVec 64} (hwf : MagWord.Wf man exp) :
    MagWord.val man exp = none ↔ man = magInfMan := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · simp [magWord_val_zero]; exact d_true rfl
  · simp [magWord_val_inf]
  · unfold MagWord.val; simp [mag_norm_ne_inf hhi, mag_norm_ne_zero hlo]

/-- Strict order lemma for normalized `mag_t` pairs: larger exponent implies strictly larger value
because `man ∈ [2^29, 2^30)`. -/
public theorem magVal_lt_of_exp_lt {xm ym : Nat} {xe ye : Int}
    (hxm_hi : xm < magLimbTop) (hym_lo : magLimbMin ≤ ym) (hlt : xe < ye) :
    dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (ye - 30) := by
  have h1 : dyadicVal (xm : Int) (xe - 30) < dyadicVal (magLimbTop : Int) (xe - 30) := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
    exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hxm_hi))
      (Rat.zpow_pos (d_true rfl))
  have h2 : dyadicVal (magLimbTop : Int) (xe - 30) =
      dyadicVal (magLimbMin : Int) (xe + 1 - 30) := by
    have ht : (magLimbTop : Int) = ((magLimbMin * 2 ^ 1 : Nat) : Int) := d_true rfl
    rw [ht, int_sub30_eq_add1_sub1 xe]; exact dyadicVal_shift_left magLimbMin 1 (xe + 1 - 30)
  have h3 : dyadicVal (magLimbMin : Int) (xe + 1 - 30) ≤ dyadicVal (magLimbMin : Int) (ye - 30) :=
    dyadicVal_mono_exp (Int.natCast_nonneg _) (Int.sub_le_sub_right (Int.add_one_le_iff.mpr hlt) 30)
  have h4 : dyadicVal (magLimbMin : Int) (ye - 30) ≤ dyadicVal (ym : Int) (ye - 30) :=
    dyadicVal_mono_mant (Int.ofNat_le.mpr hym_lo) _
  exact rat_lt_of_lt_of_le h1 (h2 ▸ Rat.le_trans h3 h4)

/-! ## 3. Directed-Rounding Inequalities for Normalization & Operations -/

/-- Upward right-shift rounding bound: `x ≤ (x / 2^sh + (if x % 2^sh ≠ 0 then 1 else 0)) * 2^sh`. -/
public theorem nat_div_pow2_ceil_ge (x sh : Nat) :
    x ≤ (x / 2 ^ sh + if x % 2 ^ sh ≠ 0 then 1 else 0) * 2 ^ sh :=
  nat_div_ceil_ge (Nat.two_pow_pos sh)

/-- Downward right-shift rounding bound: `(x / 2^sh) * 2^sh ≤ x`. -/
public theorem nat_div_pow2_floor_le (x sh : Nat) :
    (x / 2 ^ sh) * 2 ^ sh ≤ x := by
  rw [Nat.mul_comm]; exact Nat.mul_div_le x (2 ^ sh)

/-- Ceiling division rounding bound: `a / b ≤ (a / b_nat + (if a % b ≠ 0 then 1 else 0))`. -/
public theorem rat_div_le_nat_div_ceil {a b : Nat} (hb : 0 < b) :
    (a : Rat) / (b : Rat) ≤ ((a / b + if a % b ≠ 0 then 1 else 0 : Nat) : Rat) := by
  have hbpos : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hrat : (a : Rat) ≤ ((a / b + if a % b ≠ 0 then 1 else 0 : Nat) : Rat) * (b : Rat) := by
    simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (nat_div_ceil_ge (a := a) hb)
  have hdiv := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hbpos))
  rw [← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hbpos), Rat.mul_one] at hdiv
  exact hdiv

private theorem mag_large_diff_term_le {ym : Nat} {xe ye : Int}
    (hym : ym < magLimbTop) (hdiff : 30 ≤ xe - ye) :
    dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal 1 (xe - 30) := by
  have ha := dyadicVal_mono_mant (Int.ofNat_le.mpr (Nat.le_of_lt hym)) (ye - 30)
  have hb : dyadicVal (magLimbTop : Int) (ye - 30) = dyadicVal 1 ye := by
    have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := d_true rfl
    rw [ht]; exact dyadicVal_shift_left 1 30 ye
  have hye : ye ≤ xe - 30 := by
    have h1 := Int.sub_le_sub_right (Int.add_le_add_right hdiff ye) 30
    rwa [Int.sub_add_cancel, Int.add_comm 30 ye, Int.add_sub_cancel] at h1
  exact Rat.le_trans ha (hb ▸ dyadicVal_mono_exp (d_true rfl) hye)

/-- Upward addition bound when `xe - ye ≥ 30`:
`xm * 2^(xe-30) + ym * 2^(ye-30) ≤ (xm + 1) * 2^(xe-30)`. -/
public theorem mag_add_large_diff_le {xm ym : Nat} {xe ye : Int}
    (hym : ym < magLimbTop) (hdiff : 30 ≤ xe - ye) :
    dyadicVal (xm : Int) (xe - 30) + dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal ((xm + 1 : Nat) : Int) (xe - 30) := by
  have h2 : dyadicVal (xm : Int) (xe - 30) + dyadicVal 1 (xe - 30) =
      dyadicVal ((xm + 1 : Nat) : Int) (xe - 30) := by rw [dyadicVal_add_same_exp]; simp
  exact h2 ▸ rat_add_le_add_left (mag_large_diff_term_le hym hdiff)

/-- Downward subtraction bound when `xe - ye ≥ 30`:
`(xm - 1) * 2^(xe-30) ≤ xm * 2^(xe-30) - ym * 2^(ye-30)`. -/
public theorem mag_sub_large_diff_ge {xm ym : Nat} {xe ye : Int}
    (hxm : 1 ≤ xm) (hym : ym < magLimbTop) (hdiff : 30 ≤ xe - ye) :
    dyadicVal ((xm - 1 : Nat) : Int) (xe - 30) ≤
      dyadicVal (xm : Int) (xe - 30) - dyadicVal (ym : Int) (ye - 30) := by
  have h2 : dyadicVal ((xm - 1 : Nat) : Int) (xe - 30) + dyadicVal 1 (xe - 30) =
      dyadicVal (xm : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp, ← Int.natCast_one, ← Int.natCast_add, Nat.sub_add_cancel hxm]
  exact rat_le_sub_of_add_le (h2 ▸ rat_add_le_add_left (mag_large_diff_term_le hym hdiff))

/-- Square-root upper bound from `u ≤ s^2` for shifted mantissa (`u = xm * 2^30` or `xm * 2^31`). -/
public theorem mag_sqrt_upper_of_sq {xm s : Nat} {xe k : Int} {odd : Bool}
    (hk : if odd then 2 * k + 1 = xe - 30 else 2 * k = xe - 30)
    (hsq : (if odd then xm * 2 ^ 31 else xm * 2 ^ 30) ≤ s * s) :
    dyadicVal (xm : Int) (xe - 30) ≤
      dyadicVal (s : Int) (k - 15) * dyadicVal (s : Int) (k - 15) := by
  rw [dyadicVal_mul]
  have hk2 : (k - 15) + (k - 15) = 2 * k - 30 := by
    rw [Int.two_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
      Int.add_left_comm (-15) k, ← Int.add_assoc k k]; rfl
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk hsq
    have hmul : dyadicVal (xm : Int) (xe - 30) =
        dyadicVal ((xm * 2 ^ 30 : Nat) : Int) (2 * k - 30) := by
      rw [hk]; exact (dyadicVal_shift_left xm 30 (xe - 30)).symm
    rw [hmul, hk2]
    exact dyadicVal_mono_mant (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hsq) _
  · simp only [↓reduceIte] at hk hsq
    have hmul : dyadicVal (xm : Int) (xe - 30) =
        dyadicVal ((xm * 2 ^ 31 : Nat) : Int) (2 * k - 30) := by
      have he : (2 * k - 30 : Int) = (xe - 30) - (31 : Nat) := by
        rw [← hk, show ((31 : Nat) : Int) = 31 from rfl, Int.sub_eq_add_neg,
          Int.sub_eq_add_neg, Int.add_assoc]; rfl
      rw [he]; exact (dyadicVal_shift_left xm 31 (xe - 30)).symm
    rw [hmul, hk2]
    exact dyadicVal_mono_mant (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hsq) _

/-- Monotonicity of `magMulOpt` for upper bounds (used in `mag_pow_ui_raw` loop invariant). -/
public theorem magMulOpt_mono {a1 a2 b1 b2 : Option Rat}
    (ha0 : ∀ q, a1 = some q → 0 ≤ q) (hb0 : ∀ q, b1 = some q → 0 ≤ q)
    (ha20 : ∀ q, a2 = some q → 0 ≤ q) (hb20 : ∀ q, b2 = some q → 0 ≤ q)
    (ha : magLe a1 a2) (hb : magLe b1 b2) :
    magLe (magMulOpt a1 b1) (magMulOpt a2 b2) := by
  cases a1 with
  | none =>
    cases a2 with
    | some _ => cases ha
    | none =>
      cases b1 with
      | none => cases b2 <;> simp [magMulOpt, magLe] at hb ⊢
      | some qb1 =>
        cases b2 with
        | none => by_cases h0 : qb1 = 0 <;> simp [magMulOpt, magLe, h0]
        | some qb2 =>
          by_cases h0 : qb1 = 0
          · by_cases h2 : qb2 = 0 <;> simp [magMulOpt, magLe, h0, h2]
          · have hgt := rat_lt_of_lt_of_le (rat_pos_of_nonneg_ne (hb0 qb1 rfl) h0) hb
            simp [magMulOpt, magLe, h0, Rat.ne_of_gt hgt]
  | some qa1 =>
    cases a2 with
    | none =>
      cases b1 with
      | none =>
        cases b2 with
        | none => by_cases h0 : qa1 = 0 <;> simp [magMulOpt, magLe, h0]
        | some _ => cases hb
      | some qb1 =>
        cases b2 with
        | none => simp [magMulOpt, magLe]
        | some qb2 =>
          by_cases h2 : qb2 = 0
          · simp [magMulOpt, magLe, rat_eq_zero_of_le_zero (hb0 qb1 rfl) (h2 ▸ hb), h2]
          · simp [magMulOpt, magLe, h2]
    | some qa2 =>
      cases b1 with
      | none =>
        cases b2 with
        | none =>
          by_cases h0 : qa1 = 0
          · by_cases h2 : qa2 = 0 <;> simp [magMulOpt, magLe, h0, h2]
          · have hgt := rat_lt_of_lt_of_le (rat_pos_of_nonneg_ne (ha0 qa1 rfl) h0) ha
            simp [magMulOpt, magLe, h0, Rat.ne_of_gt hgt]
        | some _ => cases hb
      | some qb1 =>
        cases b2 with
        | none =>
          by_cases h2 : qa2 = 0
          · simp [magMulOpt, magLe, rat_eq_zero_of_le_zero (ha0 qa1 rfl) (h2 ▸ ha), h2]
          · simp [magMulOpt, magLe, h2]
        | some qb2 =>
          simp only [magMulOpt, magLe] at ha hb ⊢
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha (hb0 qb1 rfl))
            (Rat.mul_le_mul_of_nonneg_left hb (ha20 qa2 rfl))

/-! ## 4. BitVec 64 & Directed-Rounding Bridge Lemmas -/

public theorem bv64_toInt_add_small {a : BitVec 64} {c : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt + c.toInt) (hhi : a.toInt + c.toInt < 2 ^ 63) :
    (a + c).toInt = a.toInt + c.toInt := by
  rw [BitVec.toInt_add, bmod64_eq hlo hhi]

public theorem bv64_toInt_sub_small {a : BitVec 64} {c : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt - c.toInt) (hhi : a.toInt - c.toInt < 2 ^ 63) :
    (a - c).toInt = a.toInt - c.toInt := by
  rw [BitVec.toInt_sub, bmod64_eq hlo hhi]

public theorem bv64_toInt_of_range {a b : BitVec 64}
    (ha : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (hb : -(2 ^ 61 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 61) :
    (a + b).toInt = a.toInt + b.toInt ∧ (a - b).toInt = a.toInt - b.toInt :=
  ⟨bv64_toInt_add_small (int_ge_add_of_ge ha.1 hb.1 (d_true rfl))
      (int_add_lt_of_le ha.2 hb.2 (d_true rfl)),
   bv64_toInt_sub_small (int_ge_sub_of_ge ha.1 hb.2 (d_true rfl))
      (int_sub_lt_of_le ha.2 hb.1 (d_true rfl))⟩

public theorem bv64_toInt_eq_toNat_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [nat_two_mul_lt_p64 hx, ↓reduceIte]

public theorem bv64_toInt_ofNat_small {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (d_true rfl))]
  have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by rw [htn]; exact hn
  rw [bv64_toInt_eq_toNat_of_lt hlt, htn]

public theorem bv64_neg_magExpBound_toInt :
    (0#64 - (0x0400000000000000#64 : BitVec 64)).toInt = -magExpBound := d_true rfl

public theorem bv64_magExpBound_toInt :
    (0x0400000000000000#64 : BitVec 64).toInt = magExpBound := d_true rfl

public theorem bv64_clz_bits_bounds {x : BitVec 64} (hx : x ≠ 0#64) :
    let bits := 64 - x.clz.toNat
    1 ≤ bits ∧ bits ≤ 64 ∧ 2 ^ (bits - 1) ≤ x.toNat ∧ x.toNat < 2 ^ bits ∧
    (64#64 - x.clz).toNat = bits := by
  have hxNe : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
  have hlogLe63 : Nat.log2 x.toNat ≤ 63 := Nat.le_of_lt_succ ((Nat.log2_lt hxNe).mpr x.isLt)
  have hne : x ≠ 0 := hx
  have hclz : x.clz.toNat = 63 - Nat.log2 x.toNat := by
    rw [BitVec.toNat_clz, ite_eq_right (fun h => absurd h hne), Nat.add_comm, ← Nat.sub_sub]
  have hclzLe63 : x.clz.toNat ≤ 63 := hclz ▸ Nat.sub_le 63 _
  have hbits_aux : ∀ k : Nat, k ≤ 63 → 64 - (63 - k) = k + 1 := fun k hk => by
    rw [show 64 = 63 + 1 from rfl, Nat.add_sub_assoc (Nat.sub_le 63 k), Nat.sub_sub_self hk,
      Nat.add_comm]
  have hbits : 64 - x.clz.toNat = Nat.log2 x.toNat + 1 := hclz ▸ hbits_aux _ hlogLe63
  have hsub : (64#64 - x.clz).toNat = 64 - x.clz.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_succ_of_le hclzLe63))]; rfl
  refine ⟨hbits ▸ Nat.succ_le_succ (Nat.zero_le _), Nat.sub_le 64 _, ?_, ?_, hsub⟩
  · rw [hbits, Nat.add_sub_cancel]; exact Nat.log2_self_le hxNe
  · rw [hbits]; exact Nat.lt_log2_self

public theorem bv64_and_mask_toNat {x : BitVec 64} {sh : BitVec 64}
    (hsh : sh.toNat < 64) :
    (x &&& ((1#64 <<< (sh.toNat % 64)) - 1#64)).toNat = x.toNat % 2 ^ sh.toNat := by
  rw [Nat.mod_eq_of_lt hsh]
  have h1 : (1#64 <<< sh.toNat : BitVec 64).toNat = 2 ^ sh.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (d_true rfl) hsh)]
  have hsub : ((1#64 <<< sh.toNat : BitVec 64) - 1#64).toNat = 2 ^ sh.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (h1 ▸ Nat.one_le_two_pow)), h1]; rfl
  rw [BitVec.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_shl_toNat_eq {x : BitVec 64} {k : Nat} (hfit : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]
public theorem bv64_shr_toNat_eq (x : BitVec 64) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem magLimbMin_underflow_eq :
    dyadicVal (magLimbMin : Int) (-magExpBound - 30) = dyadicVal 1 (-magExpBound - 1) := by
  have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := d_true rfl
  have he : (-magExpBound - 30 : Int) = (-magExpBound - 1) - (29 : Nat) := by
    rw [int_sub_sub_eq]; rfl
  rw [ht, he]; exact dyadicVal_shift_left 1 29 (-magExpBound - 1)

public theorem magNormUp_underflow_le {x bits : Nat} {esh e : Int}
    (hx : x < 2 ^ bits) (he : esh + (bits : Int) ≤ e) (hlo : e < -magExpBound) :
    dyadicVal (x : Int) esh ≤ dyadicVal (magLimbMin : Int) (-magExpBound - 30) := by
  have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr (Nat.le_of_lt hx)) esh
  have h2 : dyadicVal ((2 ^ bits : Nat) : Int) esh = dyadicVal 1 (esh + (bits : Int)) := by
    simpa [Nat.one_mul, Int.add_sub_cancel] using dyadicVal_shift_left 1 bits (esh + (bits : Int))
  have h3 := dyadicVal_mono_exp (m := 1) (d_true rfl) (Int.le_trans he (Int.le_sub_one_of_lt hlo))
  rw [magLimbMin_underflow_eq]; exact Rat.le_trans h1 (h2 ▸ h3)

public theorem magNormDown_overflow_le {x bits : Nat} {esh : Int}
    (hx : 2 ^ (bits - 1) ≤ x) (hbits : 1 ≤ bits) (hhi : magExpBound < esh + (bits : Int)) :
    dyadicVal ((magLimbTop - 1 : Nat) : Int) (magExpBound - 30) ≤ dyadicVal (x : Int) esh := by
  have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr (Nat.sub_le magLimbTop 1)) (magExpBound - 30)
  have h2 : dyadicVal (magLimbTop : Int) (magExpBound - 30) = dyadicVal 1 magExpBound := by
    have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := d_true rfl
    rw [ht]; exact dyadicVal_shift_left 1 30 magExpBound
  have hle : magExpBound ≤ esh + ((bits - 1 : Nat) : Int) := by
    have hsub : esh + ((bits - 1 : Nat) : Int) = esh + (bits : Int) - 1 := by
      rw [Int.ofNat_sub hbits, Int.natCast_one, Int.add_sub_assoc]
    rw [hsub]; exact Int.le_sub_one_of_lt hhi
  have h3 := dyadicVal_mono_exp (m := 1) (d_true rfl) hle
  have h4 : dyadicVal 1 (esh + ((bits - 1 : Nat) : Int)) =
      dyadicVal ((2 ^ (bits - 1) : Nat) : Int) esh := by
    simpa [Nat.one_mul, Int.add_sub_cancel] using
      (dyadicVal_shift_left 1 (bits - 1) (esh + ((bits - 1 : Nat) : Int))).symm
  have h5 := dyadicVal_mono_mant (Int.ofNat_le.mpr hx) esh
  exact Rat.le_trans h1 (Rat.le_trans (h2 ▸ h3) (h4 ▸ h5))

public theorem magSetUi2Exp_underflow_le {x : Nat} {e : Int}
    (hx : x < 2 ^ 64) (he : e < -magExpBound - 64) :
    dyadicVal (x : Int) e ≤ dyadicVal (magLimbMin : Int) (-magExpBound - 30) :=
  magNormUp_underflow_le (bits := 64) hx (Int.le_refl _)
    (by have h := Int.add_lt_add_right he 64; rwa [Int.sub_add_cancel] at h)

public theorem magMul2Exp_underflow_le {xm : Nat} {xe e : Int}
    (hxm : xm < magLimbTop) (he : xe + e < -magExpBound) :
    dyadicVal (xm : Int) (xe - 30) * dyadicVal 1 e ≤
      dyadicVal (magLimbMin : Int) (-magExpBound - 30) := by
  rw [dyadicVal_mul, Int.mul_one, int_sub_add_eq]
  have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr (Nat.le_of_lt hxm)) (xe + e - 30)
  have h2 : dyadicVal (magLimbTop : Int) (xe + e - 30) = dyadicVal 1 (xe + e) := by
    have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := d_true rfl
    rw [ht]; exact dyadicVal_shift_left 1 30 (xe + e)
  have h3 := dyadicVal_mono_exp (m := 1) (d_true rfl) (Int.le_sub_one_of_lt he)
  rw [magLimbMin_underflow_eq]; exact Rat.le_trans h1 (h2 ▸ h3)

private theorem mag_small_diff_yup_le {ym diff : Nat} {xe ye : Int}
    (hye : ye = xe - (diff : Int)) :
    dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal ((ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0 : Nat) : Int) (xe - 30) := by
  let yup := ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0
  have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr (nat_div_pow2_ceil_ge ym diff)) (ye - 30)
  have h2 : dyadicVal ((yup * 2 ^ diff : Nat) : Int) (ye - 30) =
      dyadicVal (yup : Int) (xe - 30) := by
    have he : ye - 30 = (xe - 30) - (diff : Int) := by
      rw [hye, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_right_comm]
    rw [he]; exact dyadicVal_shift_left yup diff (xe - 30)
  exact h2 ▸ h1

public theorem mag_add_small_diff_le {xm ym diff : Nat} {xe ye : Int}
    (hye : ye = xe - (diff : Int)) :
    dyadicVal (xm : Int) (xe - 30) + dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal ((xm + ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0 : Nat) : Int)
        (xe - 30) := by
  let yup := ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0
  have hsum : dyadicVal (xm : Int) (xe - 30) + dyadicVal (yup : Int) (xe - 30) =
      dyadicVal ((xm + yup : Nat) : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp, ← Int.natCast_add]
  rw [Nat.add_assoc, ← hsum]; exact rat_add_le_add_left (mag_small_diff_yup_le hye)

public theorem mag_sub_small_diff_ge {xm ym diff : Nat} {xe ye : Int}
    (hye : ye = xe - (diff : Int))
    (hge : ym / 2 ^ diff + (if ym % 2 ^ diff ≠ 0 then 1 else 0) ≤ xm) :
    dyadicVal ((xm - (ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0) : Nat) : Int)
        (xe - 30) ≤
      dyadicVal (xm : Int) (xe - 30) - dyadicVal (ym : Int) (ye - 30) := by
  let yup := ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0
  have hadd : dyadicVal ((xm - yup : Nat) : Int) (xe - 30) + dyadicVal (yup : Int) (xe - 30) =
      dyadicVal (xm : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp, ← Int.natCast_add, Nat.sub_add_cancel hge]
  exact rat_le_sub_of_add_le (hadd ▸ rat_add_le_add_left (mag_small_diff_yup_le hye))

public theorem mag_div_fin_le {xm ym : Nat} {xe ye : Int} (hym : 0 < ym) :
    dyadicVal (xm : Int) (xe - 30) / dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal (((xm * 2 ^ 31) / ym + if (xm * 2 ^ 31) % ym ≠ 0 then 1 else 0 : Nat) : Int)
        ((xe - ye) - 31) := by
  have hq := rat_div_le_nat_div_ceil (a := xm * 2 ^ 31) (b := ym) hym
  have hpos : (0 : Rat) < (2 : Rat) ^ ((xe - ye) - 31) := Rat.zpow_pos (d_true rfl)
  have hmul := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt hpos)
  have hlhs : dyadicVal (xm : Int) (xe - 30) / dyadicVal (ym : Int) (ye - 30) =
      ((xm * 2 ^ 31 : Nat) : Rat) / (ym : Rat) * (2 : Rat) ^ ((xe - ye) - 31) := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.natCast_mul, Rat.natCast_pow]
    have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2, ← Rat.zpow_natCast]
    have hexp : xe - 30 = (31 : Int) + ((xe - ye) - 31) + (ye - 30) := by
      rw [int_add_sub_cancel_left, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc, Int.add_left_comm (-ye) ye, ← Int.add_assoc ye (-ye), Int.add_right_neg,
        Int.zero_add]
    have hpow : (2 : Rat) ^ (xe - 30) =
        (2 : Rat) ^ (31 : Int) * (2 : Rat) ^ ((xe - ye) - 31) * (2 : Rat) ^ (ye - 30) := by
      rw [← Rat.zpow_add (d_true rfl), ← Rat.zpow_add (d_true rfl), hexp]
    have hyne : (2 : Rat) ^ (ye - 30) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (d_true rfl))
    rw [hpow, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; simp only [Rat.intCast_natCast]
    calc (xm : Rat) * ((2 : Rat) ^ (31 : Int) * (2 : Rat) ^ (xe - ye - 31) *
            (2 : Rat) ^ (ye - 30)) * (((2 : Rat) ^ (ye - 30))⁻¹ * (ym : Rat)⁻¹)
        = (xm : Rat) * ((2 : Rat) ^ (31 : Int) * (2 : Rat) ^ (xe - ye - 31)) *
            ((2 : Rat) ^ (ye - 30) * ((2 : Rat) ^ (ye - 30))⁻¹) * (ym : Rat)⁻¹ := by
          simp only [Rat.mul_assoc]
      _ = (xm : Rat) * (2 : Rat) ^ (31 : Int) * (2 : Rat) ^ (xe - ye - 31) * (ym : Rat)⁻¹ := by
          rw [Rat.mul_inv_cancel _ hyne, Rat.mul_one, ← Rat.mul_assoc]
      _ = (xm : Rat) * (2 : Rat) ^ (31 : Int) * (ym : Rat)⁻¹ * (2 : Rat) ^ (xe - ye - 31) := by
          rw [Rat.mul_assoc ((xm : Rat) * (2 : Rat) ^ (31 : Int)),
            Rat.mul_comm ((2 : Rat) ^ (xe - ye - 31)), ← Rat.mul_assoc]
  rw [hlhs, dyadicVal_eq_mul_zpow, Rat.intCast_natCast]; exact hmul

public theorem magAddOpt_mono_right {x y1 y2 : Option Rat} (hy : magLe y1 y2) :
    magLe (magAddOpt x y1) (magAddOpt x y2) := by
  cases x <;> cases y1 <;> cases y2 <;> simp [magAddOpt, magLe] at hy ⊢
  exact rat_add_le_add_left hy

public theorem magCmpVal_fin_eq {xm ym : Nat} {xe ye : Int}
    (hxm1 : magLimbMin ≤ xm) (hxm2 : xm < magLimbTop)
    (hym1 : magLimbMin ≤ ym) (hym2 : ym < magLimbTop) :
    magCmpVal (some (dyadicVal (xm : Int) (xe - 30))) (some (dyadicVal (ym : Int) (ye - 30))) =
      if xe < ye then -1 else if ye < xe then 1 else
      if xm < ym then -1 else if ym < xm then 1 else 0 := by
  unfold magCmpVal
  by_cases h1 : xe < ye
  · simp [h1, magVal_lt_of_exp_lt hxm2 hym1 h1]
  · by_cases h2 : ye < xe
    · have hgt := magVal_lt_of_exp_lt hym2 hxm1 h2; simp [h1, h2, hgt, rat_not_lt_of_lt hgt]
    · have heq : xe = ye := Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1); subst heq
      have hpos : (0 : Rat) < (2 : Rat) ^ (xe - 30) := Rat.zpow_pos (d_true rfl)
      by_cases h3 : xm < ym
      · have hlt : dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (xe - 30) := by
          rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
          exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr h3)) hpos
        simp [h1, h3, hlt]
      · by_cases h4 : ym < xm
        · have hgt : dyadicVal (ym : Int) (xe - 30) < dyadicVal (xm : Int) (xe - 30) := by
            rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]; exact Rat.mul_lt_mul_of_pos_right
              (Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr h4)) hpos
          simp [h1, h3, h4, hgt, rat_not_lt_of_lt hgt]
        · have hmeq : xm = ym := Nat.le_antisymm (Nat.not_lt.mp h4) (Nat.not_lt.mp h3)
          subst hmeq; simp [h1, h3, Rat.lt_irrefl]

public theorem magCmpVal_nonneg_iff (a b : Option Rat) : 0 ≤ magCmpVal a b ↔ magLe b a := by
  cases a <;> cases b <;> simp [magCmpVal, magLe]
  · rename_i qa qb
    by_cases h1 : qa < qb
    · simp only [h1, ↓reduceIte, Rat.not_le.mpr h1, iff_false]; exact d_true rfl
    · by_cases h2 : qb < qa <;> simp only [h1, h2, ↓reduceIte, Rat.not_lt.mp h1, iff_true] <;>
        exact d_true rfl

public theorem magCmpVal_nonpos_iff (a b : Option Rat) : magCmpVal a b ≤ 0 ↔ magLe a b := by
  cases a <;> cases b <;> simp [magCmpVal, magLe]
  · rename_i qa qb
    by_cases h1 : qa < qb
    · simp only [h1, ↓reduceIte, Rat.le_of_lt h1, iff_true]; exact d_true rfl
    · by_cases h2 : qb < qa
      · simp only [h1, h2, ↓reduceIte, Rat.not_le.mpr h2, iff_false]; exact d_true rfl
      · simp only [h1, h2, ↓reduceIte, Rat.not_lt.mp h2, iff_true]; exact d_true rfl

public theorem magMulOpt_one_left (a : Option Rat) : magMulOpt (some 1) a = a := by
  cases a <;> simp [magMulOpt]
public theorem magMulOpt_one_right (a : Option Rat) : magMulOpt a (some 1) = a := by
  cases a <;> simp [magMulOpt]

public theorem magMulOpt_assoc (a b c : Option Rat) :
    magMulOpt (magMulOpt a b) c = magMulOpt a (magMulOpt b c) := by
  cases a with
  | none =>
    cases b with
    | none =>
      cases c with
      | none => rfl
      | some qc => by_cases hqc : qc = 0 <;> simp [magMulOpt, hqc]
    | some qb =>
      by_cases hqb : qb = 0
      · subst hqb; cases c <;> simp [magMulOpt]
      · cases c with
        | none => simp [magMulOpt, hqb]
        | some qc =>
          by_cases hqc : qc = 0
          · subst hqc; simp [magMulOpt, hqb]
          · have hmul : qb * qc ≠ 0 := fun h => (Rat.mul_eq_zero.mp h).elim hqb hqc
            simp [magMulOpt, hqb, hqc, hmul]
  | some qa =>
    by_cases hqa : qa = 0
    · subst hqa; cases b with
      | none =>
        cases c with
        | none => rfl
        | some qc => by_cases hqc : qc = 0 <;> simp [magMulOpt, hqc]
      | some qb =>
        cases c with
        | none => by_cases hqb : qb = 0 <;> simp [magMulOpt, hqb]
        | some _ => simp [magMulOpt]
    · cases b with
      | none =>
        cases c with
        | none => simp [magMulOpt, hqa]
        | some qc => by_cases hqc : qc = 0 <;> simp [magMulOpt, hqa, hqc]
      | some qb =>
        by_cases hqb : qb = 0
        · subst hqb; cases c <;> simp [magMulOpt]
        · cases c with
          | none =>
            have hmul : qa * qb ≠ 0 := fun h => (Rat.mul_eq_zero.mp h).elim hqa hqb
            simp [magMulOpt, hqa, hqb, hmul]
          | some _ => simp [magMulOpt, Rat.mul_assoc]

public theorem magPowOpt_nonneg {a : Option Rat} (ha : ∀ q, a = some q → 0 ≤ q) (e : Nat) :
    ∀ q, magPowOpt a e = some q → 0 ≤ q := by
  unfold magPowOpt
  by_cases he : e = 0
  · simp only [he, ↓reduceIte]; intro q hq; cases hq; exact d_true rfl
  · simp only [he, ↓reduceIte]
    cases a with
    | none => intro q hq; cases hq
    | some qa => intro q hq; cases hq; exact Rat.pow_nonneg (ha qa rfl)

public theorem magMulOpt_nonneg {a b : Option Rat}
    (ha : ∀ q, a = some q → 0 ≤ q) (hb : ∀ q, b = some q → 0 ≤ q) :
    ∀ q, magMulOpt a b = some q → 0 ≤ q := by
  cases a with
  | none =>
    cases b with
    | none => intro q hq; cases hq
    | some qb =>
      by_cases h0 : qb = 0
      · subst h0; intro q hq; simp [magMulOpt] at hq; subst hq; exact d_true rfl
      · intro q hq; simp [magMulOpt, h0] at hq
  | some qa =>
    cases b with
    | none =>
      by_cases h0 : qa = 0
      · subst h0; intro q hq; simp [magMulOpt] at hq; subst hq; exact d_true rfl
      · intro q hq; simp [magMulOpt, h0] at hq
    | some qb =>
      intro q hq; simp [magMulOpt] at hq; subst hq; exact Rat.mul_nonneg (ha qa rfl) (hb qb rfl)

public theorem magPowOpt_mono {a b : Option Rat} (e : Nat)
    (ha : ∀ q, a = some q → 0 ≤ q) (hb : ∀ q, b = some q → 0 ≤ q) (hle : magLe a b) :
    magLe (magPowOpt a e) (magPowOpt b e) := by
  unfold magPowOpt
  by_cases he : e = 0
  · simp only [he, ↓reduceIte]; exact magLe_refl _
  · simp only [he, ↓reduceIte]
    cases a with
    | none => cases b with | none => trivial | some _ => cases hle
    | some qa => cases b with
      | none => trivial
      | some qb =>
        simp only [magLe] at hle ⊢; have hqa := ha qa rfl; clear ha hb he
        induction e with
        | zero => simp [Rat.pow_zero]
        | succ k ih =>
          rw [Rat.pow_succ, Rat.pow_succ]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hqa)
            (Rat.mul_le_mul_of_nonneg_left hle (Rat.pow_nonneg (Rat.le_trans hqa hle)))

public theorem magPowOpt_step (x : Option Rat) {e : Nat} (he : 0 < e) :
    magPowOpt x e =
      magMulOpt (if e % 2 = 1 then x else some 1) (magPowOpt (magMulOpt x x) (e / 2)) := by
  have hene : e ≠ 0 := Nat.ne_of_gt he; have hdm := Nat.div_add_mod e 2
  have hmod0 : e % 2 ≠ 1 → e % 2 = 0 := fun h => (Nat.mod_two_eq_zero_or_one e).resolve_right h
  have hhalf_ne : e % 2 ≠ 1 → e / 2 ≠ 0 := fun h h0 => by
    rw [h0, hmod0 h] at hdm; exact hene hdm.symm
  cases x with
  | none =>
    unfold magPowOpt
    by_cases hodd : e % 2 = 1
    · by_cases hhalf : e / 2 = 0 <;> simp [hene, hodd, hhalf, magMulOpt]
    · simp [hene, hodd, hhalf_ne hodd, magMulOpt]
  | some q =>
    have hpow_add : ∀ m n : Nat, q ^ (m + n) = q ^ m * q ^ n := fun m n => by
      induction n with
      | zero => simp
      | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]
    have hpow_mul2 : ∀ k : Nat, (q * q) ^ k = q ^ (2 * k) := fun k => by
      induction k with
      | zero => simp
      | succ j ih => rw [Rat.pow_succ, ih, Nat.mul_succ, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
    unfold magPowOpt
    by_cases hodd : e % 2 = 1
    · by_cases hhalf : e / 2 = 0
      · have he1 : e = 1 := (by rw [hhalf, hodd] at hdm; exact hdm.symm)
        subst he1; simp [magMulOpt]
      · simp only [hene, ↓reduceIte, hodd, hhalf, magMulOpt]; congr 1; rw [hpow_mul2]
        have h1 : q * q ^ (2 * (e / 2)) = q ^ 1 * q ^ (2 * (e / 2)) := by rw [Rat.pow_one]
        rw [h1, ← hpow_add, Nat.add_comm 1, ← hodd, hdm]
    · simp only [hene, ↓reduceIte, hodd, hhalf_ne hodd, magMulOpt, Rat.one_mul]; congr 1
      rw [hpow_mul2, ← Nat.add_zero (2 * (e / 2)), ← hmod0 hodd, hdm]

public theorem mag_lt_one_iff_exp_le_zero {xm : Nat} {xe : Int}
    (hlo : magLimbMin ≤ xm) (hhi : xm < magLimbTop) :
    dyadicVal (xm : Int) (xe - 30) < 1 ↔ xe ≤ 0 := by
  rw [dyadicVal_one_eq.symm]; constructor
  · intro hlt
    by_cases h : xe ≤ 0
    · exact h
    · have ha := dyadicVal_mono_exp (m := (magLimbMin : Int)) (Int.natCast_nonneg _)
        (Int.sub_le_sub_right (Int.add_one_le_iff.mpr (Int.not_le.mp h)) 30)
      have hb := dyadicVal_mono_mant (Int.ofNat_le.mpr hlo) (xe - 30)
      exact absurd hlt (Rat.not_lt.mpr (Rat.le_trans ha hb))
  · intro hle; exact magVal_lt_of_exp_lt hhi (Nat.le_refl _) (Int.lt_of_le_of_lt hle (d_true rfl))

public theorem magGeom_of_bounds {x d : Rat} {n : Nat} {num : Option Rat}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hd0 : 0 < d) (hdle : d ≤ 1 - x)
    (hnum : magLe (some (x ^ n)) num) :
    magLe (some (x ^ n / (1 - x))) (magDivOpt num (some d)) := by
  cases num with
  | none => simp [magDivOpt, magLe]
  | some qn =>
    have hdne : d ≠ 0 := Rat.ne_of_gt hd0; simp only [magDivOpt, hdne, ↓reduceIte, magLe] at hnum ⊢
    have h1mx : 0 < 1 - x := rat_sub_pos_of_lt hx1
    have h1 : x ^ n / (1 - x) ≤ qn / (1 - x) := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hnum (Rat.le_of_lt (Rat.inv_pos.mpr h1mx))
    have h2 : qn / (1 - x) ≤ qn / d := by
      have hqn0 : 0 ≤ qn := Rat.le_trans (Rat.pow_nonneg hx0) hnum; rw [Rat.div_def, Rat.div_def]
      have hinv : (1 - x)⁻¹ ≤ d⁻¹ := by
        have hstep := Rat.mul_le_mul_of_nonneg_left hdle (Rat.le_of_lt (Rat.inv_pos.mpr hd0))
        rw [Rat.inv_mul_cancel d hdne] at hstep
        have hstep2 := Rat.mul_le_mul_of_nonneg_right hstep (Rat.le_of_lt (Rat.inv_pos.mpr h1mx))
        rwa [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel (1 - x) (Rat.ne_of_gt h1mx),
          Rat.mul_one] at hstep2
      exact Rat.mul_le_mul_of_nonneg_left hinv hqn0
    exact Rat.le_trans h1 h2

private theorem bv64_toInt_emod2_eq (a : BitVec 64) :
    a.toInt % 2 = ((a.toNat % 2 : Nat) : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * a.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]
    have h264 : ((2 ^ 64 : Nat) : Int) = ((2 ^ 63 : Nat) : Int) * 2 := d_true rfl
    rw [Int.sub_eq_add_neg, h264, ← Int.neg_mul, Int.add_mul_emod_self_right]; rfl

private theorem bv64_and1_toNat (a : BitVec 64) : (a &&& 1#64).toNat = a.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem int_tdiv2_eq_ediv2_of_even {z : Int} (heven : z % 2 = 0) : z.tdiv 2 = z / 2 := by
  have h2 : z = 2 * (z / 2) := by
    have h := Int.mul_ediv_add_emod z 2; rw [heven, Int.add_zero] at h; exact h.symm
  cases hk : z / 2 with
  | ofNat m =>
    have hz : z = ((2 * m : Nat) : Int) := by rw [h2, hk, Int.natCast_mul]; rfl
    rw [hz]; change Int.ofNat (2 * m / 2) = Int.ofNat m; rw [Nat.mul_div_right _ (d_true rfl)]
  | negSucc m =>
    have hz : z = Int.negSucc (2 * m + 1) := by
      rw [h2, hk, Int.negSucc_eq, Int.negSucc_eq, Int.mul_neg, Int.natCast_add, Int.natCast_mul,
        Int.mul_add]; rfl
    rw [hz]; change -(((2 * m + 1 + 1) / 2 : Nat) : Int) = Int.negSucc m
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by rw [Nat.mul_succ], Nat.mul_div_right _ (d_true rfl)]
    rw [hdiv]; rfl

public theorem bv64_sdiv2_even {a : BitVec 64}
    (hb : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (heven : a &&& 1#64 = 0#64) :
    2 * (a.sdiv 2#64).toInt = a.toInt := by
  have hmod2 : a.toInt % 2 = 0 := by
    have h1 := congrArg BitVec.toNat heven
    rw [bv64_and1_toNat] at h1; rw [bv64_toInt_emod2_eq, h1]; rfl
  have h2 : (2#64 : BitVec 64).toInt = 2 := d_true rfl
  have h2dm : 2 * (a.toInt / 2) = a.toInt := by
    have h := Int.mul_ediv_add_emod a.toInt 2; rwa [hmod2, Int.add_zero] at h
  have hlo : -(2 ^ 62 : Int) ≤ a.toInt / 2 :=
    Int.le_trans (d_true rfl) (Int.ediv_le_ediv (d_true rfl) hb.1)
  have hhi : a.toInt / 2 < 2 ^ 63 :=
    Int.lt_of_le_of_lt (Int.ediv_le_ediv (d_true rfl) hb.2) (d_true rfl)
  rw [BitVec.toInt_sdiv, h2, int_tdiv2_eq_ediv2_of_even hmod2, bmod64_eq hlo hhi, h2dm]

public theorem bv64_sdiv2_odd {a : BitVec 64}
    (hb : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (hodd : a &&& 1#64 ≠ 0#64) :
    2 * ((a - 1#64).sdiv 2#64).toInt + 1 = a.toInt := by
  have hne : a.toNat % 2 ≠ 0 := fun hz =>
    hodd (BitVec.eq_of_toNat_eq (by rw [bv64_and1_toNat, hz]; rfl))
  have hpos : 1 ≤ a.toNat := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0])
  have hsubN : (a - 1#64).toNat = a.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#64) (y := a)).mpr hpos)]; rfl
  have heven : (a - 1#64) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [bv64_and1_toNat, hsubN]
    have hm1 : a.toNat % 2 = 1 := (Nat.mod_two_eq_zero_or_one a.toNat).resolve_left hne
    have hdm := Nat.div_add_mod a.toNat 2; rw [hm1] at hdm
    have hsub : a.toNat - 1 = 2 * (a.toNat / 2) := Nat.sub_eq_of_eq_add hdm.symm
    rw [hsub, Nat.mul_mod_right]; rfl
  have ha1 : (a - 1#64).toInt = a.toInt - 1 :=
    bv64_toInt_sub_small
      (int_ge_sub_of_ge hb.1 (Int.le_refl _) (d_true rfl))
      (int_sub_lt_of_le hb.2 (Int.le_refl _) (d_true rfl))
  have hb2 : -(2 ^ 61 : Int) ≤ (a - 1#64).toInt ∧ (a - 1#64).toInt ≤ 2 ^ 61 := by
    rw [ha1]
    have hneMin : a.toInt ≠ -(2 ^ 61 : Int) := fun heq => by
      have hm := bv64_toInt_emod2_eq a; rw [heq] at hm
      exact hne (Int.ofNat.inj (hm.symm.trans (d_true rfl)))
    have hgt : -(2 ^ 61 : Int) < a.toInt :=
      Decidable.byContradiction fun h => hneMin (Int.le_antisymm (Int.not_lt.mp h) hb.1)
    exact ⟨Int.le_sub_one_of_lt hgt,
      Int.le_trans (Int.sub_le_self _ (d_true rfl)) hb.2⟩
  rw [bv64_sdiv2_even hb2 heven, ha1, Int.sub_add_cancel]

/-! ## 5. Pre-Proved Constant & Step Lemmas (Pure Kernel, Zero Tactic Bloat) -/

public theorem bv64_sext32_0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := d_true rfl
public theorem bv64_sext32_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := d_true rfl
public theorem bv64_sext32_2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := d_true rfl
public theorem bv64_sext32_15 : BitVec.signExtend 64 (15 : BitVec 32) = 15#64 := d_true rfl
public theorem bv64_sext32_30 : BitVec.signExtend 64 (30 : BitVec 32) = 30#64 := d_true rfl
public theorem bv64_sext32_31 : BitVec.signExtend 64 (31 : BitVec 32) = 31#64 := d_true rfl
public theorem bv64_sext32_60 : BitVec.signExtend 64 (60 : BitVec 32) = 60#64 := d_true rfl
public theorem bv64_sext32_64 : BitVec.signExtend 64 (64 : BitVec 32) = 64#64 := d_true rfl

public theorem bv64_sext32_0_toInt : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := d_true rfl
public theorem bv64_sext32_1_toInt : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := d_true rfl
public theorem bv64_sext32_15_toInt :
    (BitVec.signExtend 64 (15 : BitVec 32)).toInt = 15 := d_true rfl
public theorem bv64_sext32_30_toInt :
    (BitVec.signExtend 64 (30 : BitVec 32)).toInt = 30 := d_true rfl
public theorem bv64_sext32_31_toInt :
    (BitVec.signExtend 64 (31 : BitVec 32)).toInt = 31 := d_true rfl
public theorem bv64_sext32_60_toInt :
    (BitVec.signExtend 64 (60 : BitVec 32)).toInt = 60 := d_true rfl
public theorem bv64_val_bound_toInt : (288230376151711744 : BitVec 64).toInt = magExpBound :=
  d_true rfl
public theorem bv64_val_neg_bound_toInt :
    ((0 : BitVec 64) - 288230376151711744).toInt = -magExpBound := d_true rfl
public theorem bv64_val_neg_bound64_toInt :
    ((0 : BitVec 64) - 288230376151711744 - BitVec.signExtend 64 (64 : BitVec 32)).toInt =
      -magExpBound - 64 := d_true rfl

public theorem magLimbMin_wf_underflow :
    MagWord.Wf (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744) :=
  Or.inr (Or.inr ⟨d_true rfl, d_true rfl,
    Int.le_of_eq bv64_val_neg_bound_toInt.symm,
    bv64_val_neg_bound_toInt ▸ d_true rfl⟩)

public theorem magLimbMin_val_underflow :
    MagWord.val (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744) =
      some (dyadicVal (magLimbMin : Int) (-magExpBound - 30)) := by
  unfold MagWord.val; have hni : (536870912 : BitVec 64) ≠ magInfMan := d_true rfl
  have hnz : (536870912 : BitVec 64) ≠ 0#64 := d_true rfl
  have hmn : (536870912 : BitVec 64).toNat = magLimbMin := d_true rfl
  simp only [hni, hnz, ↓reduceIte, hmn, bv64_val_neg_bound_toInt]

public theorem magLimbMax_wf_overflow :
    MagWord.Wf (1073741823 : BitVec 64) (288230376151711744 : BitVec 64) :=
  Or.inr (Or.inr ⟨d_true rfl, d_true rfl,
    bv64_val_bound_toInt ▸ d_true rfl,
    Int.le_of_eq bv64_val_bound_toInt⟩)

public theorem magLimbMax_val_overflow :
    MagWord.val (1073741823 : BitVec 64) (288230376151711744 : BitVec 64) =
      some (dyadicVal ((magLimbTop - 1 : Nat) : Int) (magExpBound - 30)) := by
  unfold MagWord.val; have hni : (1073741823 : BitVec 64) ≠ magInfMan := d_true rfl
  have hnz : (1073741823 : BitVec 64) ≠ 0#64 := d_true rfl
  have hmn : (1073741823 : BitVec 64).toNat = magLimbTop - 1 := d_true rfl
  simp only [hni, hnz, ↓reduceIte, hmn, bv64_val_bound_toInt]

public theorem magWord_wf_val_of_norm {man exp : BitVec 64}
    (hlo : magLimbMin ≤ man.toNat) (hhi : man.toNat < magLimbTop)
    (helo : -magExpBound ≤ exp.toInt) (hehi : exp.toInt ≤ magExpBound) :
    MagWord.Wf man exp ∧
    MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) :=
  ⟨Or.inr (Or.inr ⟨hlo, hhi, helo, hehi⟩),
   by unfold MagWord.val; simp only [mag_norm_ne_inf hhi, mag_norm_ne_zero hlo, ↓reduceIte]⟩

public theorem bv64_bound_sub_toInt {xe : BitVec 64}
    (hlo : -magExpBound ≤ xe.toInt) (hhi : xe.toInt ≤ magExpBound) :
    ((288230376151711744 : BitVec 64) - xe).toInt = magExpBound - xe.toInt := by
  rw [bv64_toInt_sub_small
    (int_ge_sub_of_ge (Int.le_of_eq bv64_val_bound_toInt.symm) hhi (d_true rfl))
    (int_sub_lt_of_le (Int.le_of_eq bv64_val_bound_toInt) hlo (d_true rfl)),
    bv64_val_bound_toInt]

public theorem bv64_neg_bound_sub_toInt {xe : BitVec 64}
    (hlo : -magExpBound ≤ xe.toInt) (hhi : xe.toInt ≤ magExpBound) :
    (((0 : BitVec 64) - 288230376151711744) - xe).toInt = -magExpBound - xe.toInt := by
  rw [bv64_toInt_sub_small
    (int_ge_sub_of_ge (Int.le_of_eq bv64_val_neg_bound_toInt.symm) hhi (d_true rfl))
    (int_sub_lt_of_le (Int.le_of_eq bv64_val_neg_bound_toInt) hlo (d_true rfl)),
    bv64_val_neg_bound_toInt]

public theorem magMul2Exp_in_range {xm xe e : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop)
    (hlo : -magExpBound ≤ xe.toInt + e.toInt) (hhi : xe.toInt + e.toInt ≤ magExpBound)
    (hvx : MagWord.val xm xe = some (dyadicVal (xm.toNat : Int) (xe.toInt - 30))) :
    MagWord.Wf xm (xe + e) ∧
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) (MagWord.val xm (xe + e)) := by
  have hadd : (xe + e).toInt = xe.toInt + e.toInt :=
    bv64_toInt_add_small (Int.le_trans (d_true rfl) hlo) (Int.lt_of_le_of_lt hhi (d_true rfl))
  obtain ⟨hwf', hval'⟩ := magWord_wf_val_of_norm (exp := xe + e) hxl hxh (hadd ▸ hlo) (hadd ▸ hhi)
  have hvne : dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≠ 0 :=
    Rat.ne_of_gt (magVal_pos_of_norm (exp := xe) hxl hxh)
  refine ⟨hwf', ?_⟩
  rw [hvx, hval', hadd]; simp only [magMul2ExpOpt, hvne, ↓reduceIte, magLe]
  rw [dyadicVal_mul, Int.mul_one, int_sub_add_eq]; exact Rat.le_refl

public theorem magMul2Exp_zero_exp {xm xe e : BitVec 64}
    (hhe : e.toInt = 0) :
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) (MagWord.val xm xe) := by
  rw [hhe]
  cases MagWord.val xm xe with
  | none => trivial
  | some q =>
    simp only [magMul2ExpOpt]
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte]; exact magLe_refl _
    · simp only [hq, ↓reduceIte, dyadicVal_one_zero, Rat.mul_one]; exact magLe_refl _

public theorem magMul2Exp_underflow_word {xm xe e : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop)
    (he : xe.toInt + e.toInt < -magExpBound)
    (hvx : MagWord.val xm xe = some (dyadicVal (xm.toNat : Int) (xe.toInt - 30))) :
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt)
      (MagWord.val (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744)) := by
  have hvne : dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≠ 0 :=
    Rat.ne_of_gt (magVal_pos_of_norm (exp := xe) hxl hxh)
  rw [hvx, magLimbMin_val_underflow]; simp only [magMul2ExpOpt, hvne, ↓reduceIte, magLe]
  exact magMul2Exp_underflow_le hxh he

public theorem bv64_exp_diff_toNat {aex aey : BitVec 64}
    (h1 : -magExpBound ≤ aex.toInt) (h2 : aex.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ aey.toInt) (h4 : aey.toInt ≤ magExpBound)
    (hge : aey.toInt ≤ aex.toInt) :
    (aex - aey).toNat = (aex.toInt - aey.toInt).toNat ∧
    (aex - aey).toInt = aex.toInt - aey.toInt := by
  have hi : (aex - aey).toInt = aex.toInt - aey.toInt :=
    bv64_toInt_sub_small (int_ge_sub_of_ge h1 h4 (d_true rfl)) (int_sub_lt_of_le h2 h3 (d_true rfl))
  exact ⟨by rw [bv64_toNat_eq_toInt_toNat (hi ▸ Int.sub_nonneg.mpr hge), hi], hi⟩

private theorem bv64_exp_sub_const_bounds {x c : BitVec 64} {k : Int}
    (hx1 : -(2 ^ 59 : Int) ≤ x.toInt) (hx2 : x.toInt ≤ 2 ^ 59)
    (hc : c.toInt = k) (hk1 : -64 ≤ k) (hk2 : k ≤ 64) :
    (x - c).toInt = x.toInt - k ∧ -(2 ^ 60 : Int) ≤ (x - c).toInt ∧ (x - c).toInt ≤ 2 ^ 60 := by
  have hs : (x - c).toInt = x.toInt - k := by
    rw [bv64_toInt_sub_small
      (int_ge_sub_of_ge hx1 (hc ▸ hk2) (d_true rfl))
      (int_sub_lt_of_le hx2 (hc ▸ hk1) (d_true rfl)), hc]
  exact ⟨hs, hs ▸ int_ge_sub_of_ge hx1 hk2 (d_true rfl), hs ▸ int_sub_le_of_le hx2 hk1 (d_true rfl)⟩

public theorem bv64_exp_sub30_bounds {aex : BitVec 64}
    (h1 : -magExpBound ≤ aex.toInt) (h2 : aex.toInt ≤ magExpBound) :
    (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt = aex.toInt - 30 ∧
    -(2 ^ 60 : Int) ≤ (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt ∧
    (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt ≤ 2 ^ 60 :=
  bv64_exp_sub_const_bounds (Int.le_trans (d_true rfl) h1) (Int.le_trans h2 (d_true rfl))
    bv64_sext32_30_toInt (d_true rfl) (d_true rfl)

public theorem bv64_exp_add_sub60_bounds {xe ye : BitVec 64}
    (h1 : -magExpBound ≤ xe.toInt) (h2 : xe.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ ye.toInt) (h4 : ye.toInt ≤ magExpBound) :
    (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt = xe.toInt + ye.toInt - 60 ∧
    -(2 ^ 60 : Int) ≤ (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt ∧
    (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have ha : (xe + ye).toInt = xe.toInt + ye.toInt :=
    bv64_toInt_add_small (int_ge_add_of_ge h1 h3 (d_true rfl)) (int_add_lt_of_le h2 h4 (d_true rfl))
  simpa only [ha] using bv64_exp_sub_const_bounds (x := xe + ye)
    (ha ▸ int_ge_add_of_ge h1 h3 (d_true rfl))
    (ha ▸ Int.le_trans (Int.add_le_add h2 h4) (d_true rfl))
    bv64_sext32_60_toInt (d_true rfl) (d_true rfl)

public theorem bv64_exp_sub_sub31_bounds {xe ye : BitVec 64}
    (h1 : -magExpBound ≤ xe.toInt) (h2 : xe.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ ye.toInt) (h4 : ye.toInt ≤ magExpBound) :
    (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt = xe.toInt - ye.toInt - 31 ∧
    -(2 ^ 60 : Int) ≤ (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt ∧
    (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have ha : (xe - ye).toInt = xe.toInt - ye.toInt :=
    bv64_toInt_sub_small (int_ge_sub_of_ge h1 h4 (d_true rfl)) (int_sub_lt_of_le h2 h3 (d_true rfl))
  simpa only [ha] using bv64_exp_sub_const_bounds (x := xe - ye)
    (ha ▸ int_ge_sub_of_ge h1 h4 (d_true rfl)) (ha ▸ int_sub_le_of_le h2 h3 (d_true rfl))
    bv64_sext32_31_toInt (d_true rfl) (d_true rfl)

public theorem bv64_exp_sub15_bounds {kv : BitVec 64}
    (h1 : -(2 ^ 59 : Int) ≤ kv.toInt) (h2 : kv.toInt ≤ 2 ^ 59) :
    (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt = kv.toInt - 15 ∧
    -(2 ^ 60 : Int) ≤ (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt ∧
    (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt ≤ 2 ^ 60 :=
  bv64_exp_sub_const_bounds h1 h2 bv64_sext32_15_toInt (d_true rfl) (d_true rfl)

public theorem mag_isqrt_init_pos {u : BitVec 64}
    (huLo : 2 ^ 59 ≤ u.toNat) (huHi : u.toNat < 2 ^ 61) :
    let r0 : BitVec 64 := (1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)
    r0.toNat = 2 ^ 31 ∧ r0 ≠ 0#64 ∧
    0 < ((r0 + u / r0) >>> ((1 : BitVec 64).toNat % 64)).toNat := by
  have _ := huLo
  have hr0Eq : ((1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)).toNat = 2 ^ 31 := d_true rfl
  have hr0Ne : ((1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)) ≠ 0#64 := d_true rfl
  refine ⟨hr0Eq, hr0Ne, ?_⟩
  let r0 : BitVec 64 := (1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)
  change 0 < ((r0 + u / r0) >>> ((1 : BitVec 64).toNat % 64)).toNat
  have hdiv : (u / r0).toNat = u.toNat / 2 ^ 31 := by rw [BitVec.toNat_udiv, hr0Eq]
  have hdivLt : u.toNat / 2 ^ 31 < 2 ^ 30 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)).mpr (Nat.lt_of_lt_of_eq huHi (d_true rfl))
  have hadd : (r0 + u / r0).toNat = 2 ^ 31 + u.toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, hr0Eq, hdiv, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.add_lt_add_left hdivLt _) (d_true rfl))]
  rw [show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, hadd, Nat.pow_one]
  exact Nat.div_pos (Nat.le_trans (d_true rfl) (Nat.le_add_right _ _)) (d_true rfl)

public theorem mag_isqrt_loop1_step {u nc : BitVec 64}
    (huLo : 2 ^ 59 ≤ u.toNat) (huHi : u.toNat < 2 ^ 61)
    (hncPos : 0 < nc.toNat) (hncLe : nc.toNat ≤ 2 ^ 31) :
    nc ≠ 0#64 ∧ 0 < ((nc + u / nc) >>> ((1 : BitVec 64).toNat % 64)).toNat := by
  refine ⟨fun h => Nat.ne_of_gt hncPos (h ▸ rfl), ?_⟩
  have hdivN : (u / nc).toNat = u.toNat / nc.toNat := BitVec.toNat_udiv ..
  have hdivGe : 2 ^ 28 ≤ u.toNat / nc.toNat := by
    rw [Nat.le_div_iff_mul_le hncPos]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hncLe) (Nat.le_trans (d_true rfl) huLo)
  have hsumLt : nc.toNat + u.toNat / nc.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hncLe (Nat.lt_of_le_of_lt (Nat.div_le_self ..) huHi))
      (d_true rfl)
  have haddN : (nc + u / nc).toNat = nc.toNat + u.toNat / nc.toNat := by
    rw [BitVec.toNat_add, hdivN, Nat.mod_eq_of_lt hsumLt]
  rw [show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, haddN, Nat.pow_one]
  exact Nat.div_pos (Nat.le_trans (d_true rfl) (Nat.le_add_left_of_le hdivGe)) (d_true rfl)

public theorem mag_isqrt_loop2_sq {rc : BitVec 64} (hrcLe : rc.toNat ≤ 2 ^ 31) :
    (rc + 1).toNat = rc.toNat + 1 ∧
    ((rc + 1) * (rc + 1)).toNat = (rc.toNat + 1) * (rc.toNat + 1) := by
  have h1 : rc.toNat + 1 ≤ 2 ^ 31 + 1 := Nat.add_le_add_right hrcLe 1
  have hp1 : (rc + 1).toNat = rc.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (d_true rfl))]
  exact ⟨hp1, by
    rw [BitVec.toNat_mul, hp1,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h1) (d_true rfl))]⟩

public theorem mag_isqrt_loop2_lt {r u : Nat} (huHi : u < 2 ^ 61)
    (hle : (r + 1) * (r + 1) ≤ u) : r + 1 < 2 ^ 31 := by
  by_cases h : r + 1 < 2 ^ 31
  · exact h
  · have hge := Nat.not_lt.mp h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul hge hge) hle) huHi) (d_true rfl)

public theorem mag_isqrt_loop3_sq {rc : BitVec 64} (hrcLe : rc.toNat ≤ 2 ^ 31) :
    (rc * rc).toNat = rc.toNat * rc.toNat := by
  rw [BitVec.toNat_mul,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul hrcLe hrcLe) (d_true rfl))]

public theorem mag_isqrt_loop3_pos {r u : Nat} (huLo : 2 ^ 59 ≤ u) (hgt : u < r * r) :
    1 ≤ r := by
  by_cases h : 1 ≤ r
  · exact h
  · have h0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.not_le.mp h))
    rw [h0] at hgt; exact absurd (Nat.lt_of_le_of_lt huLo hgt) (d_true rfl)

public theorem mag_isqrt_loop3_lt {r u : Nat} (huHi : u < 2 ^ 61) (hrLe : r ≤ 2 ^ 31)
    (hle : r * r ≤ u) : r < 2 ^ 31 := by
  by_cases h : r < 2 ^ 31
  · exact h
  · rw [Nat.le_antisymm hrLe (Nat.not_lt.mp h)] at hle
    exact absurd (Nat.lt_of_le_of_lt hle huHi) (d_true rfl)

public theorem mag_isqrt_final_lt_bound {r u : Nat} (huHi : u < 2 ^ 61) (hrLt : r < 2 ^ 31)
    (hlt : r * r < u) : r + 1 < 2 ^ 31 := by
  by_cases h : r + 1 < 2 ^ 31
  · exact h
  · rw [Nat.le_antisymm (Nat.le_sub_one_of_lt hrLt) (Nat.sub_le_of_le_add (Nat.not_lt.mp h))] at hlt
    exact absurd (Nat.lt_trans hlt huHi) (d_true rfl)

public theorem mag_isqrt_final_ge_prev {r u : Nat} (huLo : 2 ^ 59 ≤ u)
    (hle : r * r ≤ u) (hge : u ≤ r * r) : (r - 1) * (r - 1) < u := by
  have hrPos : 1 ≤ r := by
    by_cases h : 1 ≤ r
    · exact h
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.not_le.mp h))] at hge
      exact absurd (Nat.le_trans huLo hge) (d_true rfl)
  have hlt1 : r - 1 < r := Nat.sub_lt hrPos (d_true rfl)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt1) hle

public theorem mag_sqrt_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab ha)
    (Rat.mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))

public theorem mag_mul_prod_toNat {xm ym : BitVec 64}
    (hxh : xm.toNat < magLimbTop) (hyh : ym.toNat < magLimbTop) :
    (xm * ym).toNat = xm.toNat * ym.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt
    (Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hxh hyh) (d_true rfl))]

public theorem mag_div_num_and_q_bounds {xm ym : BitVec 64}
    (hxh : xm.toNat < magLimbTop) (hyl : magLimbMin ≤ ym.toNat) :
    0 < ym.toNat ∧
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 ∧
    xm.toNat * 2 ^ 31 / ym.toNat < 2 ^ 33 := by
  have hymPos : 0 < ym.toNat := Nat.lt_of_lt_of_le (d_true (p := 0 < magLimbMin) rfl) hyl
  have h1 : xm.toNat * 2 ^ 31 < magLimbTop * 2 ^ 31 :=
    Nat.mul_lt_mul_of_pos_right hxh (Nat.two_pow_pos 31)
  have hnum : (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 := by
    rw [show ((31 : BitVec 64).toNat % 64) = 31 from rfl]
    exact bv64_shl_toNat_eq (Nat.lt_trans h1 (d_true rfl))
  have hq : xm.toNat * 2 ^ 31 / ym.toNat < 2 ^ 33 := by
    rw [Nat.div_lt_iff_lt_mul hymPos]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 (d_true rfl)) (Nat.mul_le_mul_left _ hyl)
  exact ⟨hymPos, hnum, hq⟩

public theorem mag_sqrt_u_even {xm : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop) :
    (xm <<< ((30 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 30 ∧
    2 ^ 59 ≤ (xm <<< ((30 : BitVec 64).toNat % 64)).toNat ∧
    (xm <<< ((30 : BitVec 64).toNat % 64)).toNat < 2 ^ 61 := by
  have hlt := Nat.mul_lt_mul_of_pos_right hxh (Nat.two_pow_pos 30)
  have hu : (xm <<< ((30 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 30 := by
    rw [show ((30 : BitVec 64).toNat % 64) = 30 from rfl]
    exact bv64_shl_toNat_eq (Nat.lt_trans hlt (d_true rfl))
  exact ⟨hu, hu ▸ Nat.le_trans (d_true rfl) (Nat.mul_le_mul_right (2 ^ 30) hxl),
    hu ▸ Nat.lt_trans hlt (d_true rfl)⟩

public theorem mag_sqrt_u_odd {xm : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop) :
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 ∧
    2 ^ 59 ≤ (xm <<< ((31 : BitVec 64).toNat % 64)).toNat ∧
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat < 2 ^ 61 := by
  have hlt := Nat.mul_lt_mul_of_pos_right hxh (Nat.two_pow_pos 31)
  have hu : (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 := by
    rw [show ((31 : BitVec 64).toNat % 64) = 31 from rfl]
    exact bv64_shl_toNat_eq (Nat.lt_trans hlt (d_true rfl))
  exact ⟨hu, hu ▸ Nat.le_trans (d_true rfl) (Nat.mul_le_mul_right (2 ^ 31) hxl),
    hu ▸ Nat.lt_of_lt_of_le hlt (d_true rfl)⟩

public theorem mag_add_carry_shift (e : Int) :
    dyadicVal (magLimbTop : Int) (e - 30) = dyadicVal (magLimbMin : Int) (e + 1 - 30) := by
  have ht : (magLimbTop : Int) = ((magLimbMin * 2 ^ 1 : Nat) : Int) := d_true rfl
  rw [ht, int_sub30_eq_add1_sub1 e]; exact dyadicVal_shift_left magLimbMin 1 _

public theorem mag_sum_small_toNat {ax ay inc : BitVec 64} {d : Nat}
    (haxH : ax.toNat < magLimbTop) (hayH : ay.toNat < magLimbTop) (hd : d < 30)
    (hinc : inc.toNat = if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) :
    (ax + (ay >>> (d % 64)) + inc).toNat =
      ax.toNat + ay.toNat / 2 ^ d + if ay.toNat % 2 ^ d ≠ 0 then 1 else 0 := by
  have hyhi : (ay >>> (d % 64)).toNat = ay.toNat / 2 ^ d := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hd (d_true rfl))]; exact bv64_shr_toNat_eq ay d
  have hdivLt := Nat.lt_of_le_of_lt (Nat.div_le_self ay.toNat (2 ^ d)) hayH
  have hincLe : (if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  have hb1 : ax.toNat + ay.toNat / 2 ^ d < magLimbTop + magLimbTop := Nat.add_lt_add haxH hdivLt
  rw [BitVec.toNat_add, BitVec.toNat_add, hyhi, hinc,
    Nat.mod_eq_of_lt (Nat.lt_trans hb1 (d_true rfl)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hb1 hincLe) (d_true rfl))]

public theorem mag_yup_small_toNat {ay inc : BitVec 64} {d : Nat}
    (hayH : ay.toNat < magLimbTop) (hd : d < 30)
    (hinc : inc.toNat = if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) :
    ((ay >>> (d % 64)) + inc).toNat =
      ay.toNat / 2 ^ d + if ay.toNat % 2 ^ d ≠ 0 then 1 else 0 := by
  have hyhi : (ay >>> (d % 64)).toNat = ay.toNat / 2 ^ d := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hd (d_true rfl))]; exact bv64_shr_toNat_eq ay d
  have hdivLt := Nat.lt_of_le_of_lt (Nat.div_le_self ay.toNat (2 ^ d)) hayH
  have hincLe : (if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  rw [BitVec.toNat_add, hyhi, hinc,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hdivLt hincLe) (d_true rfl))]

end LeanQbe.T.Examples.Flint.Proofs
