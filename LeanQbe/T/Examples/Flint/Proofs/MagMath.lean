/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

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

/-! ## 1. `dyadicVal` Exact Algebra -/

private theorem rat_two_pow_pos' (n : Nat) : (0 : Rat) < (2 : Rat) ^ n :=
  Rat.pow_pos (by decide)

private theorem rat_two_pow_ne_zero (n : Nat) : (2 : Rat) ^ n ≠ 0 :=
  Rat.ne_of_gt (rat_two_pow_pos' n)

private theorem rat_zpow_two_eq_dyadic (e : Int) : dyadicVal 1 e = (2 : Rat) ^ e := by
  unfold dyadicVal
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte, Rat.intCast_one, Rat.one_mul]
    have h1 : e = (e.toNat : Int) := by omega
    conv => rhs; rw [h1, Rat.zpow_natCast]
  · simp only [he, ↓reduceIte, Rat.intCast_one]
    have h1 : e = -((-e).toNat : Int) := by omega
    conv => rhs; rw [h1, Rat.zpow_neg, Rat.zpow_natCast]
    rw [Rat.div_def, Rat.one_mul]

public theorem dyadicVal_eq_mul_zpow (m e : Int) : dyadicVal m e = (m : Rat) * (2 : Rat) ^ e := by
  unfold dyadicVal
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]
    have h1 : e = (e.toNat : Int) := by omega
    conv => rhs; rw [h1, Rat.zpow_natCast]
  · simp only [he, ↓reduceIte]
    have h1 : e = -((-e).toNat : Int) := by omega
    conv => rhs; rw [h1, Rat.zpow_neg, Rat.zpow_natCast]
    rw [Rat.div_def]

public theorem dyadicVal_zero_mant (e : Int) : dyadicVal 0 e = 0 := by
  rw [dyadicVal_eq_mul_zpow, Rat.intCast_zero, Rat.zero_mul]

public theorem dyadicVal_zero_exp (m : Int) : dyadicVal m 0 = (m : Rat) := by
  rw [dyadicVal_eq_mul_zpow, Rat.zpow_zero, Rat.mul_one]

public theorem dyadicVal_one_zero : dyadicVal 1 0 = 1 := by
  rw [dyadicVal_zero_exp]; rfl

public theorem dyadicVal_nonneg {m : Int} (hm : 0 ≤ m) (e : Int) : 0 ≤ dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt (Rat.zpow_pos (by decide)))

public theorem dyadicVal_pos {m : Int} (hm : 0 < m) (e : Int) : 0 < dyadicVal m e := by
  rw [dyadicVal_eq_mul_zpow]
  exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.zpow_pos (by decide))

public theorem dyadicVal_mul_zpow (m e d : Int) :
    dyadicVal m e * (2 : Rat) ^ d = dyadicVal m (e + d) := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.mul_assoc, ← Rat.zpow_add (by decide)]

public theorem dyadicVal_mul (m1 e1 m2 e2 : Int) :
    dyadicVal m1 e1 * dyadicVal m2 e2 = dyadicVal (m1 * m2) (e1 + e2) := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.intCast_mul, Rat.zpow_add (by decide)]
  grind

public theorem dyadicVal_shift_left (m : Nat) (k : Nat) (e : Int) :
    dyadicVal ((m * 2 ^ k : Nat) : Int) (e - (k : Int)) = dyadicVal (m : Int) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_natCast, Rat.natCast_mul,
    Rat.natCast_pow, Rat.intCast_natCast]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.mul_assoc, ← Rat.zpow_add (by decide)]
  have he : (k : Int) + (e - (k : Int)) = e := by omega
  rw [he]

public theorem dyadicVal_mono_mant {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (by decide)))

public theorem dyadicVal_mono_exp {m : Int} (hm : 0 ≤ m) {e1 e2 : Int} (he : e1 ≤ e2) :
    dyadicVal m e1 ≤ dyadicVal m e2 := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
  have hz : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
    have hdiff : e2 = e1 + ((e2 - e1).toNat : Int) := by omega
    rw [hdiff, Rat.zpow_add (by decide), Rat.zpow_natCast]
    have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (e2 - e1).toNat := by
      have hnat : 1 ≤ 2 ^ (e2 - e1).toNat := Nat.one_le_two_pow
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hnat
    have := Rat.mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat))
      (by decide) (n := e1)))
    rwa [Rat.mul_one] at this
  exact Rat.mul_le_mul_of_nonneg_left hz (Rat.intCast_nonneg.mpr hm)

public theorem dyadicVal_add_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e + dyadicVal m2 e = dyadicVal (m1 + m2) e := by
  rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
    Rat.intCast_add, Rat.add_mul]

public theorem dyadicVal_one_eq : dyadicVal (magLimbMin : Int) (1 - 30) = 1 := by
  have h1 : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
  rw [h1, show (1 : Int) - 30 = 0 - (29 : Nat) by omega, dyadicVal_shift_left 1 29 0]
  exact dyadicVal_one_zero

/-! ## 2. `MagWord` & `magLe` Algebraic Properties -/

public theorem magLe_refl (a : Option Rat) : magLe a a := by
  cases a with
  | none => trivial
  | some q => exact Rat.le_refl

public theorem magLe_trans {a b c : Option Rat} (h1 : magLe a b) (h2 : magLe b c) : magLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [magLe] at h1 h2 ⊢
  · exact Rat.le_trans h1 h2

public theorem magLe_none (a : Option Rat) : magLe a none := by
  cases a <;> trivial

public theorem magVal_nonneg {man exp : BitVec 64} (_hwf : MagWord.Wf man exp) {q : Rat}
    (hv : MagWord.val man exp = some q) : 0 ≤ q := by
  unfold MagWord.val at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv; exact Rat.le_refl
    · cases hv; exact dyadicVal_nonneg (by omega) _

public theorem magVal_pos_of_norm {man exp : BitVec 64}
    (hlo : magLimbMin ≤ man.toNat) (_hhi : man.toNat < magLimbTop) :
    0 < dyadicVal (man.toNat : Int) (exp.toInt - 30) :=
  dyadicVal_pos (by unfold magLimbMin at hlo; omega) _

public theorem magWord_wf_zero : MagWord.Wf 0#64 0#64 := Or.inl ⟨rfl, rfl⟩

public theorem magWord_wf_inf : MagWord.Wf magInfMan 0#64 := Or.inr (Or.inl ⟨rfl, rfl⟩)

public theorem magWord_wf_one : MagWord.Wf (BitVec.ofNat 64 magLimbMin) 1#64 := by
  refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;> decide

public theorem magWord_val_zero : MagWord.val 0#64 0#64 = some 0 := by decide

public theorem magWord_val_inf : MagWord.val magInfMan 0#64 = none := by decide

public theorem magWord_val_one : MagWord.val (BitVec.ofNat 64 magLimbMin) 1#64 = some 1 := by
  unfold MagWord.val
  have h1 : BitVec.ofNat 64 magLimbMin ≠ magInfMan := by decide
  have h2 : BitVec.ofNat 64 magLimbMin ≠ 0#64 := by decide
  simp only [h1, h2, ↓reduceIte]
  have h3 : (BitVec.ofNat 64 magLimbMin).toNat = magLimbMin := by decide
  have h4 : (1#64 : BitVec 64).toInt = 1 := by decide
  rw [h3, h4, dyadicVal_one_eq]

public theorem magWord_val_is_zero_iff {man exp : BitVec 64} (hwf : MagWord.Wf man exp) :
    MagWord.val man exp = some 0 ↔ man = 0#64 := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · simp [magWord_val_zero]
  · simp [magWord_val_inf]; decide
  · have hni : man ≠ magInfMan := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbTop magInfMan at *; simp at this; omega
    have hnz : man ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbMin at *; simp at this; omega
    unfold MagWord.val; simp only [hni, hnz, ↓reduceIte]
    have hpos := magVal_pos_of_norm (exp := exp) hlo hhi
    exact ⟨fun h => absurd (Option.some.inj h) (Rat.ne_of_gt hpos), fun h => False.elim h⟩

public theorem magWord_val_is_inf_iff {man exp : BitVec 64} (hwf : MagWord.Wf man exp) :
    MagWord.val man exp = none ↔ man = magInfMan := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · simp [magWord_val_zero]; decide
  · simp [magWord_val_inf]
  · have hni : man ≠ magInfMan := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbTop magInfMan at *; simp at this; omega
    have hnz : man ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbMin at *; simp at this; omega
    unfold MagWord.val; simp only [hni, hnz, ↓reduceIte]
    simp

/-- Strict order lemma for normalized `mag_t` pairs: larger exponent implies strictly larger value
because `man ∈ [2^29, 2^30)`. -/
public theorem magVal_lt_of_exp_lt {xm ym : Nat} {xe ye : Int}
    (hxm_hi : xm < magLimbTop) (hym_lo : magLimbMin ≤ ym) (hlt : xe < ye) :
    dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (ye - 30) := by
  have h1 : dyadicVal (xm : Int) (xe - 30) < dyadicVal (magLimbTop : Int) (xe - 30) := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
    exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
      (Rat.zpow_pos (by decide))
  have h2 : dyadicVal (magLimbTop : Int) (xe - 30) =
      dyadicVal (magLimbMin : Int) (xe + 1 - 30) := by
    have ht : (magLimbTop : Int) = ((magLimbMin * 2 ^ 1 : Nat) : Int) := by decide
    rw [ht, show xe - 30 = (xe + 1 - 30) - (1 : Nat) by omega]
    exact dyadicVal_shift_left magLimbMin 1 (xe + 1 - 30)
  have h3 : dyadicVal (magLimbMin : Int) (xe + 1 - 30) ≤ dyadicVal (magLimbMin : Int) (ye - 30) :=
    dyadicVal_mono_exp (by unfold magLimbMin; omega) (by omega)
  have h4 : dyadicVal (magLimbMin : Int) (ye - 30) ≤ dyadicVal (ym : Int) (ye - 30) :=
    dyadicVal_mono_mant (by omega) _
  grind

/-! ## 3. Directed-Rounding Inequalities for Normalization & Operations -/

/-- Upward right-shift rounding bound: `x ≤ (x / 2^sh + (if x % 2^sh ≠ 0 then 1 else 0)) * 2^sh`. -/
public theorem nat_div_pow2_ceil_ge (x sh : Nat) :
    x ≤ (x / 2 ^ sh + if x % 2 ^ sh ≠ 0 then 1 else 0) * 2 ^ sh := by
  have hdiv := Nat.div_add_mod x (2 ^ sh)
  have hlt := Nat.mod_lt x (Nat.two_pow_pos sh)
  by_cases hr : x % 2 ^ sh = 0
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    rw [Nat.mul_comm]; omega
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (x / 2 ^ sh)]; omega

/-- Downward right-shift rounding bound: `(x / 2^sh) * 2^sh ≤ x`. -/
public theorem nat_div_pow2_floor_le (x sh : Nat) :
    (x / 2 ^ sh) * 2 ^ sh ≤ x := by
  rw [Nat.mul_comm]; exact Nat.mul_div_le x (2 ^ sh)

/-- Ceiling division rounding bound: `a / b ≤ (a / b_nat + (if a % b ≠ 0 then 1 else 0))`. -/
public theorem rat_div_le_nat_div_ceil {a b : Nat} (hb : 0 < b) :
    (a : Rat) / (b : Rat) ≤ ((a / b + if a % b ≠ 0 then 1 else 0 : Nat) : Rat) := by
  have hbpos : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hnat : a ≤ (a / b + if a % b ≠ 0 then 1 else 0) * b := by
    have hdiv := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    by_cases hr : a % b = 0
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
      rw [Nat.mul_comm]; omega
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm (a / b)]; omega
  have hrat : (a : Rat) ≤ ((a / b + if a % b ≠ 0 then 1 else 0 : Nat) : Rat) * (b : Rat) := by
    simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr hnat
  have hdiv := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hbpos))
  rw [← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hbpos), Rat.mul_one] at hdiv
  exact hdiv

/-- Upward addition bound when `xe - ye ≥ 30`:
`xm * 2^(xe-30) + ym * 2^(ye-30) ≤ (xm + 1) * 2^(xe-30)`. -/
public theorem mag_add_large_diff_le {xm ym : Nat} {xe ye : Int}
    (hym : ym < magLimbTop) (hdiff : 30 ≤ xe - ye) :
    dyadicVal (xm : Int) (xe - 30) + dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal ((xm + 1 : Nat) : Int) (xe - 30) := by
  have h1 : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal 1 (xe - 30) := by
    have ha : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal (magLimbTop : Int) (ye - 30) :=
      dyadicVal_mono_mant (by omega) _
    have hb : dyadicVal (magLimbTop : Int) (ye - 30) = dyadicVal 1 ye := by
      have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
      rw [ht, show ye - 30 = ye - (30 : Nat) by omega]
      exact dyadicVal_shift_left 1 30 ye
    have hc : dyadicVal 1 ye ≤ dyadicVal 1 (xe - 30) :=
      dyadicVal_mono_exp (by omega) (by omega)
    exact Rat.le_trans ha (hb ▸ hc)
  have h2 : dyadicVal (xm : Int) (xe - 30) + dyadicVal 1 (xe - 30) =
      dyadicVal ((xm + 1 : Nat) : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp]; simp
  grind

/-- Downward subtraction bound when `xe - ye ≥ 30`:
`(xm - 1) * 2^(xe-30) ≤ xm * 2^(xe-30) - ym * 2^(ye-30)`. -/
public theorem mag_sub_large_diff_ge {xm ym : Nat} {xe ye : Int}
    (hxm : 1 ≤ xm) (hym : ym < magLimbTop) (hdiff : 30 ≤ xe - ye) :
    dyadicVal ((xm - 1 : Nat) : Int) (xe - 30) ≤
      dyadicVal (xm : Int) (xe - 30) - dyadicVal (ym : Int) (ye - 30) := by
  have h1 : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal 1 (xe - 30) := by
    have ha := dyadicVal_mono_mant (m1 := (ym : Int)) (m2 := (magLimbTop : Int))
      (by omega) (ye - 30)
    have hb : dyadicVal (magLimbTop : Int) (ye - 30) = dyadicVal 1 ye := by
      have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
      rw [ht, show ye - 30 = ye - (30 : Nat) by omega]
      exact dyadicVal_shift_left 1 30 ye
    exact Rat.le_trans ha (hb ▸ dyadicVal_mono_exp (by omega) (by omega))
  have h2 : dyadicVal ((xm - 1 : Nat) : Int) (xe - 30) + dyadicVal 1 (xe - 30) =
      dyadicVal (xm : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp]
    have : ((xm - 1 : Nat) : Int) + 1 = (xm : Int) := by omega
    rw [this]
  grind

/-- Square-root upper bound from `u ≤ s^2` for shifted mantissa (`u = xm * 2^30` or `xm * 2^31`). -/
public theorem mag_sqrt_upper_of_sq {xm s : Nat} {xe k : Int} {odd : Bool}
    (hk : if odd then 2 * k + 1 = xe - 30 else 2 * k = xe - 30)
    (hsq : (if odd then xm * 2 ^ 31 else xm * 2 ^ 30) ≤ s * s) :
    dyadicVal (xm : Int) (xe - 30) ≤
      dyadicVal (s : Int) (k - 15) * dyadicVal (s : Int) (k - 15) := by
  rw [dyadicVal_mul]
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk hsq
    have hmul : dyadicVal (xm : Int) (xe - 30) =
        dyadicVal ((xm * 2 ^ 30 : Nat) : Int) (2 * k - 30) := by
      rw [show (2 * k - 30 : Int) = (xe - 30) - (30 : Nat) by omega]
      exact (dyadicVal_shift_left xm 30 (xe - 30)).symm
    rw [hmul, show (k - 15) + (k - 15) = 2 * k - 30 by omega]
    exact dyadicVal_mono_mant (by exact_mod_cast hsq) _
  · simp only [↓reduceIte] at hk hsq
    have hmul : dyadicVal (xm : Int) (xe - 30) =
        dyadicVal ((xm * 2 ^ 31 : Nat) : Int) (2 * k - 30) := by
      rw [show (2 * k - 30 : Int) = (xe - 30) - (31 : Nat) by omega]
      exact (dyadicVal_shift_left xm 31 (xe - 30)).symm
    rw [hmul, show (k - 15) + (k - 15) = 2 * k - 30 by omega]
    exact dyadicVal_mono_mant (by exact_mod_cast hsq) _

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
          · have hgt : 0 < qb2 := by
              have := hb0 qb1 rfl; simp only [magLe] at hb; grind
            have h2 : qb2 ≠ 0 := Rat.ne_of_gt hgt
            simp [magMulOpt, magLe, h0, h2]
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
          · have h1 : qb1 = 0 := by
              have := hb0 qb1 rfl; simp only [magLe] at hb; grind
            simp [magMulOpt, magLe, h1, h2]
          · simp [magMulOpt, magLe, h2]
    | some qa2 =>
      cases b1 with
      | none =>
        cases b2 with
        | none =>
          by_cases h0 : qa1 = 0
          · by_cases h2 : qa2 = 0 <;> simp [magMulOpt, magLe, h0, h2]
          · have hgt : 0 < qa2 := by
              have := ha0 qa1 rfl; simp only [magLe] at ha; grind
            simp [magMulOpt, magLe, h0, Rat.ne_of_gt hgt]
        | some _ => cases hb
      | some qb1 =>
        cases b2 with
        | none =>
          by_cases h2 : qa2 = 0
          · have h1 : qa1 = 0 := by
              have := ha0 qa1 rfl; simp only [magLe] at ha; grind
            simp [magMulOpt, magLe, h1, h2]
          · simp [magMulOpt, magLe, h2]
        | some qb2 =>
          simp only [magMulOpt, magLe] at ha hb ⊢
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha (hb0 qb1 rfl))
            (Rat.mul_le_mul_of_nonneg_left hb (ha20 qa2 rfl))

/-! ## 4. BitVec 64 & Directed-Rounding Bridge Lemmas -/

public theorem bv64_toInt_of_range {a b : BitVec 64}
    (ha : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (hb : -(2 ^ 61 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 61) :
    (a + b).toInt = a.toInt + b.toInt ∧ (a - b).toInt = a.toInt - b.toInt := by
  constructor
  · rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

public theorem bv64_toInt_add_small {a : BitVec 64} {c : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt + c.toInt) (hhi : a.toInt + c.toInt < 2 ^ 63) :
    (a + c).toInt = a.toInt + c.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

public theorem bv64_toInt_sub_small {a : BitVec 64} {c : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt - c.toInt) (hhi : a.toInt - c.toInt < 2 ^ 63) :
    (a - c).toInt = a.toInt - c.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

public theorem bv64_toInt_ofNat_small {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

public theorem bv64_toInt_eq_toNat_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

public theorem bv64_neg_magExpBound_toInt :
    (0#64 - (0x0400000000000000#64 : BitVec 64)).toInt = -magExpBound := by
  decide

public theorem bv64_magExpBound_toInt :
    (0x0400000000000000#64 : BitVec 64).toInt = magExpBound := by
  decide

public theorem bv64_clz_bits_bounds {x : BitVec 64} (hx : x ≠ 0#64) :
    let bits := 64 - x.clz.toNat
    1 ≤ bits ∧ bits ≤ 64 ∧ 2 ^ (bits - 1) ≤ x.toNat ∧ x.toNat < 2 ^ bits ∧
    (64#64 - x.clz).toNat = bits := by
  have hxPos : 0 < x.toNat := by
    apply Nat.pos_of_ne_zero; intro h0; exact hx (BitVec.eq_of_toNat_eq h0)
  have hxLt := x.isLt
  have hlogLt : Nat.log2 x.toNat < 64 := (Nat.log2_lt (by omega)).mpr hxLt
  have hne : x ≠ 0 := hx
  have hclz : x.clz.toNat = 63 - Nat.log2 x.toNat := by
    rw [BitVec.toNat_clz, ite_eq_right (fun h => absurd h hne)]; omega
  have hbits : 64 - x.clz.toNat = Nat.log2 x.toNat + 1 := by omega
  have hlo : 2 ^ Nat.log2 x.toNat ≤ x.toNat := Nat.log2_self_le (by omega)
  have hhi : x.toNat < 2 ^ (Nat.log2 x.toNat + 1) := Nat.lt_log2_self
  have hsub : (64#64 - x.clz).toNat = 64 - x.clz.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change x.clz.toNat ≤ 64; omega)]
    rfl
  refine ⟨by omega, by omega, ?_, ?_, hsub⟩
  · simpa [hbits] using hlo
  · simpa [hbits] using hhi

public theorem bv64_and_mask_toNat {x : BitVec 64} {sh : BitVec 64}
    (hsh : sh.toNat < 64) :
    (x &&& ((1#64 <<< (sh.toNat % 64)) - 1#64)).toNat = x.toNat % 2 ^ sh.toNat := by
  rw [Nat.mod_eq_of_lt hsh]
  have h1 : (1#64 <<< sh.toNat : BitVec 64).toNat = 2 ^ sh.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hsh)]
  have hsub : ((1#64 <<< sh.toNat : BitVec 64) - 1#64).toNat = 2 ^ sh.toNat - 1 := by
    have hge : 1 ≤ 2 ^ sh.toNat := Nat.one_le_two_pow
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega), h1]; rfl
  rw [BitVec.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_shl_toNat_eq {x : BitVec 64} {k : Nat}
    (hfit : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]

public theorem bv64_shr_toNat_eq (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem magNormUp_underflow_le {x bits : Nat} {esh e : Int}
    (hx : x < 2 ^ bits) (he : esh + (bits : Int) ≤ e) (hlo : e < -magExpBound) :
    dyadicVal (x : Int) esh ≤ dyadicVal (magLimbMin : Int) (-magExpBound - 30) := by
  have h1 : dyadicVal (x : Int) esh ≤ dyadicVal ((2 ^ bits : Nat) : Int) esh :=
    dyadicVal_mono_mant (by omega) _
  have h2 : dyadicVal ((2 ^ bits : Nat) : Int) esh = dyadicVal 1 (esh + (bits : Int)) := by
    have h := dyadicVal_shift_left 1 bits (esh + (bits : Int))
    simpa [Nat.one_mul, Int.add_sub_cancel] using h
  have h3 : dyadicVal 1 (esh + (bits : Int)) ≤ dyadicVal 1 (-magExpBound - 1) :=
    dyadicVal_mono_exp (by omega) (by omega)
  have h4 : dyadicVal (magLimbMin : Int) (-magExpBound - 30) = dyadicVal 1 (-magExpBound - 1) := by
    have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
    rw [ht, show (-magExpBound - 30 : Int) = (-magExpBound - 1) - (29 : Nat) by omega]
    exact dyadicVal_shift_left 1 29 (-magExpBound - 1)
  rw [h4]; exact Rat.le_trans h1 (h2 ▸ h3)

public theorem magNormDown_overflow_le {x bits : Nat} {esh : Int}
    (hx : 2 ^ (bits - 1) ≤ x) (hbits : 1 ≤ bits) (hhi : magExpBound < esh + (bits : Int)) :
    dyadicVal ((magLimbTop - 1 : Nat) : Int) (magExpBound - 30) ≤ dyadicVal (x : Int) esh := by
  have h1 : dyadicVal ((magLimbTop - 1 : Nat) : Int) (magExpBound - 30) ≤
      dyadicVal (magLimbTop : Int) (magExpBound - 30) :=
    dyadicVal_mono_mant (by unfold magLimbTop; omega) _
  have h2 : dyadicVal (magLimbTop : Int) (magExpBound - 30) = dyadicVal 1 magExpBound := by
    have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
    rw [ht, show (magExpBound - 30 : Int) = magExpBound - (30 : Nat) by omega]
    exact dyadicVal_shift_left 1 30 magExpBound
  have h3 : dyadicVal 1 magExpBound ≤ dyadicVal 1 (esh + ((bits - 1 : Nat) : Int)) :=
    dyadicVal_mono_exp (by omega) (by omega)
  have h4 : dyadicVal 1 (esh + ((bits - 1 : Nat) : Int)) =
      dyadicVal ((2 ^ (bits - 1) : Nat) : Int) esh := by
    have h := dyadicVal_shift_left 1 (bits - 1) (esh + ((bits - 1 : Nat) : Int))
    simpa [Nat.one_mul, Int.add_sub_cancel] using h.symm
  have h5 : dyadicVal ((2 ^ (bits - 1) : Nat) : Int) esh ≤ dyadicVal (x : Int) esh :=
    dyadicVal_mono_mant (by omega) _
  exact Rat.le_trans h1 (Rat.le_trans (h2 ▸ h3) (h4 ▸ h5))

public theorem magSetUi2Exp_underflow_le {x : Nat} {e : Int}
    (hx : x < 2 ^ 64) (he : e < -magExpBound - 64) :
    dyadicVal (x : Int) e ≤ dyadicVal (magLimbMin : Int) (-magExpBound - 30) :=
  magNormUp_underflow_le (bits := 64) hx (e := e + 64) (by omega) (by omega)

public theorem magMul2Exp_underflow_le {xm : Nat} {xe e : Int}
    (hxm : xm < magLimbTop) (he : xe + e < -magExpBound) :
    dyadicVal (xm : Int) (xe - 30) * dyadicVal 1 e ≤
      dyadicVal (magLimbMin : Int) (-magExpBound - 30) := by
  rw [dyadicVal_mul, Int.mul_one, show (xe - 30) + e = (xe + e) - 30 by omega]
  have h1 : dyadicVal (xm : Int) (xe + e - 30) ≤ dyadicVal (magLimbTop : Int) (xe + e - 30) :=
    dyadicVal_mono_mant (by omega) _
  have h2 : dyadicVal (magLimbTop : Int) (xe + e - 30) = dyadicVal 1 (xe + e) := by
    have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
    rw [ht, show (xe + e - 30 : Int) = (xe + e) - (30 : Nat) by omega]
    exact dyadicVal_shift_left 1 30 (xe + e)
  have h3 : dyadicVal 1 (xe + e) ≤ dyadicVal 1 (-magExpBound - 1) :=
    dyadicVal_mono_exp (by omega) (by omega)
  have h4 : dyadicVal (magLimbMin : Int) (-magExpBound - 30) = dyadicVal 1 (-magExpBound - 1) := by
    have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
    rw [ht, show (-magExpBound - 30 : Int) = (-magExpBound - 1) - (29 : Nat) by omega]
    exact dyadicVal_shift_left 1 29 (-magExpBound - 1)
  rw [h4]; exact Rat.le_trans h1 (h2 ▸ h3)

public theorem mag_add_small_diff_le {xm ym diff : Nat} {xe ye : Int}
    (hye : ye = xe - (diff : Int)) :
    dyadicVal (xm : Int) (xe - 30) + dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal ((xm + ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0 : Nat) : Int)
        (xe - 30) := by
  let yup := ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0
  have hy_le : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal (yup : Int) (xe - 30) := by
    have hnat : ym ≤ yup * 2 ^ diff := nat_div_pow2_ceil_ge ym diff
    have h1 : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal ((yup * 2 ^ diff : Nat) : Int) (ye - 30) :=
      dyadicVal_mono_mant (Int.ofNat_le.mpr hnat) (ye - 30)
    have h2 : dyadicVal ((yup * 2 ^ diff : Nat) : Int) (ye - 30) =
        dyadicVal (yup : Int) (xe - 30) := by
      rw [show ye - 30 = (xe - 30) - (diff : Int) by omega]
      exact dyadicVal_shift_left yup diff (xe - 30)
    exact h2 ▸ h1
  have hsum : dyadicVal (xm : Int) (xe - 30) + dyadicVal (yup : Int) (xe - 30) =
      dyadicVal ((xm + yup : Nat) : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp, show (xm : Int) + (yup : Int) = ((xm + yup : Nat) : Int) by omega]
  have heq : xm + ym / 2 ^ diff + (if ym % 2 ^ diff ≠ 0 then 1 else 0) = xm + yup := by
    dsimp only [yup]; omega
  rw [heq]; grind

public theorem mag_sub_small_diff_ge {xm ym diff : Nat} {xe ye : Int}
    (hye : ye = xe - (diff : Int))
    (hge : ym / 2 ^ diff + (if ym % 2 ^ diff ≠ 0 then 1 else 0) ≤ xm) :
    dyadicVal ((xm - (ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0) : Nat) : Int)
        (xe - 30) ≤
      dyadicVal (xm : Int) (xe - 30) - dyadicVal (ym : Int) (ye - 30) := by
  let yup := ym / 2 ^ diff + if ym % 2 ^ diff ≠ 0 then 1 else 0
  have hy_le : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal (yup : Int) (xe - 30) := by
    have hnat : ym ≤ yup * 2 ^ diff := nat_div_pow2_ceil_ge ym diff
    have h1 : dyadicVal (ym : Int) (ye - 30) ≤ dyadicVal ((yup * 2 ^ diff : Nat) : Int) (ye - 30) :=
      dyadicVal_mono_mant (Int.ofNat_le.mpr hnat) (ye - 30)
    have h2 : dyadicVal ((yup * 2 ^ diff : Nat) : Int) (ye - 30) =
        dyadicVal (yup : Int) (xe - 30) := by
      rw [show ye - 30 = (xe - 30) - (diff : Int) by omega]
      exact dyadicVal_shift_left yup diff (xe - 30)
    exact h2 ▸ h1
  have hadd : dyadicVal ((xm - yup : Nat) : Int) (xe - 30) + dyadicVal (yup : Int) (xe - 30) =
      dyadicVal (xm : Int) (xe - 30) := by
    rw [dyadicVal_add_same_exp]; congr 1; omega
  grind

public theorem mag_div_fin_le {xm ym : Nat} {xe ye : Int} (hym : 0 < ym) :
    dyadicVal (xm : Int) (xe - 30) / dyadicVal (ym : Int) (ye - 30) ≤
      dyadicVal (((xm * 2 ^ 31) / ym + if (xm * 2 ^ 31) % ym ≠ 0 then 1 else 0 : Nat) : Int)
        ((xe - ye) - 31) := by
  have hq := rat_div_le_nat_div_ceil (a := xm * 2 ^ 31) (b := ym) hym
  have hpos : (0 : Rat) < (2 : Rat) ^ ((xe - ye) - 31) := Rat.zpow_pos (by decide)
  have hmul := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt hpos)
  have hlhs : dyadicVal (xm : Int) (xe - 30) / dyadicVal (ym : Int) (ye - 30) =
      ((xm * 2 ^ 31 : Nat) : Rat) / (ym : Rat) * (2 : Rat) ^ ((xe - ye) - 31) := by
    rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.natCast_mul, Rat.natCast_pow]
    have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
    rw [h2, ← Rat.zpow_natCast]
    have hpow : (2 : Rat) ^ (xe - 30) =
        (2 : Rat) ^ (31 : Int) * (2 : Rat) ^ ((xe - ye) - 31) * (2 : Rat) ^ (ye - 30) := by
      rw [← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
      congr 1; omega
    have hyne : (2 : Rat) ^ (ye - 30) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
    rw [hpow, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hc := Rat.mul_inv_cancel ((2 : Rat) ^ (ye - 30)) hyne
    simp only [Rat.intCast_natCast]; grind
  rw [hlhs, dyadicVal_eq_mul_zpow, Rat.intCast_natCast]; exact hmul

public theorem magAddOpt_mono_right {x y1 y2 : Option Rat} (hy : magLe y1 y2) :
    magLe (magAddOpt x y1) (magAddOpt x y2) := by
  cases x <;> cases y1 <;> cases y2 <;> simp [magAddOpt, magLe] at hy ⊢
  grind

public theorem magCmpVal_fin_eq {xm ym : Nat} {xe ye : Int}
    (hxm1 : magLimbMin ≤ xm) (hxm2 : xm < magLimbTop)
    (hym1 : magLimbMin ≤ ym) (hym2 : ym < magLimbTop) :
    magCmpVal (some (dyadicVal (xm : Int) (xe - 30))) (some (dyadicVal (ym : Int) (ye - 30))) =
      if xe < ye then -1 else if ye < xe then 1 else
      if xm < ym then -1 else if ym < xm then 1 else 0 := by
  unfold magCmpVal
  by_cases h1 : xe < ye
  · have hlt := magVal_lt_of_exp_lt hxm2 hym1 h1
    simp [h1, hlt]
  · by_cases h2 : ye < xe
    · have hgt := magVal_lt_of_exp_lt hym2 hxm1 h2
      have hnlt : ¬ dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (ye - 30) := by grind
      simp [h1, h2, hgt, hnlt]
    · have heq : xe = ye := by omega
      subst heq
      have hpos : (0 : Rat) < (2 : Rat) ^ (xe - 30) := Rat.zpow_pos (by decide)
      by_cases h3 : xm < ym
      · have hlt : dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (xe - 30) := by
          rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
          exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega)) hpos
        simp [h1, h3, hlt]
      · by_cases h4 : ym < xm
        · have hgt : dyadicVal (ym : Int) (xe - 30) < dyadicVal (xm : Int) (xe - 30) := by
            rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
            exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega)) hpos
          have hnlt : ¬ dyadicVal (xm : Int) (xe - 30) < dyadicVal (ym : Int) (xe - 30) := by grind
          simp [h1, h3, h4, hgt, hnlt]
        · have hmeq : xm = ym := by omega
          subst hmeq; simp [h1, h3, Rat.lt_irrefl]

public theorem magCmpVal_nonneg_iff (a b : Option Rat) : 0 ≤ magCmpVal a b ↔ magLe b a := by
  cases a <;> cases b <;> simp [magCmpVal, magLe]
  · rename_i qa qb
    by_cases h1 : qa < qb
    · simp [h1]; grind
    · by_cases h2 : qb < qa <;> simp [h1, h2] <;> grind

public theorem magCmpVal_nonpos_iff (a b : Option Rat) : magCmpVal a b ≤ 0 ↔ magLe a b := by
  cases a <;> cases b <;> simp [magCmpVal, magLe]
  · rename_i qa qb
    by_cases h1 : qa < qb
    · simp [h1]; grind
    · by_cases h2 : qb < qa <;> simp [h1, h2] <;> grind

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
          · have hmul : qb * qc ≠ 0 := fun h => by
              rcases Rat.mul_eq_zero.mp h with h1 | h2
              · exact hqb h1
              · exact hqc h2
            simp [magMulOpt, hqb, hqc, hmul]
  | some qa =>
    by_cases hqa : qa = 0
    · subst hqa
      cases b with
      | none =>
        cases c with
        | none => rfl
        | some qc => by_cases hqc : qc = 0 <;> simp [magMulOpt, hqc]
      | some qb =>
        cases c with
        | none => by_cases hqb : qb = 0 <;> simp [magMulOpt, hqb]
        | some qc => simp [magMulOpt]
    · cases b with
      | none =>
        cases c with
        | none => simp [magMulOpt, hqa]
        | some qc =>
          by_cases hqc : qc = 0 <;> simp [magMulOpt, hqa, hqc]
      | some qb =>
        by_cases hqb : qb = 0
        · subst hqb; cases c <;> simp [magMulOpt]
        · cases c with
          | none =>
            have hmul : qa * qb ≠ 0 := fun h => by
              rcases Rat.mul_eq_zero.mp h with h1 | h2
              · exact hqa h1
              · exact hqb h2
            simp [magMulOpt, hqa, hqb, hmul]
          | some qc => simp [magMulOpt, Rat.mul_assoc]

public theorem magPowOpt_nonneg {a : Option Rat} (ha : ∀ q, a = some q → 0 ≤ q) (e : Nat) :
    ∀ q, magPowOpt a e = some q → 0 ≤ q := by
  unfold magPowOpt
  split
  · intro q hq; cases hq; decide
  · cases a with
    | none => intro q hq; cases hq
    | some qa =>
      intro q hq; cases hq; exact Rat.pow_nonneg (ha qa rfl)

public theorem magMulOpt_nonneg {a b : Option Rat}
    (ha : ∀ q, a = some q → 0 ≤ q) (hb : ∀ q, b = some q → 0 ≤ q) :
    ∀ q, magMulOpt a b = some q → 0 ≤ q := by
  cases a with
  | none =>
    cases b with
    | none => intro q hq; cases hq
    | some qb =>
      by_cases h0 : qb = 0
      · subst h0; intro q hq; simp [magMulOpt] at hq; subst hq; decide
      · intro q hq; simp [magMulOpt, h0] at hq
  | some qa =>
    cases b with
    | none =>
      by_cases h0 : qa = 0
      · subst h0; intro q hq; simp [magMulOpt] at hq; subst hq; decide
      · intro q hq; simp [magMulOpt, h0] at hq
    | some qb =>
      intro q hq; simp [magMulOpt] at hq; subst hq; exact Rat.mul_nonneg (ha qa rfl) (hb qb rfl)

public theorem magPowOpt_mono {a b : Option Rat} (e : Nat)
    (ha : ∀ q, a = some q → 0 ≤ q) (hb : ∀ q, b = some q → 0 ≤ q) (hle : magLe a b) :
    magLe (magPowOpt a e) (magPowOpt b e) := by
  unfold magPowOpt
  split
  · exact magLe_refl _
  · rename_i hene
    cases a with
    | none => cases b with
      | none => trivial
      | some _ => cases hle
    | some qa => cases b with
      | none => trivial
      | some qb =>
        simp only [magLe] at hle ⊢
        have hqa := ha qa rfl
        clear ha hb hene
        induction e with
        | zero => simp [Rat.pow_zero]
        | succ k ih =>
          rw [Rat.pow_succ, Rat.pow_succ]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hqa)
            (Rat.mul_le_mul_of_nonneg_left hle (Rat.pow_nonneg (Rat.le_trans hqa hle)))

public theorem magPowOpt_step (x : Option Rat) {e : Nat} (he : 0 < e) :
    magPowOpt x e =
      magMulOpt (if e % 2 = 1 then x else some 1) (magPowOpt (magMulOpt x x) (e / 2)) := by
  have hene : e ≠ 0 := by omega
  cases x with
  | none =>
    unfold magPowOpt
    by_cases hodd : e % 2 = 1
    · by_cases hhalf : e / 2 = 0 <;> simp [hene, hodd, hhalf, magMulOpt]
    · have hhalf : e / 2 ≠ 0 := by omega
      simp [hene, hodd, hhalf, magMulOpt]
  | some q =>
    have hpow_add : ∀ m n : Nat, q ^ (m + n) = q ^ m * q ^ n := by
      intro m n; induction n with
      | zero => simp
      | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]
    have hpow_mul2 : ∀ k : Nat, (q * q) ^ k = q ^ (2 * k) := by
      intro k; induction k with
      | zero => simp
      | succ j ih =>
        rw [Rat.pow_succ, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
          Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
    unfold magPowOpt
    by_cases hodd : e % 2 = 1
    · by_cases hhalf : e / 2 = 0
      · have he1 : e = 1 := by omega
        subst he1; simp [magMulOpt]
      · simp only [hene, ↓reduceIte, hodd, hhalf, magMulOpt]
        congr 1
        rw [hpow_mul2]
        have h1 : q * q ^ (2 * (e / 2)) = q ^ 1 * q ^ (2 * (e / 2)) := by rw [Rat.pow_one]
        rw [h1, ← hpow_add, show 1 + 2 * (e / 2) = e by omega]
    · have hhalf : e / 2 ≠ 0 := by omega
      simp only [hene, ↓reduceIte, hodd, hhalf, magMulOpt, Rat.one_mul]
      congr 1
      rw [hpow_mul2, show 2 * (e / 2) = e by omega]

public theorem mag_lt_one_iff_exp_le_zero {xm : Nat} {xe : Int}
    (hlo : magLimbMin ≤ xm) (hhi : xm < magLimbTop) :
    dyadicVal (xm : Int) (xe - 30) < 1 ↔ xe ≤ 0 := by
  have h1 : (1 : Rat) = dyadicVal (magLimbMin : Int) (1 - 30) := dyadicVal_one_eq.symm
  rw [h1]
  constructor
  · intro hlt
    by_cases h : xe ≤ 0
    · exact h
    · have ha : dyadicVal (magLimbMin : Int) (1 - 30) ≤ dyadicVal (magLimbMin : Int) (xe - 30) :=
        dyadicVal_mono_exp (by unfold magLimbMin; omega) (by omega)
      have hb : dyadicVal (magLimbMin : Int) (xe - 30) ≤ dyadicVal (xm : Int) (xe - 30) :=
        dyadicVal_mono_mant (by omega) _
      grind
  · intro hle
    exact magVal_lt_of_exp_lt hhi (Nat.le_refl _) (by omega)

public theorem magGeom_of_bounds {x d : Rat} {n : Nat} {num : Option Rat}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hd0 : 0 < d) (hdle : d ≤ 1 - x)
    (hnum : magLe (some (x ^ n)) num) :
    magLe (some (x ^ n / (1 - x))) (magDivOpt num (some d)) := by
  cases num with
  | none => simp [magDivOpt, magLe]
  | some qn =>
    have hdne : d ≠ 0 := Rat.ne_of_gt hd0
    simp only [magDivOpt, hdne, ↓reduceIte, magLe] at hnum ⊢
    have h1mx : 0 < 1 - x := by grind
    have h1 : x ^ n / (1 - x) ≤ qn / (1 - x) := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hnum (Rat.le_of_lt (Rat.inv_pos.mpr h1mx))
    have h2 : qn / (1 - x) ≤ qn / d := by
      have hqn0 : 0 ≤ qn := Rat.le_trans (Rat.pow_nonneg hx0) hnum
      rw [Rat.div_def, Rat.div_def]
      have hinv : (1 - x)⁻¹ ≤ d⁻¹ := by
        have hstep := Rat.mul_le_mul_of_nonneg_left hdle (Rat.le_of_lt (Rat.inv_pos.mpr hd0))
        rw [Rat.inv_mul_cancel d hdne] at hstep
        have hstep2 := Rat.mul_le_mul_of_nonneg_right hstep (Rat.le_of_lt (Rat.inv_pos.mpr h1mx))
        rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel (1 - x) (Rat.ne_of_gt h1mx),
          Rat.mul_one] at hstep2
        exact hstep2
      exact Rat.mul_le_mul_of_nonneg_left hinv hqn0
    exact Rat.le_trans h1 h2

public theorem bv64_sdiv2_even {a : BitVec 64}
    (hb : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (heven : a &&& 1#64 = 0#64) :
    2 * (a.sdiv 2#64).toInt = a.toInt := by
  have hmod2 : a.toInt % 2 = 0 := by
    have h1 := congrArg BitVec.toNat heven
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hte : a.toInt.tdiv 2 = a.toInt / 2 := by
    cases h : a.toInt with
    | ofNat n => rfl
    | negSucc n =>
      rw [h] at hmod2
      change -(↑(n + 1) / (2 : Nat) : Int) = Int.negSucc n / 2
      omega
  have h2 : (2#64 : BitVec 64).toInt = 2 := by decide
  rw [BitVec.toInt_sdiv, h2, hte, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

public theorem bv64_sdiv2_odd {a : BitVec 64}
    (hb : -(2 ^ 61 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 61)
    (hodd : a &&& 1#64 ≠ 0#64) :
    2 * ((a - 1#64).sdiv 2#64).toInt + 1 = a.toInt := by
  have heven : (a - 1#64) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (a &&& 1#64).toNat = a.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hne : a.toNat % 2 ≠ 0 := by
      intro hz; apply hodd; apply BitVec.eq_of_toNat_eq; rw [h1, hz]; rfl
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
    have ha := a.isLt
    change (2 ^ 64 - 1 + a.toNat) % 2 ^ 64 % 2 = 0
    have hpos : 1 ≤ a.toNat := by omega
    have hmod : (2 ^ 64 - 1 + a.toNat) % 2 ^ 64 = a.toNat - 1 := by omega
    rw [hmod]; omega
  have ha1 : (a - 1#64).toInt = a.toInt - 1 := by
    rw [BitVec.toInt_sub, show (1#64 : BitVec 64).toInt = 1 from by decide,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have hb2 : -(2 ^ 61 : Int) ≤ (a - 1#64).toInt ∧ (a - 1#64).toInt ≤ 2 ^ 61 := by
    have ha_mod : a.toInt % 2 ≠ 0 := by
      have h1 : (a &&& 1#64).toNat = a.toNat % 2 := by
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hne : a.toNat % 2 ≠ 0 := by
        intro hz; apply hodd; apply BitVec.eq_of_toNat_eq; rw [h1, hz]; rfl
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    omega
  have h := bv64_sdiv2_even hb2 heven
  omega

/-! ## 5. Pre-Proved Constant & Step Lemmas (Zero Heavy `decide`/`omega` in WP Proofs) -/

public theorem bv64_sext32_0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
public theorem bv64_sext32_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
public theorem bv64_sext32_2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
public theorem bv64_sext32_15 : BitVec.signExtend 64 (15 : BitVec 32) = 15#64 := by decide
public theorem bv64_sext32_30 : BitVec.signExtend 64 (30 : BitVec 32) = 30#64 := by decide
public theorem bv64_sext32_31 : BitVec.signExtend 64 (31 : BitVec 32) = 31#64 := by decide
public theorem bv64_sext32_60 : BitVec.signExtend 64 (60 : BitVec 32) = 60#64 := by decide
public theorem bv64_sext32_64 : BitVec.signExtend 64 (64 : BitVec 32) = 64#64 := by decide

public theorem bv64_sext32_0_toInt : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := by decide
public theorem bv64_sext32_1_toInt : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := by decide
public theorem bv64_sext32_15_toInt :
    (BitVec.signExtend 64 (15 : BitVec 32)).toInt = 15 := by decide
public theorem bv64_sext32_30_toInt :
    (BitVec.signExtend 64 (30 : BitVec 32)).toInt = 30 := by decide
public theorem bv64_sext32_31_toInt :
    (BitVec.signExtend 64 (31 : BitVec 32)).toInt = 31 := by decide
public theorem bv64_sext32_60_toInt :
    (BitVec.signExtend 64 (60 : BitVec 32)).toInt = 60 := by decide

public theorem bv64_val_bound_toInt :
    (288230376151711744 : BitVec 64).toInt = magExpBound := by
  decide

public theorem bv64_val_neg_bound_toInt :
    ((0 : BitVec 64) - 288230376151711744).toInt = -magExpBound := by
  decide

public theorem bv64_val_neg_bound64_toInt :
    ((0 : BitVec 64) - 288230376151711744 - BitVec.signExtend 64 (64 : BitVec 32)).toInt =
      -magExpBound - 64 := by
  decide

public theorem magLimbMin_wf_underflow :
    MagWord.Wf (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744) := by
  refine Or.inr (Or.inr ⟨by decide, by decide, ?_, ?_⟩)
  · rw [bv64_val_neg_bound_toInt]; unfold magExpBound; omega
  · rw [bv64_val_neg_bound_toInt]; unfold magExpBound; omega

public theorem magLimbMin_val_underflow :
    MagWord.val (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744) =
      some (dyadicVal (magLimbMin : Int) (-magExpBound - 30)) := by
  unfold MagWord.val
  have hni : (536870912 : BitVec 64) ≠ magInfMan := by decide
  have hnz : (536870912 : BitVec 64) ≠ 0#64 := by decide
  have hmn : (536870912 : BitVec 64).toNat = magLimbMin := by decide
  simp only [hni, hnz, ↓reduceIte, hmn, bv64_val_neg_bound_toInt]

public theorem magLimbMax_wf_overflow :
    MagWord.Wf (1073741823 : BitVec 64) (288230376151711744 : BitVec 64) := by
  refine Or.inr (Or.inr ⟨by decide, by decide, ?_, ?_⟩)
  · rw [bv64_val_bound_toInt]; unfold magExpBound; omega
  · rw [bv64_val_bound_toInt]; unfold magExpBound; omega

public theorem magLimbMax_val_overflow :
    MagWord.val (1073741823 : BitVec 64) (288230376151711744 : BitVec 64) =
      some (dyadicVal ((magLimbTop - 1 : Nat) : Int) (magExpBound - 30)) := by
  unfold MagWord.val
  have hni : (1073741823 : BitVec 64) ≠ magInfMan := by decide
  have hnz : (1073741823 : BitVec 64) ≠ 0#64 := by decide
  have hmn : (1073741823 : BitVec 64).toNat = magLimbTop - 1 := by decide
  simp only [hni, hnz, ↓reduceIte, hmn, bv64_val_bound_toInt]

public theorem magWord_wf_val_of_norm {man exp : BitVec 64}
    (hlo : magLimbMin ≤ man.toNat) (hhi : man.toNat < magLimbTop)
    (helo : -magExpBound ≤ exp.toInt) (hehi : exp.toInt ≤ magExpBound) :
    MagWord.Wf man exp ∧
    MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) := by
  have hwf : MagWord.Wf man exp := Or.inr (Or.inr ⟨hlo, hhi, helo, hehi⟩)
  have hni : man ≠ magInfMan := fun h => by
    have := congrArg BitVec.toNat h
    have ht : magLimbTop = 0x40000000 := rfl
    have hi : magInfMan.toNat = 0xFFFFFFFF := rfl
    omega
  have hnz : man ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    have hl : magLimbMin = 0x20000000 := rfl
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  exact ⟨hwf, by unfold MagWord.val; simp [hni, hnz]⟩

public theorem bv64_bound_sub_toInt {xe : BitVec 64}
    (hlo : -magExpBound ≤ xe.toInt) (hhi : xe.toInt ≤ magExpBound) :
    ((288230376151711744 : BitVec 64) - xe).toInt = magExpBound - xe.toInt := by
  rw [bv64_toInt_sub_small
    (by rw [bv64_val_bound_toInt]; unfold magExpBound at *; omega)
    (by rw [bv64_val_bound_toInt]; unfold magExpBound at *; omega), bv64_val_bound_toInt]

public theorem bv64_neg_bound_sub_toInt {xe : BitVec 64}
    (hlo : -magExpBound ≤ xe.toInt) (hhi : xe.toInt ≤ magExpBound) :
    (((0 : BitVec 64) - 288230376151711744) - xe).toInt = -magExpBound - xe.toInt := by
  rw [bv64_toInt_sub_small
    (by rw [bv64_val_neg_bound_toInt]; unfold magExpBound at *; omega)
    (by rw [bv64_val_neg_bound_toInt]; unfold magExpBound at *; omega), bv64_val_neg_bound_toInt]

public theorem magMul2Exp_in_range {xm xe e : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop)
    (hlo : -magExpBound ≤ xe.toInt + e.toInt) (hhi : xe.toInt + e.toInt ≤ magExpBound)
    (hvx : MagWord.val xm xe = some (dyadicVal (xm.toNat : Int) (xe.toInt - 30))) :
    MagWord.Wf xm (xe + e) ∧
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) (MagWord.val xm (xe + e)) := by
  have hadd : (xe + e).toInt = xe.toInt + e.toInt :=
    bv64_toInt_add_small (by unfold magExpBound at *; omega) (by unfold magExpBound at *; omega)
  obtain ⟨hwf', hval'⟩ := magWord_wf_val_of_norm (exp := xe + e) hxl hxh (by omega) (by omega)
  have hpos := magVal_pos_of_norm (exp := xe) hxl hxh
  have hvne : dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≠ 0 := Rat.ne_of_gt hpos
  refine ⟨hwf', ?_⟩
  rw [hvx, hval', hadd]; simp only [magMul2ExpOpt, hvne, ↓reduceIte, magLe]
  rw [dyadicVal_mul, Int.mul_one, show (xe.toInt - 30) + e.toInt = xe.toInt + e.toInt - 30 by omega]
  exact Rat.le_refl

public theorem magMul2Exp_zero_exp {xm xe e : BitVec 64}
    (hhe : e.toInt = 0) :
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) (MagWord.val xm xe) := by
  rw [hhe]
  cases MagWord.val xm xe with
  | none => trivial
  | some q =>
    simp only [magMul2ExpOpt]
    split
    · rename_i hq; subst hq; exact magLe_refl _
    · rw [dyadicVal_one_zero, Rat.mul_one]; exact magLe_refl _

public theorem magMul2Exp_underflow_word {xm xe e : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop)
    (he : xe.toInt + e.toInt < -magExpBound)
    (hvx : MagWord.val xm xe = some (dyadicVal (xm.toNat : Int) (xe.toInt - 30))) :
    magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt)
      (MagWord.val (536870912 : BitVec 64) ((0 : BitVec 64) - 288230376151711744)) := by
  have hpos := magVal_pos_of_norm (exp := xe) hxl hxh
  have hvne : dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≠ 0 := Rat.ne_of_gt hpos
  rw [hvx, magLimbMin_val_underflow]; simp only [magMul2ExpOpt, hvne, ↓reduceIte, magLe]
  exact magMul2Exp_underflow_le hxh he

public theorem bv64_exp_diff_toNat {aex aey : BitVec 64}
    (h1 : -magExpBound ≤ aex.toInt) (h2 : aex.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ aey.toInt) (h4 : aey.toInt ≤ magExpBound)
    (hge : aey.toInt ≤ aex.toInt) :
    (aex - aey).toNat = (aex.toInt - aey.toInt).toNat ∧
    (aex - aey).toInt = aex.toInt - aey.toInt := by
  have hi : (aex - aey).toInt = aex.toInt - aey.toInt :=
    bv64_toInt_sub_small (by unfold magExpBound at *; omega) (by unfold magExpBound at *; omega)
  have hcond := (aex - aey).toInt_eq_toNat_cond
  unfold magExpBound at *; omega

public theorem bv64_exp_sub30_bounds {aex : BitVec 64}
    (h1 : -magExpBound ≤ aex.toInt) (h2 : aex.toInt ≤ magExpBound) :
    (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt = aex.toInt - 30 ∧
    -(2 ^ 60 : Int) ≤ (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt ∧
    (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have hs : (aex - BitVec.signExtend 64 (30 : BitVec 32)).toInt = aex.toInt - 30 := by
    rw [bv64_toInt_sub_small
      (by rw [bv64_sext32_30_toInt]; unfold magExpBound at *; omega)
      (by rw [bv64_sext32_30_toInt]; unfold magExpBound at *; omega), bv64_sext32_30_toInt]
  refine ⟨hs, by rw [hs]; unfold magExpBound at *; omega,
    by rw [hs]; unfold magExpBound at *; omega⟩

public theorem bv64_exp_add_sub60_bounds {xe ye : BitVec 64}
    (h1 : -magExpBound ≤ xe.toInt) (h2 : xe.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ ye.toInt) (h4 : ye.toInt ≤ magExpBound) :
    (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt = xe.toInt + ye.toInt - 60 ∧
    -(2 ^ 60 : Int) ≤ (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt ∧
    (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have ha : (xe + ye).toInt = xe.toInt + ye.toInt :=
    bv64_toInt_add_small (by unfold magExpBound at *; omega) (by unfold magExpBound at *; omega)
  have hs : (xe + ye - BitVec.signExtend 64 (60 : BitVec 32)).toInt = xe.toInt + ye.toInt - 60 := by
    rw [bv64_toInt_sub_small
      (by rw [ha, bv64_sext32_60_toInt]; unfold magExpBound at *; omega)
      (by rw [ha, bv64_sext32_60_toInt]; unfold magExpBound at *; omega), ha, bv64_sext32_60_toInt]
  refine ⟨hs, by rw [hs]; unfold magExpBound at *; omega,
    by rw [hs]; unfold magExpBound at *; omega⟩

public theorem bv64_exp_sub_sub31_bounds {xe ye : BitVec 64}
    (h1 : -magExpBound ≤ xe.toInt) (h2 : xe.toInt ≤ magExpBound)
    (h3 : -magExpBound ≤ ye.toInt) (h4 : ye.toInt ≤ magExpBound) :
    (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt = xe.toInt - ye.toInt - 31 ∧
    -(2 ^ 60 : Int) ≤ (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt ∧
    (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have ha : (xe - ye).toInt = xe.toInt - ye.toInt :=
    bv64_toInt_sub_small (by unfold magExpBound at *; omega) (by unfold magExpBound at *; omega)
  have hs : (xe - ye - BitVec.signExtend 64 (31 : BitVec 32)).toInt = xe.toInt - ye.toInt - 31 := by
    rw [bv64_toInt_sub_small
      (by rw [ha, bv64_sext32_31_toInt]; unfold magExpBound at *; omega)
      (by rw [ha, bv64_sext32_31_toInt]; unfold magExpBound at *; omega), ha, bv64_sext32_31_toInt]
  refine ⟨hs, by rw [hs]; unfold magExpBound at *; omega,
    by rw [hs]; unfold magExpBound at *; omega⟩

public theorem bv64_exp_sub15_bounds {kv : BitVec 64}
    (h1 : -(2 ^ 59 : Int) ≤ kv.toInt) (h2 : kv.toInt ≤ 2 ^ 59) :
    (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt = kv.toInt - 15 ∧
    -(2 ^ 60 : Int) ≤ (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt ∧
    (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt ≤ 2 ^ 60 := by
  have hs : (kv - BitVec.signExtend 64 (15 : BitVec 32)).toInt = kv.toInt - 15 := by
    rw [bv64_toInt_sub_small
      (by rw [bv64_sext32_15_toInt]; omega)
      (by rw [bv64_sext32_15_toInt]; omega), bv64_sext32_15_toInt]
  exact ⟨hs, by rw [hs]; omega, by rw [hs]; omega⟩

public theorem mag_isqrt_init_pos {u : BitVec 64}
    (huLo : 2 ^ 59 ≤ u.toNat) (huHi : u.toNat < 2 ^ 61) :
    let r0 : BitVec 64 := (1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)
    r0.toNat = 2 ^ 31 ∧ r0 ≠ 0#64 ∧
    0 < ((r0 + u / r0) >>> ((1 : BitVec 64).toNat % 64)).toNat := by
  have hr0Eq : ((1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)).toNat = 2 ^ 31 := by decide
  have hr0Ne : ((1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)) ≠ 0#64 := by decide
  refine ⟨hr0Eq, hr0Ne, ?_⟩
  let r0 : BitVec 64 := (1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)
  change 0 < ((r0 + u / r0) >>> ((1 : BitVec 64).toNat % 64)).toNat
  have hdiv : (u / r0).toNat = u.toNat / 2 ^ 31 := by rw [BitVec.toNat_udiv, hr0Eq]
  have hdivGe : 2 ^ 28 ≤ u.toNat / 2 ^ 31 := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos 31)]; omega
  have hdivLt : u.toNat / 2 ^ 31 < 2 ^ 30 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]; omega
  have hadd : (r0 + u / r0).toNat = 2 ^ 31 + u.toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, hr0Eq, hdiv, Nat.mod_eq_of_lt (by omega)]
  rw [show ((1 : BitVec 64).toNat % 64) = 1 by decide, bv64_shr_toNat_eq, hadd]; omega

public theorem mag_isqrt_loop1_step {u nc : BitVec 64}
    (huLo : 2 ^ 59 ≤ u.toNat) (huHi : u.toNat < 2 ^ 61)
    (hncPos : 0 < nc.toNat) (hncLe : nc.toNat ≤ 2 ^ 31) :
    nc ≠ 0#64 ∧ 0 < ((nc + u / nc) >>> ((1 : BitVec 64).toNat % 64)).toNat := by
  have hncNe : nc ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  refine ⟨hncNe, ?_⟩
  have hdivN : (u / nc).toNat = u.toNat / nc.toNat := BitVec.toNat_udiv ..
  have hdivGe : 2 ^ 28 ≤ u.toNat / nc.toNat := by
    rw [Nat.le_div_iff_mul_le hncPos]
    have : 2 ^ 28 * nc.toNat ≤ 2 ^ 28 * 2 ^ 31 := Nat.mul_le_mul_left _ hncLe
    omega
  have hdivLe : u.toNat / nc.toNat ≤ u.toNat := Nat.div_le_self ..
  have haddN : (nc + u / nc).toNat = nc.toNat + u.toNat / nc.toNat := by
    rw [BitVec.toNat_add, hdivN, Nat.mod_eq_of_lt (by omega)]
  rw [show ((1 : BitVec 64).toNat % 64) = 1 by decide, bv64_shr_toNat_eq, haddN]; omega

public theorem mag_isqrt_loop2_sq {rc : BitVec 64} (hrcLe : rc.toNat ≤ 2 ^ 31) :
    (rc + 1).toNat = rc.toNat + 1 ∧
    ((rc + 1) * (rc + 1)).toNat = (rc.toNat + 1) * (rc.toNat + 1) := by
  have hp1 : (rc + 1).toNat = rc.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hp1, ?_⟩
  rw [BitVec.toNat_mul, hp1, Nat.mod_eq_of_lt]
  have : (rc.toNat + 1) * (rc.toNat + 1) ≤ (2 ^ 31 + 1) * (2 ^ 31 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

public theorem mag_isqrt_loop2_lt {r u : Nat} (huHi : u < 2 ^ 61)
    (hle : (r + 1) * (r + 1) ≤ u) : r + 1 < 2 ^ 31 := by
  by_cases h : r + 1 < 2 ^ 31
  · exact h
  · have : 2 ^ 31 * 2 ^ 31 ≤ (r + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

public theorem mag_isqrt_loop3_sq {rc : BitVec 64} (hrcLe : rc.toNat ≤ 2 ^ 31) :
    (rc * rc).toNat = rc.toNat * rc.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
  have := Nat.mul_le_mul hrcLe hrcLe; omega

public theorem mag_isqrt_loop3_pos {r u : Nat} (huLo : 2 ^ 59 ≤ u) (hgt : u < r * r) :
    1 ≤ r := by
  by_cases h : 1 ≤ r
  · exact h
  · have h0 : r = 0 := by omega
    rw [h0] at hgt; omega

public theorem mag_isqrt_loop3_lt {r u : Nat} (huHi : u < 2 ^ 61) (hrLe : r ≤ 2 ^ 31)
    (hle : r * r ≤ u) : r < 2 ^ 31 := by
  by_cases h : r < 2 ^ 31
  · exact h
  · have heq : r = 2 ^ 31 := by omega
    rw [heq] at hle; omega

public theorem mag_isqrt_final_lt_bound {r u : Nat} (huHi : u < 2 ^ 61) (hrLt : r < 2 ^ 31)
    (hlt : r * r < u) : r + 1 < 2 ^ 31 := by
  by_cases h : r + 1 < 2 ^ 31
  · exact h
  · have heq : r = 2 ^ 31 - 1 := by omega
    rw [heq] at hlt; omega

public theorem mag_isqrt_final_ge_prev {r u : Nat} (huLo : 2 ^ 59 ≤ u)
    (hle : r * r ≤ u) (hge : u ≤ r * r) : (r - 1) * (r - 1) < u := by
  have hrPos : 1 ≤ r := by
    by_cases h : 1 ≤ r
    · exact h
    · have h0 : r = 0 := by omega
      rw [h0] at hge; omega
  have hlt : (r - 1) * (r - 1) < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  omega

public theorem mag_sqrt_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab ha)
    (Rat.mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))

public theorem mag_mul_prod_toNat {xm ym : BitVec 64}
    (hxh : xm.toNat < magLimbTop) (hyh : ym.toNat < magLimbTop) :
    (xm * ym).toNat = xm.toNat * ym.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
  have h1 : xm.toNat * ym.toNat < magLimbTop * magLimbTop := Nat.mul_lt_mul_of_lt_of_lt hxh hyh
  have h2 : magLimbTop * magLimbTop < 2 ^ 64 := by unfold magLimbTop; omega
  omega

public theorem mag_div_num_and_q_bounds {xm ym : BitVec 64}
    (hxh : xm.toNat < magLimbTop) (hyl : magLimbMin ≤ ym.toNat) :
    0 < ym.toNat ∧
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 ∧
    xm.toNat * 2 ^ 31 / ym.toNat < 2 ^ 33 := by
  have hymPos : 0 < ym.toNat := by unfold magLimbMin at hyl; omega
  have hnum : (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 := by
    rw [show ((31 : BitVec 64).toNat % 64) = 31 by decide]
    exact bv64_shl_toNat_eq (by unfold magLimbTop at hxh; omega)
  have hq : xm.toNat * 2 ^ 31 / ym.toNat < 2 ^ 33 := by
    rw [Nat.div_lt_iff_lt_mul hymPos]
    have h1 : xm.toNat * 2 ^ 31 < magLimbTop * 2 ^ 31 :=
      Nat.mul_lt_mul_of_pos_right hxh (Nat.two_pow_pos 31)
    have h2 : 2 ^ 33 * magLimbMin ≤ 2 ^ 33 * ym.toNat := Nat.mul_le_mul_left _ hyl
    have h3 : magLimbTop * 2 ^ 31 ≤ 2 ^ 33 * magLimbMin := by
      unfold magLimbTop magLimbMin; omega
    omega
  exact ⟨hymPos, hnum, hq⟩

public theorem mag_sqrt_u_even {xm : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop) :
    (xm <<< ((30 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 30 ∧
    2 ^ 59 ≤ (xm <<< ((30 : BitVec 64).toNat % 64)).toNat ∧
    (xm <<< ((30 : BitVec 64).toNat % 64)).toNat < 2 ^ 61 := by
  have hu : (xm <<< ((30 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 30 := by
    rw [show ((30 : BitVec 64).toNat % 64) = 30 by decide]
    exact bv64_shl_toNat_eq (by unfold magLimbTop at hxh; omega)
  refine ⟨hu, ?_, ?_⟩ <;> (rw [hu]; unfold magLimbMin magLimbTop at *; omega)

public theorem mag_sqrt_u_odd {xm : BitVec 64}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop) :
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 ∧
    2 ^ 59 ≤ (xm <<< ((31 : BitVec 64).toNat % 64)).toNat ∧
    (xm <<< ((31 : BitVec 64).toNat % 64)).toNat < 2 ^ 61 := by
  have hu : (xm <<< ((31 : BitVec 64).toNat % 64)).toNat = xm.toNat * 2 ^ 31 := by
    rw [show ((31 : BitVec 64).toNat % 64) = 31 by decide]
    exact bv64_shl_toNat_eq (by unfold magLimbTop at hxh; omega)
  refine ⟨hu, ?_, ?_⟩ <;> (rw [hu]; unfold magLimbMin magLimbTop at *; omega)

public theorem mag_add_carry_shift (e : Int) :
    dyadicVal (magLimbTop : Int) (e - 30) = dyadicVal (magLimbMin : Int) (e + 1 - 30) := by
  have ht : (magLimbTop : Int) = ((magLimbMin * 2 ^ 1 : Nat) : Int) := by decide
  rw [ht, show e - 30 = (e + 1 - 30) - (1 : Nat) by omega]
  exact dyadicVal_shift_left magLimbMin 1 _

public theorem mag_sum_small_toNat {ax ay inc : BitVec 64} {d : Nat}
    (haxH : ax.toNat < magLimbTop) (hayH : ay.toNat < magLimbTop) (hd : d < 30)
    (hinc : inc.toNat = if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) :
    (ax + (ay >>> (d % 64)) + inc).toNat =
      ax.toNat + ay.toNat / 2 ^ d + if ay.toNat % 2 ^ d ≠ 0 then 1 else 0 := by
  have hyhi : (ay >>> (d % 64)).toNat = ay.toNat / 2 ^ d := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact bv64_shr_toNat_eq ay d
  have hdivLe : ay.toNat / 2 ^ d ≤ ay.toNat := Nat.div_le_self ..
  have hincLe : (if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) ≤ 1 := by split <;> omega
  rw [BitVec.toNat_add, BitVec.toNat_add, hyhi, hinc]
  have hb1 : ax.toNat + ay.toNat / 2 ^ d < 2 ^ 64 := by unfold magLimbTop at *; omega
  rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt (by unfold magLimbTop at *; omega)]

public theorem mag_yup_small_toNat {ay inc : BitVec 64} {d : Nat}
    (hayH : ay.toNat < magLimbTop) (hd : d < 30)
    (hinc : inc.toNat = if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) :
    ((ay >>> (d % 64)) + inc).toNat =
      ay.toNat / 2 ^ d + if ay.toNat % 2 ^ d ≠ 0 then 1 else 0 := by
  have hyhi : (ay >>> (d % 64)).toNat = ay.toNat / 2 ^ d := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact bv64_shr_toNat_eq ay d
  have hdivLe : ay.toNat / 2 ^ d ≤ ay.toNat := Nat.div_le_self ..
  have hincLe : (if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) ≤ 1 := by split <;> omega
  rw [BitVec.toNat_add, hyhi, hinc, Nat.mod_eq_of_lt (by unfold magLimbTop at *; omega)]

end LeanQbe.T.Examples.Flint.Proofs
