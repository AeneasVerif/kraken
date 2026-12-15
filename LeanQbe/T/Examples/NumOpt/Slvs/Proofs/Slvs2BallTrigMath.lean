/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigMath
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import LeanQbe.T.Examples.Flint.Proofs.RealTransTrig
import LeanQbe.T.Examples.Flint.Proofs.RealTransAtan
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2BallTrigMath`: Pure Mathematical Soundness for Pure-GPR `BrepFb64` Trig

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical soundness theorems supporting every pure-GPR
transcendental primitive in `slvs2_krawczyk_checker.h`:

1. **Machin-Certified 114-Bit & 59-Bit `pi/2` Constants**:
   - `machin_pih_114_bounds`, `machin_pih_h2_in_ball`, `machin_pih_59_bounds`.
2. **Exact Integer Quadrant Rotation**:
   - `cSin_cCos_add_int_half_pi` for arbitrary `k : Int`, plus `bv64_and3_eq_toInt_emod4`.
3. **10-Term Alternating Leibniz Taylor Bounds**:
   - `slvs2_sin_taylor_tail`, `slvs2_cos_taylor_tail` on `|u| < 1`,
   - `slvs2_atan_halve4_id` (`cAtan x = 16 * cAtanHalf (halve^4 x)`),
   - `slvs2_atan_taylor_real` (continuous extension of `rt_cAtanHalf_ofRat_tail` to ALL `t : CReal`
     with `|t| ≤ 1/2`).
4. **`BrepFb64` Pure-GPR Trig Helper Soundness**:
   - `slvs2_ball_mid_lt_one_of_clz`, `slvs2_ball_err_from_abs_sound`,
     `slvs2_ball_hull_sound`, `slvs2_ball_abs_lt_one_sound`, `slvs2_ball_unit_interval_encloses`,
     `slvs2_sin_cos_widen_encloses`, `slvs2_asin_endpoint_hull_encloses`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

/-! ## 1. Machin-Certified 114-Bit & 59-Bit `pi/2` Constant Bounds -/

@[expose] public def slvs2PihSum114 : Int :=
  215888603272 * 2 ^ 77 + 96840404044 * 2 ^ 39 + 219384907489

private def scaledAtanStep (num denBase : Nat) (scale : Nat) (i : Nat) (acc : Int × Int) :
    Int × Int :=
  let d := (2 * i + 1) * denBase ^ (2 * i + 1)
  let q : Int := Int.ofNat ((num * scale) / d)
  if i % 2 == 0 then (acc.1 + q, acc.2 + (q + 1))
  else (acc.1 - (q + 1), acc.2 - q)

private def scaledAtanBounds (num denBase : Nat) (scale : Nat) : Nat → Int × Int
  | 0 => (0, 0)
  | n + 1 => scaledAtanStep num denBase scale n (scaledAtanBounds num denBase scale n)

private theorem rat_natCast_pow (a k : Nat) : ((a ^ k : Nat) : Rat) = (a : Rat) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]

private theorem rat_abs_of_nonpos {q : Rat} (hq : q ≤ 0) : q.abs = -q := by
  have h1 : 0 ≤ -q := by grind
  have h2 := Rat.abs_of_nonneg h1
  rw [show (-q).abs = q.abs by unfold Rat.abs; grind] at h2
  exact h2

private theorem rat_div_nat_bounds (n d : Nat) (hd : 0 < d) :
    ((n / d : Nat) : Rat) ≤ (n : Rat) / (d : Rat) ∧
    (n : Rat) / (d : Rat) ≤ ((n / d + 1 : Nat) : Rat) := by
  have hdPos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
  have hInvPos : (0 : Rat) < ((d : Rat))⁻¹ := Rat.inv_pos.mpr hdPos
  have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
  have h2 : n ≤ (n / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := n) hd
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hr1 : ((n / d : Nat) : Rat) * (d : Rat) ≤ (n : Rat) := by
    rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr h1
  have hr2 : (n : Rat) ≤ ((n / d + 1 : Nat) : Rat) * (d : Rat) := by
    rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr h2
  have hm1 := Rat.mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hInvPos)
  have hm2 := Rat.mul_le_mul_of_nonneg_right hr2 (Rat.le_of_lt hInvPos)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdPos), Rat.mul_one, ← Rat.div_def] at hm1
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdPos), Rat.mul_one, ← Rat.div_def] at hm2
  exact ⟨hm1, hm2⟩

private theorem rat_inv_nat_pow (d k : Nat) :
    ((1 : Rat) / (d : Rat)) ^ k = 1 / ((d ^ k : Nat) : Rat) := by
  induction k with
  | zero => simp [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ, ih, Nat.pow_succ, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      Rat.inv_mul_rev, Rat.mul_comm]

private theorem rat_intCast_ofNat (n : Nat) : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by
  rw [Int.ofNat_eq_natCast, Rat.intCast_natCast]

private theorem scaledAtanBounds_sound (num denBase scale : Nat) (hden : 0 < denBase)
    (hscale : 0 < scale) :
    ∀ n : Nat,
      let b := scaledAtanBounds num denBase scale n
      (b.1 : Rat) / (scale : Rat) ≤ (num : Rat) * rtAtanSum (1 / (denBase : Rat)) n ∧
      (num : Rat) * rtAtanSum (1 / (denBase : Rat)) n ≤ (b.2 : Rat) / (scale : Rat)
  | 0 => by
    simp only [scaledAtanBounds, rtAtanSum, ratSum, Rat.mul_zero]
    rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul]
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | n + 1 => by
    have ih := scaledAtanBounds_sound num denBase scale hden hscale n
    have hsPos : (0 : Rat) < (scale : Rat) := Rat.natCast_pos.mpr hscale
    have hsNe : (scale : Rat) ≠ 0 := Rat.ne_of_gt hsPos
    let d := (2 * n + 1) * denBase ^ (2 * n + 1)
    have hdPos : 0 < d := Nat.mul_pos (by omega) (Nat.pow_pos hden)
    have hq := rat_div_nat_bounds (num * scale) d hdPos
    have hterm : (num : Rat) * ((1 / (denBase : Rat)) ^ (2 * n + 1) / ((2 * n + 1 : Nat) : Rat)) =
        ((num * scale : Nat) : Rat) / (d : Rat) / (scale : Rat) := by
      rw [rat_inv_nat_pow, Rat.natCast_mul]
      dsimp only [d]; rw [Rat.natCast_mul]
      have hdm : (1 : Rat) / ((denBase ^ (2 * n + 1) : Nat) : Rat) / ((2 * n + 1 : Nat) : Rat) =
          1 / (((2 * n + 1 : Nat) : Rat) * ((denBase ^ (2 * n + 1) : Nat) : Rat)) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
          Rat.inv_mul_rev, Rat.mul_comm]
      rw [hdm, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
      have hcan : (num : Rat) * (scale : Rat) *
          (((2 * n + 1 : Nat) : Rat) * ((denBase ^ (2 * n + 1) : Nat) : Rat))⁻¹ * (scale : Rat)⁻¹ =
          (num : Rat) * (((2 * n + 1 : Nat) : Rat) * ((denBase ^ (2 * n + 1) : Nat) : Rat))⁻¹ *
            ((scale : Rat) * (scale : Rat)⁻¹) := by grind
      rw [hcan, Rat.mul_inv_cancel _ hsNe, Rat.mul_one]
    have hsumSucc : rtAtanSum (1 / (denBase : Rat)) (n + 1) =
        rtAtanSum (1 / (denBase : Rat)) n +
        (if n % 2 = 1 then (-1 : Rat) else 1) * (1 / (denBase : Rat)) ^ (2 * n + 1) /
          ((2 * n + 1 : Nat) : Rat) := rfl
    have hqLo : (((num * scale) / d : Nat) : Rat) / (scale : Rat) ≤
        ((num * scale : Nat) : Rat) / (d : Rat) / (scale : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hq.1 (Rat.le_of_lt (Rat.inv_pos.mpr hsPos))
    have hqHi : ((num * scale : Nat) : Rat) / (d : Rat) / (scale : Rat) ≤
        (((num * scale) / d + 1 : Nat) : Rat) / (scale : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hq.2 (Rat.le_of_lt (Rat.inv_pos.mpr hsPos))
    rw [← hterm] at hqLo hqHi
    unfold scaledAtanBounds scaledAtanStep
    dsimp only
    rw [hsumSucc, Rat.mul_add]
    have hq1 : ((Int.ofNat ((num * scale) / d) : Int) : Rat) = (((num * scale) / d : Nat) : Rat) :=
      rat_intCast_ofNat _
    have hq2 : ((Int.ofNat ((num * scale) / d) + 1 : Int) : Rat) =
        (((num * scale) / d + 1 : Nat) : Rat) := by
      rw [Rat.intCast_add, hq1, Rat.natCast_add]; rfl
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · have hbe : (n % 2 == 0) = true := by simp [hev]
      have hne1 : ¬ n % 2 = 1 := by omega
      simp only [hbe, ↓reduceIte, hne1, Rat.one_mul]
      rw [Rat.intCast_add, Rat.intCast_add, hq1, hq2]
      simp only [Rat.div_def] at ih hqLo hqHi ⊢
      grind
    · have hbe : (n % 2 == 0) = false := by simp [hodd]
      rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte, hodd]
      have hnegT : (num : Rat) *
          (-1 * (1 / (denBase : Rat)) ^ (2 * n + 1) / ((2 * n + 1 : Nat) : Rat)) =
          -((num : Rat) * ((1 / (denBase : Rat)) ^ (2 * n + 1) / ((2 * n + 1 : Nat) : Rat))) := by
        grind
      rw [hnegT, Rat.intCast_sub, Rat.intCast_sub, hq1, hq2]
      simp only [Rat.div_def] at ih hqLo hqHi ⊢
      grind

private theorem scaledAtanTail_le (num denBase scale k : Nat) (hden : 0 < denBase)
    (hscale : 0 < scale) :
    let d := (2 * k + 1) * denBase ^ (2 * k + 1)
    let t := (num * scale) / d + 1
    (num : Rat) * ((1 / (denBase : Rat)).abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
      (t : Rat) / (scale : Rat) := by
  intro d t
  have hsPos : (0 : Rat) < (scale : Rat) := Rat.natCast_pos.mpr hscale
  have hsNe : (scale : Rat) ≠ 0 := Rat.ne_of_gt hsPos
  have hdPos : 0 < d := Nat.mul_pos (by omega) (Nat.pow_pos hden)
  have habs : (1 / (denBase : Rat)).abs = 1 / (denBase : Rat) := by
    apply Rat.abs_of_nonneg
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hden))
  rw [habs, rat_inv_nat_pow]
  have hterm : (num : Rat) *
      (1 / ((denBase ^ (2 * k + 1) : Nat) : Rat) / ((2 * k + 1 : Nat) : Rat)) =
      ((num * scale : Nat) : Rat) / (d : Rat) / (scale : Rat) := by
    rw [Rat.natCast_mul]
    dsimp only [d]; rw [Rat.natCast_mul]
    have hdm : (1 : Rat) / ((denBase ^ (2 * k + 1) : Nat) : Rat) / ((2 * k + 1 : Nat) : Rat) =
        1 / (((2 * k + 1 : Nat) : Rat) * ((denBase ^ (2 * k + 1) : Nat) : Rat)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
        Rat.inv_mul_rev, Rat.mul_comm]
    rw [hdm, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
    have hcan : (num : Rat) * (scale : Rat) *
        (((2 * k + 1 : Nat) : Rat) * ((denBase ^ (2 * k + 1) : Nat) : Rat))⁻¹ * (scale : Rat)⁻¹ =
        (num : Rat) * (((2 * k + 1 : Nat) : Rat) * ((denBase ^ (2 * k + 1) : Nat) : Rat))⁻¹ *
          ((scale : Rat) * (scale : Rat)⁻¹) := by grind
    rw [hcan, Rat.mul_inv_cancel _ hsNe, Rat.mul_one]
  rw [hterm]
  exact Rat.mul_le_mul_of_nonneg_right (rat_div_nat_bounds (num * scale) d hdPos).2
    (Rat.le_of_lt (Rat.inv_pos.mpr hsPos))

private def machinScale : Nat := 2 ^ 130
private def machinB5 : Int × Int := scaledAtanBounds 8 5 machinScale 26
private def machinB239 : Int × Int := scaledAtanBounds 2 239 machinScale 8
private def machinT5 : Int := Int.ofNat ((8 * machinScale) / (53 * 5 ^ 53) + 1)
private def machinT239 : Int := Int.ofNat ((2 * machinScale) / (17 * 239 ^ 17) + 1)
private def machinPi2Lo : Int := machinB5.1 - machinT5 - machinB239.2 - machinT239
private def machinPi2Hi : Int := machinB5.2 + machinT5 - machinB239.1 + machinT239

private theorem machin_int_check_lo : (slvs2PihSum114 - 1) * 2 ^ 16 ≤ machinPi2Lo := by decide
private theorem machin_int_check_hi : machinPi2Hi ≤ (slvs2PihSum114 + 1) * 2 ^ 16 := by decide
private theorem machin_int_check_59_lo :
    (905502432259640355 - 1 : Int) * 2 ^ 55 ≤ slvs2PihSum114 - 1 := by decide
private theorem machin_int_check_59_hi :
    slvs2PihSum114 + 1 ≤ (905502432259640355 + 1 : Int) * 2 ^ 55 := by decide

private theorem dyadicVal_neg_nat (m : Int) (k : Nat) :
    dyadicVal m (-Int.ofNat k) = (m : Rat) / ((2 ^ k : Nat) : Rat) := by
  by_cases hk : k = 0
  · subst hk
    have h1 : dyadicVal m (-Int.ofNat 0) = (m : Rat) * (2 : Rat) ^ 0 := rfl
    rw [h1, Rat.pow_zero, Nat.pow_zero, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · unfold dyadicVal
    have hnot : ¬ (0 : Int) ≤ -Int.ofNat k := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hto : (-(-Int.ofNat k)).toNat = k := by
      rw [Int.neg_neg]; rfl
    rw [ite_eq_right hnot, hto, rat_natCast_pow]; rfl

public section

/-- **114-Bit Machin-Certified `pi/2` Enclosure**:
certifies the exact 3-part decomposition `H0 + H1 + (H2 ± 1) * 2^-114` in
`slvs2_krawczyk_checker.h`. -/
theorem machin_pih_114_bounds :
    CReal.ofRat (dyadicVal (slvs2PihSum114 - 1) (-114)) ≤ CReal.ofRat (1 / 2) * cPi ∧
    CReal.ofRat (1 / 2) * cPi ≤ CReal.ofRat (dyadicVal (slvs2PihSum114 + 1) (-114)) := by
  have hsPos : 0 < machinScale := Nat.two_pow_pos 130
  have h5tail := rt_cAtanHalf_ofRat_tail realRefSpec (m := 1 / 5)
    (by rw [Rat.abs_of_nonneg (by grind)]; grind) (k := 26) (by decide)
  have h239tail := rt_cAtanHalf_ofRat_tail realRefSpec (m := 1 / 239)
    (by rw [Rat.abs_of_nonneg (by grind)]; grind) (k := 8) (by decide)
  have h5sum := scaledAtanBounds_sound 8 5 machinScale (by decide) hsPos 26
  have h239sum := scaledAtanBounds_sound 2 239 machinScale (by decide) hsPos 8
  have h5t := scaledAtanTail_le 8 5 machinScale 26 (by decide) hsPos
  have h239t := scaledAtanTail_le 2 239 machinScale 8 (by decide) hsPos
  have h8nn : (0 : CReal) ≤ CReal.ofRat 8 := (CReal.ofRat_le_iff 0 8).mpr (by decide)
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h8a5_lo := CReal.mul_le_mul_of_nonneg_left h5tail.1 h8nn
  have h8a5_hi := CReal.mul_le_mul_of_nonneg_left h5tail.2 h8nn
  have h2a239_lo := CReal.mul_le_mul_of_nonneg_left h239tail.1 h2nn
  have h2a239_hi := CReal.mul_le_mul_of_nonneg_left h239tail.2 h2nn
  rw [← CReal.ofRat_mul] at h8a5_lo h8a5_hi h2a239_lo h2a239_hi
  have hpi2 : CReal.ofRat (1 / 2) * cPi =
      CReal.ofRat 8 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 2 * cAtanHalf (CReal.ofRat (1 / 239)) := by
    rw [realRefSpec.cPi_def_eq]; grind
  have hrat_lo : (machinPi2Lo : Rat) / (machinScale : Rat) ≤
      8 * (rtAtanSum (1 / 5) 26 - (1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat)) -
      2 * (rtAtanSum (1 / 239) 8 + (1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat)) := by
    have h1 : (machinB5.1 : Rat) / (machinScale : Rat) ≤ (8 : Rat) * rtAtanSum (1 / 5) 26 := h5sum.1
    have h2 : (8 : Rat) * ((1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat)) ≤
        (machinT5 : Rat) / (machinScale : Rat) := by
      dsimp only [machinT5]; rw [rat_intCast_ofNat]; exact h5t
    have h3 : (2 : Rat) * rtAtanSum (1 / 239) 8 ≤ (machinB239.2 : Rat) / (machinScale : Rat) :=
      h239sum.2
    have h4 : (2 : Rat) * ((1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat)) ≤
        (machinT239 : Rat) / (machinScale : Rat) := by
      dsimp only [machinT239]; rw [rat_intCast_ofNat]; exact h239t
    dsimp only [machinPi2Lo]
    rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.div_def]
    rw [Rat.div_def] at h1 h2 h3 h4
    grind
  have hrat_hi :
      8 * (rtAtanSum (1 / 5) 26 + (1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat)) -
      2 * (rtAtanSum (1 / 239) 8 - (1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat)) ≤
      (machinPi2Hi : Rat) / (machinScale : Rat) := by
    have h1 : (8 : Rat) * rtAtanSum (1 / 5) 26 ≤ (machinB5.2 : Rat) / (machinScale : Rat) := h5sum.2
    have h2 : (8 : Rat) * ((1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat)) ≤
        (machinT5 : Rat) / (machinScale : Rat) := by
      dsimp only [machinT5]; rw [rat_intCast_ofNat]; exact h5t
    have h3 : (machinB239.1 : Rat) / (machinScale : Rat) ≤ (2 : Rat) * rtAtanSum (1 / 239) 8 :=
      h239sum.1
    have h4 : (2 : Rat) * ((1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat)) ≤
        (machinT239 : Rat) / (machinScale : Rat) := by
      dsimp only [machinT239]; rw [rat_intCast_ofNat]; exact h239t
    dsimp only [machinPi2Hi]
    rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_add, Rat.div_def]
    rw [Rat.div_def] at h1 h2 h3 h4
    grind
  have hscale_lo : dyadicVal (slvs2PihSum114 - 1) (-114) ≤
      (machinPi2Lo : Rat) / (machinScale : Rat) := by
    rw [show (-114 : Int) = -Int.ofNat 114 from rfl, dyadicVal_neg_nat]
    have h130 : ((2 ^ 130 : Nat) : Rat) = ((2 ^ 114 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Nat.pow_add]
    have hmul : (((slvs2PihSum114 - 1) * 2 ^ 16 : Int) : Rat) ≤ (machinPi2Lo : Rat) :=
      Rat.intCast_le_intCast.mpr machin_int_check_lo
    dsimp only [machinScale]; rw [h130]
    have h216 : ((2 ^ 16 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
    have hrew : ((slvs2PihSum114 - 1 : Int) : Rat) / ((2 ^ 114 : Nat) : Rat) =
        (((slvs2PihSum114 - 1) * 2 ^ 16 : Int) : Rat) /
          (((2 ^ 114 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)) := by
      rw [Rat.intCast_mul, show ((2 ^ 16 : Int) : Rat) = ((2 ^ 16 : Nat) : Rat) by decide]
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      have : ((slvs2PihSum114 - 1 : Int) : Rat) * ((2 ^ 16 : Nat) : Rat) *
          (((2 ^ 16 : Nat) : Rat)⁻¹ * ((2 ^ 114 : Nat) : Rat)⁻¹) =
          ((slvs2PihSum114 - 1 : Int) : Rat) * ((2 ^ 114 : Nat) : Rat)⁻¹ *
            (((2 ^ 16 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ h216, Rat.mul_one]
    rw [hrew]
    exact Rat.mul_le_mul_of_nonneg_right hmul
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos 114))
        (Rat.natCast_pos.mpr (by decide)))))
  have hscale_hi : (machinPi2Hi : Rat) / (machinScale : Rat) ≤
      dyadicVal (slvs2PihSum114 + 1) (-114) := by
    rw [show (-114 : Int) = -Int.ofNat 114 from rfl, dyadicVal_neg_nat]
    have h130 : ((2 ^ 130 : Nat) : Rat) = ((2 ^ 114 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Nat.pow_add]
    have hmul : (machinPi2Hi : Rat) ≤ (((slvs2PihSum114 + 1) * 2 ^ 16 : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr machin_int_check_hi
    dsimp only [machinScale]; rw [h130]
    have h216 : ((2 ^ 16 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
    have hrew : ((slvs2PihSum114 + 1 : Int) : Rat) / ((2 ^ 114 : Nat) : Rat) =
        (((slvs2PihSum114 + 1) * 2 ^ 16 : Int) : Rat) /
          (((2 ^ 114 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)) := by
      rw [Rat.intCast_mul, show ((2 ^ 16 : Int) : Rat) = ((2 ^ 16 : Nat) : Rat) by decide]
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      have : ((slvs2PihSum114 + 1 : Int) : Rat) * ((2 ^ 16 : Nat) : Rat) *
          (((2 ^ 16 : Nat) : Rat)⁻¹ * ((2 ^ 114 : Nat) : Rat)⁻¹) =
          ((slvs2PihSum114 + 1 : Int) : Rat) * ((2 ^ 114 : Nat) : Rat)⁻¹ *
            (((2 ^ 16 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ h216, Rat.mul_one]
    rw [hrew]
    exact Rat.mul_le_mul_of_nonneg_right hmul
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos 114))
        (Rat.natCast_pos.mpr (by decide)))))
  have hc_lo := (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans hscale_lo hrat_lo)
  have hc_hi := (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans hrat_hi hscale_hi)
  rw [CReal.ofRat_sub] at hc_lo hc_hi
  rw [hpi2]
  have hsub_lo :
      CReal.ofRat (8 * (rtAtanSum (1 / 5) 26 - (1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat))) -
      CReal.ofRat (2 * (rtAtanSum (1 / 239) 8 + (1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat))) ≤
      CReal.ofRat 8 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 2 * cAtanHalf (CReal.ofRat (1 / 239)) := by
    have h1 := h8a5_lo; have h2 := h2a239_hi
    clear h5tail h239tail h5sum h239sum h5t h239t hrat_lo hrat_hi hscale_lo hscale_hi hc_lo hc_hi
      h8a5_hi h2a239_lo hpi2
    grind
  have hsub_hi : CReal.ofRat 8 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 2 * cAtanHalf (CReal.ofRat (1 / 239)) ≤
      CReal.ofRat (8 * (rtAtanSum (1 / 5) 26 + (1 / 5 : Rat).abs ^ 53 / ((53 : Nat) : Rat))) -
      CReal.ofRat
        (2 * (rtAtanSum (1 / 239) 8 - (1 / 239 : Rat).abs ^ 17 / ((17 : Nat) : Rat))) := by
    have h1 := h8a5_hi; have h2 := h2a239_lo
    clear h5tail h239tail h5sum h239sum h5t h239t hrat_lo hrat_hi hscale_lo hscale_hi hc_lo hc_hi
      h8a5_lo h2a239_hi hpi2
    grind
  exact ⟨CReal.le_trans hc_lo hsub_lo, CReal.le_trans hsub_hi hc_hi⟩

/-- Exact 3-part remainder enclosure for `H2 = (219384907489 ± 1) * 2^-114`:
encloses `pi/2 - H0 - H1`! -/
theorem machin_pih_h2_in_ball :
    let h0 := CReal.ofRat (dyadicVal 215888603272 (-37))
    let h1 := CReal.ofRat (dyadicVal 96840404044 (-75))
    let rem := CReal.ofRat (1 / 2) * cPi - h0 - h1
    CReal.ofRat (dyadicVal (219384907489 - 1) (-114)) ≤ rem ∧
    rem ≤ CReal.ofRat (dyadicVal (219384907489 + 1) (-114)) := by
  have hb := machin_pih_114_bounds
  have hshift0 : dyadicVal 215888603272 (-37) = dyadicVal (215888603272 * 2 ^ 77) (-114) := by
    have := slvs_dyadicVal_shift_nat 215888603272 77 (-114)
    rw [show (-114 : Int) + Int.ofNat 77 = -37 by decide] at this; exact this.symm
  have hshift1 : dyadicVal 96840404044 (-75) = dyadicVal (96840404044 * 2 ^ 39) (-114) := by
    have := slvs_dyadicVal_shift_nat 96840404044 39 (-114)
    rw [show (-114 : Int) + Int.ofNat 39 = -75 by decide] at this; exact this.symm
  have hadd : ∀ a b : Int, dyadicVal a (-114) + dyadicVal b (-114) = dyadicVal (a + b) (-114) := by
    intro a b; rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind
  have hsumLo : dyadicVal (slvs2PihSum114 - 1) (-114) =
      dyadicVal 215888603272 (-37) + dyadicVal 96840404044 (-75) +
      dyadicVal (219384907489 - 1) (-114) := by
    rw [hshift0, hshift1, hadd, hadd]; rfl
  have hsumHi : dyadicVal (slvs2PihSum114 + 1) (-114) =
      dyadicVal 215888603272 (-37) + dyadicVal 96840404044 (-75) +
      dyadicVal (219384907489 + 1) (-114) := by
    rw [hshift0, hshift1, hadd, hadd]; rfl
  rw [hsumLo, hsumHi, CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_add] at hb
  dsimp only
  exact ⟨by grind, by grind⟩

/-- **59-Bit Machin-Certified `pi/2` Enclosure**
(`SLVS2_PIH_59 = (905502432259640355 ± 1) * 2^-59`). -/
theorem machin_pih_59_bounds :
    CReal.ofRat (dyadicVal (905502432259640355 - 1) (-59)) ≤ CReal.ofRat (1 / 2) * cPi ∧
    CReal.ofRat (1 / 2) * cPi ≤ CReal.ofRat (dyadicVal (905502432259640355 + 1) (-59)) := by
  have hb := machin_pih_114_bounds
  have hlo : dyadicVal (905502432259640355 - 1) (-59) ≤ dyadicVal (slvs2PihSum114 - 1) (-114) := by
    have hsh := slvs_dyadicVal_shift_nat (905502432259640355 - 1) 55 (-114)
    rw [show (-114 : Int) + Int.ofNat 55 = -59 by decide] at hsh
    rw [← hsh]
    exact slvs_dyadicVal_mono machin_int_check_59_lo (-114)
  have hhi : dyadicVal (slvs2PihSum114 + 1) (-114) ≤ dyadicVal (905502432259640355 + 1) (-59) := by
    have hsh := slvs_dyadicVal_shift_nat (905502432259640355 + 1) 55 (-114)
    rw [show (-114 : Int) + Int.ofNat 55 = -59 by decide] at hsh
    rw [← hsh]
    exact slvs_dyadicVal_mono machin_int_check_59_hi (-114)
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hlo) hb.1,
         CReal.le_trans hb.2 ((CReal.ofRat_le_iff _ _).mpr hhi)⟩

end

/-! ## 2. Exact Integer Quadrant Rotation for Arbitrary `k : Int` & `k : BitVec 64` -/

private theorem cSin_cCos_add_half_pi (t : CReal) :
    cSin (t + CReal.ofRat (1 / 2) * cPi) = cCos t ∧
    cCos (t + CReal.ofRat (1 / 2) * cPi) = -cSin t := by
  have h := rt_cSin_cCos_add realRefSpec t (CReal.ofRat (1 / 2) * cPi)
  rw [(rt_cSin_cCos_half_pi realRefSpec).1, (rt_cSin_cCos_half_pi realRefSpec).2] at h
  exact ⟨by grind, by grind⟩

private theorem cSin_cCos_add_nat_half_pi (t : CReal) (n : Nat) :
    match n % 4 with
    | 0 => cSin (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cSin t ∧
           cCos (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cCos t
    | 1 => cSin (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cCos t ∧
           cCos (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cSin t
    | 2 => cSin (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cSin t ∧
           cCos (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cCos t
    | _ => cSin (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cCos t ∧
           cCos (t + CReal.ofRat (n : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cSin t := by
  induction n with
  | zero =>
    simp only [Nat.zero_mod]
    rw [show ((0 : Nat) : Rat) = 0 from rfl, CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have harg : t + CReal.ofRat ((k + 1 : Nat) : Rat) * (CReal.ofRat (1 / 2) * cPi) =
        (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) + CReal.ofRat (1 / 2) * cPi := by
      rw [Rat.natCast_add, CReal.ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_one]
      grind
    have hstep := cSin_cCos_add_half_pi (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi))
    rw [← harg] at hstep
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · rw [h0] at ih; rw [show (k + 1) % 4 = 1 by omega]
      exact ⟨by rw [hstep.1, ih.2], by rw [hstep.2, ih.1]⟩
    · rw [h1] at ih; rw [show (k + 1) % 4 = 2 by omega]
      exact ⟨by rw [hstep.1, ih.2], by rw [hstep.2, ih.1]⟩
    · rw [h2] at ih; rw [show (k + 1) % 4 = 3 by omega]
      exact ⟨by rw [hstep.1, ih.2], by rw [hstep.2, ih.1]; grind⟩
    · rw [h3] at ih; rw [show (k + 1) % 4 = 0 by omega]
      exact ⟨by rw [hstep.1, ih.2], by rw [hstep.2, ih.1]; grind⟩

public section

/-- **Exact Integer Quadrant Rotation** for arbitrary `k : Int` (positive, zero, or negative). -/
theorem cSin_cCos_add_int_half_pi (t : CReal) (k : Int) :
    match (k % 4).toNat with
    | 0 => cSin (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cSin t ∧
           cCos (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cCos t
    | 1 => cSin (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cCos t ∧
           cCos (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cSin t
    | 2 => cSin (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cSin t ∧
           cCos (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cCos t
    | _ => cSin (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = -cCos t ∧
           cCos (t + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)) = cSin t := by
  cases k with
  | ofNat n =>
    have hmod : (Int.ofNat n % 4).toNat = n % 4 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hmod, rat_intCast_ofNat]
    exact cSin_cCos_add_nat_half_pi t n
  | negSucc n =>
    let m : Nat := n + 1
    let r : Nat := (4 - m % 4) % 4
    have hmod : (Int.negSucc n % 4).toNat = r := by dsimp only [r, m]; omega
    let s := t + CReal.ofRat ((Int.negSucc n : Int) : Rat) * (CReal.ofRat (1 / 2) * cPi)
    have hback : s + CReal.ofRat (m : Rat) * (CReal.ofRat (1 / 2) * cPi) = t := by
      dsimp only [s, m]
      have hneg : ((Int.negSucc n : Int) : Rat) = -((n + 1 : Nat) : Rat) := by
        rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]
        rfl
      rw [hneg, CReal.ofRat_neg]; grind
    have hm := cSin_cCos_add_nat_half_pi s m
    rw [hback] at hm
    rw [hmod]
    have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0] at hm; have hr : r = 0 := by dsimp only [r]; omega
      rw [hr]; exact ⟨hm.1.symm, hm.2.symm⟩
    · rw [h1] at hm; have hr : r = 3 := by dsimp only [r]; omega
      rw [hr]; exact ⟨by grind, by grind⟩
    · rw [h2] at hm; have hr : r = 2 := by dsimp only [r]; omega
      rw [hr]; exact ⟨by grind, by grind⟩
    · rw [h3] at hm; have hr : r = 1 := by dsimp only [r]; omega
      rw [hr]; exact ⟨by grind, by grind⟩

/-- Exact bitwise-to-Euclidean-mod-4 bridge for any signed 64-bit integer `k : BitVec 64`. -/
theorem bv64_and3_eq_toInt_emod4 (k : BitVec 64) :
    (k &&& 3#64).toNat = (k.toInt % 4).toNat := by
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toInt_eq_toNat_cond]
  have hlt := k.isLt
  split <;> omega

end

/-! ## 3. 10-Term Alternating Leibniz Taylor Bounds (`sin`, `cos`, `atan` on `CReal`) -/

@[expose] public section

/-- Exact `k`-term alternating `atan` Taylor sum over `CReal` matching `slvs2_ball_atan_taylor`. -/
noncomputable def cAtanSumC (t : CReal) : Nat → CReal
  | 0 => 0
  | n + 1 =>
    cAtanSumC t n +
      (if n % 2 = 1 then (-1 : CReal) else 1) * cPow t (2 * n + 1) /
        CReal.ofRat ((2 * n + 1 : Nat) : Rat)

end

private theorem cPow_ofRat (q : Rat) (n : Nat) : cPow (CReal.ofRat q) n = CReal.ofRat (q ^ n) := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact CReal.ofRat_one.symm
  | succ k ih =>
    change CReal.ofRat q * cPow (CReal.ofRat q) k = CReal.ofRat (q ^ (k + 1))
    rw [ih, ← CReal.ofRat_mul, Rat.pow_succ, Rat.mul_comm]

private theorem cAtanSumC_ofRat (q : Rat) (k : Nat) :
    cAtanSumC (CReal.ofRat q) k = CReal.ofRat (rtAtanSum q k) := by
  induction k with
  | zero => exact CReal.ofRat_zero.symm
  | succ n ih =>
    change cAtanSumC (CReal.ofRat q) n +
        (if n % 2 = 1 then (-1 : CReal) else 1) * cPow (CReal.ofRat q) (2 * n + 1) /
          CReal.ofRat ((2 * n + 1 : Nat) : Rat) =
      CReal.ofRat (rtAtanSum q n +
        (if n % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * n + 1) / ((2 * n + 1 : Nat) : Rat))
    have hdiv : CReal.ofRat ((if n % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * n + 1) /
        ((2 * n + 1 : Nat) : Rat)) =
        CReal.ofRat ((if n % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * n + 1)) /
          CReal.ofRat ((2 * n + 1 : Nat) : Rat) := by
      rw [Rat.div_def, CReal.ofRat_mul, CReal.ofRat_inv, CReal.div_eq_mul_inv]
    rw [ih, cPow_ofRat, CReal.ofRat_add, hdiv, CReal.ofRat_mul]
    split
    · rw [CReal.ofRat_neg, CReal.ofRat_one]
    · rw [CReal.ofRat_one]

private theorem cAbs_cPow (x : CReal) (n : Nat) : cAbs (cPow x n) = cPow (cAbs x) n := by
  induction n with
  | zero =>
    change cAbs 1 = 1
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by grind, CReal.le_refl 1⟩
    · exact (cAbs_le_iff.mp (CReal.le_refl (cAbs 1))).2
  | succ k ih =>
    change cAbs (x * cPow x k) = cAbs x * cPow (cAbs x) k
    rw [cAbs_mul, ih]

private theorem cPow_le_one_of_le_one {x : CReal} (hx0 : (0 : CReal) ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    cPow x n ≤ 1 := by
  induction n with
  | zero => exact CReal.le_refl 1
  | succ k ih =>
    change x * cPow x k ≤ 1
    have h1 := CReal.mul_le_mul_of_nonneg_left ih hx0
    rw [CReal.mul_one] at h1
    exact CReal.le_trans h1 hx1

private theorem cPow_lip_unit {x y : CReal} (hx : cAbs x ≤ 1) (hy : cAbs y ≤ 1) (n : Nat) :
    cAbs (cPow x n - cPow y n) ≤ CReal.ofRat (n : Rat) * cAbs (x - y) := by
  induction n with
  | zero =>
    change cAbs ((1 : CReal) - 1) ≤ CReal.ofRat ((0 : Nat) : Rat) * cAbs (x - y)
    rw [CReal.sub_self, cAbs_zero, show ((0 : Nat) : Rat) = 0 from rfl,
      CReal.ofRat_zero, CReal.zero_mul]
    exact CReal.le_refl 0
  | succ k ih =>
    change cAbs (x * cPow x k - y * cPow y k) ≤ CReal.ofRat ((k + 1 : Nat) : Rat) * cAbs (x - y)
    have hsplit : x * cPow x k - y * cPow y k = (x - y) * cPow x k + y * (cPow x k - cPow y k) := by
      grind
    rw [hsplit]
    have htri : cAbs ((x - y) * cPow x k + y * (cPow x k - cPow y k)) ≤
        cAbs (x - y) * cAbs (cPow x k) + cAbs y * cAbs (cPow x k - cPow y k) := by
      rw [← cAbs_mul, ← cAbs_mul]
      have h1 := cAbs_le_iff.mp (CReal.le_refl (cAbs ((x - y) * cPow x k)))
      have h2 := cAbs_le_iff.mp (CReal.le_refl (cAbs (y * (cPow x k - cPow y k))))
      exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
    have hxpow : cAbs (cPow x k) ≤ 1 := by
      rw [cAbs_cPow]; exact cPow_le_one_of_le_one (cAbs_nonneg x) hx k
    have ht1 : cAbs (x - y) * cAbs (cPow x k) ≤ cAbs (x - y) := by
      have h := CReal.mul_le_mul_of_nonneg_left hxpow (cAbs_nonneg (x - y))
      rwa [CReal.mul_one] at h
    have ht2 : cAbs y * cAbs (cPow x k - cPow y k) ≤ CReal.ofRat (k : Rat) * cAbs (x - y) := by
      have h1 := CReal.mul_le_mul_of_nonneg_right hy (cAbs_nonneg (cPow x k - cPow y k))
      rw [CReal.one_mul] at h1
      exact CReal.le_trans h1 ih
    have hsum : cAbs (x - y) + CReal.ofRat (k : Rat) * cAbs (x - y) =
        CReal.ofRat ((k + 1 : Nat) : Rat) * cAbs (x - y) := by
      rw [Rat.natCast_add, CReal.ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_one]
      grind
    grind

private theorem cAtanSumC_lip_unit {x y : CReal} (hx : cAbs x ≤ 1) (hy : cAbs y ≤ 1) (N : Nat) :
    cAbs (cAtanSumC x N - cAtanSumC y N) ≤ CReal.ofRat (N : Rat) * cAbs (x - y) := by
  induction N with
  | zero =>
    change cAbs ((0 : CReal) - 0) ≤ CReal.ofRat ((0 : Nat) : Rat) * cAbs (x - y)
    rw [CReal.sub_self, cAbs_zero, show ((0 : Nat) : Rat) = 0 from rfl,
      CReal.ofRat_zero, CReal.zero_mul]
    exact CReal.le_refl 0
  | succ k ih =>
    change cAbs ((cAtanSumC x k +
        (if k % 2 = 1 then (-1 : CReal) else 1) * cPow x (2 * k + 1) /
          CReal.ofRat ((2 * k + 1 : Nat) : Rat)) -
      (cAtanSumC y k +
        (if k % 2 = 1 then (-1 : CReal) else 1) * cPow y (2 * k + 1) /
          CReal.ofRat ((2 * k + 1 : Nat) : Rat))) ≤
      CReal.ofRat ((k + 1 : Nat) : Rat) * cAbs (x - y)
    let sg : CReal := if k % 2 = 1 then (-1 : CReal) else 1
    let dk : CReal := CReal.ofRat ((2 * k + 1 : Nat) : Rat)
    have hdkPos : (0 : CReal) < dk :=
      (CReal.ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    have hsgAbs : cAbs sg = 1 := by
      dsimp only [sg]; split
      · apply CReal.le_antisymm
        · exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
        · have h := (cAbs_le_iff.mp (CReal.le_refl (cAbs (-1)))).1; grind
      · apply CReal.le_antisymm
        · exact cAbs_le_iff.mpr ⟨by grind, CReal.le_refl 1⟩
        · exact (cAbs_le_iff.mp (CReal.le_refl (cAbs 1))).2
    have hsplit : (cAtanSumC x k + sg * cPow x (2 * k + 1) / dk) -
        (cAtanSumC y k + sg * cPow y (2 * k + 1) / dk) =
        (cAtanSumC x k - cAtanSumC y k) +
          sg * (cPow x (2 * k + 1) - cPow y (2 * k + 1)) * dk⁻¹ := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind
    rw [hsplit]
    have htri : cAbs ((cAtanSumC x k - cAtanSumC y k) +
          sg * (cPow x (2 * k + 1) - cPow y (2 * k + 1)) * dk⁻¹) ≤
        cAbs (cAtanSumC x k - cAtanSumC y k) +
          cAbs (sg * (cPow x (2 * k + 1) - cPow y (2 * k + 1)) * dk⁻¹) := by
      have h1 := cAbs_le_iff.mp (CReal.le_refl (cAbs (cAtanSumC x k - cAtanSumC y k)))
      have h2 := cAbs_le_iff.mp (CReal.le_refl
        (cAbs (sg * (cPow x (2 * k + 1) - cPow y (2 * k + 1)) * dk⁻¹)))
      exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
    have hinvPos : (0 : CReal) < dk⁻¹ :=
      (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := dk)).mpr hdkPos
    have hinvAbs : cAbs dk⁻¹ = dk⁻¹ := by
      apply CReal.le_antisymm
      · exact cAbs_le_iff.mpr ⟨by grind, CReal.le_refl _⟩
      · exact (cAbs_le_iff.mp (CReal.le_refl (cAbs dk⁻¹))).2
    have hterm : cAbs (sg * (cPow x (2 * k + 1) - cPow y (2 * k + 1)) * dk⁻¹) ≤ cAbs (x - y) := by
      rw [cAbs_mul, cAbs_mul, hsgAbs, CReal.one_mul, hinvAbs]
      have hp := cPow_lip_unit hx hy (2 * k + 1)
      have hm := CReal.mul_le_mul_of_nonneg_right hp hinvPos.1
      have hcan : dk * cAbs (x - y) * dk⁻¹ = cAbs (x - y) := by
        calc
          dk * cAbs (x - y) * dk⁻¹ = cAbs (x - y) * (dk * dk⁻¹) := by grind
          _ = cAbs (x - y) := by rw [CReal.mul_inv_cancel hdkPos.2.symm, CReal.mul_one]
      exact CReal.le_trans hm (by dsimp only [dk] at hcan; rw [hcan]; exact CReal.le_refl _)
    have hsum : CReal.ofRat (k : Rat) * cAbs (x - y) + cAbs (x - y) =
        CReal.ofRat ((k + 1 : Nat) : Rat) * cAbs (x - y) := by
      rw [Rat.natCast_add, CReal.ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_one]
      grind
    grind

private theorem rat_pow_nonneg_of_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) : 0 ≤ q ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hq

private theorem cAbs_ofRat_odd_pow_div {q : Rat} {d : Rat} (hd : 0 < d) (k : Nat) :
    cAbs (CReal.ofRat (q ^ (2 * k + 1) / d)) = CReal.ofRat (q.abs ^ (2 * k + 1) / d) := by
  have hnn : (0 : Rat) ≤ q.abs ^ (2 * k + 1) / d := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_pow_nonneg_of_nonneg (by unfold Rat.abs; grind) _)
      (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  by_cases hq0 : 0 ≤ q
  · rw [Rat.abs_of_nonneg hq0] at hnn ⊢
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by have := (CReal.ofRat_le_iff 0 _).mpr hnn; grind, CReal.le_refl _⟩
    · exact (cAbs_le_iff.mp (CReal.le_refl _)).2
  · have habs : q.abs = -q := rat_abs_of_nonpos (by grind)
    have hneg : (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := by
      have aux : ∀ j : Nat, (-q) ^ (2 * j + 1) = -(q ^ (2 * j + 1)) := fun j => by
        induction j with
        | zero => simp [Rat.pow_one]
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega]
          conv => lhs; rw [Rat.pow_succ, Rat.pow_succ, ih]
          conv => rhs; rw [Rat.pow_succ, Rat.pow_succ]
          grind
      exact aux k
    have hqEq : -(q ^ (2 * k + 1) / d) = q.abs ^ (2 * k + 1) / d := by
      rw [habs, hneg, Rat.div_def, Rat.div_def, Rat.neg_mul]
    have hnnC := (CReal.ofRat_le_iff 0 _).mpr hnn
    rw [← hqEq] at hnnC ⊢
    rw [CReal.ofRat_neg] at hnnC ⊢
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
    · have h := (cAbs_le_iff.mp (CReal.le_refl (cAbs (CReal.ofRat (q ^ (2 * k + 1) / d))))).1
      grind

public section

/-- **10-Term Alternating Leibniz Taylor Remainder for `cSin` on `|u| < 1`**. -/
theorem slvs2_sin_taylor_tail {u : Rat} (hu : u.abs < 1) :
    cAbs (cSin (CReal.ofRat u) - CReal.ofRat (rtSinSum u 10)) ≤
      cAbs (CReal.ofRat (u ^ 21 / (natFact 21 : Rat))) := by
  have hb := rt_cSin_ofRat_tail realRefSpec hu (j := 10) (by decide)
  have htail := cAbs_ofRat_odd_pow_div (q := u) (d := (natFact 21 : Rat))
    (Rat.natCast_pos.mpr (by decide)) 10
  rw [htail, cAbs_le_iff]
  have h1 := hb.1; have h2 := hb.2
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  exact ⟨by grind, by grind⟩

/-- **10-Term Alternating Leibniz Taylor Remainder for `cCos` on `|u| < 1`**. -/
theorem slvs2_cos_taylor_tail {u : Rat} (hu : u.abs < 1) :
    cAbs (cCos (CReal.ofRat u) - CReal.ofRat (rtCosSum u 10)) ≤
      cAbs (CReal.ofRat (u ^ 20 / (natFact 20 : Rat))) := by
  have hb := rt_cCos_ofRat_tail realRefSpec hu (j := 10) (by decide)
  have heven : u ^ 20 = u.abs ^ 20 := by
    have aux : ∀ k : Nat, u ^ (2 * k) = u.abs ^ (2 * k) := fun k => by
      induction k with
      | zero => simp [Rat.pow_zero]
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, Rat.pow_succ, Rat.pow_succ,
          Rat.pow_succ, Rat.pow_succ, ih]
        by_cases h0 : 0 ≤ u
        · rw [Rat.abs_of_nonneg h0]
        · rw [rat_abs_of_nonpos (by grind)]; grind
    exact aux 10
  have hnn : (0 : Rat) ≤ u.abs ^ 20 / (natFact 20 : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_pow_nonneg_of_nonneg (by unfold Rat.abs; grind) _)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide))))
  have htail : cAbs (CReal.ofRat (u ^ 20 / (natFact 20 : Rat))) =
      CReal.ofRat (u.abs ^ 20 / (natFact 20 : Rat)) := by
    rw [heven]
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by have := (CReal.ofRat_le_iff 0 _).mpr hnn; grind, CReal.le_refl _⟩
    · exact (cAbs_le_iff.mp (CReal.le_refl _)).2
  rw [htail, cAbs_le_iff]
  have h1 := hb.1; have h2 := hb.2
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  exact ⟨by grind, by grind⟩

/-- **4-Fold Half-Angle `cAtan` Reduction Identity**:
`cAtan x = 16 * cAtanHalf (halve^4 x)` for ALL `x : CReal`. -/
theorem slvs2_atan_halve4_id (x : CReal) :
    cAtan x = CReal.ofRat 16 *
      cAtanHalf (rtAtanHalve (rtAtanHalve (rtAtanHalve (rtAtanHalve x)))) := by
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have h2_unit : CReal.ofRat (-1) ≤ rtAtanHalve (rtAtanHalve x) ∧
      rtAtanHalve (rtAtanHalve x) ≤ 1 := by
    have hlo : CReal.ofRat (-1) ≤ CReal.ofRat (-(1 / 2)) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hhi : CReal.ofRat (1 / 2) ≤ 1 := (CReal.ofRat_le_iff _ 1).mpr (by grind)
    exact ⟨CReal.le_trans hlo h2.1, CReal.le_trans h2.2 hhi⟩
  have h3 := rt_atanHalve_unit_le_half h2_unit.1 h2_unit.2
  have hs1 := rt_cAtanHalf_halve realRefSpec h2.1 h2.2
  have hs2 := rt_cAtanHalf_halve realRefSpec h3.1 h3.2
  rw [realRefSpec.cAtan_def_eq x, ← hs1, ← hs2]
  have h16 : CReal.ofRat 4 * (CReal.ofRat 2 * (CReal.ofRat 2 *
      cAtanHalf (rtAtanHalve (rtAtanHalve (rtAtanHalve (rtAtanHalve x)))))) =
      CReal.ofRat 16 *
        cAtanHalf (rtAtanHalve (rtAtanHalve (rtAtanHalve (rtAtanHalve x)))) := by
    rw [← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    congr 1; congr 1; grind
  exact h16

/-- **10-Term Alternating Leibniz Taylor Bound for `cAtanHalf` on `|t| ≤ 1/2`**. -/
theorem slvs2_atan_taylor_real {t : CReal}
    (htLo : CReal.ofRat (-(1 / 2)) ≤ t) (htHi : t ≤ CReal.ofRat (1 / 2)) :
    cAbs (cAtanHalf t - cAtanSumC t 10) ≤ cAbs (cPow t 21 / CReal.ofRat 21) := by
  have htAbs : cAbs t ≤ 1 := by
    have hlo : -(1 : CReal) ≤ CReal.ofRat (-(1 / 2)) := by
      have := (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)
      rwa [CReal.ofRat_neg, CReal.ofRat_one] at this
    have hhi : CReal.ofRat (1 / 2) ≤ 1 := (CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind)
    exact cAbs_le_iff.mpr ⟨CReal.le_trans hlo htLo, CReal.le_trans htHi hhi⟩
  have h21Pos : (0 : CReal) < CReal.ofRat 21 := (CReal.ofRat_lt_iff 0 21).mpr (by decide)
  have h21InvPos : (0 : CReal) < (CReal.ofRat 21)⁻¹ :=
    (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat 21)).mpr h21Pos
  have h21InvAbs : cAbs (CReal.ofRat 21)⁻¹ = (CReal.ofRat 21)⁻¹ := by
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by grind, CReal.le_refl _⟩
    · exact (cAbs_le_iff.mp (CReal.le_refl _)).2
  apply CReal.le_of_forall_add_twoPowInv (C := 16) (by decide)
  intro k
  obtain ⟨q, hqLo, hqHi, hqD1, hqD2⟩ := rt_creal_approx_rat_in htLo htHi k
  have hqAbs : q.abs ≤ 1 / 2 := by
    by_cases h0 : 0 ≤ q
    · rw [Rat.abs_of_nonneg h0]; exact hqHi
    · rw [rat_abs_of_nonpos (by grind)]; grind
  have hdist : cAbs (t - CReal.ofRat q) ≤ CReal.ofRat (twoPowInv k) := by
    rw [cAbs_le_iff]; rw [CReal.ofRat_neg] at hqD1; exact ⟨hqD1, hqD2⟩
  have hqAbsC : cAbs (CReal.ofRat q) ≤ 1 := by
    have h1 := (CReal.ofRat_le_iff (-1) q).mpr (by grind)
    have h2 := (CReal.ofRat_le_iff q 1).mpr (by grind)
    rw [CReal.ofRat_neg, CReal.ofRat_one] at h1; rw [CReal.ofRat_one] at h2
    exact cAbs_le_iff.mpr ⟨h1, h2⟩
  have hqLoC : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat q := (CReal.ofRat_le_iff _ _).mpr hqLo
  have hqHiC : CReal.ofRat q ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff _ _).mpr hqHi
  have hLipAtan : cAbs (cAtanHalf t - cAtanHalf (CReal.ofRat q)) ≤
      CReal.ofRat (4 * twoPowInv k) := by
    have h := realRefSpec.cAtanHalf_lip (rt_twoPowInv_nonneg k) ⟨hqD1, hqD2⟩
    have h2le4 : CReal.ofRat (2 * twoPowInv k) ≤ CReal.ofRat (4 * twoPowInv k) :=
      (CReal.ofRat_le_iff _ _).mpr (by have := rt_twoPowInv_nonneg k; grind)
    rw [cAbs_le_iff]
    have h1 := h.1; have h2 := h.2
    rw [CReal.ofRat_neg] at h1
    exact ⟨by grind, by grind⟩
  have hLipSum : cAbs (cAtanSumC t 10 - cAtanSumC (CReal.ofRat q) 10) ≤
      CReal.ofRat 10 * CReal.ofRat (twoPowInv k) :=
    CReal.le_trans (cAtanSumC_lip_unit htAbs hqAbsC 10)
      (CReal.mul_le_mul_of_nonneg_left hdist ((CReal.ofRat_le_iff 0 10).mpr (by decide)))
  have hLipTail : cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21) ≤
      cAbs (cPow t 21 / CReal.ofRat 21) + CReal.ofRat (twoPowInv k) := by
    have hp := cPow_lip_unit hqAbsC htAbs 21
    have hdiv : cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21 - cPow t 21 / CReal.ofRat 21) ≤
        cAbs (CReal.ofRat q - t) := by
      rw [show cPow (CReal.ofRat q) 21 / CReal.ofRat 21 - cPow t 21 / CReal.ofRat 21 =
        (cPow (CReal.ofRat q) 21 - cPow t 21) * (CReal.ofRat 21)⁻¹ by
        rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind]
      rw [cAbs_mul, h21InvAbs]
      have hm := CReal.mul_le_mul_of_nonneg_right hp h21InvPos.1
      have hcan : CReal.ofRat 21 * cAbs (CReal.ofRat q - t) * (CReal.ofRat 21)⁻¹ =
          cAbs (CReal.ofRat q - t) := by
        calc
          CReal.ofRat 21 * cAbs (CReal.ofRat q - t) * (CReal.ofRat 21)⁻¹ =
              cAbs (CReal.ofRat q - t) * (CReal.ofRat 21 * (CReal.ofRat 21)⁻¹) := by grind
          _ = cAbs (CReal.ofRat q - t) := by rw [CReal.mul_inv_cancel h21Pos.2.symm, CReal.mul_one]
      exact CReal.le_trans hm
        (by rw [show ((21 : Nat) : Rat) = 21 from rfl, hcan]; exact CReal.le_refl _)
    have hcomm : cAbs (CReal.ofRat q - t) = cAbs (t - CReal.ofRat q) := by
      have h1 := cAbs_le_iff.mp (CReal.le_refl (cAbs (t - CReal.ofRat q)))
      have h2 := cAbs_le_iff.mp (CReal.le_refl (cAbs (CReal.ofRat q - t)))
      exact CReal.le_antisymm (cAbs_le_iff.mpr ⟨by grind, by grind⟩)
        (cAbs_le_iff.mpr ⟨by grind, by grind⟩)
    rw [hcomm] at hdiv
    have htri : cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21) ≤
        cAbs (cPow t 21 / CReal.ofRat 21) +
        cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21 - cPow t 21 / CReal.ofRat 21) := by
      have h1 := cAbs_le_iff.mp (CReal.le_refl (cAbs (cPow t 21 / CReal.ofRat 21)))
      have h2 := cAbs_le_iff.mp (CReal.le_refl
        (cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21 - cPow t 21 / CReal.ofRat 21)))
      exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
    grind
  have hqTail : cAbs (cAtanHalf (CReal.ofRat q) - cAtanSumC (CReal.ofRat q) 10) ≤
      cAbs (cPow (CReal.ofRat q) 21 / CReal.ofRat 21) := by
    have hb := rt_cAtanHalf_ofRat_tail realRefSpec hqAbs (k := 10) (by decide)
    have hdivEq : cPow (CReal.ofRat q) 21 / CReal.ofRat 21 = CReal.ofRat (q ^ 21 / 21) := by
      rw [cPow_ofRat, Rat.div_def, CReal.ofRat_mul, CReal.ofRat_inv, CReal.div_eq_mul_inv]
    rw [cAtanSumC_ofRat, hdivEq, cAbs_ofRat_odd_pow_div (q := q) (d := 21) (by decide) 10,
      cAbs_le_iff]
    rw [CReal.ofRat_sub, CReal.ofRat_add] at hb
    exact ⟨by grind, by grind⟩
  have hsplit : cAtanHalf t - cAtanSumC t 10 =
      (cAtanHalf t - cAtanHalf (CReal.ofRat q)) +
      (cAtanHalf (CReal.ofRat q) - cAtanSumC (CReal.ofRat q) 10) +
      (cAtanSumC (CReal.ofRat q) 10 - cAtanSumC t 10) := by grind
  have htri1 : cAbs (cAtanHalf t - cAtanSumC t 10) ≤
      cAbs (cAtanHalf t - cAtanHalf (CReal.ofRat q)) +
      cAbs (cAtanHalf (CReal.ofRat q) - cAtanSumC (CReal.ofRat q) 10) +
      cAbs (cAtanSumC t 10 - cAtanSumC (CReal.ofRat q) 10) := by
    rw [hsplit]
    have h1 := cAbs_le_iff.mp (CReal.le_refl (cAbs (cAtanHalf t - cAtanHalf (CReal.ofRat q))))
    have h2 := cAbs_le_iff.mp (CReal.le_refl
      (cAbs (cAtanHalf (CReal.ofRat q) - cAtanSumC (CReal.ofRat q) 10)))
    have h3 := cAbs_le_iff.mp (CReal.le_refl (cAbs (cAtanSumC t 10 - cAtanSumC (CReal.ofRat q) 10)))
    exact cAbs_le_iff.mpr ⟨by grind, by grind⟩
  rw [CReal.ofRat_mul] at hLipAtan ⊢
  have htwNN : (0 : CReal) ≤ CReal.ofRat (twoPowInv k) :=
    (CReal.ofRat_le_iff 0 _).mpr (rt_twoPowInv_nonneg k)
  have h15le16 : CReal.ofRat 4 * CReal.ofRat (twoPowInv k) +
      CReal.ofRat 10 * CReal.ofRat (twoPowInv k) + CReal.ofRat (twoPowInv k) ≤
      CReal.ofRat 16 * CReal.ofRat (twoPowInv k) := by
    have hsum : CReal.ofRat 4 * CReal.ofRat (twoPowInv k) +
        CReal.ofRat 10 * CReal.ofRat (twoPowInv k) + CReal.ofRat (twoPowInv k) =
        CReal.ofRat 15 * CReal.ofRat (twoPowInv k) := by
      have : (4 : CReal) * CReal.ofRat (twoPowInv k) + (10 : CReal) * CReal.ofRat (twoPowInv k) +
          CReal.ofRat (twoPowInv k) = (15 : CReal) * CReal.ofRat (twoPowInv k) := by grind
      exact this
    rw [hsum]
    exact CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff 15 16).mpr (by decide)) htwNN
  clear hqAbs hqAbsC hqLoC hqHiC hdist hsplit htAbs h21Pos h21InvPos h21InvAbs hqLo hqHi hqD1 hqD2
  grind

end

/-! ## 4. Pure-GPR `BrepFb64` Trig Helper Soundness Lemmas -/

public section

/-- Soundness of `slvs2_ball_mid_lt_pow2` at `log2_lim = 0`:
if `m ≠ 0` and `(63 - clz64(|m|)) + e < 0`, then `|dyadicVal m e| < 1`. -/
theorem slvs2_ball_mid_lt_one_of_clz {m : Int} {e : Int} (hm : m ≠ 0)
    (hlt : m.natAbs < 2 ^ 64)
    (htop : Int.ofNat (63 - (BitVec.clz (BitVec.ofNat 64 m.natAbs)).toNat) + e < 0) :
    (dyadicVal m e).abs < 1 := by
  let x : BitVec 64 := BitVec.ofNat 64 m.natAbs
  have hxToNat : x.toNat = m.natAbs := by
    dsimp only [x]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hxpos : x.toNat ≠ 0 := by
    rw [hxToNat]; exact fun h0 => hm (Int.natAbs_eq_zero.mp h0)
  have hne : x ≠ 0#64 := fun h0 => hxpos (by rw [h0]; rfl)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]
    have hne' : x ≠ 0 := hne
    simp only [hne', ↓reduceIte]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hub : m.natAbs < 2 ^ (x.toNat.log2 + 1) := by
    rw [← hxToNat]; exact (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)
  let b : Nat := 63 - x.clz.toNat
  have hbEq : b = x.toNat.log2 := by dsimp only [b]; omega
  have heNeg : e < 0 := by
    have htop' : Int.ofNat b + e < 0 := htop
    simp only [Int.ofNat_eq_natCast] at htop'; omega
  let k : Nat := (-e).toNat
  have heEq : e = -Int.ofNat k := by
    dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
  have hb1Le : x.toNat.log2 + 1 ≤ k := by
    have htop' : Int.ofNat b + e < 0 := htop
    dsimp only [k]; rw [hbEq] at htop'; simp only [Int.ofNat_eq_natCast] at htop'; omega
  have hmLtK : m.natAbs < 2 ^ k :=
    Nat.lt_of_lt_of_le hub (Nat.pow_le_pow_right (by decide) hb1Le)
  have habsEq : (dyadicVal m e).abs = dyadicVal (Int.ofNat m.natAbs) e := by
    rcases Int.le_total 0 m with h0 | h0
    · rw [Rat.abs_of_nonneg (slvs_dyadicVal_nonneg h0 e)]
      congr 1; simp only [Int.ofNat_eq_natCast]; omega
    · have hneg : dyadicVal m e ≤ 0 := by
        have := slvs_dyadicVal_mono (m1 := m) (m2 := 0) h0 e
        rwa [dyadicVal_zero] at this
      rw [rat_abs_of_nonpos hneg, ← slvs_dyadicVal_neg]
      congr 1; simp only [Int.ofNat_eq_natCast]; omega
  rw [habsEq, heEq, dyadicVal_neg_nat]
  have hdenPos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos k)
  have hnumLt : ((Int.ofNat m.natAbs : Int) : Rat) < ((2 ^ k : Nat) : Rat) := by
    rw [rat_intCast_ofNat]; exact Rat.natCast_lt_natCast.mpr hmLtK
  have hm := Rat.mul_lt_mul_of_pos_right hnumLt (Rat.inv_pos.mpr hdenPos)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hdenPos), ← Rat.div_def] at hm
  exact hm

/-- Soundness of `slvs2_ball_err_from_abs`:
`[-U, +U]` encloses every `δ` with `|δ| ≤ |x|` for any `x` enclosed in `wa`. -/
theorem slvs2_ball_err_from_abs_sound {wa err : Fb64Word}
    (hIndet : wa.rad_m = fb64IndetRad → ∀ δ : CReal, err.Encloses δ)
    (hFin : wa.rad_m ≠ fb64IndetRad →
      let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
      ∀ δ : CReal, CReal.ofRat (-U) ≤ δ → δ ≤ CReal.ofRat U → err.Encloses δ) :
    ∀ x δ : CReal, wa.Encloses x → cAbs δ ≤ cAbs x → err.Encloses δ := by
  intro x δ hx hδ
  by_cases hI : wa.rad_m = fb64IndetRad
  · exact hIndet hI δ
  · have hU := slvs_ball_abs_hi_bounds hI
    have hxb := hU.2 x hx
    have hxAbs : cAbs x ≤ CReal.ofRat (dyadicVal
        (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt) := by
      rw [cAbs_le_iff]; rw [CReal.ofRat_neg] at hxb; exact hxb
    have hδb := cAbs_le_iff.mp (CReal.le_trans hδ hxAbs)
    rw [← CReal.ofRat_neg] at hδb
    exact hFin hI δ hδb.1 hδb.2

/-- Soundness of `slvs2_ball_unit_interval` (`[-1, +1]` encloses `cSin x` and `cCos x` globally). -/
theorem slvs2_ball_unit_interval_encloses {w : Fb64Word}
    (hPack : ∀ x : CReal,
      CReal.ofRat (dyadicVal (0 - Int.ofNat 1) 0) ≤ x →
      x ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 1) 0) → w.Encloses x) :
    (∀ x : CReal, w.Encloses (cSin x)) ∧ (∀ x : CReal, w.Encloses (cCos x)) := by
  have hlo : dyadicVal (0 - Int.ofNat 1) 0 = -1 := by
    rw [dyadicVal_eq_zpow]; simp only [Int.ofNat_eq_natCast]; grind
  have hhi : dyadicVal (0 + Int.ofNat 1) 0 = 1 := by
    rw [dyadicVal_eq_zpow]; simp only [Int.ofNat_eq_natCast]; grind
  rw [hlo, hhi] at hPack
  exact ⟨fun x => hPack (cSin x) (rt_cSin_bounds realRefSpec x).1 (rt_cSin_bounds realRefSpec x).2,
         fun x => hPack (cCos x) (rt_cCos_bounds realRefSpec x).1 (rt_cCos_bounds realRefSpec x).2⟩

/-- Soundness of `slvs2_ball_hull`:
encloses every `z ∈ [x, y]` whenever `b_lo.Encloses x` and `b_hi.Encloses y`. -/
theorem slvs2_ball_hull_sound {bLo bHi wMid wHalf wErr wRes : Fb64Word}
    (hMid : ∀ x y : CReal, bLo.Encloses x → bHi.Encloses y →
      wMid.Encloses ((x + y) * CReal.ofRat (1 / 2)))
    (hHalf : ∀ x y : CReal, bLo.Encloses x → bHi.Encloses y →
      wHalf.Encloses ((y - x) * CReal.ofRat (1 / 2)))
    (hErr : ∀ a δ : CReal, wHalf.Encloses a → cAbs δ ≤ cAbs a → wErr.Encloses δ)
    (hAdd : ∀ m δ : CReal, wMid.Encloses m → wErr.Encloses δ → wRes.Encloses (m + δ))
    {x y z : CReal} (hx : bLo.Encloses x) (hy : bHi.Encloses y) (hxz : x ≤ z) (hzy : z ≤ y) :
    wRes.Encloses z := by
  let m := (x + y) * CReal.ofRat (1 / 2)
  let h := (y - x) * CReal.ofRat (1 / 2)
  have hzm : m + (z - m) = z := by grind
  rw [← hzm]
  apply hAdd m (z - m) (hMid x y hx hy)
  apply hErr h (z - m) (hHalf x y hx hy)
  have hhNN : (0 : CReal) ≤ h :=
    CReal.mul_nonneg (by grind) ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind))
  have hhAbs : cAbs h = h := by
    apply CReal.le_antisymm
    · exact cAbs_le_iff.mpr ⟨by grind, CReal.le_refl h⟩
    · exact (cAbs_le_iff.mp (CReal.le_refl (cAbs h))).2
  rw [hhAbs, cAbs_le_iff]
  dsimp only [m, h]
  have h1 : x = (x + y) * CReal.ofRat (1 / 2) - (y - x) * CReal.ofRat (1 / 2) := by grind
  have h2 : y = (x + y) * CReal.ofRat (1 / 2) + (y - x) * CReal.ofRat (1 / 2) := by grind
  exact ⟨by grind, by grind⟩

/-- Soundness of `slvs2_ball_abs_lt_one`:
strictly certifies `(-1 : Rat) < lo`, `hi < 1`, and `∀ x ∈ wa, -1 < x ∧ x < 1`. -/
theorem slvs2_ball_abs_lt_one_sound {wa : Fb64Word}
    (hSubPos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < 1 - x)
    (hAddPos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < 1 + x) :
    (-1 : Rat) < (fb64ToKrawIv wa).lo ∧
    (fb64ToKrawIv wa).hi < 1 ∧
    ∀ x : CReal, wa.Encloses x → -(1 : CReal) < x ∧ x < 1 := by
  have hep := fb64_encloses_endpoints wa
  have hhiC : CReal.ofRat (fb64ToKrawIv wa).hi < 1 := by
    have h := hSubPos _ hep.2; change (0 : CReal) < 1 - CReal.ofRat (fb64ToKrawIv wa).hi at h
    grind
  have hloC : -(1 : CReal) < CReal.ofRat (fb64ToKrawIv wa).lo := by
    have h := hAddPos _ hep.1; change (0 : CReal) < 1 + CReal.ofRat (fb64ToKrawIv wa).lo at h
    grind
  have hloR : (-1 : Rat) < (fb64ToKrawIv wa).lo := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_neg] at hloC
    exact slvs_creal_ofRat_lt_iff.mp hloC
  have hhiR : (fb64ToKrawIv wa).hi < 1 := by
    rw [← CReal.ofRat_one] at hhiC
    exact slvs_creal_ofRat_lt_iff.mp hhiC
  refine ⟨hloR, hhiR, fun x hx => ?_⟩
  have h1 := hSubPos x hx
  have h2 := hAddPos x hx
  exact ⟨by grind, by grind⟩

/-- 1-Lipschitz widening + quadrant rotation soundness for `slvs2_ball_sin_cos_core`. -/
theorem slvs2_sin_cos_widen_encloses {x : Fb64Word} (hfin : x.rad_m ≠ fb64IndetRad)
    {k : BitVec 64} {wr wSinU wCosU wRRad wXRad wSinR wCosR wSinX wCosX : Fb64Word}
    (hrFin : wr.rad_m ≠ fb64IndetRad)
    (hrEnc : wr.Encloses (CReal.ofRat (dyadicVal x.mid_m.toInt x.exp.toInt) -
      CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi)))
    (hSinU : wSinU.Encloses (cSin (CReal.ofRat (dyadicVal wr.mid_m.toInt wr.exp.toInt))))
    (hCosU : wCosU.Encloses (cCos (CReal.ofRat (dyadicVal wr.mid_m.toInt wr.exp.toInt))))
    (hRRad : ∀ δ : CReal,
      CReal.ofRat (-dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt) ≤ δ →
      δ ≤ CReal.ofRat (dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt) → wRRad.Encloses δ)
    (hXRad : ∀ δ : CReal,
      CReal.ofRat (-dyadicVal (Int.ofNat x.rad_m.toNat) x.exp.toInt) ≤ δ →
      δ ≤ CReal.ofRat (dyadicVal (Int.ofNat x.rad_m.toNat) x.exp.toInt) → wXRad.Encloses δ)
    (hAddSR : ∀ a b : CReal, wSinU.Encloses a → wRRad.Encloses b → wSinR.Encloses (a + b))
    (hAddCR : ∀ a b : CReal, wCosU.Encloses a → wRRad.Encloses b → wCosR.Encloses (a + b))
    (hAddSX : ∀ a b : CReal, wSinR.Encloses a → wXRad.Encloses b → wSinX.Encloses (a + b))
    (hAddCX : ∀ a b : CReal, wCosR.Encloses a → wXRad.Encloses b → wCosX.Encloses (a + b)) :
    ∀ xv : CReal, x.Encloses xv →
      wSinX.Encloses (cSin (xv - CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi))) ∧
      wCosX.Encloses (cCos (xv - CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi))) := by
  intro xv hxv
  let xm := CReal.ofRat (dyadicVal x.mid_m.toInt x.exp.toInt)
  let khp := CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi)
  let u := CReal.ofRat (dyadicVal wr.mid_m.toInt wr.exp.toInt)
  have hrBds := hrEnc.resolve_left hrFin
  have hDiffR : cAbs ((xm - khp) - u) ≤
      CReal.ofRat (dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt) := by
    have hlo : dyadicVal (wr.mid_m.toInt - Int.ofNat wr.rad_m.toNat) wr.exp.toInt =
        dyadicVal wr.mid_m.toInt wr.exp.toInt -
          dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt := by
      rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]; grind
    have hhi : dyadicVal (wr.mid_m.toInt + Int.ofNat wr.rad_m.toNat) wr.exp.toInt =
        dyadicVal wr.mid_m.toInt wr.exp.toInt +
          dyadicVal (Int.ofNat wr.rad_m.toNat) wr.exp.toInt := by
      rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind
    rw [hlo, hhi, CReal.ofRat_sub, CReal.ofRat_add] at hrBds
    exact cAbs_le_iff.mpr ⟨by dsimp only [u]; grind, by dsimp only [u]; grind⟩
  have hxBds := hxv.resolve_left hfin
  have hDiffX : cAbs ((xv - khp) - (xm - khp)) ≤
      CReal.ofRat (dyadicVal (Int.ofNat x.rad_m.toNat) x.exp.toInt) := by
    have hlo : dyadicVal (x.mid_m.toInt - Int.ofNat x.rad_m.toNat) x.exp.toInt =
        dyadicVal x.mid_m.toInt x.exp.toInt - dyadicVal (Int.ofNat x.rad_m.toNat) x.exp.toInt := by
      rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]; grind
    have hhi : dyadicVal (x.mid_m.toInt + Int.ofNat x.rad_m.toNat) x.exp.toInt =
        dyadicVal x.mid_m.toInt x.exp.toInt + dyadicVal (Int.ofNat x.rad_m.toNat) x.exp.toInt := by
      rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind
    rw [hlo, hhi, CReal.ofRat_sub, CReal.ofRat_add] at hxBds
    rw [show (xv - khp) - (xm - khp) = xv - xm by grind]
    exact cAbs_le_iff.mpr ⟨by dsimp only [xm]; grind, by dsimp only [xm]; grind⟩
  have hSinR : wSinR.Encloses (cSin (xm - khp)) := by
    rw [show cSin (xm - khp) = cSin u + (cSin (xm - khp) - cSin u) by grind]
    apply hAddSR _ _ hSinU
    have hlip := cAbs_le_iff.mp (CReal.le_trans (cSin_lip_one (xm - khp) u) hDiffR)
    rw [← CReal.ofRat_neg] at hlip
    exact hRRad _ hlip.1 hlip.2
  have hCosR : wCosR.Encloses (cCos (xm - khp)) := by
    rw [show cCos (xm - khp) = cCos u + (cCos (xm - khp) - cCos u) by grind]
    apply hAddCR _ _ hCosU
    have hlip := cAbs_le_iff.mp (CReal.le_trans (cCos_lip_one (xm - khp) u) hDiffR)
    rw [← CReal.ofRat_neg] at hlip
    exact hRRad _ hlip.1 hlip.2
  refine ⟨?_, ?_⟩
  · rw [show cSin (xv - khp) = cSin (xm - khp) + (cSin (xv - khp) - cSin (xm - khp)) by grind]
    apply hAddSX _ _ hSinR
    have hlip := cAbs_le_iff.mp (CReal.le_trans (cSin_lip_one (xv - khp) (xm - khp)) hDiffX)
    rw [← CReal.ofRat_neg] at hlip
    exact hXRad _ hlip.1 hlip.2
  · rw [show cCos (xv - khp) = cCos (xm - khp) + (cCos (xv - khp) - cCos (xm - khp)) by grind]
    apply hAddCX _ _ hCosR
    have hlip := cAbs_le_iff.mp (CReal.le_trans (cCos_lip_one (xv - khp) (xm - khp)) hDiffX)
    rw [← CReal.ofRat_neg] at hlip
    exact hXRad _ hlip.1 hlip.2

/-- Soundness of `slvs2_ball_asin` monotone endpoint hull on `|a| < 1`. -/
theorem slvs2_asin_endpoint_hull_encloses {wa wAsLo wAsHi wRes : Fb64Word}
    (hfin : wa.rad_m ≠ fb64IndetRad)
    (hInOpen : ∀ x : CReal, wa.Encloses x → -(1 : CReal) < x ∧ x < 1)
    (hLo : wAsLo.Encloses (cAsin (CReal.ofRat (fb64ToKrawIv wa).lo)))
    (hHi : wAsHi.Encloses (cAsin (CReal.ofRat (fb64ToKrawIv wa).hi)))
    (hHull : ∀ x y z : CReal, wAsLo.Encloses x → wAsHi.Encloses y → x ≤ z → z ≤ y →
      wRes.Encloses z) :
    ∀ x : CReal, wa.Encloses x → wRes.Encloses (cAsin x) := by
  intro x hx
  have hep := fb64_encloses_endpoints wa
  have hloOpen := hInOpen _ hep.1
  have hhiOpen := hInOpen _ hep.2
  have hxb := hx.resolve_left hfin
  have hle1 : cAsin (CReal.ofRat (fb64ToKrawIv wa).lo) ≤ cAsin x :=
    cAsin_mono hloOpen.1 hxb.1 (hInOpen x hx).2
  have hle2 : cAsin x ≤ cAsin (CReal.ofRat (fb64ToKrawIv wa).hi) :=
    cAsin_mono (hInOpen x hx).1 hxb.2 hhiOpen.2
  exact hHull _ _ _ hLo hHi hle1 hle2

end

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 machin_pih_114_bounds
#assert_std3 machin_pih_h2_in_ball
#assert_std3 machin_pih_59_bounds
#assert_std3 cSin_cCos_add_int_half_pi
#assert_std3 bv64_and3_eq_toInt_emod4
#assert_std3 slvs2_sin_taylor_tail
#assert_std3 slvs2_cos_taylor_tail
#assert_std3 slvs2_atan_halve4_id
#assert_std3 slvs2_atan_taylor_real
#assert_std3 slvs2_ball_mid_lt_one_of_clz
#assert_std3 slvs2_ball_err_from_abs_sound
#assert_std3 slvs2_ball_unit_interval_encloses
#assert_std3 slvs2_ball_hull_sound
#assert_std3 slvs2_ball_abs_lt_one_sound
#assert_std3 slvs2_sin_cos_widen_encloses
#assert_std3 slvs2_asin_endpoint_hull_encloses

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
