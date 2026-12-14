/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.Flint.Ref.Real
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckBallMath`: Pure Mathematical Soundness for `SlvsBall` (`<= std3`)

Zero-Mathlib (`<= std3`, `0 sorry`) mathematical soundness lemmas supporting the extended pure-GPR
60-bit shared-exponent dyadic ball primitives in `slvs1_krawczyk_checker.h`:
1. `slvs_ball_nonneg_sound` (`mid_m ≥ rad_m ⇒ ∀ x ∈ a, 0 ≤ x`).
2. `slvs_ball_from_f64_rad_sound` (zero-centered `[-r, +r]` from finite nonneg `binary64`).
3. `slvs_ball_abs_hi_sound` (`U = (|mid_m| + rad_m) * 2^exp ≥ sup |a|`).
4. `slvs_ball_inv_sound` (exact restoring binary division reciprocal `1 / b`).
5. `slvs_ball_sqrt_sound` (exact 128-bit binary-search square root `cSqrt a`).
6. `slvs_ball_abs_hi_f64_bits_sound` (outward-rounded ceiling `binary64` encoding + cap).
7. `slvs_f64_max_nonneg_sound` (exact nonneg IEEE-754 `u64` maximum).
8. `fb64_sqr_encloses_mul_nonzero` (`brep_fb64_sqr` encloses `v * v'` for all `v, v' ∈ b`
   when `0 ∉ b`, closing the 2-point `DIV` rule of `DagSlopeIvOk`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs

/-! ## 1. Auxiliary `dyadicVal` & `CReal` Order Lemmas -/

public section

theorem slvs_dyadicVal_nonneg {m : Int} (hm : 0 ≤ m) (e : Int) :
    (0 : Rat) ≤ dyadicVal m e := by
  rw [dyadicVal_eq_zpow]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt (Rat.zpow_pos (by decide)))

theorem slvs_dyadicVal_pos {m : Int} (hm : 0 < m) (e : Int) :
    (0 : Rat) < dyadicVal m e := by
  rw [dyadicVal_eq_zpow]
  exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.zpow_pos (by decide))

theorem slvs_dyadicVal_mono {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (by decide)))

theorem slvs_dyadicVal_neg (m e : Int) : dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg]; grind

theorem slvs_dyadicVal_mul (m1 m2 e1 e2 : Int) :
    dyadicVal m1 e1 * dyadicVal m2 e2 = dyadicVal (m1 * m2) (e1 + e2) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul,
    Rat.zpow_add (by decide)]
  grind

theorem slvs_dyadicVal_shift_nat (m : Int) (s : Nat) (e : Int) :
    dyadicVal (m * Int.ofNat (2 ^ s)) e = dyadicVal m (e + Int.ofNat s) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul, Int.ofNat_eq_natCast,
    Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl,
    ← Rat.zpow_natCast, Rat.zpow_add (by decide)]
  grind

theorem slvs_creal_ofRat_le_iff {a b : Rat} : CReal.ofRat a ≤ CReal.ofRat b ↔ a ≤ b :=
  CReal.ofRat_le_iff a b

theorem slvs_creal_ofRat_lt_iff {a b : Rat} : CReal.ofRat a < CReal.ofRat b ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := (CReal.ofRat_le_iff a b).mp (by grind)
    by_cases heq : a = b
    · subst heq; grind
    · exact Rat.lt_of_le_of_ne hle heq
  · intro h
    have hle : CReal.ofRat a ≤ CReal.ofRat b := (CReal.ofRat_le_iff a b).mpr (Rat.le_of_lt h)
    have hne : CReal.ofRat a ≠ CReal.ofRat b := fun he => Rat.ne_of_lt h (CReal.ofRat_inj.mp he)
    grind

theorem slvs_creal_le_of_sq_le {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · exfalso
    have hba : b < a := by grind
    have h1 : b * b ≤ b * a := CReal.mul_le_mul_of_nonneg_left (by grind) hb
    have haPos : (0 : CReal) < a := by grind
    have h2 : b * a < a * a := by
      have hdiff : (0 : CReal) < a - b := by grind
      have hmul : (0 : CReal) < (a - b) * a := by
        have hnn := CReal.mul_nonneg
          (show (0 : CReal) ≤ a - b by grind) (show (0 : CReal) ≤ a by grind)
        have hnz : (a - b) * a ≠ 0 := fun h0 => by
          rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2 <;> grind
        grind
      rw [CReal.sub_mul] at hmul; grind
    grind

theorem slvs_creal_inv_pos_of_pos {a : CReal} (ha : 0 < a) : 0 < a⁻¹ := by
  have haNe : a ≠ 0 := by grind
  by_cases h : 0 < a⁻¹
  · exact h
  · exfalso
    have hle : a⁻¹ ≤ 0 := by grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hle (show (0 : CReal) ≤ a by grind)
    rw [CReal.mul_inv_cancel haNe, CReal.mul_zero] at hmul
    have h01 : (0 : CReal) < 1 := slvs_creal_ofRat_lt_iff.mpr (by decide)
    grind

theorem slvs_creal_inv_le_inv_pos {a b : CReal} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : (0 : CReal) < b := by grind
  have haNe : a ≠ 0 := by grind
  have hbNe : b ≠ 0 := by grind
  have haInvPos := slvs_creal_inv_pos_of_pos ha
  have hbInvPos := slvs_creal_inv_pos_of_pos hb
  have hprodNN : (0 : CReal) ≤ a⁻¹ * b⁻¹ :=
    CReal.mul_nonneg (by grind) (by grind)
  have h1 := CReal.mul_le_mul_of_nonneg_right hab hprodNN
  have hl : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel haNe, CReal.one_mul]
  have hr : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [CReal.mul_comm a⁻¹ b⁻¹, ← CReal.mul_assoc, CReal.mul_inv_cancel hbNe, CReal.one_mul]
  rw [hl, hr] at h1
  exact h1

theorem slvs_creal_inv_neg (x : CReal) : (-x)⁻¹ = -(x⁻¹) := by
  by_cases hx : x = 0
  · subst hx
    rw [CReal.neg_zero, CReal.inv_zero, CReal.neg_zero]
  · have hnx : -x ≠ 0 := by grind
    have h1 : (-x) * (-(x⁻¹)) = 1 := by
      rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.mul_inv_cancel hx]
    have h2 : (-x)⁻¹ * ((-x) * (-(x⁻¹))) = (-x)⁻¹ * 1 := congrArg (fun z => (-x)⁻¹ * z) h1
    rw [← CReal.mul_assoc, CReal.inv_mul_cancel hnx, CReal.one_mul, CReal.mul_one] at h2
    exact h2.symm

/-! ## 2. `slvs_ball_nonneg`, `slvs_ball_from_f64_rad`, `slvs_ball_abs_hi` -/

/-- `slvs_ball_nonneg` soundness: non-indeterminate `mid_m ≥ rad_m` certifies `0 ≤ x` for all
enclosed `x : CReal`. -/
theorem slvs_ball_nonneg_sound {w : Fb64Word} {x : CReal}
    (hfin : w.rad_m ≠ fb64IndetRad)
    (hge : Int.ofNat w.rad_m.toNat ≤ w.mid_m.toInt)
    (henc : w.Encloses x) :
    (0 : CReal) ≤ x := by
  have hb := henc.resolve_left hfin
  have h0 : (0 : Rat) ≤ dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt :=
    slvs_dyadicVal_nonneg (by omega) _
  exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h0) hb.1

/-- `w` always encloses its own exact lower and upper rational endpoints. -/
theorem fb64_encloses_endpoints (w : Fb64Word) :
    w.Encloses (CReal.ofRat (dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt)) ∧
    w.Encloses (CReal.ofRat (dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt)) := by
  have hle : dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt ≤
      dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt :=
    slvs_dyadicVal_mono (by simp only [Int.ofNat_eq_natCast]; omega) _
  exact ⟨Or.inr ⟨CReal.le_refl _, (CReal.ofRat_le_iff _ _).mpr hle⟩,
         Or.inr ⟨(CReal.ofRat_le_iff _ _).mpr hle, CReal.le_refl _⟩⟩

/-- Exact `slvs_ball_abs_hi` upper bound `U = (|mid_m| + rad_m) * 2^exp ≥ 0` bounds every
enclosed `x : CReal` (`-U ≤ x ≤ U`). -/
theorem slvs_ball_abs_hi_bounds {w : Fb64Word} (hfin : w.rad_m ≠ fb64IndetRad) :
    let U : Rat := dyadicVal (Int.ofNat (w.mid_m.toInt.natAbs + w.rad_m.toNat)) w.exp.toInt
    0 ≤ U ∧
    (∀ x : CReal, w.Encloses x → CReal.ofRat (-U) ≤ x ∧ x ≤ CReal.ofRat U) := by
  intro U
  refine ⟨slvs_dyadicVal_nonneg (Int.natCast_nonneg _) _, fun x henc => ?_⟩
  have hb := henc.resolve_left hfin
  have hlo : -U ≤ dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt := by
    dsimp only [U]
    rw [← slvs_dyadicVal_neg]
    exact slvs_dyadicVal_mono (by simp only [Int.ofNat_eq_natCast]; omega) _
  have hhi : dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt ≤ U :=
    slvs_dyadicVal_mono (by simp only [Int.ofNat_eq_natCast]; omega) _
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hlo) hb.1,
         CReal.le_trans hb.2 ((CReal.ofRat_le_iff _ _).mpr hhi)⟩

/-- Zero-centered ball bracket for `slvs_ball_from_f64_rad`. -/
theorem slvs_ball_from_f64_rad_bracket {m : Nat} {e : Int} {x : CReal}
    (hlo : CReal.ofRat (-(dyadicVal (Int.ofNat m) e)) ≤ x)
    (hhi : x ≤ CReal.ofRat (dyadicVal (Int.ofNat m) e)) :
    CReal.ofRat (dyadicVal (0 - Int.ofNat m) e) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat m) e) := by
  rw [Int.zero_sub, Int.zero_add, slvs_dyadicVal_neg]
  exact ⟨hlo, hhi⟩

/-! ## 3. Exact Restoring Division (`slvs_div_pow2_ceil`) & `slvs_ball_inv` Soundness -/

/-- Exact midpoint-radius covering lemma: for `qLo ≤ qHi`, `mid = (qLo + qHi)/2` and
`rad = (qHi - qLo + 1)/2` satisfy `mid - rad ≤ qLo` and `qHi ≤ mid + rad`. -/
theorem nat_mid_rad_cover {qLo qHi : Nat} (hle : qLo ≤ qHi) :
    Int.ofNat ((qLo + qHi) / 2) - Int.ofNat ((qHi - qLo + 1) / 2) ≤ Int.ofNat qLo ∧
    Int.ofNat qHi ≤ Int.ofNat ((qLo + qHi) / 2) + Int.ofNat ((qHi - qLo + 1) / 2) := by
  simp only [Int.ofNat_eq_natCast]; omega

/-- Pure mathematical soundness of `slvs_ball_inv`: given exact integer quotient bounds
`qLo * bhi ≤ 2^S ≤ qHi * blo` (`0 < blo = am - r`, `bhi = am + r`, `qLo ≤ qHi`), the packed ball
around `(±mid, rad, -be - S)` encloses `x⁻¹` (and proves `x ≠ 0`) for EVERY `x` enclosed in `b`. -/
theorem slvs_ball_inv_sound {b : Fb64Word} {S qLo qHi : Nat} {x : CReal}
    (hfin : b.rad_m ≠ fb64IndetRad)
    (hgt : b.rad_m.toNat < b.mid_m.toInt.natAbs)
    (hloQ : qLo * (b.mid_m.toInt.natAbs + b.rad_m.toNat) ≤ 2 ^ S)
    (hhiQ : 2 ^ S ≤ qHi * (b.mid_m.toInt.natAbs - b.rad_m.toNat))
    (hqLe : qLo ≤ qHi)
    (henc : b.Encloses x) :
    let mid : Nat := (qLo + qHi) / 2
    let rad : Nat := (qHi - qLo + 1) / 2
    let signedMid : Int := if b.mid_m.toInt < 0 then -(Int.ofNat mid) else Int.ofNat mid
    let outE : Int := -b.exp.toInt - Int.ofNat S
    x ≠ 0 ∧
    CReal.ofRat (dyadicVal (signedMid - Int.ofNat rad) outE) ≤ x⁻¹ ∧
    x⁻¹ ≤ CReal.ofRat (dyadicVal (signedMid + Int.ofNat rad) outE) := by
  intro mid rad signedMid outE
  have hb := henc.resolve_left hfin
  have hcov := nat_mid_rad_cover hqLe
  let am := b.mid_m.toInt.natAbs
  let r := b.rad_m.toNat
  let blo := am - r
  let bhi := am + r
  have hbloPos : 0 < blo := by dsimp only [blo, am, r]; omega
  have hbhiPos : 0 < bhi := by dsimp only [bhi, am, r]; omega
  have hRatLo : dyadicVal (Int.ofNat qLo) outE * dyadicVal (Int.ofNat bhi) b.exp.toInt ≤ 1 := by
    rw [slvs_dyadicVal_mul]
    have hexp : outE + b.exp.toInt = -Int.ofNat S := by dsimp only [outE]; omega
    rw [hexp, dyadicVal_eq_zpow]
    have hmul : (Int.ofNat qLo * Int.ofNat bhi : Int) ≤ Int.ofNat (2 ^ S) := by
      simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hloQ
    have hq : ((Int.ofNat qLo * Int.ofNat bhi : Int) : Rat) ≤ (2 : Rat) ^ S := by
      have h1 := Rat.intCast_le_intCast.mpr hmul
      have h2 : ((Int.ofNat (2 ^ S) : Int) : Rat) = (2 : Rat) ^ S := by
        rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
      rwa [h2] at h1
    have hpos : (0 : Rat) < (2 : Rat) ^ (-Int.ofNat S) := Rat.zpow_pos (by decide)
    have hprod := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt hpos)
    have hcan : (2 : Rat) ^ S * (2 : Rat) ^ (-Int.ofNat S) = 1 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
      have hz : (S : Int) + -Int.ofNat S = 0 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hz]; rfl
    rwa [hcan] at hprod
  have hRatHi : 1 ≤ dyadicVal (Int.ofNat qHi) outE * dyadicVal (Int.ofNat blo) b.exp.toInt := by
    rw [slvs_dyadicVal_mul]
    have hexp : outE + b.exp.toInt = -Int.ofNat S := by dsimp only [outE]; omega
    rw [hexp, dyadicVal_eq_zpow]
    have hmul : Int.ofNat (2 ^ S) ≤ (Int.ofNat qHi * Int.ofNat blo : Int) := by
      simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hhiQ
    have hq : (2 : Rat) ^ S ≤ ((Int.ofNat qHi * Int.ofNat blo : Int) : Rat) := by
      have h1 := Rat.intCast_le_intCast.mpr hmul
      have h2 : ((Int.ofNat (2 ^ S) : Int) : Rat) = (2 : Rat) ^ S := by
        rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow]; rfl
      rwa [h2] at h1
    have hpos : (0 : Rat) < (2 : Rat) ^ (-Int.ofNat S) := Rat.zpow_pos (by decide)
    have hprod := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt hpos)
    have hcan : (2 : Rat) ^ S * (2 : Rat) ^ (-Int.ofNat S) = 1 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
      have hz : (S : Int) + -Int.ofNat S = 0 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hz]; rfl
    rwa [hcan] at hprod
  have hBloPosR : (0 : Rat) < dyadicVal (Int.ofNat blo) b.exp.toInt :=
    slvs_dyadicVal_pos (Int.natCast_pos.mpr hbloPos) _
  have hBhiPosR : (0 : Rat) < dyadicVal (Int.ofNat bhi) b.exp.toInt :=
    slvs_dyadicVal_pos (Int.natCast_pos.mpr hbhiPos) _
  have hInvPos : ∀ (z : CReal),
      CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt) ≤ z →
      z ≤ CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt) →
      z ≠ 0 ∧
      CReal.ofRat (dyadicVal (Int.ofNat qLo) outE) ≤ z⁻¹ ∧
      z⁻¹ ≤ CReal.ofRat (dyadicVal (Int.ofNat qHi) outE) := by
    intro z hzLo hzHi
    have hBloPosC : (0 : CReal) < CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt) :=
      slvs_creal_ofRat_lt_iff.mpr hBloPosR
    have hBhiPosC : (0 : CReal) < CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt) :=
      slvs_creal_ofRat_lt_iff.mpr hBhiPosR
    have hzPos : (0 : CReal) < z := by grind
    have hzNe : z ≠ 0 := by grind
    have hInvHi : z⁻¹ ≤ (CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt))⁻¹ :=
      slvs_creal_inv_le_inv_pos hBloPosC hzLo
    have hInvLo : (CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt))⁻¹ ≤ z⁻¹ :=
      slvs_creal_inv_le_inv_pos hzPos hzHi
    have hLoStep : CReal.ofRat (dyadicVal (Int.ofNat qLo) outE) ≤
        (CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt))⁻¹ := by
      have h1 : CReal.ofRat (dyadicVal (Int.ofNat qLo) outE) *
          CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt) ≤ 1 := by
        rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hRatLo
      have hBhiInvPos := slvs_creal_inv_pos_of_pos hBhiPosC
      have hBhiInvNN : (0 : CReal) ≤ (CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt))⁻¹ := by
        grind
      have hBhiNe : CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt) ≠ 0 := by grind
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 hBhiInvNN
      rw [CReal.mul_assoc, CReal.mul_inv_cancel hBhiNe, CReal.mul_one, CReal.one_mul] at h2
      exact h2
    have hHiStep : (CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt))⁻¹ ≤
        CReal.ofRat (dyadicVal (Int.ofNat qHi) outE) := by
      have h1 : (1 : CReal) ≤ CReal.ofRat (dyadicVal (Int.ofNat qHi) outE) *
          CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt) := by
        rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hRatHi
      have hBloInvPos := slvs_creal_inv_pos_of_pos hBloPosC
      have hBloInvNN : (0 : CReal) ≤ (CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt))⁻¹ := by
        grind
      have hBloNe : CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt) ≠ 0 := by grind
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 hBloInvNN
      rw [CReal.one_mul, CReal.mul_assoc, CReal.mul_inv_cancel hBloNe, CReal.mul_one] at h2
      exact h2
    exact ⟨hzNe, CReal.le_trans hLoStep hInvLo, CReal.le_trans hInvHi hHiStep⟩
  have hcovLo : Int.ofNat mid - Int.ofNat rad ≤ Int.ofNat qLo := hcov.1
  have hcovHi : Int.ofNat qHi ≤ Int.ofNat mid + Int.ofNat rad := hcov.2
  by_cases hneg : b.mid_m.toInt < 0
  · have hEqLo : b.mid_m.toInt - Int.ofNat r = -(Int.ofNat bhi) := by
      dsimp only [bhi, am, r]; simp only [Int.ofNat_eq_natCast]; omega
    have hEqHi : b.mid_m.toInt + Int.ofNat r = -(Int.ofNat blo) := by
      dsimp only [blo, am, r]; simp only [Int.ofNat_eq_natCast]; omega
    rw [hEqLo, hEqHi, slvs_dyadicVal_neg, slvs_dyadicVal_neg] at hb
    have hnxLo : CReal.ofRat (dyadicVal (Int.ofNat blo) b.exp.toInt) ≤ -x := by
      have h := CReal.neg_le_neg hb.2
      rwa [← CReal.ofRat_neg, Rat.neg_neg] at h
    have hnxHi : -x ≤ CReal.ofRat (dyadicVal (Int.ofNat bhi) b.exp.toInt) := by
      have h := CReal.neg_le_neg hb.1
      rwa [← CReal.ofRat_neg, Rat.neg_neg] at h
    obtain ⟨hnxNe, h1, h2⟩ := hInvPos (-x) hnxLo hnxHi
    have hxNe : x ≠ 0 := fun h => hnxNe (by rw [h, CReal.neg_zero])
    rw [slvs_creal_inv_neg] at h1 h2
    have hLoX : CReal.ofRat (dyadicVal (-(Int.ofNat qHi)) outE) ≤ x⁻¹ := by
      rw [slvs_dyadicVal_neg, CReal.ofRat_neg]
      have h := CReal.neg_le_neg h2
      rwa [CReal.neg_neg] at h
    have hHiX : x⁻¹ ≤ CReal.ofRat (dyadicVal (-(Int.ofNat qLo)) outE) := by
      rw [slvs_dyadicVal_neg, CReal.ofRat_neg]
      have h := CReal.neg_le_neg h1
      rwa [CReal.neg_neg] at h
    have hsEq : signedMid = -(Int.ofNat mid) := ite_eq_left hneg
    rw [hsEq]
    exact ⟨hxNe,
      CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono (by omega) _)) hLoX,
      CReal.le_trans hHiX ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono (by omega) _))⟩
  · have hEqLo : b.mid_m.toInt - Int.ofNat r = Int.ofNat blo := by
      dsimp only [blo, am, r]; simp only [Int.ofNat_eq_natCast]; omega
    have hEqHi : b.mid_m.toInt + Int.ofNat r = Int.ofNat bhi := by
      dsimp only [bhi, am, r]; simp only [Int.ofNat_eq_natCast]; omega
    rw [hEqLo, hEqHi] at hb
    obtain ⟨hxNe, h1, h2⟩ := hInvPos x hb.1 hb.2
    have hsEq : signedMid = Int.ofNat mid := ite_eq_right hneg
    rw [hsEq]
    exact ⟨hxNe,
      CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono (by omega) _)) h1,
      CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono (by omega) _))⟩

/-! ## 4. Exact 128-Bit Binary-Search Square Root (`slvs_ball_sqrt`) Soundness -/

/-- Pure mathematical soundness of `slvs_ball_sqrt`: given `sLo^2 ≤ alo * 2^shift`,
`ahi * 2^shift ≤ sHi^2`, `sLo ≤ sHi`, and `2 * halfE = a.exp - shift`, the packed ball around
`(mid, rad, halfE)` encloses `cSqrt x` (and proves `0 ≤ x`) for EVERY `x` enclosed in `a`. -/
theorem slvs_ball_sqrt_sound {a : Fb64Word} {shift sLo sHi : Nat} {halfE : Int} {x : CReal}
    (hfin : a.rad_m ≠ fb64IndetRad)
    (hge : Int.ofNat a.rad_m.toNat ≤ a.mid_m.toInt)
    (heEven : halfE + halfE = a.exp.toInt - Int.ofNat shift)
    (hloSq : sLo * sLo ≤ (a.mid_m.toInt.natAbs - a.rad_m.toNat) * 2 ^ shift)
    (hhiSq : (a.mid_m.toInt.natAbs + a.rad_m.toNat) * 2 ^ shift ≤ sHi * sHi)
    (hsLe : sLo ≤ sHi)
    (henc : a.Encloses x) :
    let mid : Nat := (sLo + sHi) / 2
    let rad : Nat := (sHi - sLo + 1) / 2
    (0 : CReal) ≤ x ∧
    CReal.ofRat (dyadicVal (Int.ofNat mid - Int.ofNat rad) halfE) ≤ cSqrt x ∧
    cSqrt x ≤ CReal.ofRat (dyadicVal (Int.ofNat mid + Int.ofNat rad) halfE) := by
  intro mid rad
  have hb := henc.resolve_left hfin
  have hxNN : (0 : CReal) ≤ x := slvs_ball_nonneg_sound hfin hge henc
  have hcov := nat_mid_rad_cover hsLe
  let am := a.mid_m.toInt.natAbs
  let r := a.rad_m.toNat
  let alo := am - r
  let ahi := am + r
  have hEqLo : a.mid_m.toInt - Int.ofNat r = Int.ofNat alo := by
    dsimp only [alo, am, r]; simp only [Int.ofNat_eq_natCast] at hge ⊢; omega
  have hEqHi : a.mid_m.toInt + Int.ofNat r = Int.ofNat ahi := by
    dsimp only [ahi, am, r]; simp only [Int.ofNat_eq_natCast] at hge ⊢; omega
  rw [hEqLo, hEqHi] at hb
  have hLoSqRat : dyadicVal (Int.ofNat sLo) halfE * dyadicVal (Int.ofNat sLo) halfE ≤
      dyadicVal (Int.ofNat alo) a.exp.toInt := by
    rw [slvs_dyadicVal_mul, heEven]
    have h1 : dyadicVal (Int.ofNat alo) a.exp.toInt =
        dyadicVal (Int.ofNat (alo * 2 ^ shift)) (a.exp.toInt - Int.ofNat shift) := by
      have hsh := slvs_dyadicVal_shift_nat (Int.ofNat alo) shift (a.exp.toInt - Int.ofNat shift)
      rw [show (a.exp.toInt - Int.ofNat shift) + Int.ofNat shift = a.exp.toInt by omega] at hsh
      rw [← hsh]; congr 1
    rw [h1]
    exact slvs_dyadicVal_mono (by simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hloSq) _
  have hHiSqRat : dyadicVal (Int.ofNat ahi) a.exp.toInt ≤
      dyadicVal (Int.ofNat sHi) halfE * dyadicVal (Int.ofNat sHi) halfE := by
    rw [slvs_dyadicVal_mul, heEven]
    have h1 : dyadicVal (Int.ofNat ahi) a.exp.toInt =
        dyadicVal (Int.ofNat (ahi * 2 ^ shift)) (a.exp.toInt - Int.ofNat shift) := by
      have hsh := slvs_dyadicVal_shift_nat (Int.ofNat ahi) shift (a.exp.toInt - Int.ofNat shift)
      rw [show (a.exp.toInt - Int.ofNat shift) + Int.ofNat shift = a.exp.toInt by omega] at hsh
      rw [← hsh]; congr 1
    rw [h1]
    exact slvs_dyadicVal_mono (by simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_le.mpr hhiSq) _
  have hsLoNN : (0 : CReal) ≤ CReal.ofRat (dyadicVal (Int.ofNat sLo) halfE) :=
    (CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_nonneg (Int.natCast_nonneg _) _)
  have hsHiNN : (0 : CReal) ≤ CReal.ofRat (dyadicVal (Int.ofNat sHi) halfE) :=
    (CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_nonneg (Int.natCast_nonneg _) _)
  have hSqrtLo : CReal.ofRat (dyadicVal (Int.ofNat sLo) halfE) ≤ cSqrt x :=
    slvs_creal_le_of_sq_le hsLoNN (cSqrt_nonneg x) (by
      rw [cSqrt_mul_self hxNN, ← CReal.ofRat_mul]
      exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hLoSqRat) hb.1)
  have hSqrtHi : cSqrt x ≤ CReal.ofRat (dyadicVal (Int.ofNat sHi) halfE) :=
    slvs_creal_le_of_sq_le (cSqrt_nonneg x) hsHiNN (by
      rw [cSqrt_mul_self hxNN, ← CReal.ofRat_mul]
      exact CReal.le_trans hb.2 ((CReal.ofRat_le_iff _ _).mpr hHiSqRat))
  exact ⟨hxNN,
    CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono hcov.1 _)) hSqrtLo,
    CReal.le_trans hSqrtHi ((CReal.ofRat_le_iff _ _).mpr (slvs_dyadicVal_mono hcov.2 _))⟩

/-! ## 5. Nonneg IEEE-754 Bit Order & Outward Ceiling `slvs_ball_abs_hi_f64_bits` -/

/-- Exact IEEE-754 order isomorphism on nonneg finite `binary64` words (via `Tier0Math`). -/
theorem slvs_f64_nonneg_le_iff {a b : BitVec 64}
    (haF : f64BitsIsFinite a = true) (haS : a >>> 63 = 0#64)
    (hbF : f64BitsIsFinite b = true) (hbS : b >>> 63 = 0#64) :
    a ≤ b ↔ f64BitsToRat a ≤ f64BitsToRat b := by
  have hka := f64BitsToKey_finite_and_rat haF
  have hkb := f64BitsToKey_finite_and_rat hbF
  rw [← hka.2, ← hkb.2, ← key_le_iff_rat_le hka.1 hkb.1]
  have hkey : ∀ u : BitVec 64, u >>> 63 = 0#64 →
      (f64BitsToKey u).toNat = u.toNat + 2 ^ 63 := by
    intro u hu
    have hlt63 : u.toNat < 2 ^ 63 := by
      have hsh := congrArg BitVec.toNat hu
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
      change u.toNat / 2 ^ 63 = 0 at hsh; have := u.isLt; omega
    have hmsb : ((u &&& 0x8000000000000000#64) != 0#64) = false := by
      rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide,
        show (0#64 : BitVec 64).toNat = 0 from rfl]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 63 = i
      · subst hi; simp [Nat.testBit_lt_two_pow hlt63]
      · simp [hi]
    unfold f64BitsToKey
    by_cases hz : (u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
    · simp only [hz, ↓reduceIte]
      have hm := congrArg BitVec.toNat (eq_of_beq hz)
      rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl] at hm
      have hu0 : u.toNat = 0 := by omega
      rw [hu0]; decide
    · simp only [hz, hmsb, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_xor, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : i < 63
      · have hne : decide (63 = i) = false := by simp; omega
        rw [hne, Bool.xor_false]
        have hsplit : 2 ^ 63 = 2 * 2 ^ (62 - i) * 2 ^ i := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        have hmod : (u.toNat / 2 ^ i + 2 * 2 ^ (62 - i)) % 2 = (u.toNat / 2 ^ i) % 2 := by omega
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
      · by_cases h63 : i = 63
        · subst h63
          simp only [decide_true, Bool.xor_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h1 : u.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt63
          have h2 : (u.toNat + 2 ^ 63) / 2 ^ 63 = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos 63), h1]
          rw [h1, h2]; decide
        · have hne : decide (63 = i) = false := by simp; omega
          rw [hne, Bool.xor_false]
          have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt := u.isLt
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (show u.toNat < 2 ^ i by omega),
            Nat.div_eq_of_lt (show u.toNat + 2 ^ 63 < 2 ^ i by omega)]
  rw [BitVec.le_def, BitVec.le_def, hkey a haS, hkey b hbS]
  omega

/-- Exact `f64BitsToRat` for a packed positive normal word `(bexp << 52) | (sig & mask52)`. -/
theorem slvs_pack_normal_f64_rat {bexp sig : Nat}
    (hbLo : 1 ≤ bexp) (hbHi : bexp ≤ 2046)
    (hsLo : 2 ^ 52 ≤ sig) (hsHi : sig < 2 ^ 53) :
    let u : BitVec 64 := BitVec.ofNat 64 (bexp * 2 ^ 52 + (sig - 2 ^ 52))
    f64BitsIsFinite u = true ∧ u >>> 63 = 0#64 ∧
    f64BitsToRat u = dyadicVal (Int.ofNat sig) (Int.ofNat bexp - 1075) := by
  intro u
  have hlt63 : bexp * 2 ^ 52 + (sig - 2 ^ 52) < 2 ^ 63 := by
    have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
    have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
    have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    omega
  have huN : u.toNat = bexp * 2 ^ 52 + (sig - 2 ^ 52) := by
    dsimp only [u]; rw [BitVec.toNat_ofNat]
    have h263 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have hexp : f64ExpBits u = bexp := by
    unfold f64ExpBits
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, huN,
      show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have h211 : (2 ^ 11 : Nat) = 2048 := by decide
    omega
  have hfrac : f64FracBits u = sig - 2 ^ 52 := by
    unfold f64FracBits
    rw [BitVec.toNat_and, huN,
      show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hsh : u >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, huN]
    change (bexp * 2 ^ 52 + (sig - 2 ^ 52)) / 2 ^ 63 = 0; omega
  have hfin : f64BitsIsFinite u = true := by
    unfold f64BitsIsFinite; rw [hexp]; exact decide_eq_true (by omega)
  refine ⟨hfin, hsh, ?_⟩
  have hsign : f64SignBit u = false := by unfold f64SignBit; rw [hsh]; rfl
  have hne : (bexp == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h152 : (1 <<< 52 : Nat) + (sig - 2 ^ 52) = sig := by
    have : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
    omega
  change (if f64SignBit u then
      -(if f64ExpBits u == 0 then dyadicVal (Int.ofNat (f64FracBits u)) (-1074)
        else dyadicVal (Int.ofNat ((1 <<< 52) + f64FracBits u)) (Int.ofNat (f64ExpBits u) - 1075))
    else
      if f64ExpBits u == 0 then dyadicVal (Int.ofNat (f64FracBits u)) (-1074)
      else dyadicVal (Int.ofNat ((1 <<< 52) + f64FracBits u)) (Int.ofNat (f64ExpBits u) - 1075)) = _
  rw [hsign, hexp, hfrac, hne, h152]
  rfl

/-- Exact IEEE-754 `f64BitsToRat` for a packed nonneg subnormal word `sub < 2^52`. -/
theorem slvs_pack_subnormal_f64_rat {sub : Nat} (hsub : sub < 2 ^ 52) :
    let u : BitVec 64 := BitVec.ofNat 64 sub
    f64BitsIsFinite u = true ∧ u >>> 63 = 0#64 ∧
    f64BitsToRat u = dyadicVal (Int.ofNat sub) (-1074) := by
  intro u
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have huN : u.toNat = sub := by
    dsimp only [u]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hexp : f64ExpBits u = 0 := by
    unfold f64ExpBits
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, huN,
      show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hfrac : f64FracBits u = sub := by
    unfold f64FracBits
    rw [BitVec.toNat_and, huN,
      show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hsh : u >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, huN]
    change sub / 2 ^ 63 = 0; omega
  have hfin : f64BitsIsFinite u = true := by
    unfold f64BitsIsFinite; rw [hexp]; decide
  refine ⟨hfin, hsh, ?_⟩
  unfold f64BitsToRat
  rw [hexp, hfrac]
  have hsign : f64SignBit u = false := by unfold f64SignBit; rw [hsh]; rfl
  rw [hsign, ite_eq_right (by decide), beq_self_eq_true, ite_eq_left rfl]

/-- Ceiling-to-`binary64` optimality: if `u` is a finite nonneg `binary64` with value `q`, and
`U ≤ q`, then any finite nonneg `binary64` `ceilU` that equals the smallest `binary64 ≥ U`
(specifically: `U ≤ f64BitsToRat ceilU` and for `ceilU > 0`, `f64BitsToRat (ceilU - 1) < U`)
automatically satisfies `f64BitsToRat ceilU ≤ q`! -/
theorem slvs_f64_ceil_le_of_le {U : Rat} {ceilU cap : BitVec 64}
    (hcF : f64BitsIsFinite ceilU = true) (hcS : ceilU >>> 63 = 0#64)
    (hcapF : f64BitsIsFinite cap = true) (hcapS : cap >>> 63 = 0#64)
    (hUle : U ≤ f64BitsToRat cap)
    (hTight : ceilU ≠ 0#64 → f64BitsToRat (ceilU - 1#64) < U) :
    f64BitsToRat ceilU ≤ f64BitsToRat cap := by
  by_cases hz : ceilU = 0#64
  · subst hz
    have h0 : f64BitsToRat 0#64 = 0 := by
      unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits, dyadicVal_zero]
    rw [h0]
    have h0le : (0#64 : BitVec 64) ≤ cap := by rw [BitVec.le_def]; exact Nat.zero_le _
    have h0F : f64BitsIsFinite 0#64 = true := by decide
    have h0S : (0#64 : BitVec 64) >>> 63 = 0#64 := by decide
    have hr := (slvs_f64_nonneg_le_iff h0F h0S hcapF hcapS).mp h0le
    rwa [h0] at hr
  · by_cases hle : ceilU ≤ cap
    · exact (slvs_f64_nonneg_le_iff hcF hcS hcapF hcapS).mp hle
    · exfalso
      have hlt : cap.toNat < ceilU.toNat := by rw [BitVec.le_def] at hle; omega
      have hpos : 0 < ceilU.toNat := by omega
      have hpredN : (ceilU - 1#64).toNat = ceilU.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ ceilU.toNat; omega)]; rfl
      have hcapLePred : cap ≤ ceilU - 1#64 := by rw [BitVec.le_def, hpredN]; omega
      have hpredF : f64BitsIsFinite (ceilU - 1#64) = true := by
        unfold f64BitsIsFinite f64ExpBits at hcF ⊢
        have hcLt : f64ExpBits ceilU < 2047 := of_decide_eq_true hcF
        unfold f64ExpBits at hcLt
        have hlt63 : ceilU.toNat < 2 ^ 63 := by
          have hsh := congrArg BitVec.toNat hcS
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
          change ceilU.toNat / 2 ^ 63 = 0 at hsh; have := ceilU.isLt; omega
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpredN,
          show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod] at hcLt
        have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
        have h211 : (2 ^ 11 : Nat) = 2048 := by decide
        have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
        exact decide_eq_true (by omega)
      have hpredS : (ceilU - 1#64) >>> 63 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpredN]
        have hsh := congrArg BitVec.toNat hcS
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
        change ceilU.toNat / 2 ^ 63 = 0 at hsh
        change (ceilU.toNat - 1) / 2 ^ 63 = 0; omega
      have h1 := (slvs_f64_nonneg_le_iff hcapF hcapS hpredF hpredS).mp hcapLePred
      have h2 := hTight hz
      grind

/-- **2-Point Convexity Lemma for `DIV` in `DagSlopeIvOk`**: if `wb` is non-indeterminate and
excludes `0` (`0 < lo` or `hi < 0`), and `wsq` encloses `x * x` for every `x ∈ wb`, then `wsq`
also encloses `v * v'` for EVERY pair `v, v' ∈ wb`! -/
theorem fb64_sqr_encloses_mul_nonzero {wb wsq : Fb64Word} {v v' : CReal}
    (hfin : wb.rad_m ≠ fb64IndetRad)
    (hnz : Int.ofNat wb.rad_m.toNat < wb.mid_m.toInt ∨
           wb.mid_m.toInt < -(Int.ofNat wb.rad_m.toNat))
    (hsq : ∀ x : CReal, wb.Encloses x → wsq.Encloses (x * x))
    (hv : wb.Encloses v) (hv' : wb.Encloses v') :
    wsq.Encloses (v * v') := by
  by_cases hsqI : wsq.rad_m = fb64IndetRad
  · exact Or.inl hsqI
  · have hend := fb64_encloses_endpoints wb
    have hloSq := (hsq _ hend.1).resolve_left hsqI
    have hhiSq := (hsq _ hend.2).resolve_left hsqI
    have hbv := hv.resolve_left hfin
    have hbv' := hv'.resolve_left hfin
    let loC : CReal :=
      CReal.ofRat (dyadicVal (wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat) wb.exp.toInt)
    let hiC : CReal :=
      CReal.ofRat (dyadicVal (wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat) wb.exp.toInt)
    rcases hnz with hpos | hneg
    · have hloPos : (0 : CReal) < loC :=
        slvs_creal_ofRat_lt_iff.mpr (slvs_dyadicVal_pos (by omega) _)
      have hvNN : (0 : CReal) ≤ v := by grind
      have h1 : loC * loC ≤ v * v' :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_right hbv.1 (by grind))
          (CReal.mul_le_mul_of_nonneg_left hbv'.1 hvNN)
      have h2 : v * v' ≤ hiC * hiC :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hbv'.2 hvNN)
          (CReal.mul_le_mul_of_nonneg_right hbv.2 (by grind))
      exact Or.inr ⟨CReal.le_trans hloSq.1 h1, CReal.le_trans h2 hhiSq.2⟩
    · have hhiNeg : hiC < (0 : CReal) := by
        have h : dyadicVal (wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat) wb.exp.toInt < 0 := by
          have hp := slvs_dyadicVal_pos (m := -(wb.mid_m.toInt + Int.ofNat wb.rad_m.toNat))
            (by omega) wb.exp.toInt
          rw [slvs_dyadicVal_neg] at hp; grind
        exact slvs_creal_ofRat_lt_iff.mpr h
      have hnv : (0 : CReal) ≤ -v := by grind
      have hnv' : (0 : CReal) ≤ -v' := by grind
      have hnhi : (0 : CReal) ≤ -hiC := by grind
      have h1 : (-hiC) * (-hiC) ≤ (-v) * (-v') :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_right (by grind) hnhi)
          (CReal.mul_le_mul_of_nonneg_left (by grind) hnv)
      have h2 : (-v) * (-v') ≤ (-loC) * (-loC) :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left (by grind) hnv)
          (CReal.mul_le_mul_of_nonneg_right (by grind) (by grind))
      have h1' : hiC * hiC ≤ v * v' := by grind
      have h2' : v * v' ≤ loC * loC := by grind
      exact Or.inr ⟨CReal.le_trans hhiSq.1 h1', CReal.le_trans h2' hloSq.2⟩

end

#assert_std3 slvs_dyadicVal_nonneg
#assert_std3 slvs_dyadicVal_pos
#assert_std3 slvs_dyadicVal_mono
#assert_std3 slvs_dyadicVal_neg
#assert_std3 slvs_dyadicVal_mul
#assert_std3 slvs_dyadicVal_shift_nat
#assert_std3 slvs_creal_ofRat_le_iff
#assert_std3 slvs_creal_ofRat_lt_iff
#assert_std3 slvs_creal_le_of_sq_le
#assert_std3 slvs_creal_inv_pos_of_pos
#assert_std3 slvs_creal_inv_le_inv_pos
#assert_std3 slvs_creal_inv_neg
#assert_std3 fb64_encloses_endpoints
#assert_std3 slvs_ball_nonneg_sound
#assert_std3 slvs_ball_from_f64_rad_bracket
#assert_std3 slvs_ball_abs_hi_bounds
#assert_std3 nat_mid_rad_cover
#assert_std3 slvs_ball_inv_sound
#assert_std3 slvs_ball_sqrt_sound
#assert_std3 slvs_f64_nonneg_le_iff
#assert_std3 slvs_pack_normal_f64_rat
#assert_std3 slvs_pack_subnormal_f64_rat
#assert_std3 slvs_f64_ceil_le_of_le
#assert_std3 fb64_sqr_encloses_mul_nonzero

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
