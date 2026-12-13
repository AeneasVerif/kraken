/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2Math`: Pure Tier-2 Dual-Gap Algebra & FP Bounds (`<= std3`)

Zero-FrameCalc pure math kit imported by `Tier2PrimalComp`, `Tier2GroupElitComp`,
`Tier2GroupSglComp`, `Tier2DualCertComp`, and `Tier2InactiveIdent`:
1. Tight IEEE-754 shrink lemmas (`f64_lt_one_le_one_sub_u64`, `ivNextDn_normal_shrink`,
   `f64Mul_ivNextDn_shrink`, `ivNextUp_sqrt_5u`) for active-SGL 6-try projection.
2. Uniform `pow2Z` no-overflow & nonnegativity bounds on `Tier2DualGapRegime`.
3. Active-SGL 6-try norm-projection closure (`sgl_active_unorm_le_gw_after_6`, `shrink5_le_149_10`).
4. Exact inactive-SGL zero-block monotone descent (`t2_sgl_inactive_zero_descent`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open Float.Model

/-! ## 1. Tight IEEE-754 Shrink & Sqrt Lemmas (`<= std3`) -/

private theorem f64_nonneg_lt_2p63 {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) : b.toNat < 2 ^ 63 := by
  have hdec := f64_toNat_decomp b
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
  have he := (f64IsFinite_iff_exp_lt b).mp hfin
  have hm := f64Mant_lt b
  have hpow : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
  have h1 : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2046 * 2 ^ 52 + 2 ^ 52 < 2048 * 2 ^ 52 := by have := Nat.two_pow_pos 52; omega
  omega

private theorem f64ValRat_strictMono_nonneg {a b : BitVec 64}
    (hsa : f64Sign a = false) (hsb : f64Sign b = false)
    (_hfa : f64IsFinite a = true) (_hfb : f64IsFinite b = true)
    (hlt : a.toNat < b.toNat) : f64ValRat a < f64ValRat b := by
  have hda := f64_toNat_decomp a;
    simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hda
  have hdb := f64_toNat_decomp b;
    simp only [hsb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdb
  have hma := f64Mant_lt a; have hmb := f64Mant_lt b
  have hva : f64ValRat a = f64MagRat a := by unfold f64ValRat; simp [hsa]
  have hvb : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hsb]
  rw [hva, hvb]; unfold f64MagRat
  by_cases heq : f64Exp a = f64Exp b
  · have hmlt : f64Mant a < f64Mant b := by omega
    rw [heq]
    by_cases h0 : f64Exp b = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hmlt) (pow2Z_pos (-1074))
    · have hne : (f64Exp b == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega))
        (pow2Z_pos ((f64Exp b : Int) - 1075))
  · have helt : f64Exp a < f64Exp b := by
      by_cases h1 : f64Exp a < f64Exp b
      · exact h1
      · exfalso
        have hge : f64Exp b + 1 ≤ f64Exp a := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ 52) hge
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hneb : (f64Exp b == 0) = false := beq_false_of_ne (by omega)
    simp only [hneb, Bool.false_eq_true, ↓reduceIte]
    have hlowB : ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075) ≤
        ((2 ^ 52 + f64Mant b : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075) :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
        (Rat.le_of_lt (pow2Z_pos _))
    by_cases ha0 : f64Exp a = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte]
      have h1 : (f64Mant a : Rat) * pow2Z (-1074) <
          ((2 ^ 52 : Nat) : Rat) * pow2Z (-1074) :=
        Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hma) (pow2Z_pos (-1074))
      have h2 : pow2Z (-1074) ≤ pow2Z ((f64Exp b : Int) - 1075) := pow2Z_le_of_le (by omega)
      have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := 2 ^ 52))
      grind
    · have hnea : (f64Exp a == 0) = false := beq_false_of_ne ha0
      simp only [hnea, Bool.false_eq_true, ↓reduceIte]
      have h1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) <
          ((2 ^ 53 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) :=
        Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega)) (pow2Z_pos _)
      have h2 : ((2 ^ 53 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) =
          ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1074) := by
        have hcast : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
          rw [Nat.pow_succ, Rat.natCast_mul]; rfl
        have hstep : 2 * pow2Z ((f64Exp a : Int) - 1075) = pow2Z ((f64Exp a : Int) - 1074) := by
          rw [← pow2Z_add_one]; congr 1; omega
        rw [hcast, Rat.mul_assoc, hstep]
      have h3 : pow2Z ((f64Exp a : Int) - 1074) ≤ pow2Z ((f64Exp b : Int) - 1075) :=
        pow2Z_le_of_le (by omega)
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := 2 ^ 52))
      grind

private theorem f64ValRat_mono_nonneg {a b : BitVec 64}
    (hsa : f64Sign a = false) (hsb : f64Sign b = false)
    (hfa : f64IsFinite a = true) (hfb : f64IsFinite b = true)
    (hle : a.toNat ≤ b.toNat) : f64ValRat a ≤ f64ValRat b := by
  by_cases heq : a.toNat = b.toNat
  · rw [BitVec.eq_of_toNat_eq heq]; exact Rat.le_refl
  · exact Rat.le_of_lt (f64ValRat_strictMono_nonneg hsa hsb hfa hfb (by omega))

private theorem f64UlpRat_ge_of_normal {b : BitVec 64} (_hfin : f64IsFinite b = true)
    (hs : f64Sign b = false) (hexp : 1 ≤ f64Exp b) :
    (f64Mant b = 0 → f64UlpRat b / 2 = u64 * f64ValRat b) ∧
    (f64Mant b ≠ 0 → f64UlpRat b / 2 < u64 * f64ValRat b ∧ u64 * f64ValRat b < f64UlpRat b) := by
  have hval : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hs]
  have hne0 : (f64Exp b == 0) = false := beq_false_of_ne (by omega)
  have hmag : f64MagRat b =
      (((2 ^ 52 + f64Mant b : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075)) := by
    unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hulp : f64UlpRat b = pow2Z ((f64Exp b : Int) - 1075) := by
    unfold f64UlpRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have huEq : u64 * ((2 ^ 52 : Nat) : Rat) = 1 / 2 := by
    unfold u64; rw [← pow2Z_nat_eq 52, ← pow2Z_add]
    have : (-53 : Int) + ((52 : Nat) : Int) = -1 := by omega
    rw [this, pow2Z_neg_one]
  have hpos := pow2Z_pos ((f64Exp b : Int) - 1075)
  constructor
  · intro hm0
    rw [hval, hmag, hulp, hm0, Nat.add_zero]
    have : u64 * (((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075)) =
        (u64 * ((2 ^ 52 : Nat) : Rat)) * pow2Z ((f64Exp b : Int) - 1075) := by grind
    rw [this, huEq]; grind
  · intro hmne
    rw [hval, hmag, hulp]
    have hmlt := f64Mant_lt b
    have hgt52 : ((2 ^ 52 : Nat) : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (by omega)
    have hlt53 : ((2 ^ 52 + f64Mant b : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (by omega)
    have hu53 : u64 * ((2 ^ 53 : Nat) : Rat) = 1 := by
      unfold u64; rw [← pow2Z_nat_eq 53, ← pow2Z_add]
      have : (-53 : Int) + ((53 : Nat) : Int) = 0 := by omega
      rw [this, pow2Z_zero]
    have hlo1 := Rat.mul_lt_mul_of_pos_left hgt52 u64_pos; rw [huEq] at hlo1
    have hlo2 := Rat.mul_lt_mul_of_pos_right hlo1 hpos
    have hhi1 := Rat.mul_lt_mul_of_pos_left hlt53 u64_pos; rw [hu53] at hhi1
    have hhi2 := Rat.mul_lt_mul_of_pos_right hhi1 hpos
    exact ⟨by grind, by grind⟩

private theorem f64Exp_gt_one_of_ge {b : BitVec 64} {e : Int} (he : -1000 ≤ e)
    (hge : pow2Z e ≤ f64ValRat b) : f64Sign b = false ∧ 1 < f64Exp b := by
  have hpos : 0 < f64ValRat b := by have := pow2Z_pos e; grind
  have hs : f64Sign b = false := by
    by_cases h : f64Sign b = true
    · exfalso; unfold f64ValRat at hpos; simp only [h, ↓reduceIte] at hpos
      have := f64MagRat_nonneg b; grind
    · exact Bool.eq_false_iff.mpr h
  refine ⟨hs, ?_⟩
  by_cases hgt : 1 < f64Exp b
  · exact hgt
  · exfalso
    have hexpLe : f64Exp b ≤ 1 := by omega
    have hmag : f64MagRat b ≤ pow2Z (-1021) := by
      unfold f64MagRat
      have hmlt := f64Mant_lt b
      by_cases h0 : f64Exp b = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        have h1 : (f64Mant b : Rat) ≤ pow2Z ((52 : Nat) : Int) := by
          rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hmlt)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-1074)))
        rw [← pow2Z_add] at h2
        exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
      · have he1 : f64Exp b = 1 := by omega
        have hne0 : (f64Exp b == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have h1 : ((2 ^ 52 + f64Mant b : Nat) : Rat) ≤ pow2Z ((53 : Nat) : Int) := by
          rw [pow2Z_nat_eq 53]; exact Rat.natCast_le_natCast.mpr (by omega)
        have h2 :=
          Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
        rw [← pow2Z_add] at h2
        exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    have hval : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hs]
    have hlt : pow2Z (-1021) < pow2Z e := pow2Z_lt_of_lt_z (by omega)
    grind

private theorem f64NextDn_eq_sub1 {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) (hne0 : b ≠ 0#64) : f64NextDn b = b - 1#64 := by
  have hnan := isFloatNaN_of_f64IsFinite_true hfin
  rw [← ivNextDn_eq_f64NextDn b hnan]
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) :=
    fun hl => by have := (f64IsNaN_iff b).mpr hl; rw [hnan] at this; cases this
  have hnotNinf : (b == 0xFFF0000000000000#64) = false :=
    beq_false_of_ne fun heq => by rw [heq] at hs; cases hs
  have hnotZ : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false :=
    beq_false_of_ne fun heq => by
      have h1 := congrArg BitVec.toNat heq; rw [f64AbsBits_toNat] at h1
      have hlt63 := f64_nonneg_lt_2p63 hs hfin
      rw [Nat.mod_eq_of_lt hlt63] at h1; exact hne0 (BitVec.eq_of_toNat_eq h1)
  have hs0 : ((b &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
    by_cases hne : (b &&& 0x8000000000000000#64) ≠ 0#64
    · have := (f64Sign_iff_mask b).mpr hne; rw [this] at hs; cases hs
    · exact Classical.not_not.mp hne)
  unfold ivNextDn; simp [hnotNan, hnotNinf, hnotZ, hs0]

/-- Every finite binary64 `b` with `val(b) ≥ 2^-900` shrinks by at least `(1 - u64)` under
`ivNextDn`! -/
public theorem ivNextDn_normal_shrink {b : BitVec 64} (hfin : f64IsFinite b = true)
    (hge : pow2Z (-900) ≤ f64ValRat b) :
    f64ValRat (ivNextDn b) ≤ (1 - u64) * f64ValRat b := by
  have ⟨hs, hexp⟩ := f64Exp_gt_one_of_ge (by omega) hge
  have hne0 : b ≠ 0#64 := fun h => by
    subst h; rw [f64ValRat_zero] at hge; have := pow2Z_pos (-900); grind
  have hnan : isFloatNaN .d b = false := isFloatNaN_of_f64IsFinite_true hfin
  rw [ivNextDn_valRat_eq_f64NextDn b hnan, f64ValRat_nextDn_pos hs hfin hne0]
  have ⟨h0, h1⟩ := f64UlpRat_ge_of_normal hfin hs (by omega)
  by_cases hm : f64Mant b = 0
  · simp only [hexp, hm, and_self, ↓reduceIte]; rw [h0 hm]; grind
  · simp only [hm, and_false, ↓reduceIte]; have := (h1 hm).2; grind

/-- Any finite binary64 `d` with `f64ValRat d < 1` satisfies `f64ValRat d ≤ 1 - u64`. -/
public theorem f64_lt_one_le_one_sub_u64 {d : BitVec 64} (_hfin : f64IsFinite d = true)
    (hlt : f64ValRat d < 1) : f64ValRat d ≤ 1 - u64 := by
  by_cases hs : f64Sign d = true
  · have hle0 : f64ValRat d ≤ 0 := by
      unfold f64ValRat; simp only [hs, ↓reduceIte]; have := f64MagRat_nonneg d; grind
    have := u64_le_half_z; grind
  · have hsf : f64Sign d = false := Bool.eq_false_iff.mpr hs
    have hval : f64ValRat d = f64MagRat d := by unfold f64ValRat; simp [hsf]
    have hexp : f64Exp d < 1023 := by
      by_cases hltE : f64Exp d < 1023
      · exact hltE
      · exfalso
        have hne0 : (f64Exp d == 0) = false := beq_false_of_ne (by omega)
        have h1 : 1 ≤ f64MagRat d := by
          unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          have hm1 : pow2Z ((52 : Nat) : Int) ≤ ((2 ^ 52 + f64Mant d : Nat) : Rat) := by
            rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (by omega)
          have hp1 : pow2Z (-52) ≤ pow2Z ((f64Exp d : Int) - 1075) := pow2Z_le_of_le (by omega)
          have hmul := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos ((52 : Nat) : Int)))
            (Rat.le_of_lt (pow2Z_pos (-52))) hm1 hp1
          rw [← pow2Z_add] at hmul
          have hz : ((52 : Nat) : Int) + (-52) = 0 := by omega
          rw [hz, pow2Z_zero] at hmul; exact hmul
        grind
    have hmlt := f64Mant_lt d
    by_cases h0 : f64Exp d = 0
    · have hle : f64MagRat d ≤ pow2Z (-1022) := by
        unfold f64MagRat; simp only [h0, beq_self_eq_true, ↓reduceIte]
        have h1 : (f64Mant d : Rat) ≤ pow2Z ((52 : Nat) : Int) := by
          rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hmlt)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-1074)))
        rw [← pow2Z_add] at h2; exact h2
      have h2 : pow2Z (-1022) ≤ 1 / 2 := by
        rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      have := u64_le_half_z; grind
    · have hne0 : (f64Exp d == 0) = false := beq_false_of_ne h0
      have hle : f64MagRat d ≤ 1 - u64 := by
        unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have hmLe : ((2 ^ 52 + f64Mant d : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega)
        have hp : pow2Z ((f64Exp d : Int) - 1075) ≤ pow2Z (-53) := pow2Z_le_of_le (by omega)
        have h2 := rat_mul_le_mul_nn Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _)) hmLe hp
        have hsub : ((2 ^ 53 - 1 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) - 1 := by
          have h1 := Rat.natCast_add (2 ^ 53 - 1) 1
          have h2 : 2 ^ 53 - 1 + 1 = 2 ^ 53 := Nat.sub_add_cancel (Nat.one_le_two_pow)
          rw [h2] at h1; grind
        have h53 : ((2 ^ 53 : Nat) : Rat) * pow2Z (-53) = 1 := by
          rw [← pow2Z_nat_eq 53, ← pow2Z_add]
          rw [show ((53 : Nat) : Int) + (-53) = 0 by omega, pow2Z_zero]
        unfold u64; rw [hsub] at h2; grind
      grind

/-- Multiplying normal positive `a ≥ 2^-900` by `b ∈ [2^-10, 1 - u64]` via `f64_mul_lo`
(`ivNextDn (f64Mul a b)`) drops `a` by at least `(1 - 2 * u64)`! -/
public theorem f64Mul_ivNextDn_shrink {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (haLo : pow2Z (-900) ≤ f64ValRat a) (haHi : f64ValRat a ≤ pow2Z 900)
    (hbLo : pow2Z (-10) ≤ f64ValRat b) (hbHi : f64ValRat b ≤ 1 - u64) :
    let r := ivNextDn (f64Mul a b)
    f64IsFinite r = true ∧
    f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
      f64ValRat r ∧
    f64ValRat r ≤ f64ValRat a * f64ValRat b ∧
    f64ValRat r ≤ (1 - 2 * u64) * f64ValRat a := by
  have haPos : 0 < f64ValRat a := by have := pow2Z_pos (-900); grind
  have hbPos : 0 < f64ValRat b := by have := pow2Z_pos (-10); grind
  have habAbs900 : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 900 := by
    rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos))]
    have h1 := rat_mul_le_mul_nn (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos) haHi
      (by have := u64_pos; grind : f64ValRat b ≤ 1)
    grind
  have habAbs : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 :=
    Rat.le_trans habAbs900 (pow2Z_le_of_le (by omega))
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow ha hb
  have hpFin : f64IsFinite (f64Mul a b) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_z habAbs900 (by omega))
  have hdn := ivNextDn_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
    (fmul_mixedRnErr ha hb hpFin) habAbs
  refine ⟨hdn.1, hdn.2.1, hdn.2.2, ?_⟩
  have ⟨hsa, hexpa⟩ := f64Exp_gt_one_of_ge (by omega) haLo
  have hne0a : a ≠ 0#64 := fun h => by
    subst h; rw [f64ValRat_zero] at haLo; have := pow2Z_pos (-900); grind
  have hdnA_err := ivNextDn_finite_and_err ha (by
    rw [rat_abs_of_nn (Rat.le_of_lt haPos)]; exact Rat.le_trans haHi (pow2Z_le_of_le (by omega)))
  have hnanA := isFloatNaN_of_f64IsFinite_true ha
  have haDnFin : f64IsFinite (f64NextDn a) = true := by
    have := hdnA_err.1; rwa [f64IsFinite_ivNextDn a hnanA] at this
  have hdnGe901 : pow2Z (-901) ≤ f64ValRat (f64NextDn a) := by
    have h := hdnA_err.2.2
    rw [ivNextDn_valRat_eq_f64NextDn a hnanA, rat_abs_of_nn (Rat.le_of_lt haPos)] at h
    have hu : 2 * u64 ≤ 1 / 4 := by
      unfold u64
      have h1 : 2 * pow2Z (-53) = pow2Z (-52) := (pow2Z_add_one (-53)).symm
      have h2 : (1 : Rat) / 4 = pow2Z (-2) := by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind
      rw [h1, h2]; exact pow2Z_le_of_le (by omega)
    have heta : 2 * eta64 ≤ pow2Z (-902) := by
      unfold eta64
      have h1 : 2 * pow2Z (-1075) = pow2Z (-1074) := (pow2Z_add_one (-1075)).symm
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have h900 := pow2Z_add_one (-901); have h901 := pow2Z_add_one (-902)
    have := pow2Z_pos (-902)
    have := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt haPos)
    grind
  have ⟨hsDn, hexpDn⟩ := f64Exp_gt_one_of_ge (by omega) hdnGe901
  have hdnNe0 : f64NextDn a ≠ 0#64 := fun h => by
    rw [h, f64ValRat_zero] at hdnGe901; have := pow2Z_pos (-901); grind
  have hpLo : pow2Z (-911) ≤ f64ValRat (f64Mul a b) := by
    have hprod : pow2Z (-910) ≤ f64ValRat a * f64ValRat b := by
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-900)))
        (Rat.le_of_lt (pow2Z_pos (-10))) haLo hbLo
      rw [← pow2Z_add] at hm; exact hm
    have h1 := rat_abs_le_iff.mp (fmul_mixedRnErr ha hb hpFin)
    rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos))] at h1
    have hu : u64 ≤ 1 / 4 := by
      unfold u64
      have h2 : (1 : Rat) / 4 = pow2Z (-2) := by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind
      rw [h2]; exact pow2Z_le_of_le (by omega)
    have heta : eta64 ≤ pow2Z (-912) := by unfold eta64; exact pow2Z_le_of_le (by omega)
    have h910 := pow2Z_add_one (-911); have h911 := pow2Z_add_one (-912)
    have := pow2Z_pos (-912)
    have := Rat.mul_le_mul_of_nonneg_right hu
      (Rat.mul_nonneg (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos))
    grind
  have ⟨hsP, _⟩ := f64Exp_gt_one_of_ge (by omega) hpLo
  have hdnEqA : f64NextDn a = a - 1#64 := f64NextDn_eq_sub1 hsa ha hne0a
  have hmid : f64ValRat a * f64ValRat b ≤ (1 - u64) * f64ValRat a := by
    have := Rat.mul_le_mul_of_nonneg_left hbHi (Rat.le_of_lt haPos); grind
  have hpLeDn : f64ValRat (f64Mul a b) ≤ f64ValRat (f64NextDn a) := by
    by_cases hle : f64ValRat (f64Mul a b) ≤ f64ValRat (f64NextDn a)
    · exact hle
    · exfalso
      have hpGeA : f64ValRat a ≤ f64ValRat (f64Mul a b) := by
        by_cases hge : f64ValRat a ≤ f64ValRat (f64Mul a b)
        · exact hge
        · exfalso
          have hltNat : (f64Mul a b).toNat < a.toNat := by
            by_cases h1 : (f64Mul a b).toNat < a.toNat
            · exact h1
            · exfalso; have := f64ValRat_mono_nonneg hsa hsP ha hpFin (by omega); grind
          have hgtNat : (f64NextDn a).toNat < (f64Mul a b).toNat := by
            by_cases h1 : (f64NextDn a).toNat < (f64Mul a b).toNat
            · exact h1
            · exfalso; have := f64ValRat_mono_nonneg hsP hsDn hpFin haDnFin (by omega); grind
          have hsub : (f64NextDn a).toNat = a.toNat - 1 := by
            rw [hdnEqA]; have := a.isLt
            have hposN : 0 < a.toNat := by
              have : a.toNat ≠ 0 := fun h => hne0a (BitVec.eq_of_toNat_eq h); omega
            rw [BitVec.toNat_sub]; simp; omega
          omega
      have hnear := (fmul_isNearestF64 ha hb hpFin).2 (f64NextDn a) haDnFin
      have hdn1 := f64ValRat_nextDn_pos hsa ha hne0a
      have ⟨h0a, h1a⟩ := f64UlpRat_ge_of_normal ha hsa (by omega)
      have hdiffP : 0 ≤ f64ValRat (f64Mul a b) - f64ValRat a * f64ValRat b := by
        have := u64_pos; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt haPos); grind
      rw [rat_abs_of_nn hdiffP,
        rat_abs_eq (f64ValRat (f64NextDn a) - f64ValRat a * f64ValRat b)] at hnear
      by_cases hm : f64Mant a = 0
      · simp only [hexpa, hm, and_self, ↓reduceIte] at hdn1; rw [h0a hm] at hdn1
        rw [hdn1] at hnear; split at hnear <;> grind
      · simp only [hm, and_false, ↓reduceIte] at hdn1; have ⟨hgtHalf, _⟩ := h1a hm
        have hltMid : f64ValRat a * f64ValRat b < f64ValRat a - f64UlpRat a / 2 := by grind
        rw [hdn1] at hnear; split at hnear <;> grind
  have hdn2Fin : f64IsFinite (f64NextDn (f64NextDn a)) = true := by
    have h := (ivNextDn_finite_and_err haDnFin (by
      rw [rat_abs_of_nn (by have := pow2Z_pos (-901); grind)]
      exact Rat.le_trans (Rat.le_of_lt (f64NextDn_lt_valRat ha haDnFin))
        (Rat.le_trans haHi (pow2Z_le_of_le (by omega))))).1
    rwa [f64IsFinite_ivNextDn _ (isFloatNaN_of_f64IsFinite_true haDnFin)] at h
  have hdn2Le : f64ValRat (ivNextDn (f64Mul a b)) ≤ f64ValRat (f64NextDn (f64NextDn a)) := by
    have hnanP := isFloatNaN_of_f64IsFinite_true hpFin
    rw [ivNextDn_valRat_eq_f64NextDn _ hnanP]
    have hleNat : (f64Mul a b).toNat ≤ (f64NextDn a).toNat := by
      by_cases h1 : (f64Mul a b).toNat ≤ (f64NextDn a).toNat
      · exact h1
      · exfalso; have := f64ValRat_strictMono_nonneg hsDn hsP haDnFin hpFin (by omega); grind
    have hdnPEq : f64NextDn (f64Mul a b) = f64Mul a b - 1#64 :=
      f64NextDn_eq_sub1 hsP hpFin (fun h => by
        rw [h, f64ValRat_zero] at hpLo; have := pow2Z_pos (-911); grind)
    have hdn2Eq : f64NextDn (f64NextDn a) = f64NextDn a - 1#64 :=
      f64NextDn_eq_sub1 hsDn haDnFin hdnNe0
    have hposP : 0 < (f64Mul a b).toNat := by
      have : (f64Mul a b).toNat ≠ 0 := fun h => by
        have hz : f64Mul a b = 0#64 := BitVec.eq_of_toNat_eq h
        rw [hz, f64ValRat_zero] at hpLo; have := pow2Z_pos (-911); grind
      omega
    have hsubP : (f64NextDn (f64Mul a b)).toNat = (f64Mul a b).toNat - 1 := by
      rw [hdnPEq]; have := (f64Mul a b).isLt; rw [BitVec.toNat_sub]; simp; omega
    have hsubD : (f64NextDn (f64NextDn a)).toNat = (f64NextDn a).toNat - 1 := by
      rw [hdn2Eq]; have := (f64NextDn a).isLt; rw [BitVec.toNat_sub]; simp; omega
    have hsDnP : f64Sign (f64NextDn (f64Mul a b)) = false := by
      have hlt63 := f64_nonneg_lt_2p63 hsP hpFin
      exact Bool.eq_false_iff.mpr fun h => by rw [f64Sign_iff_ge, hsubP] at h; omega
    have hsDn2 : f64Sign (f64NextDn (f64NextDn a)) = false := by
      have hlt63 := f64_nonneg_lt_2p63 hsDn haDnFin
      exact Bool.eq_false_iff.mpr fun h => by rw [f64Sign_iff_ge, hsubD] at h; omega
    have hfinDnP : f64IsFinite (f64NextDn (f64Mul a b)) = true := by
      have := hdn.1; rwa [f64IsFinite_ivNextDn _ hnanP] at this
    exact f64ValRat_mono_nonneg hsDnP hsDn2 hfinDnP hdn2Fin (by omega)
  have hdn1 := f64ValRat_nextDn_pos hsa ha hne0a
  have hdn2 := f64ValRat_nextDn_pos hsDn haDnFin hdnNe0
  have ⟨h0a, h1a⟩ := f64UlpRat_ge_of_normal ha hsa (by omega)
  have hdecA := f64_toNat_decomp a
  simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecA
  have hdecD := f64_toNat_decomp (f64NextDn a)
  simp only [hsDn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecD
  have hsubA : (f64NextDn a).toNat = a.toNat - 1 := by
    rw [hdnEqA]; have := a.isLt
    have hposN : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun h => hne0a (BitVec.eq_of_toNat_eq h); omega
    rw [BitVec.toNat_sub]; simp; omega
  have hmltD := f64Mant_lt (f64NextDn a); have hmltA := f64Mant_lt a
  by_cases hm0 : f64Mant a = 0
  · have heqExp : f64Exp (f64NextDn a) = f64Exp a - 1 ∧ f64Mant (f64NextDn a) = 2 ^ 52 - 1 := by
      have hpos52 := Nat.two_pow_pos 52
      have hmul : f64Exp a * 2 ^ 52 = (f64Exp a - 1) * 2 ^ 52 + 2 ^ 52 := by
        have he1 : f64Exp a = (f64Exp a - 1) + 1 := by omega
        conv => lhs; rw [he1]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmDne : f64Mant (f64NextDn a) ≠ 0 := by rw [heqExp.2]; decide
    have hulpD : f64UlpRat (f64NextDn a) = f64UlpRat a / 2 := by
      unfold f64UlpRat
      have h1 : (f64Exp (f64NextDn a) == 0) = false := beq_false_of_ne (by omega)
      have h2 : (f64Exp a == 0) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [heqExp.1]
      have he : ((f64Exp a : Int) - 1075) = ((f64Exp a - 1 : Nat) : Int) - 1075 + 1 := by omega
      rw [he, pow2Z_add_one]; grind
    simp only [hexpa, hm0, and_self, ↓reduceIte] at hdn1
    simp only [hmDne, and_false, ↓reduceIte] at hdn2
    rw [hulpD, h0a hm0] at hdn2; rw [h0a hm0] at hdn1; grind
  · have heqExp : f64Exp (f64NextDn a) = f64Exp a ∧ f64Mant (f64NextDn a) = f64Mant a - 1 := by
      have hpos52 := Nat.two_pow_pos 52; omega
    have hulpD : f64UlpRat (f64NextDn a) = f64UlpRat a := by unfold f64UlpRat; rw [heqExp.1]
    simp only [hm0, and_false, ↓reduceIte] at hdn1
    have hltU := (h1a hm0).2; have hposU := f64UlpRat_pos a
    by_cases hmD0 : f64Mant (f64NextDn a) = 0
    · simp only [hexpDn, hmD0, and_self, ↓reduceIte] at hdn2
      rw [hulpD] at hdn2
      have hdn2Sub : f64ValRat (f64NextDn (f64NextDn a)) = f64ValRat a - (3 / 2) * f64UlpRat a := by
        grind
      have hma1 : f64Mant a = 1 := by omega
      have hvalA : f64ValRat a = (((2 ^ 52 + 1 : Nat) : Rat) * f64UlpRat a) := by
        have hval : f64ValRat a = f64MagRat a := by unfold f64ValRat; simp [hsa]
        rw [hval]; unfold f64MagRat f64UlpRat
        have hne : (f64Exp a == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hma1]
      have h2u : 2 * u64 * ((2 ^ 52 + 1 : Nat) : Rat) ≤ 3 / 2 := by
        have h1 : ((2 ^ 52 + 1 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) + 1 := Rat.natCast_add _ _
        have h52 : u64 * ((2 ^ 52 : Nat) : Rat) = 1 / 2 := by
          unfold u64; rw [← pow2Z_nat_eq 52, ← pow2Z_add]
          rw [show (-53 : Int) + ((52 : Nat) : Int) = -1 by omega, pow2Z_neg_one]
        have hu := u64_le_half_z
        have hdist : 2 * u64 * (((2 ^ 52 : Nat) : Rat) + 1) =
            2 * (u64 * ((2 ^ 52 : Nat) : Rat)) + 2 * u64 := by grind
        rw [h1, hdist, h52]; grind
      have hm := Rat.mul_le_mul_of_nonneg_right h2u (Rat.le_of_lt hposU)
      have h2ua : 2 * u64 * f64ValRat a ≤ (3 / 2) * f64UlpRat a := by
        rw [hvalA]; have hassoc : 2 * u64 * (((2 ^ 52 + 1 : Nat) : Rat) * f64UlpRat a) =
          (2 * u64 * ((2 ^ 52 + 1 : Nat) : Rat)) * f64UlpRat a := by grind
        grind
      grind
    · simp only [hmD0, and_false, ↓reduceIte] at hdn2; rw [hulpD] at hdn2; grind

/-- Tighter `ivNextUp (f64Sqrt x)` bound: `(1 + 5 * u64) * B + 8 * eta64`! -/
public theorem ivNextUp_sqrt_5u {x : BitVec 64}
    (hx : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxBd : f64ValRat x ≤ pow2Z 900)
    (hsFin : f64IsFinite (f64Sqrt x) = true) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
    (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64) := by
  have hbase := ivNextUp_sqrt_bound hx hxNN hxBd hsFin
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun B hB hBsq => ?_⟩
  obtain ⟨hsNN, hdnSq, _⟩ := sqrt_bracket_rat hx hxNN hsFin
  have hsNotNan : isFloatNaN .d (f64Sqrt x) = false := isFloatNaN_of_f64IsFinite_true hsFin
  have hsAbs1000 : (f64ValRat (f64Sqrt x)).abs ≤ pow2Z 1000 := by
    rw [rat_abs_of_nn hsNN]
    have hB450 : f64ValRat x ≤ ratSq (pow2Z 450) := by unfold ratSq; rw [← pow2Z_add]; exact hxBd
    have hb := hbase.2.2.2 (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB450
    have hlt := f64ValRat_lt_nextUp hsFin (by
      have h1 := hbase.1; rwa [f64IsFinite_ivNextUp _ hsNotNan] at h1)
    rw [← ivNextUp_valRat_eq_f64NextUp _ hsNotNan] at hlt
    have hu8 : 1 + 8 * u64 ≤ 2 := by
      have h1 : 8 * u64 = pow2Z (-50) := by
        unfold u64; rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_nat_eq 3]; grind
      have h2 := pow2Z_le_of_le (show (-50 : Int) ≤ 0 by omega); rw [pow2Z_zero] at h2; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hu8 (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 8 * eta64 ≤ pow2Z 450 := by
      unfold eta64; rw [show (8 : Rat) * pow2Z (-1075) = pow2Z (-1072) by
        rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega,
          pow2Z_add, pow2Z_nat_eq 3]; grind]
      exact pow2Z_le_of_le (by omega)
    have h3 : 3 * pow2Z 450 ≤ pow2Z 1000 :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide : (3 : Rat) ≤ 4)
        (Rat.le_of_lt (pow2Z_pos 450)))
        (by rw [show (4 : Rat) * pow2Z 450 = pow2Z 452 by
              rw [show (452 : Int) = ((2 : Nat) : Int) + 450 by omega,
                pow2Z_add, pow2Z_nat_eq 2]; grind]; exact pow2Z_le_of_le (by omega))
    grind
  have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true := by
    have h := (ivNextDn_finite_and_err hsFin hsAbs1000).1
    rwa [f64IsFinite_ivNextDn _ hsNotNan] at h
  have hdnStep := f64ValRat_sub_nextDn_le hsFin hdnFin
  rw [rat_abs_of_nn hsNN] at hdnStep
  have hdnLeB : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B := by
    by_cases hdnNN : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x))
    · have hsq := hdnSq hdnFin hdnNN
      by_cases hle : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B
      · exact hle
      · exfalso
        have hsqLt : ratSq B < ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
          unfold ratSq
          have := rat_mul_pos (by grind : 0 < f64ValRat (f64NextDn (f64Sqrt x)) - B)
            (by grind : 0 < f64ValRat (f64NextDn (f64Sqrt x)) + B)
          grind
        grind
    · grind
  have h1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ B + 2 * eta64 := by grind
  have huSmall : 16 * u64 ≤ (1 : Rat) / 8 := by
    have h1 : 16 * u64 = pow2Z (-49) := by
      unfold u64; rw [show (-49 : Int) = ((4 : Nat) : Int) + (-53) by omega,
        pow2Z_add, pow2Z_nat_eq 4]; grind
    have h2 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind
    rw [h1, h2]; exact pow2Z_le_of_le (by omega)
  have hdenPos : 0 < 1 - 2 * u64 := by have := u64_pos; grind
  have hinv : 1 / (1 - 2 * u64) ≤ 1 + (5 / 2) * u64 := by
    rw [rat_div_le_iff hdenPos]
    have := Rat.mul_le_mul_of_nonneg_right (by grind : 5 * u64 ≤ 1 / 2) (Rat.le_of_lt u64_pos)
    grind
  have hsLe : f64ValRat (f64Sqrt x) ≤ (1 + (5 / 2) * u64) * B + 3 * eta64 := by
    have hdiv := rat_div_le_div_of_nonneg_right h1 hdenPos
    have hl : (1 - 2 * u64) * f64ValRat (f64Sqrt x) / (1 - 2 * u64) = f64ValRat (f64Sqrt x) := by
      have : 1 - 2 * u64 ≠ 0 := by grind
      grind
    rw [hl] at hdiv
    have hmul := Rat.mul_le_mul_of_nonneg_left hinv (by
      have := eta64_pos;
      grind : 0 ≤ B + 2 * eta64)
    have hr : (B + 2 * eta64) * (1 / (1 - 2 * u64)) = (B + 2 * eta64) / (1 - 2 * u64) := by grind
    have he : 2 * eta64 * (1 + (5 / 2) * u64) ≤ 3 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 + (5 / 2) * u64 ≤ 3 / 2)
        (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
      grind
    grind
  have hup := ivNextUp_finite_and_err hsFin hsAbs1000
  rw [rat_abs_of_nn hsNN] at hup
  have hprod : (1 + 2 * u64) * (1 + (5 / 2) * u64) ≤ 1 + 5 * u64 := by
    have := Rat.mul_le_mul_of_nonneg_right (by grind : 5 * u64 ≤ 1 / 2) (Rat.le_of_lt u64_pos)
    grind
  have hmB := Rat.mul_le_mul_of_nonneg_right hprod hB
  have hmE : (1 + 2 * u64) * (3 * eta64) + 2 * eta64 ≤ 8 * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 2 * u64 ≤ 2)
      (by have := eta64_pos; grind : 0 ≤ 3 * eta64)
    grind
  have hmS := Rat.mul_le_mul_of_nonneg_left hsLe (by have := u64_pos; grind : 0 ≤ 1 + 2 * u64)
  grind

/-! ## 2. Uniform `Tier2DualGapRegime` Nonnegativity & `pow2Z` No-Overflow Kit (`<= std3`) -/

public theorem t2_pow2_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.boxReg.M_r ≤ pow2Z 221 ∧
    T2.boxReg.M_rHat ≤ pow2Z 222 ∧
    T2.boxReg.M_dual_v ≤ pow2Z 342 ∧
    T2.boxReg.δ_dual_v ≤ pow2Z 316 ∧
    0 ≤ T2.M_u ∧ T2.M_u ≤ pow2Z 345 ∧
    0 ≤ T2.M_w_v ∧ T2.M_w_v ≤ pow2Z 347 ∧
    0 ≤ T2.δ_w_v ∧ T2.δ_w_v ≤ pow2Z 317 ∧
    0 ≤ T2.M_blk_reg ∧ T2.M_blk_reg ≤ pow2Z 362 ∧
    0 ≤ T2.M_reg_t2 ∧ T2.M_reg_t2 ≤ pow2Z 363 ∧
    0 ≤ T2.M_h1 ∧ T2.M_h1 ≤ pow2Z 740 ∧
    0 ≤ T2.M_conj_t2 ∧ T2.M_conj_t2 ≤ pow2Z 762 := by
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hMX := T2.R.hNoOverflow.1; have hMy := T2.R.hNoOverflow.2.1
  have hMβ := T2.R.hNoOverflow.2.2.1; have hMlam := T2.R.hNoOverflow.2.2.2.1
  have hMρ := T2.R.hNoOverflow.2.2.2.2.1; have hMw := T2.R.hNoOverflow.2.2.2.2.2.1
  have hwMin := T2.R.hNoOverflow.2.2.2.2.2.2.2.1
  have hMX0 := T2.R.hMX; have hMy0 := T2.R.hMy; have hMβ0 := T2.R.hMβ
  have hMlam0 := T2.R.hMlam; have hMρ0 := T2.R.hMρ; have hMw0 := T2.R.hMw
  have hMr221 : T2.boxReg.M_r ≤ pow2Z 221 := by
    unfold BwenBoxRegime.M_r
    have h1 := pow2Z_mul_le_z hMX0 hMβ0 hMX hMβ (by omega : (100 : Int) + 100 ≤ 200)
    have h2 := pow2Z_mul_le_z Rat.natCast_nonneg (Rat.mul_nonneg hMX0 hMβ0) hp20 h1
      (by omega : (20 : Int) + 200 ≤ 220)
    have h3 : (P.p : Rat) * T2.R.M_X * T2.R.M_β = (P.p : Rat) * (T2.R.M_X * T2.R.M_β) := by grind
    change T2.R.M_y + (P.p : Rat) * T2.R.M_X * T2.R.M_β ≤ pow2Z 221
    rw [h3]; exact pow2Z_sum_le_z (k := 220) hMy h2 (by omega) (by omega) (by omega)
  have hMrHat222 : T2.boxReg.M_rHat ≤ pow2Z 222 := by
    unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax
    have hp12 : 12 * (P.p : Rat) ≤ pow2Z 24 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 12)
      have h4 : (12 : Rat) * pow2Z 20 ≤ 16 * pow2Z 20 :=
        Rat.mul_le_mul_of_nonneg_right (by decide) (Rat.le_of_lt (pow2Z_pos 20))
      have h24 : (16 : Rat) * pow2Z 20 = pow2Z 24 := by
        rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      grind
    have h1 : 12 * (P.p : Rat) * u64 * T2.boxReg.M_r ≤ pow2Z 220 := by
      have hu := pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
        (Rat.le_of_lt u64_pos) hp12 u64_le_pow2Z_z (by omega : (24 : Int) + (-53) ≤ -29)
      have hnn : 0 ≤ 12 * (P.p : Rat) * u64 :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12) Rat.natCast_nonneg)
          (Rat.le_of_lt u64_pos)
      exact pow2Z_mul_le_z hnn T2.boxReg.M_r_nonneg hu hMr221 (by omega)
    have h2 : 6 * (P.p : Rat) * eta64 ≤ pow2Z 220 := by
      have hp6 : 6 * (P.p : Rat) ≤ pow2Z 24 := by have := Rat.natCast_nonneg (a := P.p); grind
      exact pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
        (Rat.le_of_lt eta64_pos) hp6 eta64_le_pow2Z_z (by omega)
    have h12 : 12 * (P.p : Rat) * u64 * T2.boxReg.M_r + 6 * (P.p : Rat) * eta64 ≤ pow2Z 221 :=
      pow2Z_sum_le_z (k := 220) (c := 221) h1 h2 (by omega) (by omega) (by omega)
    exact pow2Z_sum_le_z (k := 221) (c := 222) hMr221 h12 (by omega) (by omega) (by omega)
  have hMdv342 : T2.boxReg.M_dual_v ≤ pow2Z 342 := by
    unfold BwenBoxRegime.M_dual_v
    have h1 := pow2Z_mul_le_z Rat.natCast_nonneg hMX0 hn20 hMX (by omega : (20 : Int) + 100 ≤ 120)
    exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg hMX0) T2.boxReg.M_rHat_nonneg
      h1 hMrHat222 (by omega)
  have hδdv316 : T2.boxReg.δ_dual_v ≤ pow2Z 316 := by
    unfold BwenBoxRegime.δ_dual_v
    have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
      pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (by omega)
    have h64n2 : 64 * (P.n : Rat) * (P.n : Rat) ≤ pow2Z 46 := by
      have := Rat.mul_le_mul_of_nonneg_left hn2 (by decide : (0 : Rat) ≤ 64)
      have h46 : (64 : Rat) * pow2Z 40 = pow2Z 46 := by
        rw [show (46 : Int) = ((6 : Nat) : Int) + 40 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
      grind
    have h64n2nn : 0 ≤ 64 * (P.n : Rat) * (P.n : Rat) := by
      have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.n))
      grind
    have h64n2u : 64 * (P.n : Rat) * (P.n : Rat) * u64 ≤ pow2Z (-7) :=
      pow2Z_mul_le_z h64n2nn (Rat.le_of_lt u64_pos) h64n2 u64_le_pow2Z_z (by omega)
    have h64n2unn : 0 ≤ 64 * (P.n : Rat) * (P.n : Rat) * u64 :=
      Rat.mul_nonneg h64n2nn (Rat.le_of_lt u64_pos)
    have ht1 : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.boxReg.M_X * T2.boxReg.M_rHat ≤
        pow2Z 315 := by
      have hXr := pow2Z_mul_le_z hMX0 T2.boxReg.M_rHat_nonneg hMX hMrHat222
        (by omega : (100 : Int) + 222 ≤ 322)
      have h := pow2Z_mul_le_z h64n2unn (Rat.mul_nonneg hMX0 T2.boxReg.M_rHat_nonneg)
        h64n2u hXr (by omega : (-7 : Int) + 322 ≤ 315)
      change 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤ pow2Z 315
      grind
    have ht2 : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.boxReg.M_X + T2.boxReg.M_rHat + 1) *
        pow2Z (-537) ≤ pow2Z 314 := by
      have h128 : 128 * (P.n : Rat) * (P.n : Rat) * u64 ≤ pow2Z (-6) := by
        have := pow2Z_two_mul_le_z h64n2u (by omega : (-7 : Int) + 1 ≤ -6); grind
      have h128nn : 0 ≤ 128 * (P.n : Rat) * (P.n : Rat) * u64 := by grind
      have hs : T2.boxReg.M_X + T2.boxReg.M_rHat + 1 ≤ pow2Z 224 := by
        have h1 : (1 : Rat) ≤ pow2Z 223 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have hs0 : T2.boxReg.M_X + T2.boxReg.M_rHat ≤ pow2Z 223 :=
          pow2Z_sum_le_z (k := 222) (c := 223) hMX hMrHat222 (by omega) (by omega) (by omega)
        exact pow2Z_sum_le_z (k := 223) (c := 224) hs0 h1 (by omega) (by omega) (by omega)
      have hsnn : 0 ≤ T2.boxReg.M_X + T2.boxReg.M_rHat + 1 := by
        have := T2.boxReg.M_rHat_nonneg; change 0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1; grind
      have hm1 := pow2Z_mul_le_z h128nn hsnn h128 hs (by omega : (-6 : Int) + 224 ≤ 218)
      exact pow2Z_mul_le_z (Rat.mul_nonneg h128nn hsnn) (Rat.le_of_lt (pow2Z_pos (-537)))
        hm1 (Rat.le_refl) (by omega)
    have ht3 : 64 * (P.n : Rat) * eta64 ≤ pow2Z 314 := by
      have h1 : 64 * (P.n : Rat) ≤ pow2Z 26 := by
        have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 64)
        have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
          rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
        grind
      exact pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.n); grind)
        (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by omega)
    have ht23 :=
      pow2Z_sum_le_z (k := 314) ht2 ht3 (by omega) (by omega) (by omega : (314 : Int) + 1 ≤ 315)
    have hsum :=
      pow2Z_sum_le_z (k := 315) ht1 ht23 (by omega) (by omega) (by omega : (315 : Int) + 1 ≤ 316)
    grind
  have hMu0 : 0 ≤ T2.M_u := by
    unfold Tier2DualGapRegime.M_u
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMw0) hMβ0
    have := T2.boxReg.M_dual_v_nonneg; grind
  have hMu345 : T2.M_u ≤ pow2Z 345 := by
    unfold Tier2DualGapRegime.M_u
    have hpw : (P.p : Rat) * T2.R.M_w * T2.R.M_β ≤ pow2Z 220 := by
      have h1 := pow2Z_mul_le_z Rat.natCast_nonneg hMw0 hp20 hMw (by omega : (20 : Int) + 100 ≤ 120)
      exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg hMw0) hMβ0 h1 hMβ (by omega)
    have h1 : (1 : Rat) ≤ pow2Z 343 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hs1 :=
      pow2Z_sum_le_z (k := 220) hpw hMw (by omega) (by omega) (by omega : (220 : Int) + 1 ≤ 221)
    have hs2 :=
      pow2Z_sum_le_z (k := 342) hs1 hMdv342 (by omega) (by omega) (by omega : (342 : Int) + 1 ≤ 343)
    have hs3 :=
      pow2Z_sum_le_z (k := 343) hs2 h1 (by omega) (by omega) (by omega : (343 : Int) + 1 ≤ 344)
    exact pow2Z_two_mul_le_z hs3 (by omega)
  have hMwv0 : 0 ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v; have := T2.boxReg.M_dual_v_nonneg; grind
  have hMwv347 : T2.M_w_v ≤ pow2Z 347 := by
    unfold Tier2DualGapRegime.M_w_v
    have h1 : (1 : Rat) ≤ pow2Z 346 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h0 : T2.boxReg.M_dual_v + T2.M_u ≤ pow2Z 346 :=
      pow2Z_sum_le_z (k := 345) (c := 346) hMdv342 hMu345 (by omega) (by omega) (by omega)
    exact pow2Z_sum_le_z (k := 346) (c := 347) h0 h1 (by omega) (by omega) (by omega)
  have hδwv0 : 0 ≤ T2.δ_w_v := by
    unfold Tier2DualGapRegime.δ_w_v
    have := T2.boxReg.δ_dual_v_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) (Rat.le_of_lt u64_pos)) hMwv0
    have := eta64_pos; grind
  have hδwv317 : T2.δ_w_v ≤ pow2Z 317 := by
    unfold Tier2DualGapRegime.δ_w_v
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      unfold u64; rw [show (8 : Rat) * pow2Z (-53) = pow2Z (-50) by
        rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 3];
          grind]
      exact Rat.le_refl
    have ht2 := pow2Z_mul_le_z (by have := u64_pos; grind) hMwv0 h8u hMwv347
      (by omega : (-50 : Int) + 347 ≤ 297)
    have ht3 : 8 * eta64 ≤ pow2Z 297 := by
      unfold eta64; rw [show (8 : Rat) * pow2Z (-1075) = pow2Z (-1072) by
        rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 3];
          grind]
      exact pow2Z_le_of_le (by omega)
    have ht23 :=
      pow2Z_sum_le_z (k := 297) ht2 ht3 (by omega) (by omega) (by omega : (297 : Int) + 1 ≤ 298)
    have hsum :=
      pow2Z_sum_le_z (k :=
      316) hδdv316 ht23 (by omega) (by omega) (by omega : (316 : Int) + 1 ≤ 317)
    grind
  have hMblk0 : 0 ≤ T2.M_blk_reg := by
    unfold Tier2DualGapRegime.M_blk_reg
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ T2.R.M_w / 2) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β))
    have h2 := Rat.mul_nonneg hMw0
      (by
        have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMβ0; grind :
        0 ≤ (P.p : Rat) * T2.R.M_β + 1)
    exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have hMblk362 : T2.M_blk_reg ≤ pow2Z 362 := by
    unfold Tier2DualGapRegime.M_blk_reg
    have hpβ : (P.p : Rat) * T2.R.M_β ≤ pow2Z 120 :=
      pow2Z_mul_le_z Rat.natCast_nonneg hMβ0 hp20 hMβ (by omega)
    have hpβ2 : ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 240 := by
      unfold ratSq; exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg hMβ0)
        (Rat.mul_nonneg Rat.natCast_nonneg hMβ0) hpβ hpβ (by omega)
    have ht1 : (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 340 :=
      pow2Z_mul_le_z (by grind) (ratSq_nonneg _) (by
        grind : T2.R.M_w / 2 ≤
        pow2Z 100) hpβ2 (by omega)
    have h1 : (1 : Rat) ≤ pow2Z 120 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hpβ1 : (P.p : Rat) * T2.R.M_β + 1 ≤ pow2Z 121 :=
      pow2Z_sum_le_z (k := 120) (c := 121) hpβ h1 (by omega) (by omega) (by omega)
    have ht2 : T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) ≤ pow2Z 340 :=
      pow2Z_mul_le_z hMw0 (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMβ0; grind)
        hMw hpβ1 (by omega)
    have ht12nn : 0 ≤ (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) +
        T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) := by
      have hA :=
        Rat.mul_nonneg (by grind : 0 ≤ T2.R.M_w / 2) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β))
      have hB := Rat.mul_nonneg hMw0
        (by
          have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMβ0; grind :
          0 ≤ (P.p : Rat) * T2.R.M_β + 1)
      grind
    have ht12 : (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) +
        T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) ≤ pow2Z 341 :=
      pow2Z_sum_le_z (k := 340) (c := 341) ht1 ht2 (by omega) (by omega) (by omega)
    exact pow2Z_mul_le_z Rat.natCast_nonneg ht12nn hp20 ht12 (by omega)
  have hMreg0 : 0 ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2; have := T2.boxReg.M_reg_nonneg; grind
  have hMreg363 : T2.M_reg_t2 ≤ pow2Z 363 := by
    unfold Tier2DualGapRegime.M_reg_t2
    have hbr : T2.boxReg.M_reg ≤ pow2Z 362 := by
      unfold BwenBoxRegime.M_reg
      have h1 := pow2Z_mul_le_z hMlam0 hMβ0 hMlam hMβ (by omega : (100 : Int) + 100 ≤ 200)
      have hb2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
        unfold ratSq; exact pow2Z_mul_le_z hMβ0 hMβ0 hMβ hMβ (by omega)
      have h2 := pow2Z_mul_le_z hMρ0 (ratSq_nonneg _) hMρ hb2 (by omega : (100 : Int) + 200 ≤ 300)
      have h12 : T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β ≤ pow2Z 301 :=
        pow2Z_sum_le_z (k := 300) (c := 301) h1 h2 (by omega) (by omega) (by omega)
      have h12nn : 0 ≤ T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β := by
        have := Rat.mul_nonneg hMlam0 hMβ0; have := Rat.mul_nonneg hMρ0 (ratSq_nonneg T2.R.M_β);
          grind
      exact pow2Z_mul_le_z Rat.natCast_nonneg h12nn hp20 h12 (by omega)
    exact pow2Z_sum_le_z (k := 362) (c := 363) hbr hMblk362 (by omega) (by omega) (by omega)
  have hMh10 : 0 ≤ T2.M_h1 := by
    unfold Tier2DualGapRegime.M_h1
    exact rat_div_nonneg (ratSq_nonneg _) (by have := T2.R.hwMinPos; grind)
  have hMh1_740 : T2.M_h1 ≤ pow2Z 740 := by
    unfold Tier2DualGapRegime.M_h1
    have hu2 : ratSq T2.M_u ≤ pow2Z 690 := by
      unfold ratSq; exact pow2Z_mul_le_z hMu0 hMu0 hMu345 hMu345 (by omega)
    have hden : pow2Z (-50) ≤ 2 * T2.R.wMin := by have := T2.R.hwMinPos; grind
    rw [rat_div_le_iff (by have := T2.R.hwMinPos; grind)]
    have hmul := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt (pow2Z_pos 740))
    rw [← pow2Z_add] at hmul; exact Rat.le_trans hu2 hmul
  have hMconj0 : 0 ≤ T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have h1 := Rat.mul_nonneg hMβ0 (by grind : 0 ≤ T2.M_w_v + T2.R.M_lam)
    have h2 := Rat.mul_nonneg hMρ0 (ratSq_nonneg T2.R.M_β)
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (by
      grind :
      0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1)
    grind
  have hMconj762 : T2.M_conj_t2 ≤ pow2Z 762 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have h1 := pow2Z_mul_le_z hMβ0 (by grind) hMβ
      (pow2Z_sum_le_z (k :=
        347) hMwv347 hMlam (by omega) (by omega) (by omega : (347 : Int) + 1 ≤ 348))
      (by omega : (100 : Int) + 348 ≤ 448)
    have hb2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
      unfold ratSq; exact pow2Z_mul_le_z hMβ0 hMβ0 hMβ hMβ (by omega)
    have h2 := pow2Z_mul_le_z hMρ0 (ratSq_nonneg _) hMρ hb2 (by omega : (100 : Int) + 200 ≤ 300)
    have h12 : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤ pow2Z 449 :=
      pow2Z_sum_le_z (k := 448) (c := 449) h1 h2 (by omega) (by omega) (by omega)
    have hsum : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 ≤
        pow2Z 741 :=
      pow2Z_sum_le_z (k := 740) (c := 741) h12 hMh1_740 (by omega) (by omega) (by omega)
    have hpSum := pow2Z_mul_le_z Rat.natCast_nonneg
      (by have := Rat.mul_nonneg hMβ0 (by grind : 0 ≤ T2.M_w_v + T2.R.M_lam)
          have := Rat.mul_nonneg hMρ0 (ratSq_nonneg T2.R.M_β); grind)
      hp20 hsum (by omega : (20 : Int) + 741 ≤ 761)
    have h1p : (1 : Rat) ≤ pow2Z 761 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    exact pow2Z_sum_le_z (k := 761) hpSum h1p (by omega) (by omega) (by omega)
  exact ⟨hMr221, hMrHat222, hMdv342, hδdv316, hMu0, hMu345, hMwv0, hMwv347,
    hδwv0, hδwv317, hMblk0, hMblk362, hMreg0, hMreg363, hMh10, hMh1_740, hMconj0, hMconj762⟩

/-! ## 3. Active-SGL 6-Try Projection Arithmetic (`g1 - g0 ≤ 4`, `<= std3`) -/

/-- For an active `GROUP_SGL` block of size `m ≤ 4` (`usq_hi ≤ (1 + 19*u64) * s^2 * b2 + 64*eta64`),
if `scale * ‖β_g‖₂ ≤ (1 - 14.9*u64) * gw` (which holds after 6 tries!), then `f64_sqrt_hi(usq_hi) ≤
gw`! -/
public theorem sgl_active_unorm_le_gw_after_6 {gw sc b2 usq unorm : Rat}
    (hgwLo : pow2Z (-50) ≤ gw) (_hsc0 : 0 ≤ sc) (_hb20 : 0 ≤ b2)
    (hscUb : ratSq sc * b2 ≤ ratSq ((1 - (149 / 10) * u64) * gw))
    (husqUb : usq ≤ (1 + 19 * u64) * (ratSq sc * b2) + 64 * eta64)
    (hunormUb : ∀ B : Rat, 0 ≤ B → usq ≤ ratSq B → unorm ≤ (1 + 5 * u64) * B + 8 * eta64) :
    unorm ≤ gw := by
  have hgwPos : 0 < gw := by have := pow2Z_pos (-50); grind
  have hu50 : 64 * u64 ≤ (1 : Rat) / 100 := by
    have h1 : 64 * u64 = pow2Z (-47) := by
      unfold u64; rw [show (-47 : Int) = ((6 : Nat) : Int) + (-53) by omega,
        pow2Z_add, pow2Z_nat_eq 6]; grind
    have h2 : pow2Z (-47) ≤ pow2Z (-7) := pow2Z_le_of_le (by omega)
    have h3 : pow2Z (-7) = 1 / ((2 ^ 7 : Nat) : Rat) := pow2Z_neg_nat_eq 7 (by omega)
    rw [h1]; rw [h3] at h2; grind
  have huGwDiv8 : pow2Z (-106) ≤ u64 * gw / 8 := by
    have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53))) (Rat.le_of_lt (pow2Z_pos (-50)))
      (Rat.le_refl : pow2Z (-53) ≤ u64) hgwLo
    rw [← pow2Z_add, show (-53 : Int) + (-50) = -103 by omega] at hm
    have hdiv : pow2Z (-103) / 8 = pow2Z (-106) := by
      rw [show (-103 : Int) = ((3 : Nat) : Int) + (-106) by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    have h8 := rat_div_le_div_of_nonneg_right hm (by decide : (0 : Rat) < 8)
    rw [hdiv] at h8; exact h8
  have hetaSmall : 64 * eta64 ≤ ratSq (u64 * gw / 8) := by
    have hsq : pow2Z (-212) ≤ ratSq (u64 * gw / 8) := by
      unfold ratSq
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-106)))
        (Rat.le_of_lt (pow2Z_pos (-106))) huGwDiv8 huGwDiv8
      rwa [← pow2Z_add] at hm
    have h64e : 64 * eta64 = pow2Z (-1069) := by
      unfold eta64; rw [show (-1069 : Int) = ((6 : Nat) : Int) + (-1075) by omega,
        pow2Z_add, pow2Z_nat_eq 6]; grind
    have hle := pow2Z_le_of_le (show (-1069 : Int) ≤ -212 by omega)
    grind
  let B0 : Rat := (1 - (149 / 10) * u64) * gw
  have hB0nn : 0 ≤ B0 := Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt hgwPos)
  let B : Rat := (1 + (19 / 2) * u64) * B0 + u64 * gw / 8
  have hBnn : 0 ≤ B := by
    have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + (19 / 2) * u64) hB0nn
    have h2 := rat_div_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt hgwPos))
      (by decide : (0 : Rat) < 8)
    grind
  have husqB : usq ≤ ratSq B := by
    have h1 : (1 + 19 * u64) * (ratSq sc * b2) ≤ (1 + 19 * u64) * ratSq B0 :=
      Rat.mul_le_mul_of_nonneg_left hscUb (by have := u64_pos; grind)
    have h2 : 1 + 19 * u64 ≤ ratSq (1 + (19 / 2) * u64) := by
      have := ratSq_nonneg ((19 / 2) * u64); unfold ratSq at this ⊢; grind
    have h3 : (1 + 19 * u64) * ratSq B0 ≤ ratSq ((1 + (19 / 2) * u64) * B0) := by
      have hm := Rat.mul_le_mul_of_nonneg_right h2 (ratSq_nonneg B0)
      unfold ratSq at hm ⊢; grind
    have h4 : ratSq ((1 + (19 / 2) * u64) * B0) + ratSq (u64 * gw / 8) ≤ ratSq B := by
      have hcross : 0 ≤ 2 * ((1 + (19 / 2) * u64) * B0) * (u64 * gw / 8) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
          (Rat.mul_nonneg (by have := u64_pos; grind) hB0nn))
          (rat_div_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt hgwPos))
            (by decide : (0 : Rat) < 8))
      unfold B ratSq at *; grind
    grind
  have hun := hunormUb B hBnn husqB
  have h8e : 8 * eta64 ≤ u64 * gw / 8 := by
    have h1 : 8 * eta64 = pow2Z (-1072) := by
      unfold eta64; rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega,
        pow2Z_add, pow2Z_nat_eq 3]; grind
    have h3 := pow2Z_le_of_le (show (-1072 : Int) ≤ -106 by omega)
    grind
  have hcoeff : (1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
      u64 / 8 ≤ 1 := by
    have hu3 : 0 ≤ u64 * u64 * u64 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.le_of_lt u64_pos)) (Rat.le_of_lt u64_pos)
    have hmul : (1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
        u64 / 8 =
        1 - (3 / 20) * u64 - (6717 / 40) * (u64 * u64) - (2831 / 4) * (u64 * u64 * u64) := by
      grind
    have hnn1 : 0 ≤ (6717 / 40 : Rat) * (u64 * u64) :=
      Rat.mul_nonneg (by grind : (0 : Rat) ≤ 6717 / 40)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos))
    have := u64_pos; grind
  have hlin : (1 + 5 * u64) * B + u64 * gw / 8 =
      ((1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
        u64 / 8) * gw := by
    dsimp only [B, B0]; grind
  have hfin := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt hgwPos)
  grind

/-- 5 consecutive `(1 - 3 * u64)` shrinks satisfy `(1 - 3 * u64)^5 ≤ 1 - (149 / 10) * u64`! -/
public theorem shrink5_le_149_10 :
    ratPow (1 - 3 * u64) 5 ≤ 1 - (149 / 10) * u64 := by
  have hu2 : 1000 * (u64 * u64) ≤ u64 / 10 := by
    have h1 : 10000 * u64 ≤ 1 := by
      have h40 : pow2Z (-53) * ((16384 : Nat) : Rat) = pow2Z (-39) := by
        rw [← pow2Z_nat_eq 14, ← pow2Z_add]; rfl
      have hle := pow2Z_le_of_le (show (-39 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      unfold u64; have := pow2Z_pos (-53); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos); grind
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu2NN : 0 ≤ u64 * u64 := Rat.mul_nonneg huNN huNN
  have hu3Le : u64 * u64 * u64 ≤ u64 * u64 := by
    have := Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : u64 ≤ 1) hu2NN; grind
  have hu4Le : u64 * u64 * u64 * u64 ≤ u64 * u64 := by
    have h4 := Rat.mul_le_mul_of_nonneg_right hu3Le huNN; grind
  have hu5NN : 0 ≤ u64 * u64 * u64 * u64 * u64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu2NN huNN) huNN) huNN
  have hexp : ratPow (1 - 3 * u64) 5 =
      1 - 15 * u64 + 90 * (u64 * u64) - 270 * (u64 * u64 * u64) +
        405 * (u64 * u64 * u64 * u64) - 243 * (u64 * u64 * u64 * u64 * u64) := by
    simp only [ratPow]; grind
  have h3NN : 0 ≤ u64 * u64 * u64 := Rat.mul_nonneg hu2NN huNN
  grind

/-! ## 4. Exact Inactive-SGL Zero-Block Monotone Descent (`<= std3`) -/

/-- Setting a strictly inactive `GROUP_SGL` block `g` (`‖soft(z_g)‖₂ ≤ gw`) to zero gives
EXACT zero-error monotone descent `P.unifiedObj β' s' ≤ P.unifiedObj β s`! -/
public theorem t2_sgl_inactive_zero_descent (P : UnifiedProb) (g : Fin P.effNg)
    {Lg : Rat} (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hkind : P.gKind g = .groupSgl) (hgw : 0 < P.gWeight g)
    (hNorm : P.NormBounds β s)
    (hSoftLe : rangeSum (P.g0 g) (P.g1 g)
      (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) ≤
      ratSq (P.gWeight g)) :
    let β' : RVec P.p := P.setBlock g β (fun _ => 0)
    let s' : Fin P.effNg → Rat := P.setNorm s g 0
    P.NormBounds β' s' ∧
    (∀ g', g' ≠ g → s' g' = s g') ∧
    P.unifiedObj β' s' ≤ P.unifiedObj β s := by
  intro β' s'
  have hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → β' j = β j := fun j hn => by
    dsimp only [β']; unfold UnifiedProb.setBlock; simp [hn]
  have hIn : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β' j = 0 := fun j h0 h1 => by
    dsimp only [β']; unfold UnifiedProb.setBlock; simp [h0, h1]
  have hNB' : P.NormBounds β' s' := by
    intro g'
    by_cases heq : g' = g
    · subst heq; dsimp only [s']; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
      refine ⟨Rat.le_refl, ?_⟩
      have h0 : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) = 0 := by
        rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
          rw [hIn j h0 h1];
          unfold ratSq; grind)]
        unfold rangeSum
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
      rw [h0]; unfold ratSq; grind
    · dsimp only [s']; unfold UnifiedProb.setNorm; simp only [heq, ↓reduceIte]
      have hdisj : ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → β' j = β j := fun j h0 h1 =>
        by
        apply hOut j; intro ⟨hg0, hg1⟩
        have hlt_or_gt : g'.val < g.val ∨ g.val < g'.val :=
          Nat.lt_or_gt_of_ne (fun h => heq (Fin.ext h))
        have hptr_mono : ∀ {a b : Fin (P.effNg + 1)}, a.val ≤ b.val → P.gPtr a ≤ P.gPtr b := by
          intro a b hab
          have aux : ∀ d i : Nat, (hi : i + d < P.effNg + 1) →
              P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
            intro d; induction d with
            | zero => intro i _; exact Nat.le_refl _
            | succ d ih =>
              intro i hi
              exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi))
                (Nat.le_of_lt (P.hgPtrMono ⟨i + d, Nat.lt_of_succ_lt_succ hi⟩))
          have h1 := aux (b.val - a.val) a.val (by rw [Nat.add_sub_of_le hab]; exact b.isLt)
          have he : (⟨a.val + (b.val - a.val), by rw [Nat.add_sub_of_le hab]; exact b.isLt⟩ :
              Fin (P.effNg + 1)) = b := Fin.ext (Nat.add_sub_of_le hab)
          rwa [he] at h1
        rcases hlt_or_gt with hlt | hgt
        · have := hptr_mono (a := g'.succ) (b := g.castSucc) (by simp; omega)
          unfold UnifiedProb.g0 UnifiedProb.g1 at *; omega
        · have := hptr_mono (a := g.succ) (b := g'.castSucc) (by simp; omega)
          unfold UnifiedProb.g0 UnifiedProb.g1 at *; omega
      have heqSum : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hdisj j h0 h1]
      rw [heqSum]; exact hNorm g'
  refine ⟨hNB', fun g' hne => by dsimp only [s']; unfold UnifiedProb.setNorm; simp [hne], ?_⟩
  have hexp := P.unifiedObj_sub_expansion β' β s' s
  have hfitQuad : normSq (vecSub (P.matVec β') (P.matVec β)) ≤
      Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
    have hrow : ∀ i : Fin P.n,
        ratSq (P.matVec β' i - P.matVec β i) ≤
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) *
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := fun i => by
      have hd : P.matVec β' i - P.matVec β i =
          -rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j) := by
        unfold UnifiedProb.matVec rangeSum
        rw [← finSum_sub]
        have h1 : finSum (fun j => P.X i j * β' j - P.X i j * β j) =
            finSum (fun j =>
              (-1 : Rat) * (if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j * β j else 0)) :=
          finSum_congr fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr, and_self, ↓reduceIte]; rw [hIn j hr.1 hr.2]; grind
            · simp only [hr, ↓reduceIte]; rw [hOut j hr]; grind
        rw [h1, finSum_mul_left]; grind
      rw [hd, show ratSq (-rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j)) =
        ratSq (rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j)) by unfold ratSq; grind]
      have hcs := cauchy_schwarz_sq
        (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0)
        (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0)
      have hdot : dot (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0)
          (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j) := by
        unfold dot rangeSum; exact finSum_congr fun j => by split <;> grind
      have h1 : normSq (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) := by
        unfold normSq rangeSum;
          exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
      have h2 : normSq (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
        unfold normSq rangeSum;
          exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
      rw [hdot, h1, h2] at hcs; exact hcs
    have hsum : normSq (vecSub (P.matVec β') (P.matVec β)) ≤
        finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
      unfold normSq vecSub
      rw [Rat.mul_comm, ← finSum_mul_left]
      exact finSum_le fun i => by rw [Rat.mul_comm]; exact hrow i
    have hswap : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) := by
      unfold rangeSum UnifiedProb.colSq normSq UnifiedProb.col
      rw [finSum_swap]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp [hr]
      · simp [hr, finSum_zero]
    rw [hswap] at hsum
    have hmul := Rat.mul_le_mul_of_nonneg_right hLg
      (rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g) (f := fun j => ratSq (β j))
        fun _ _ _ => ratSq_nonneg _)
    grind
  have hother : finSum (fun g' : Fin P.effNg =>
      P.blockPen g' β' (s' g') - P.blockPen g' β (s g') -
        rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j))) =
      P.blockPen g β' (s' g) - P.blockPen g β (s g) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j)) := by
    have hc : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' β' (s' g') - P.blockPen g' β (s g') -
          rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j))) =
        finSum (fun g' : Fin P.effNg =>
          if g' = g then P.blockPen g β' (s' g) - P.blockPen g β (s g) -
            rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j))
          else 0) := by
      refine finSum_congr fun g' => ?_
      by_cases heq : g' = g
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        have hdisj : ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → β' j = β j := fun j h0 h1 =>
          by
          apply hOut j; intro ⟨hg0, hg1⟩
          have hlt_or_gt : g'.val < g.val ∨ g.val < g'.val :=
            Nat.lt_or_gt_of_ne (fun h => heq (Fin.ext h))
          have hptr_mono : ∀ {a b : Fin (P.effNg + 1)}, a.val ≤ b.val → P.gPtr a ≤ P.gPtr b := by
            intro a b hab
            have aux : ∀ d i : Nat, (hi : i + d < P.effNg + 1) →
                P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
              intro d; induction d with
              | zero => intro i _; exact Nat.le_refl _
              | succ d ih =>
                intro i hi
                exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi))
                  (Nat.le_of_lt (P.hgPtrMono ⟨i + d, Nat.lt_of_succ_lt_succ hi⟩))
            have h1 := aux (b.val - a.val) a.val (by rw [Nat.add_sub_of_le hab]; exact b.isLt)
            have he : (⟨a.val + (b.val - a.val), by rw [Nat.add_sub_of_le hab]; exact b.isLt⟩ :
                Fin (P.effNg + 1)) = b := Fin.ext (Nat.add_sub_of_le hab)
            rwa [he] at h1
          rcases hlt_or_gt with hlt | hgt
          · have := hptr_mono (a := g'.succ) (b := g.castSucc) (by simp; omega)
            unfold UnifiedProb.g0 UnifiedProb.g1 at *; omega
          · have := hptr_mono (a := g.succ) (b := g'.castSucc) (by simp; omega)
            unfold UnifiedProb.g0 UnifiedProb.g1 at *; omega
        have hs'eq : s' g' = s g' := by dsimp only [s']; unfold UnifiedProb.setNorm; simp [heq]
        have hbp : P.blockPen g' β' (s' g') = P.blockPen g' β (s g') := by
          unfold UnifiedProb.blockPen; rw [hs'eq]
          have h1 := rangeSum_congr (g0 := P.g0 g') (g1 := P.g1 g')
            (f := fun j => P.penCoord j (β' j)) (h := fun j => P.penCoord j (β j))
            fun j h0 h1 => by rw [hdisj j h0 h1]
          have h2 := rangeSum_congr (g0 := P.g0 g') (g1 := P.g1 g')
            (f := fun j => (β' j).abs) (h := fun j => (β j).abs)
            fun j h0 h1 => by rw [hdisj j h0 h1]
          rw [h1, h2]
        have hcorr0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j)) = 0 := by
          rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
            rw [hdisj j h0 h1];
            grind)]
          unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
        rw [hbp, hcorr0]; grind
    rw [hc, finSum_ite_eq]
  have hbp0 : P.blockPen g β' (s' g) = 0 := by
    unfold UnifiedProb.blockPen; rw [hkind]
    dsimp only [s']; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
    have h0 : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β' j)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
        rw [hIn j h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq; simp; grind)]
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
    rw [h0]; grind
  have hbpβ : P.blockPen g β (s g) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + P.gWeight g * s g := by
    unfold UnifiedProb.blockPen; rw [hkind]
  have hcorrEq : -rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) := by
    have h1 := rangeSum_congr (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => P.corr β j * (β' j - β j)) (h := fun j => (-1 : Rat) * (P.corr β j * β j))
      fun j h0 h1 => by rw [hIn j h0 h1]; grind
    rw [h1]; unfold rangeSum
    have h2 : finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
        (-1 : Rat) * (P.corr β j * β j) else 0) =
        (-1 : Rat) * finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          P.corr β j * β j else 0) := by
      rw [← finSum_mul_left]; exact finSum_congr fun j => by split <;> grind
    rw [h2]; grind
  have hcoordLe : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j) ≤
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs := by
    intro j _ _
    have hLg0 : 0 ≤ Lg := Rat.le_trans (rangeSum_nonneg fun _ _ _ => normSq_nonneg _) hLg
    have hq1 : 0 ≤ (Lg / 2) * ratSq (β j) := Rat.mul_nonneg (by grind) (ratSq_nonneg _)
    have hq2 : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
      Rat.mul_nonneg (by have := P.hrho j; grind) (ratSq_nonneg _)
    have hlp := P.hlamPos j; have hln := P.hlamNeg j
    let z := Lg * β j + P.corr β j
    have hzb : (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j) ≤
        z * β j - (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) := by
      unfold UnifiedProb.penCoord ratSq at *; dsimp only [z]; grind
    have hsoft : z * β j - (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) ≤
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) z).abs * (β j).abs := by
      unfold ratSoftAsym ratPosPart ratNegPart
      by_cases hb0 : 0 ≤ β j
      · rw [rat_abs_of_nn hb0]
        by_cases hbz : β j ≤ 0
        · have hz0 : β j = 0 := by grind
          rw [hz0]; simp; grind
        · simp only [hb0, hbz, ↓reduceIte]
          by_cases h1 : P.lamPos j < z
          · simp only [h1, ↓reduceIte, rat_abs_of_nn (by grind : 0 ≤ z - P.lamPos j)]; grind
          · have h2 :=
              Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j else if z <
              -P.lamNeg j then z + P.lamNeg j else 0)) hb0
            have h3 := Rat.mul_le_mul_of_nonneg_right (by grind : z - P.lamPos j ≤ 0) hb0
            grind
      · have hbn : β j ≤ 0 := by grind
        rw [rat_abs_eq (β j), ite_eq_right hb0]
        simp only [hb0, hbn, ↓reduceIte]
        by_cases h1 : P.lamPos j < z
        · have h2 :=
            Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j else if z <
            -P.lamNeg j then z + P.lamNeg j else 0)) (by grind : 0 ≤ -β j)
          have h3 :=
            Rat.mul_le_mul_of_nonneg_right (by grind : -z - P.lamNeg j ≤ 0) (by grind : 0 ≤ -β j)
          grind
        · by_cases h2 : z < -P.lamNeg j
          · simp only [h1, h2, ↓reduceIte]
            rw [rat_abs_eq (z + P.lamNeg j), ite_eq_right (by grind : ¬(0 ≤ z + P.lamNeg j))]; grind
          · have h3 :=
              Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j else if z <
              -P.lamNeg j then z + P.lamNeg j else 0)) (by grind : 0 ≤ -β j)
            have h4 :=
              Rat.mul_le_mul_of_nonneg_right (by grind : -z - P.lamNeg j ≤ 0) (by grind : 0 ≤ -β j)
            grind
    grind
  have hsumLe : (1 / 2) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) ≤
      rangeSum (P.g0 g) (P.g1 g)
        (fun j =>
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) := by
    have hl : (1 / 2) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) =
        rangeSum (P.g0 g) (P.g1 g)
          (fun j => (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j)) := by
      unfold rangeSum
      have h1 : (1 / 2) * (Lg * finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ratSq (β j) else 0)) =
          finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
            (Lg / 2) * ratSq (β j) else 0) := by
        rw [← Rat.mul_assoc, ← finSum_mul_left]
        exact finSum_congr fun j => by split <;> grind
      rw [h1, ← finSum_add, ← finSum_sub]
      exact finSum_congr fun j => by split <;> grind
    rw [hl]; exact rangeSum_le hcoordLe
  have hcs : rangeSum (P.g0 g) (P.g1 g)
      (fun j => (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) ≤
      P.gWeight g * s g := by
    have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j =>
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs)
      fun _ _ _ => Rat.mul_nonneg (rat_abs_nonneg _) (rat_abs_nonneg _)
    let uV : RVec P.p := fun j =>
      if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs else 0
    let vV : RVec P.p := fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then (β j).abs else 0
    have hsq := cauchy_schwarz_sq uV vV
    have hdot : dot uV vV = rangeSum (P.g0 g) (P.g1 g)
        (fun j =>
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) := by
      dsimp only [uV, vV]; unfold dot rangeSum; exact finSum_congr fun j => by split <;> grind
    have h1 : normSq uV =
        rangeSum (P.g0 g) (P.g1 g)
          (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) := by
      dsimp only [uV]; unfold normSq rangeSum
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sq _
      · simp only [hr, ↓reduceIte]; unfold ratSq; grind
    have h2 : normSq vV =
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
      dsimp only [vV]; unfold normSq rangeSum
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sq _
      · simp only [hr, ↓reduceIte]; unfold ratSq; grind
    rw [hdot, h1, h2] at hsq
    have hmul := rat_mul_le_mul_nn
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      hSoftLe (hNorm g).2
    have hsqProd : ratSq (P.gWeight g) * ratSq (s g) = ratSq (P.gWeight g * s g) := by
      unfold ratSq; grind
    exact rat_le_of_sq_le hnn (Rat.mul_nonneg (Rat.le_of_lt hgw) (hNorm g).1) (by grind)
  rw [hother, hbp0, hbpβ] at hexp
  grind

#assert_std3 ivNextDn_normal_shrink
#assert_std3 f64_lt_one_le_one_sub_u64
#assert_std3 f64Mul_ivNextDn_shrink
#assert_std3 ivNextUp_sqrt_5u
#assert_std3 t2_pow2_bounds
#assert_std3 sgl_active_unorm_le_gw_after_6
#assert_std3 shrink5_le_149_10
#assert_std3 t2_sgl_inactive_zero_descent

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
