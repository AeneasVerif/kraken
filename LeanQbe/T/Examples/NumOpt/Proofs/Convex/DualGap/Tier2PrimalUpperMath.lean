/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2PrimalUpperMath`: Tier-2 `P_hi` Rounding Arithmetic
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp

/-! ## 0. Pure-Kernel `Rat` / `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.zero_add] at h
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_mul_l {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mul_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_div2 (x : Rat) : x / 2 = (1 / 2) * x := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_c_mul_add {c1 c2 c3 x : Rat} (hx : 0 ≤ x) (hc : c1 + c2 ≤ c3) :
    c1 * x + c2 * x ≤ c3 * x := by
  rw [← Rat.add_mul]; exact r_mul_r hc hx
private theorem r_c_mul_le {c1 c2 x : Rat} (hx : 0 ≤ x) (hc : c1 ≤ c2) : c1 * x ≤ c2 * x :=
  r_mul_r hc hx

private theorem r_div_one (x : Rat) : x / 1 = x := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.one_mul (1 : Rat)⁻¹
    rw [Rat.mul_inv_cancel (1 : Rat) (by decide)] at h; exact h.symm
  rw [Rat.div_def, h1, Rat.mul_one]
private theorem rn_add (a b c : Nat) (h : a + b = c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) + @OfNat.ofNat Rat b (@Rat.instOfNat b) =
      @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Nat) : Rat) + ((b : Nat) : Rat) = ((c : Nat) : Rat)
  rw [← Rat.natCast_add, h]
private theorem rn_mul (a b c : Nat) (h : a * b = c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) * @OfNat.ofNat Rat b (@Rat.instOfNat b) =
      @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat)
  rw [← Rat.natCast_mul, h]
private theorem rn_le (a b : Nat) (h : a ≤ b := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) ≤ @OfNat.ofNat Rat b (@Rat.instOfNat b) :=
  Rat.natCast_le_natCast.mpr h
private theorem rn_pos (a : Nat) (h : 0 < a := by decide) :
    (0 : Rat) < @OfNat.ofNat Rat a (@Rat.instOfNat a) :=
  Rat.natCast_pos.mpr h
private theorem rn_ne (a : Nat) (h : a ≠ 0 := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) ≠ 0 :=
  Rat.ne_of_gt (rn_pos a (Nat.pos_of_ne_zero h))
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x * d / d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_div_eq_of_eq_mul {a b c : Rat} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, r_mul_div_cancel hb]
private theorem r_mul_ne {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * a⁻¹) h
  rw [show a * b * a⁻¹ = b * (a * a⁻¹) by ac_rfl, Rat.mul_inv_cancel a ha, Rat.mul_one,
    Rat.zero_mul] at h1
  exact hb h1
private theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  refine (r_div_eq_of_eq_mul (r_mul_ne hb hd) ?_).symm
  rw [show (a / b) * (c / d) * (b * d) = (a / b * b) * (c / d * d) by ac_rfl,
    r_div_mul_cancel hb, r_div_mul_cancel hd]
private theorem r_frac_nn (a b : Nat) (hb : 0 < b := by decide) :
    (0 : Rat) ≤ @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) :=
  rat_div_nonneg (rn_le 0 a (Nat.zero_le a)) (rn_pos b hb)
private theorem r_frac_le (a b c d : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (h : a * d ≤ c * b := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) ≤
      @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) := by
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr h
  have hbd : (0 : Rat) < (b : Rat) * (d : Rat) := rat_mul_pos (rn_pos b hb) (rn_pos d hd)
  have h2 := r_mul_r h1 (Rat.le_of_lt (Rat.inv_pos.mpr hbd))
  have hbne : (b : Rat) ≠ 0 := rn_ne b (Nat.ne_of_gt hb)
  have hdne : (d : Rat) ≠ 0 := rn_ne d (Nat.ne_of_gt hd)
  have hL : (a : Rat) * (d : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (a : Rat) / (b : Rat) := by
    rw [← Rat.div_def, ← r_div_mul_div hbne hdne, Rat.div_def (d : Rat), Rat.mul_inv_cancel _ hdne,
      Rat.mul_one]
  have hR : (c : Rat) * (b : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (c : Rat) / (d : Rat) := by
    rw [← Rat.div_def, Rat.mul_comm (b : Rat), ← r_div_mul_div hdne hbne, Rat.div_def (b : Rat),
      Rat.mul_inv_cancel _ hbne, Rat.mul_one]
  rwa [hL, hR] at h2
private theorem r_frac_le_nat (a b c : Nat) (hb : 0 < b := by decide)
    (h : a ≤ c * b := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) ≤
      @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  have h1 := r_frac_le a b c 1 hb (by decide) (by simpa using h)
  rwa [r_div_one] at h1
private theorem r_frac_mul_nat (a b c d : Nat) (hb : b ≠ 0 := by decide)
    (h : a * c = d * b := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) *
      @OfNat.ofNat Rat c (@Rat.instOfNat c) = @OfNat.ofNat Rat d (@Rat.instOfNat d) := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  have hb' : (b : Rat) ≠ 0 := rn_ne b hb
  rw [Rat.div_def, show (a : Rat) * (b : Rat)⁻¹ * (c : Rat) = ((a : Rat) * (c : Rat)) / (b : Rat) by
    rw [Rat.div_def]; ac_rfl, ← Rat.natCast_mul, h, Rat.natCast_mul, r_mul_div_cancel hb']
private theorem r_nat_mul_frac (a b c d : Nat) (hc : c ≠ 0 := by decide)
    (h : a * b = d * c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) *
      (@OfNat.ofNat Rat b (@Rat.instOfNat b) / @OfNat.ofNat Rat c (@Rat.instOfNat c)) =
      @OfNat.ofNat Rat d (@Rat.instOfNat d) := by
  rw [Rat.mul_comm]; exact r_frac_mul_nat b c a d hc (by rw [Nat.mul_comm]; exact h)
private theorem r_frac_add_frac (a b c d e f : Nat) (hb : b ≠ 0 := by decide)
    (hd : d ≠ 0 := by decide) (hf : f ≠ 0 := by decide)
    (h : (a * d + c * b) * f = e * (b * d) := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) +
      @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
      @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hb' : (b : Rat) ≠ 0 := rn_ne b hb
  have hd' : (d : Rat) ≠ 0 := rn_ne d hd
  have hf' : (f : Rat) ≠ 0 := rn_ne f hf
  have hbd' := r_mul_ne hb' hd'
  have hL : (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      (((a * d + c * b : Nat) : Rat)) / ((b : Rat) * (d : Rat)) := by
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, r_add_div,
      ← r_div_mul_div hb' hd', Rat.div_def (d : Rat), Rat.mul_inv_cancel _ hd', Rat.mul_one,
      Rat.mul_comm (b : Rat) (d : Rat), ← r_div_mul_div hd' hb', Rat.div_def (b : Rat),
      Rat.mul_inv_cancel _ hb', Rat.mul_one]
  rw [hL]
  have heq : ((a * d + c * b : Nat) : Rat) * (f : Rat) = (e : Rat) * ((b : Rat) * (d : Rat)) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, h]
  have h1 := congrArg (· * (((b : Rat) * (d : Rat))⁻¹ * (f : Rat)⁻¹)) heq
  rw [show ((a * d + c * b : Nat) : Rat) * (f : Rat) * (((b : Rat) * (d : Rat))⁻¹ * (f : Rat)⁻¹) =
      ((a * d + c * b : Nat) : Rat) * ((b : Rat) * (d : Rat))⁻¹ * ((f : Rat) * (f : Rat)⁻¹) by
        ac_rfl,
    Rat.mul_inv_cancel _ hf', Rat.mul_one, ← Rat.div_def,
    show (e : Rat) * ((b : Rat) * (d : Rat)) * (((b : Rat) * (d : Rat))⁻¹ * (f : Rat)⁻¹) =
      (e : Rat) * (f : Rat)⁻¹ * (((b : Rat) * (d : Rat)) * ((b : Rat) * (d : Rat))⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ hbd', Rat.mul_one, ← Rat.div_def] at h1
  exact h1
private theorem r_nat_add_frac (a b c d : Nat) (hc : c ≠ 0 := by decide)
    (h : a * c + b = d := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) +
      @OfNat.ofNat Rat b (@Rat.instOfNat b) / @OfNat.ofNat Rat c (@Rat.instOfNat c) =
      @OfNat.ofNat Rat d (@Rat.instOfNat d) / @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  have h1 := r_frac_add_frac a 1 b c d c (by decide) hc hc (by
    rw [Nat.mul_one, Nat.one_mul, h])
  rwa [r_div_one] at h1

private theorem p2_scale {c : Rat} (k : Nat) {a b : Int}
    (hc : c = ((2 ^ k : Nat) : Rat)) (hab : (k : Int) + a = b) :
    c * pow2Z a = pow2Z b := by
  rw [← hab, pow2Z_add, pow2Z_nat_eq k, hc]

private theorem one_le_p2 {b : Int} (h : (0 : Int) ≤ b) : (1 : Rat) ≤ pow2Z b := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le h

private theorem quarter_eq_p2 : (1 : Rat) / 4 = pow2Z (-2) := by
  rw [show (-2 : Int) = -((2 : Nat) : Int) from rfl, pow2Z_neg_nat_eq 2 (by decide)]
  rfl

private theorem u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem eta64_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem four_u64_nn : (0 : Rat) ≤ 4 * u64 := Rat.mul_nonneg (rn_le 0 4) u64_nn
private theorem four_eta64_nn : (0 : Rat) ≤ 4 * eta64 := Rat.mul_nonneg (rn_le 0 4) eta64_nn
private theorem four_eta64_eq : 4 * eta64 = pow2Z (-1073) := p2_scale 2 rfl (by decide)

private theorem u64_16_eq : 16 * u64 = pow2Z (-49) := p2_scale 4 rfl (by decide)
private theorem u64_64_eq : 64 * u64 = pow2Z (-47) := p2_scale 6 rfl (by decide)
private theorem u64_256_eq : 256 * u64 = pow2Z (-45) := p2_scale 8 rfl (by decide)

private theorem u64_256_le_one : 256 * u64 ≤ 1 := by
  rw [u64_256_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by decide)

private theorem u64_13_le_half : 13 * u64 ≤ 1 / 2 := by
  have h1 : 16 * u64 ≤ 1 / 2 := by
    rw [u64_16_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  exact r_tr (r_c_mul_le u64_nn (rn_le 13 16)) h1

private theorem u64_48_le_four : 48 * u64 ≤ 4 := by
  have h1 : 64 * u64 ≤ 1 := by
    rw [u64_64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  exact r_tr (r_c_mul_le u64_nn (rn_le 48 64)) (r_tr h1 (rn_le 1 4))

private theorem u64_cube_bound :
    (1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64)) ≤ 1 + 13 * u64 := by
  have hu2_nn : 0 ≤ u64 * u64 := Rat.mul_nonneg u64_nn u64_nn
  have hu_le1 : u64 ≤ 1 := r_tr (by
    have h := r_c_mul_le u64_nn (rn_le 1 256); rwa [Rat.one_mul] at h) u64_256_le_one
  have hu2 : 64 * (u64 * u64) ≤ (1 / 4) * u64 := by
    have h1 := r_mul_r u64_256_le_one u64_nn
    rw [Rat.one_mul] at h1
    have h2 := r_mul_l (r_frac_nn 1 4) h1
    have hL : (1 / 4 : Rat) * (256 * u64 * u64) = 64 * (u64 * u64) := by
      rw [show (1 / 4 : Rat) * (256 * u64 * u64) = ((1 / 4 : Rat) * 256) * (u64 * u64) by ac_rfl]
      rw [r_frac_mul_nat 1 4 256 64]
    rwa [hL] at h2
  have h48 : 48 * (u64 * u64) ≤ (1 / 4) * u64 :=
    r_tr (r_c_mul_le hu2_nn (rn_le 48 64)) hu2
  have hu3 : 64 * (u64 * u64 * u64) ≤ (1 / 4) * u64 := by
    have h1 : u64 * u64 * u64 ≤ u64 * u64 := by
      have h := r_mul_l hu2_nn hu_le1; rwa [Rat.mul_one] at h
    exact r_tr (r_mul_l (rn_le 0 64) h1) hu2
  have hexp : (1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64)) =
      1 + 12 * u64 + 48 * (u64 * u64) + 64 * (u64 * u64 * u64) := by
    have hsq : (1 + 4 * u64) * (1 + 4 * u64) = 1 + 8 * u64 + 16 * (u64 * u64) := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.one_mul, Rat.mul_one]
      rw [show 1 + 4 * u64 + (4 * u64 + 4 * u64 * (4 * u64)) =
        1 + (4 * u64 + 4 * u64) + (4 * 4) * (u64 * u64) by ac_rfl]
      rw [← Rat.add_mul, rn_add 4 4 8, rn_mul 4 4 16]
    rw [hsq, Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_add, Rat.mul_one]
    rw [show 1 + 8 * u64 + 16 * (u64 * u64) +
          (4 * u64 + 4 * u64 * (8 * u64) + 4 * u64 * (16 * (u64 * u64))) =
        1 + (8 * u64 + 4 * u64) + (16 * (u64 * u64) + (4 * 8) * (u64 * u64)) +
          (4 * 16) * (u64 * u64 * u64) by ac_rfl]
    rw [← Rat.add_mul, ← Rat.add_mul, rn_add 8 4 12, rn_mul 4 8 32, rn_add 16 32 48,
      rn_mul 4 16 64]
  rw [hexp]
  have hq : (1 / 4 : Rat) + 1 / 4 ≤ 1 := by
    rw [r_frac_add_frac 1 4 1 4 2 4]; exact r_frac_le_nat 2 4 1
  have hcomb : 48 * (u64 * u64) + 64 * (u64 * u64 * u64) ≤ 1 * u64 :=
    r_tr (r_add_le h48 hu3) (r_c_mul_add u64_nn hq)
  rw [Rat.add_assoc, Rat.add_assoc]
  refine r_al (r_tr (r_al hcomb) ?_)
  rw [← Rat.add_mul, rn_add 12 1 13]
  exact Rat.le_refl

private theorem t2_reg_parts_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.M_lam * T2.R.M_β ≤ T2.M_reg_t2 ∧ T2.R.M_ρ * ratSq T2.R.M_β ≤ T2.M_reg_t2 := by
  have hpb := t2_pow2_bounds T2
  have hblk0 := hpb.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have h1 := Rat.mul_nonneg T2.R.hMlam T2.R.hMβ
  have h2 := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
  have hm := r_mul_r hp1 (r_add_nn h1 h2)
  rw [Rat.one_mul] at hm
  have hsum : T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 BwenBoxRegime.M_reg
    exact r_tr hm (r_le_add_r hblk0)
  exact ⟨r_tr (r_le_add_r h2) hsum, r_tr (r_le_add_l h1) hsum⟩

public theorem u64_4_le_quarter : 4 * u64 ≤ 1 / 4 := by
  have h1 : 4 * u64 = pow2Z (-51) := p2_scale 2 rfl (by decide)
  rw [h1, quarter_eq_p2]; exact pow2Z_le_of_le (by decide)

/-! ## 1. Per-Coordinate L1 / Ridge & Final `P_hi` Arithmetic Helpers -/

public theorem t2_reg_l1_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {lamBit bBit regOld : BitVec 64}
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamBd : f64ValRat lamBit ≤ T2.R.M_lam)
    (hb0 : 0 ≤ f64ValRat bBit) (hbBd : f64ValRat bBit ≤ T2.R.M_β)
    (hregNN : 0 ≤ f64ValRat regOld) (hregUb : f64ValRat regOld ≤ (3 / 2) * (T2.M_reg_t2 + 1)) :
    (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    ∀ prod : BitVec 64,
      f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat prod →
      f64ValRat prod ≤ f64ValRat lamBit * f64ValRat bBit +
        4 * u64 * (f64ValRat lamBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 ∧
      ∀ reg1 : BitVec 64,
        f64ValRat regOld + f64ValRat prod ≤ f64ValRat reg1 →
        f64ValRat reg1 ≤ f64ValRat regOld + f64ValRat prod +
          4 * u64 * (f64ValRat regOld + f64ValRat prod).abs + 4 * eta64 →
        f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat reg1 ∧
        f64ValRat reg1 ≤ f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit +
          20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1_nn : 0 ≤ T2.M_reg_t2 + 1 := r_add_nn hMreg0 (rn_le 0 1)
  have hLBle := (t2_reg_parts_le T2).1
  have hpNN := Rat.mul_nonneg hlam0 hb0
  have hpLe := rat_mul_le_mul_nn hlam0 hb0 hlamBd hbBd
  have hpMreg : f64ValRat lamBit * f64ValRat bBit ≤ T2.M_reg_t2 := r_tr hpLe hLBle
  have hp950 : (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hpNN]
    exact r_tr hpMreg (r_tr hMreg363 (pow2Z_le_of_le (by decide)))
  refine ⟨hp950, fun prod hpGe hpLe' => ?_⟩
  rw [rat_abs_of_nn hpNN] at hpLe'
  have hu4 := u64_4_le_quarter
  have hsumNN : 0 ≤ f64ValRat regOld + f64ValRat prod := r_add_nn hregNN (r_tr hpNN hpGe)
  have hsumUb : f64ValRat regOld + f64ValRat prod ≤ 3 * (T2.M_reg_t2 + 1) + 4 * eta64 := by
    have h1 := r_mul_r hu4 hpNN
    have hp1 : f64ValRat lamBit * f64ValRat bBit + 4 * u64 * (f64ValRat lamBit * f64ValRat bBit) ≤
        (5 / 4) * (T2.M_reg_t2 + 1) := by
      have ha : f64ValRat lamBit * f64ValRat bBit +
            4 * u64 * (f64ValRat lamBit * f64ValRat bBit) ≤
          (5 / 4) * (f64ValRat lamBit * f64ValRat bBit) := by
        have h := r_al (c := f64ValRat lamBit * f64ValRat bBit) h1
        rw [show f64ValRat lamBit * f64ValRat bBit +
            (1 / 4) * (f64ValRat lamBit * f64ValRat bBit) =
            (1 + 1 / 4) * (f64ValRat lamBit * f64ValRat bBit) by
          rw [Rat.add_mul, Rat.one_mul]] at h
        rwa [r_nat_add_frac 1 1 4 5] at h
      exact r_tr ha (r_mul_l (r_frac_nn 5 4) (r_tr hpMreg (r_le_add_r (rn_le 0 1))))
    have hprodUb : f64ValRat prod ≤ (5 / 4) * (T2.M_reg_t2 + 1) + 4 * eta64 :=
      r_tr hpLe' (r_ar hp1)
    have hcomb := r_add_le hregUb hprodUb
    rw [← Rat.add_assoc] at hcomb
    have hc : (3 / 2 : Rat) + 5 / 4 ≤ 3 := by
      rw [r_frac_add_frac 3 2 5 4 11 4]; exact r_frac_le_nat 11 4 3
    exact r_tr hcomb (r_ar (r_c_mul_add hMreg1_nn hc))
  have hsum950 : (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := one_le_p2 (by decide)
    have he : 4 * eta64 ≤ pow2Z 363 := by
      rw [four_eta64_eq]; exact pow2Z_le_of_le (by decide)
    have h366 : 8 * pow2Z 363 = pow2Z 366 := p2_scale 3 rfl (by decide)
    have hm1 : T2.M_reg_t2 + 1 ≤ 2 * pow2Z 363 := by
      have h := r_add_le hMreg363 h1
      rwa [show pow2Z 363 + pow2Z 363 = 2 * pow2Z 363 by
        rw [← rn_add 1 1 2, Rat.add_mul, Rat.one_mul]] at h
    have h3m : 3 * (T2.M_reg_t2 + 1) ≤ 6 * pow2Z 363 := by
      have h := r_mul_l (rn_le 0 3) hm1
      rwa [← Rat.mul_assoc, rn_mul 3 2 6] at h
    have h8 : 3 * (T2.M_reg_t2 + 1) + 4 * eta64 ≤ pow2Z 366 := by
      rw [← h366]
      refine r_tr (r_add_le h3m he) ?_
      rw [show 6 * pow2Z 363 + pow2Z 363 = (6 + 1) * pow2Z 363 by rw [Rat.add_mul, Rat.one_mul],
        rn_add 6 1 7]
      exact r_c_mul_le (Rat.le_of_lt (pow2Z_pos 363)) (rn_le 7 8)
    exact r_tr hsumUb (r_tr h8 (pow2Z_le_of_le (by decide)))
  refine ⟨hsum950, fun reg1 hrGe hrLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hrLe
  have h4p' : 4 * u64 * (f64ValRat lamBit * f64ValRat bBit) ≤ 4 * u64 * (T2.M_reg_t2 + 1) :=
    r_mul_l four_u64_nn (r_tr hpMreg (r_le_add_r (rn_le 0 1)))
  have h4s := r_mul_l four_u64_nn hsumUb
  have hdist4 : 4 * u64 * (3 * (T2.M_reg_t2 + 1) + 4 * eta64) =
      12 * u64 * (T2.M_reg_t2 + 1) + 4 * u64 * (4 * eta64) := by
    rw [Rat.mul_add, show 4 * u64 * (3 * (T2.M_reg_t2 + 1)) =
      (4 * 3) * u64 * (T2.M_reg_t2 + 1) by ac_rfl, rn_mul 4 3 12]
  rw [hdist4] at h4s
  have h4e : 4 * u64 * (4 * eta64) ≤ 4 * eta64 := by
    have h := r_mul_r hu4 four_eta64_nn
    exact r_tr h (r_tr (r_c_mul_le four_eta64_nn (r_frac_le_nat 1 4 1))
      (by rw [Rat.one_mul]; exact Rat.le_refl))
  have h12e : 4 * eta64 + 4 * eta64 + 4 * eta64 ≤ 12 * (T2.R.M_ρ + 1) * eta64 := by
    have hsum : 4 * eta64 + 4 * eta64 + 4 * eta64 = 12 * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul, rn_add 4 4 8, rn_add 8 4 12]
    rw [hsum, show 12 * (T2.R.M_ρ + 1) * eta64 = 12 * ((T2.R.M_ρ + 1) * eta64) by ac_rfl]
    refine r_mul_l (rn_le 0 12) ?_
    have h1 := r_mul_r (r_le_add_l (b := 1) T2.R.hMρ) eta64_nn
    rwa [Rat.one_mul] at h1
  have h20u : 4 * u64 * (T2.M_reg_t2 + 1) + 12 * u64 * (T2.M_reg_t2 + 1) ≤
      20 * u64 * (T2.M_reg_t2 + 1) := by
    have hun := Rat.mul_nonneg u64_nn hMreg1_nn
    rw [Rat.mul_assoc 4, Rat.mul_assoc 12, Rat.mul_assoc 20]
    exact r_c_mul_add hun (by rw [rn_add 4 12 16]; exact rn_le 16 20)
  refine ⟨r_tr (r_al hpGe) hrGe, ?_⟩
  have hstep1 : f64ValRat reg1 ≤ f64ValRat regOld + f64ValRat prod +
      (12 * u64 * (T2.M_reg_t2 + 1) + 4 * eta64) + 4 * eta64 :=
    r_tr hrLe (r_ar (r_al (r_tr h4s (r_al h4e))))
  have hstep2 : f64ValRat regOld + f64ValRat prod ≤
      f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit +
        4 * u64 * (T2.M_reg_t2 + 1) + 4 * eta64 := by
    have h := r_al (c := f64ValRat regOld) (r_tr hpLe' (r_ar (r_al h4p')))
    rwa [← Rat.add_assoc, ← Rat.add_assoc] at h
  have hstep3 := r_tr hstep1 (r_ar (r_ar hstep2))
  have hrearr : f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit +
      4 * u64 * (T2.M_reg_t2 + 1) + 4 * eta64 +
      (12 * u64 * (T2.M_reg_t2 + 1) + 4 * eta64) + 4 * eta64 =
      f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit +
      (4 * u64 * (T2.M_reg_t2 + 1) + 12 * u64 * (T2.M_reg_t2 + 1)) +
      (4 * eta64 + 4 * eta64 + 4 * eta64) := by ac_rfl
  rw [hrearr] at hstep3
  exact r_tr hstep3 (r_add_le (r_al h20u) h12e)

public theorem t2_reg_rho_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {rhoBit bBit reg1 : BitVec 64}
    (hrho0 : 0 ≤ f64ValRat rhoBit) (hrhoBd : f64ValRat rhoBit ≤ T2.R.M_ρ)
    (hbBd : (f64ValRat bBit).abs ≤ T2.R.M_β)
    (hregNN : 0 ≤ f64ValRat reg1) (hregUb : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1)) :
    (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    ∀ b2 : BitVec 64,
      f64ValRat bBit * f64ValRat bBit ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bBit * f64ValRat bBit +
        4 * u64 * (f64ValRat bBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 ∧
      ∀ rb2 : BitVec 64,
        f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2 →
        f64ValRat rb2 ≤ f64ValRat rhoBit * f64ValRat b2 +
          4 * u64 * (f64ValRat rhoBit * f64ValRat b2).abs + 4 * eta64 →
        ((1 / 2 : Rat) * f64ValRat rb2).abs ≤ pow2Z 950 ∧
        ∀ hrb2 : BitVec 64,
          (1 / 2 : Rat) * f64ValRat rb2 ≤ f64ValRat hrb2 →
          f64ValRat hrb2 ≤ (1 / 2 : Rat) * f64ValRat rb2 +
            4 * u64 * ((1 / 2 : Rat) * f64ValRat rb2).abs + 4 * eta64 →
          (f64ValRat reg1 + f64ValRat hrb2).abs ≤ pow2Z 950 ∧
          ∀ reg2 : BitVec 64,
            f64ValRat reg1 + f64ValRat hrb2 ≤ f64ValRat reg2 →
            f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat hrb2 +
              4 * u64 * (f64ValRat reg1 + f64ValRat hrb2).abs + 4 * eta64 →
            f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat reg2 ∧
            f64ValRat reg2 ≤ f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
              28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64 := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1_nn : 0 ≤ T2.M_reg_t2 + 1 := r_add_nn hMreg0 (rn_le 0 1)
  have hu4 := u64_4_le_quarter
  have hRBle := (t2_reg_parts_le T2).2
  have hb2Le : ratSq (f64ValRat bBit) ≤ ratSq T2.R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hbBd)
  have hMβ2_200 : ratSq T2.R.M_β ≤ pow2Z 200 := by
    unfold ratSq
    exact pow2Z_mul_le_z T2.R.hMβ T2.R.hMβ T2.R.hNoOverflow.2.2.1 T2.R.hNoOverflow.2.2.1
      (by decide)
  have hb2NN : 0 ≤ f64ValRat bBit * f64ValRat bBit := ratSq_nonneg _
  have hb2_950 : (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hb2NN]
    exact r_tr hb2Le (r_tr hMβ2_200 (pow2Z_le_of_le (by decide)))
  refine ⟨hb2_950, fun b2 hb2Ge hb2Le' => ?_⟩
  rw [rat_abs_of_nn hb2NN] at hb2Le'
  have hb2NN' : 0 ≤ f64ValRat b2 := r_tr hb2NN hb2Ge
  have hb2_202 : f64ValRat b2 ≤ pow2Z 202 := by
    have h1 := r_mul_r hu4 hb2NN
    have he : 4 * eta64 ≤ pow2Z 200 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by decide)
    have h202 : 4 * pow2Z 200 = pow2Z 202 := p2_scale 2 rfl (by decide)
    have hb2_200 : f64ValRat bBit * f64ValRat bBit ≤ pow2Z 200 := r_tr hb2Le hMβ2_200
    have h1' : 4 * u64 * (f64ValRat bBit * f64ValRat bBit) ≤ pow2Z 200 :=
      r_tr h1 (r_tr (r_c_mul_le hb2NN (r_frac_le_nat 1 4 1))
        (by rw [Rat.one_mul]; exact hb2_200))
    have hsum := r_tr hb2Le' (r_add_le (r_add_le hb2_200 h1') he)
    rw [← h202]
    refine r_tr hsum ?_
    rw [show pow2Z 200 + pow2Z 200 + pow2Z 200 = (1 + 1 + 1) * pow2Z 200 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], rn_add 1 1 2, rn_add 2 1 3]
    exact r_c_mul_le (Rat.le_of_lt (pow2Z_pos 200)) (rn_le 3 4)
  have hrb_nn := Rat.mul_nonneg hrho0 hb2NN'
  have hrb_302 := pow2Z_mul_le_z hrho0 hb2NN'
    (r_tr hrhoBd T2.R.hNoOverflow.2.2.2.2.1) hb2_202 (by decide : (100 : Int) + 202 ≤ 302)
  have hrb950 : (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hrb_nn]
    exact r_tr hrb_302 (pow2Z_le_of_le (by decide))
  refine ⟨hrb950, fun rb2 hrbGe hrbLe => ?_⟩
  rw [rat_abs_of_nn hrb_nn] at hrbLe
  have hrbNN : 0 ≤ f64ValRat rb2 := r_tr hrb_nn hrbGe
  have hhalf_rb_nn : 0 ≤ (1 / 2 : Rat) * f64ValRat rb2 := Rat.mul_nonneg (r_frac_nn 1 2) hrbNN
  have hhalf950 : ((1 / 2 : Rat) * f64ValRat rb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hhalf_rb_nn]
    have h1 := r_mul_r hu4 hrb_nn
    have he : 4 * eta64 ≤ pow2Z 302 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by decide)
    have h304 : 4 * pow2Z 302 = pow2Z 304 := p2_scale 2 rfl (by decide)
    have h1' : 4 * u64 * (f64ValRat rhoBit * f64ValRat b2) ≤ pow2Z 302 :=
      r_tr h1 (r_tr (r_c_mul_le hrb_nn (r_frac_le_nat 1 4 1))
        (by rw [Rat.one_mul]; exact hrb_302))
    have hrb_304 : f64ValRat rb2 ≤ pow2Z 304 := by
      rw [← h304]
      refine r_tr (r_tr hrbLe (r_add_le (r_add_le hrb_302 h1') he)) ?_
      rw [show pow2Z 302 + pow2Z 302 + pow2Z 302 = (1 + 1 + 1) * pow2Z 302 by
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], rn_add 1 1 2, rn_add 2 1 3]
      exact r_c_mul_le (Rat.le_of_lt (pow2Z_pos 302)) (rn_le 3 4)
    have hhalf_le : (1 / 2 : Rat) * f64ValRat rb2 ≤ f64ValRat rb2 := by
      have h := r_c_mul_le hrbNN (r_frac_le_nat 1 2 1); rwa [Rat.one_mul] at h
    exact r_tr hhalf_le (r_tr hrb_304 (pow2Z_le_of_le (by decide)))
  refine ⟨hhalf950, fun hrb2 hGe hLe => ?_⟩
  rw [rat_abs_of_nn hhalf_rb_nn] at hLe
  have hrho2_nn : 0 ≤ f64ValRat rhoBit / 2 := by
    rw [r_div2]; exact Rat.mul_nonneg (r_frac_nn 1 2) hrho0
  have htermNN : 0 ≤ (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) :=
    Rat.mul_nonneg hrho2_nn (ratSq_nonneg _)
  have htermLe : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ T2.M_reg_t2 := by
    have hm := rat_mul_le_mul_nn hrho0 (ratSq_nonneg _) hrhoBd hb2Le
    have hhalf : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤
        f64ValRat rhoBit * ratSq (f64ValRat bBit) := by
      rw [r_div2, Rat.mul_assoc]
      have h := r_c_mul_le (Rat.mul_nonneg hrho0 (ratSq_nonneg (f64ValRat bBit)))
        (r_frac_le_nat 1 2 1)
      rwa [Rat.one_mul] at h
    exact r_tr hhalf (r_tr hm hRBle)
  have hhrbUb : f64ValRat hrb2 ≤
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64 := by
    have h14u_nn : 0 ≤ 1 + 4 * u64 := r_add_nn (rn_le 0 1) four_u64_nn
    have h1 : (f64ValRat rhoBit / 2) * f64ValRat b2 ≤
        (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
          2 * T2.R.M_ρ * eta64 := by
      have hm := r_mul_l hrho2_nn hb2Le'
      have hme : (f64ValRat rhoBit / 2) * (4 * eta64) ≤ 2 * T2.R.M_ρ * eta64 := by
        rw [r_div2, show (1 / 2 : Rat) * f64ValRat rhoBit * (4 * eta64) =
          2 * f64ValRat rhoBit * eta64 by
            rw [show (1 / 2 : Rat) * f64ValRat rhoBit * (4 * eta64) =
              ((1 / 2 : Rat) * 4) * f64ValRat rhoBit * eta64 by ac_rfl,
              r_frac_mul_nat 1 2 4 2]]
        exact r_mul_r (r_mul_l (rn_le 0 2) hrhoBd) eta64_nn
      have hrew : (f64ValRat rhoBit / 2) *
          (f64ValRat bBit * f64ValRat bBit + 4 * u64 * (f64ValRat bBit * f64ValRat bBit) +
            4 * eta64) =
          (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
            (f64ValRat rhoBit / 2) * (4 * eta64) := by
        unfold ratSq
        rw [Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.one_mul]
        rw [show f64ValRat rhoBit / 2 * (4 * u64 * (f64ValRat bBit * f64ValRat bBit)) =
          4 * u64 * (f64ValRat rhoBit / 2 * (f64ValRat bBit * f64ValRat bBit)) by ac_rfl]
      rw [hrew] at hm
      exact r_tr hm (r_al hme)
    have h2 : (1 / 2 : Rat) * f64ValRat rb2 ≤
        (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * f64ValRat b2) + 2 * eta64 := by
      have hm := r_mul_l (r_frac_nn 1 2) hrbLe
      have hrew : (1 / 2 : Rat) * (f64ValRat rhoBit * f64ValRat b2 +
          4 * u64 * (f64ValRat rhoBit * f64ValRat b2) + 4 * eta64) =
          (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * f64ValRat b2) + 2 * eta64 := by
        rw [r_div2 (f64ValRat rhoBit), Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.one_mul]
        rw [show (1 / 2 : Rat) * (f64ValRat rhoBit * f64ValRat b2) =
            (1 / 2 : Rat) * f64ValRat rhoBit * f64ValRat b2 by ac_rfl,
          show (1 / 2 : Rat) * (4 * u64 * (f64ValRat rhoBit * f64ValRat b2)) =
            4 * u64 * ((1 / 2 : Rat) * f64ValRat rhoBit * f64ValRat b2) by ac_rfl,
          show (1 / 2 : Rat) * (4 * eta64) = ((1 / 2 : Rat) * 4) * eta64 by ac_rfl,
          r_frac_mul_nat 1 2 4 2]
      rwa [hrew] at hm
    have h3 : f64ValRat hrb2 ≤ (1 + 4 * u64) * ((1 / 2 : Rat) * f64ValRat rb2) + 4 * eta64 := by
      have hrew : (1 / 2 : Rat) * f64ValRat rb2 + 4 * u64 * ((1 / 2 : Rat) * f64ValRat rb2) =
          (1 + 4 * u64) * ((1 / 2 : Rat) * f64ValRat rb2) := by rw [Rat.add_mul, Rat.one_mul]
      rwa [hrew] at hLe
    have h2' : (1 / 2 : Rat) * f64ValRat rb2 ≤
        (1 + 4 * u64) * ((1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
          2 * T2.R.M_ρ * eta64) + 2 * eta64 :=
      r_tr h2 (r_ar (r_mul_l h14u_nn h1))
    have hs2 := r_mul_l h14u_nn h2'
    have hdist : (1 + 4 * u64) * ((1 + 4 * u64) * ((1 + 4 * u64) *
        ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
          2 * T2.R.M_ρ * eta64) + 2 * eta64) =
        ((1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64))) *
          ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
        ((1 + 4 * u64) * (1 + 4 * u64)) * (2 * T2.R.M_ρ * eta64) +
          (1 + 4 * u64) * (2 * eta64) := by
      rw [Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64)]
      congr 1; congr 1 <;> ac_rfl
    rw [hdist] at hs2
    have h12 : (1 + 4 * u64) * (1 + 4 * u64) ≤ 2 := by
      have h14le : 1 + 4 * u64 ≤ 5 / 4 := by
        have h := r_al (c := (1 : Rat)) hu4; rwa [r_nat_add_frac 1 1 4 5] at h
      have h54sq : (5 / 4 : Rat) * (5 / 4) ≤ 2 := by
        rw [r_div_mul_div (rn_ne 4) (rn_ne 4), rn_mul 5 5 25, rn_mul 4 4 16]
        exact r_frac_le_nat 25 16 2
      exact r_tr (rat_mul_le_mul_nn h14u_nn h14u_nn h14le h14le) h54sq
    have h14_le2 : 1 + 4 * u64 ≤ 2 := by
      have h := r_al (c := (1 : Rat)) hu4
      rw [r_nat_add_frac 1 1 4 5] at h
      exact r_tr h (r_frac_le_nat 5 4 2)
    have htermB : ((1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64))) *
        ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) ≤
        (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) := by
      have ha := r_mul_r u64_cube_bound htermNN
      rw [Rat.add_mul 1 (13 * u64), Rat.one_mul] at ha
      exact r_tr ha (r_al (r_mul_l (Rat.mul_nonneg (rn_le 0 13) u64_nn)
        (r_tr htermLe (r_le_add_r (rn_le 0 1)))))
    have heA : ((1 + 4 * u64) * (1 + 4 * u64)) * (2 * T2.R.M_ρ * eta64) ≤
        4 * T2.R.M_ρ * eta64 := by
      have h := r_mul_r h12 (Rat.mul_nonneg (Rat.mul_nonneg (rn_le 0 2) T2.R.hMρ) eta64_nn)
      rwa [show 2 * (2 * T2.R.M_ρ * eta64) = (2 * 2) * T2.R.M_ρ * eta64 by ac_rfl,
        rn_mul 2 2 4] at h
    have heB : (1 + 4 * u64) * (2 * eta64) ≤ 4 * eta64 := by
      have h := r_mul_r h14_le2 (Rat.mul_nonneg (rn_le 0 2) eta64_nn)
      rwa [← Rat.mul_assoc 2, rn_mul 2 2 4] at h
    have hMρE := Rat.mul_nonneg T2.R.hMρ eta64_nn
    have heTot : 4 * T2.R.M_ρ * eta64 + 4 * eta64 + 4 * eta64 ≤ 12 * (T2.R.M_ρ + 1) * eta64 := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, show 12 * T2.R.M_ρ * eta64 =
        12 * (T2.R.M_ρ * eta64) by ac_rfl, show 4 * T2.R.M_ρ * eta64 =
        4 * (T2.R.M_ρ * eta64) by ac_rfl, Rat.add_assoc]
      exact r_add_le (r_c_mul_le hMρE (rn_le 4 12))
        (r_c_mul_add eta64_nn (by rw [rn_add 4 4 8]; exact rn_le 8 12))
    have hfin := r_tr h3 (r_ar hs2)
    have hcomb := r_tr hfin (r_ar (r_add_le (r_add_le htermB heA) heB))
    rw [show (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) +
        4 * T2.R.M_ρ * eta64 + 4 * eta64 + 4 * eta64 =
        (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) +
        (4 * T2.R.M_ρ * eta64 + 4 * eta64 + 4 * eta64) by ac_rfl] at hcomb
    exact r_tr hcomb (r_al heTot)
  have hterm_le_hrb2 : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat hrb2 := by
    have h1 := r_mul_l hrho0 hb2Ge
    have h2 := r_mul_l (r_frac_nn 1 2) (r_tr h1 hrbGe)
    have hL : (1 / 2 : Rat) * (f64ValRat rhoBit * (f64ValRat bBit * f64ValRat bBit)) =
        (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) := by
      unfold ratSq; rw [r_div2 (f64ValRat rhoBit), Rat.mul_assoc]
    rw [hL] at h2
    exact r_tr h2 hGe
  have hsumNN : 0 ≤ f64ValRat reg1 + f64ValRat hrb2 :=
    r_add_nn hregNN (r_tr htermNN hterm_le_hrb2)
  have hsumUb : f64ValRat reg1 + f64ValRat hrb2 ≤ (7 / 2) * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64 := by
    have hm := r_mul_r u64_13_le_half hMreg1_nn
    have hhrb' : f64ValRat hrb2 ≤ (3 / 2) * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 := by
      have ha : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) ≤
          (3 / 2) * (T2.M_reg_t2 + 1) := by
        have h := r_add_le (r_tr htermLe (r_le_add_r (rn_le 0 1))) hm
        rwa [show T2.M_reg_t2 + 1 + (1 / 2) * (T2.M_reg_t2 + 1) =
          (1 + 1 / 2) * (T2.M_reg_t2 + 1) by rw [Rat.add_mul, Rat.one_mul],
          r_nat_add_frac 1 1 2 3] at h
      exact r_tr hhrbUb (r_ar ha)
    have hcomb := r_add_le hregUb hhrb'
    rw [← Rat.add_assoc] at hcomb
    exact r_tr hcomb (r_ar (r_c_mul_add hMreg1_nn
      (by rw [r_nat_add_frac 2 3 2 7]; exact Rat.le_refl)))
  have hsum950 : (f64ValRat reg1 + f64ValRat hrb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := one_le_p2 (by decide)
    have hMρ1 : 12 * (T2.R.M_ρ + 1) * eta64 ≤ pow2Z 363 := by
      have h1' : (1 : Rat) ≤ pow2Z 100 := one_le_p2 (by decide)
      have hs := pow2Z_sum_le_z (k := 100) (c := 101)
        T2.R.hNoOverflow.2.2.2.2.1 h1' (by decide) (by decide) (by decide)
      have h12 : 12 * (T2.R.M_ρ + 1) ≤ pow2Z 105 := by
        have h := r_mul_l (rn_le 0 12) hs
        have h105 : (16 : Rat) * pow2Z 101 = pow2Z 105 := p2_scale 4 rfl (by decide)
        rw [← h105]
        exact r_tr h (r_c_mul_le (Rat.le_of_lt (pow2Z_pos 101)) (rn_le 12 16))
      exact pow2Z_mul_le_z (Rat.mul_nonneg (rn_le 0 12) (r_add_nn T2.R.hMρ (rn_le 0 1)))
        eta64_nn h12 eta64_le_pow2Z_z (by decide)
    have h366 : 8 * pow2Z 363 = pow2Z 366 := p2_scale 3 rfl (by decide)
    have hm1 : T2.M_reg_t2 + 1 ≤ 2 * pow2Z 363 := by
      have h := r_add_le hMreg363 h1
      rwa [show pow2Z 363 + pow2Z 363 = 2 * pow2Z 363 by
        rw [← rn_add 1 1 2, Rat.add_mul, Rat.one_mul]] at h
    have h7 : (7 / 2) * (T2.M_reg_t2 + 1) ≤ 7 * pow2Z 363 := by
      have h := r_mul_l (r_frac_nn 7 2) hm1
      rwa [← Rat.mul_assoc, r_frac_mul_nat 7 2 2 7] at h
    have h8 : (7 / 2) * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 ≤ pow2Z 366 := by
      rw [← h366]
      refine r_tr (r_add_le h7 hMρ1) ?_
      rw [show 7 * pow2Z 363 + pow2Z 363 = (7 + 1) * pow2Z 363 by rw [Rat.add_mul, Rat.one_mul],
        rn_add 7 1 8]
      exact Rat.le_refl
    exact r_tr hsumUb (r_tr h8 (pow2Z_le_of_le (by decide)))
  refine ⟨hsum950, fun reg2 hrGe hrLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hrLe
  have h4s := r_mul_l four_u64_nn hsumUb
  have hdist4 : 4 * u64 * ((7 / 2) * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64) =
      14 * u64 * (T2.M_reg_t2 + 1) + 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) := by
    rw [Rat.mul_add, show 4 * u64 * ((7 / 2) * (T2.M_reg_t2 + 1)) =
      (4 * (7 / 2)) * u64 * (T2.M_reg_t2 + 1) by ac_rfl, r_nat_mul_frac 4 7 2 14]
  rw [hdist4] at h4s
  have hMρ1E_nn : 0 ≤ (T2.R.M_ρ + 1) * eta64 :=
    Rat.mul_nonneg (r_add_nn T2.R.hMρ (rn_le 0 1)) eta64_nn
  have h4e : 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) ≤ 4 * (T2.R.M_ρ + 1) * eta64 := by
    have h := r_mul_r u64_48_le_four hMρ1E_nn
    have heq : 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) =
        48 * u64 * ((T2.R.M_ρ + 1) * eta64) := by
      rw [show 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) =
        (4 * 12) * u64 * ((T2.R.M_ρ + 1) * eta64) by ac_rfl, rn_mul 4 12 48]
    rw [heq, Rat.mul_assoc 4]
    exact h
  have h4e' : 4 * eta64 ≤ 4 * (T2.R.M_ρ + 1) * eta64 := by
    have h := r_mul_r (r_le_add_l (b := 1) T2.R.hMρ) eta64_nn
    rw [Rat.one_mul] at h
    have h2 := r_mul_l (rn_le 0 4) h
    rwa [← Rat.mul_assoc] at h2
  have h28u : 13 * u64 * (T2.M_reg_t2 + 1) + 14 * u64 * (T2.M_reg_t2 + 1) ≤
      28 * u64 * (T2.M_reg_t2 + 1) := by
    rw [Rat.mul_assoc 13, Rat.mul_assoc 14, Rat.mul_assoc 28]
    exact r_c_mul_add (Rat.mul_nonneg u64_nn hMreg1_nn) (by rw [rn_add 13 14 27]; exact rn_le 27 28)
  have h20e : 12 * (T2.R.M_ρ + 1) * eta64 + 4 * (T2.R.M_ρ + 1) * eta64 +
      4 * (T2.R.M_ρ + 1) * eta64 ≤ 20 * (T2.R.M_ρ + 1) * eta64 := by
    rw [Rat.mul_assoc 12, Rat.mul_assoc 4, Rat.mul_assoc 20]
    rw [← Rat.add_mul, ← Rat.add_mul, rn_add 12 4 16, rn_add 16 4 20]
    exact Rat.le_refl
  refine ⟨r_tr (r_al hterm_le_hrb2) hrGe, ?_⟩
  have hstep1 : f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat hrb2 +
      (14 * u64 * (T2.M_reg_t2 + 1) + 4 * (T2.R.M_ρ + 1) * eta64) + 4 * (T2.R.M_ρ + 1) * eta64 :=
    r_tr hrLe (r_add_le (r_al (r_tr h4s (r_al h4e))) h4e')
  have hstep2 : f64ValRat reg1 + f64ValRat hrb2 ≤
      f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        13 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 := by
    have h := r_al (c := f64ValRat reg1) hhrbUb
    rwa [← Rat.add_assoc, ← Rat.add_assoc] at h
  have hstep3 := r_tr hstep1 (r_ar (r_ar hstep2))
  have hrearr : f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
      13 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 +
      (14 * u64 * (T2.M_reg_t2 + 1) + 4 * (T2.R.M_ρ + 1) * eta64) +
      4 * (T2.R.M_ρ + 1) * eta64 =
      f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
      (13 * u64 * (T2.M_reg_t2 + 1) + 14 * u64 * (T2.M_reg_t2 + 1)) +
      (12 * (T2.R.M_ρ + 1) * eta64 + 4 * (T2.R.M_ρ + 1) * eta64 +
        4 * (T2.R.M_ρ + 1) * eta64) := by ac_rfl
  rw [hrearr] at hstep3
  exact r_tr hstep3 (r_add_le (r_al h28u) h20e)

public theorem t2_tight_normBounds {P : UnifiedProb} (β : RVec P.p) :
    P.NormBounds β (fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)) := fun k => by
  refine ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, ?_⟩
  have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
      rangeSum (P.g0 k) m (fun c => ratSq (β c)) ≤ ratSq (rangeSum (P.g0 k) m (fun c =>
        (β c).abs)) := by
    intro m hle hmp; induction m with
    | zero =>
      have h0 : P.g0 k = 0 := Nat.eq_zero_of_le_zero hle
      rw [h0, rangeSum_empty, rangeSum_empty]; unfold ratSq; rw [Rat.zero_mul]; exact Rat.le_refl
    | succ m ih =>
      by_cases heq : P.g0 k = m + 1
      · rw [heq, rangeSum_empty, rangeSum_empty]; unfold ratSq; rw [Rat.zero_mul]; exact Rat.le_refl
      · have hle' : P.g0 k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle heq)
        have hmlt : m < P.p := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmp
        rw [rangeSum_step hle' hmlt, rangeSum_step hle' hmlt]
        have hp := ih hle' (Nat.le_of_lt hmlt)
        have h1 : 0 ≤ rangeSum (P.g0 k) m (fun c => (β c).abs) := rangeSum_nonneg fun _ _ _ =>
          rat_abs_nonneg _
        have h2 : 0 ≤ (β ⟨m, hmlt⟩).abs := rat_abs_nonneg _
        have hc : 0 ≤ rangeSum (P.g0 k) m (fun c => (β c).abs) * (β ⟨m, hmlt⟩).abs :=
          Rat.mul_nonneg h1 h2
        have hs : ratSq (β ⟨m, hmlt⟩) = ratSq ((β ⟨m, hmlt⟩).abs) := (rat_abs_sq _).symm
        unfold ratSq at hp hs ⊢
        rw [hs, Rat.add_mul, Rat.mul_add, Rat.mul_add]
        have hre : rangeSum (P.g0 k) m (fun c => (β c).abs) *
            rangeSum (P.g0 k) m (fun c => (β c).abs) +
          rangeSum (P.g0 k) m (fun c => (β c).abs) * (β ⟨m, hmlt⟩).abs +
          ((β ⟨m, hmlt⟩).abs * rangeSum (P.g0 k) m (fun c => (β c).abs) +
            (β ⟨m, hmlt⟩).abs * (β ⟨m, hmlt⟩).abs) =
          (rangeSum (P.g0 k) m (fun c => (β c).abs) * rangeSum (P.g0 k) m (fun c => (β c).abs) +
            (β ⟨m, hmlt⟩).abs * (β ⟨m, hmlt⟩).abs) +
          (rangeSum (P.g0 k) m (fun c => (β c).abs) * (β ⟨m, hmlt⟩).abs +
            rangeSum (P.g0 k) m (fun c => (β c).abs) * (β ⟨m, hmlt⟩).abs) := by ac_rfl
        rw [hre]
        exact r_tr (r_ar hp) (r_le_add_r (r_add_nn hc hc))
  exact aux (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k)

private theorem t2_final_fit_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) :
    (1 / 2) * normSq (P.res β) ≤ T2.boxReg.M_fit ∧
    128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 ≤ 1 / 4 ∧
    128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
      (T2.boxReg.M_r + 1) * eta64 ≤ 1 / 4 := by
  have hpb := t2_pow2_bounds T2
  have hMr221 := hpb.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have hFitBd : (1 / 2) * normSq (P.res β) ≤ T2.boxReg.M_fit := by
    have hres : ∀ i : Fin P.n, (P.res β i).abs ≤ T2.boxReg.M_r := fun i => by
      have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
      rw [rat_abs_neg, show P.y i + -(finSum fun j : Fin P.p => P.X i j * β j) = P.res β i by
        unfold UnifiedProb.res UnifiedProb.matVec vecSub; rw [← Rat.sub_eq_add_neg]] at h1
      have h2 : (finSum fun j : Fin P.p => P.X i j * β j).abs ≤
          (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => T2.R.M_X * T2.R.M_β) :=
          finSum_le fun j => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
              (t2_pen_coord_bd T2 hBox j).1
        rw [finSum_const, ← Rat.mul_assoc] at hb
        exact r_tr ha hb
      unfold BwenBoxRegime.M_r
      exact r_tr h1 (r_add_le (T2.R.hy i) h2)
    have hns : normSq (P.res β) ≤ T2.boxReg.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.boxReg.M_r_nonneg]; exact hres i)
    have hhalf : (1 / 2 : Rat) * normSq (P.res β) ≤ normSq (P.res β) := by
      have h := r_c_mul_le (normSq_nonneg (P.res β)) (r_frac_le_nat 1 2 1)
      rwa [Rat.one_mul] at h
    exact r_tr hhalf hns
  have h128np : 128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := one_le_p2 (by decide)
    have hs := pow2Z_sum_le_z (k := 21) (c := 22)
      (pow2Z_sum_le_z (k := 20) (c := 21) hn20 hp20 (by decide) (by decide) (by decide))
      h1 (by decide) (by decide) (by decide)
    have h128 : 128 * ((P.n : Rat) + (P.p : Rat) + 1) ≤ pow2Z 29 := by
      have h := r_mul_l (rn_le 0 128) hs
      have h29 : (128 : Rat) * pow2Z 22 = pow2Z 29 := p2_scale 7 rfl (by decide)
      rwa [h29] at h
    have hm := pow2Z_mul_le_z (Rat.mul_nonneg (rn_le 0 128)
        (r_add_nn (r_add_nn hnNN hpNN) (rn_le 0 1)))
      u64_nn h128 u64_le_pow2Z_z (by decide : (29 : Int) + (-53) ≤ -24)
    exact r_tr hm (by rw [quarter_eq_p2]; exact pow2Z_le_of_le (by decide))
  have hFitEta1 : 128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
      (T2.boxReg.M_r + 1) * eta64 ≤ 1 / 4 := by
    have hnp : (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
      have hm := pow2Z_mul_le_z hnNN hpNN hn20 hp20 (by decide : (20 : Int) + 20 ≤ 40)
      have h1 : (1 : Rat) ≤ pow2Z 40 := one_le_p2 (by decide)
      have s1 := pow2Z_sum_le_z (k := 40) (c := 41) hm
        (r_tr hn20 (pow2Z_le_of_le (a := 20) (b := 40) (by decide)))
        (by decide) (by decide) (by decide)
      have s2 := pow2Z_sum_le_z (k := 40) (c := 41)
        (r_tr hp20 (pow2Z_le_of_le (a := 20) (b := 40) (by decide))) h1
        (by decide) (by decide) (by decide)
      have s3 := pow2Z_sum_le_z (k := 41) (c := 42) s1 s2 (by decide) (by decide) (by decide)
      rwa [show (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + ((P.p : Rat) + 1) =
        (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 by ac_rfl] at s3
    have hMr1 : T2.boxReg.M_r + 1 ≤ pow2Z 222 :=
      pow2Z_sum_le_z (k := 221) (c := 222) hMr221 (one_le_p2 (b := 221) (by decide))
        (by decide) (by decide) (by decide)
    have hnn1 : 0 ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 :=
      r_add_nn (r_add_nn (r_add_nn (Rat.mul_nonneg hnNN hpNN) hnNN) hpNN) (rn_le 0 1)
    have hnn2 : 0 ≤ T2.boxReg.M_r + 1 := r_add_nn T2.boxReg.M_r_nonneg (rn_le 0 1)
    have hm1 := pow2Z_mul_le_z hnn1 hnn2 hnp hMr1 (by decide : (42 : Int) + 222 ≤ 264)
    have h128 : 128 * (((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (T2.boxReg.M_r + 1)) ≤ pow2Z 271 := by
      have h := r_mul_l (rn_le 0 128) hm1
      have h271 : (128 : Rat) * pow2Z 264 = pow2Z 271 := p2_scale 7 rfl (by decide)
      rwa [h271] at h
    have hfe := pow2Z_mul_le_z (Rat.mul_nonneg (rn_le 0 128)
        (Rat.mul_nonneg hnn1 hnn2)) eta64_nn h128 eta64_le_pow2Z_z
      (by decide : (271 : Int) + (-1075) ≤ -804)
    rw [← Rat.mul_assoc 128] at hfe
    exact r_tr hfe (by rw [quarter_eq_p2]; exact pow2Z_le_of_le (by decide))
  exact ⟨hFitBd, h128np, hFitEta1⟩

public theorem t2_final_P_hi_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {fit_hi reg_hi : BitVec 64}
    (hFitLo : (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi)
    (hFitUb : f64ValRat fit_hi ≤ (1 / 2) * normSq (P.res β) +
      128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
      128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) * (T2.boxReg.M_r +
        1) * eta64)
    (hRegSnd : ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) ≤ f64ValRat reg_hi)
    (hRegUb : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) +
        (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (P.effNg : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) :
    (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 ∧
    ∀ pHi : BitVec 64,
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi →
      f64ValRat pHi ≤ f64ValRat fit_hi + f64ValRat reg_hi +
        4 * u64 * (f64ValRat fit_hi + f64ValRat reg_hi).abs + 4 * eta64 →
      ∃ sβ : Fin P.effNg → Rat,
        P.NormBounds β sβ ∧
        P.unifiedObj β sβ ≤ f64ValRat pHi ∧
        ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
          f64ValRat pHi ≤ P.unifiedObj β s' + T2.E_primal_t2 := by
  have hpb := t2_pow2_bounds T2
  have hMr221 := hpb.1
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1_nn : 0 ≤ T2.M_reg_t2 + 1 := r_add_nn hMreg0 (rn_le 0 1)
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have hMfit462 : T2.boxReg.M_fit ≤ pow2Z 462 := by
    unfold BwenBoxRegime.M_fit
    have hsq : ratSq T2.boxReg.M_r ≤ pow2Z 442 := by
      unfold ratSq
      exact pow2Z_mul_le_z T2.boxReg.M_r_nonneg T2.boxReg.M_r_nonneg hMr221 hMr221 (by decide)
    exact pow2Z_mul_le_z hnNN (ratSq_nonneg _) hn20 hsq (by decide)
  obtain ⟨hFitBd, h128np, hFitEta1⟩ := t2_final_fit_bounds T2 hBox
  have hTightNB := t2_tight_normBounds β
  have hRegBd : finSum (fun k : Fin P.effNg =>
      P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs))) ≤ T2.M_reg_t2 := by
    have h := (t2_prefix_blockPen_le_M_reg T2 hBox P.effNg).2
    have hc : finSum (fun k : Fin P.effNg => if k.val < P.effNg then
        P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)) else 0) =
        finSum (fun k : Fin P.effNg =>
          P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs))) :=
      finSum_congr fun k => by simp [k.isLt]
    rwa [hc] at h
  have heffLeP : (P.effNg : Rat) ≤ (P.p : Rat) := by
    have hle : P.effNg ≤ P.p := by
      unfold UnifiedProb.effNg; split
      · exact P.hp.1
      · exact P.hng
    exact Rat.natCast_le_natCast.mpr hle
  have hsmall := t2_reg_err_small T2
  have heffReg := r_mul_r heffLeP hsmall.1
  have hRegMax : f64ValRat reg_hi ≤ T2.M_reg_t2 + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have h1 := r_tr (hRegUb _ hTightNB) (r_add_le (r_ar hRegBd) heffReg)
    rw [Rat.add_assoc] at h1
    exact r_tr h1 (r_al hsmall.2.2)
  have hFitMax : f64ValRat fit_hi ≤ (5 / 4) * T2.boxReg.M_fit + 1 / 4 := by
    have hm := r_mul_r h128np T2.boxReg.M_fit_nonneg
    have h1 := r_tr hFitUb (r_add_le (r_add_le hFitBd hm) hFitEta1)
    rwa [show T2.boxReg.M_fit + (1 / 4) * T2.boxReg.M_fit = (1 + 1 / 4) * T2.boxReg.M_fit by
      rw [Rat.add_mul, Rat.one_mul], r_nat_add_frac 1 1 4 5] at h1
  obtain ⟨sβ, hsβNB, hsβLe⟩ := hRegSnd
  have hsumNN : 0 ≤ f64ValRat fit_hi + f64ValRat reg_hi := by
    have hfitNN : 0 ≤ f64ValRat fit_hi :=
      r_tr (Rat.mul_nonneg (r_frac_nn 1 2) (normSq_nonneg (P.res β))) hFitLo
    have hbpNN : 0 ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
      finSum_nonneg fun k => by
        have h1 : 0 ≤ rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) :=
          rangeSum_nonneg fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.1
        unfold UnifiedProb.blockPen; cases P.gKind k with
        | bwen => exact h1
        | elitist =>
          have hgw : 0 ≤ P.gWeight k / 2 := by
            rw [r_div2]; exact Rat.mul_nonneg (r_frac_nn 1 2) (P.hgWeight k)
          exact r_add_nn h1 (Rat.mul_nonneg hgw (ratSq_nonneg _))
        | groupSgl =>
          exact r_add_nn h1 (Rat.mul_nonneg (P.hgWeight k) (hsβNB k).1)
    exact r_add_nn hfitNN (r_tr hbpNN hsβLe)
  have hsumUb : f64ValRat fit_hi + f64ValRat reg_hi ≤ 2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1) := by
    have h1 := r_add_le hFitMax hRegMax
    have hrew1 : (5 / 4) * T2.boxReg.M_fit + 1 / 4 + (T2.M_reg_t2 + (1 / 2) * (T2.M_reg_t2 + 1)) =
        (5 / 4) * T2.boxReg.M_fit + (3 / 2) * T2.M_reg_t2 + 3 / 4 := by
      rw [Rat.mul_add, Rat.mul_one]
      rw [show (5 / 4) * T2.boxReg.M_fit + 1 / 4 +
            (T2.M_reg_t2 + ((1 / 2) * T2.M_reg_t2 + 1 / 2)) =
          (5 / 4) * T2.boxReg.M_fit + (1 * T2.M_reg_t2 + (1 / 2) * T2.M_reg_t2) +
            ((1 / 4 : Rat) + 1 / 2) by rw [Rat.one_mul]; ac_rfl]
      rw [← Rat.add_mul, r_nat_add_frac 1 1 2 3, r_frac_add_frac 1 4 1 2 3 4]
    rw [hrew1] at h1
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_one]
    exact r_tr h1 (r_add_le (r_add_le (r_c_mul_le T2.boxReg.M_fit_nonneg (r_frac_le_nat 5 4 2))
      (r_c_mul_le hMreg0 (r_frac_le_nat 3 2 2))) (r_frac_le_nat 3 4 2))
  have hsum950 : (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 462 := one_le_p2 (by decide)
    have h363 : T2.M_reg_t2 ≤ pow2Z 462 := r_tr hMreg363 (pow2Z_le_of_le (by decide))
    have h465 : 8 * pow2Z 462 = pow2Z 465 := p2_scale 3 rfl (by decide)
    have h3 : T2.boxReg.M_fit + T2.M_reg_t2 + 1 ≤ 3 * pow2Z 462 := by
      refine r_tr (r_add_le (r_add_le hMfit462 h363) h1) ?_
      rw [show pow2Z 462 + pow2Z 462 + pow2Z 462 = (1 + 1 + 1) * pow2Z 462 by
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], rn_add 1 1 2, rn_add 2 1 3]
      exact Rat.le_refl
    have h6 : 2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1) ≤ pow2Z 465 := by
      rw [← h465]
      have hm := r_mul_l (rn_le 0 2) h3
      rw [← Rat.mul_assoc, rn_mul 2 3 6] at hm
      exact r_tr hm (r_c_mul_le (Rat.le_of_lt (pow2Z_pos 462)) (rn_le 6 8))
    exact r_tr hsumUb (r_tr h6 (pow2Z_le_of_le (by decide)))
  refine ⟨hsum950, fun pHi hpGe hpLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hpLe
  refine ⟨sβ, hsβNB, r_tr (r_add_le hFitLo hsβLe) hpGe, fun s' hs'NB => ?_⟩
  have hRegS' := hRegUb s' hs'NB
  have h4s := r_mul_l four_u64_nn hsumUb
  have hdist4 : 4 * u64 * (2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1)) =
      8 * u64 * T2.boxReg.M_fit + 8 * u64 * (T2.M_reg_t2 + 1) := by
    rw [show 4 * u64 * (2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1)) =
      (4 * 2) * u64 * (T2.boxReg.M_fit + (T2.M_reg_t2 + 1)) by ac_rfl,
      rn_mul 4 2 8, Rat.mul_add]
  rw [hdist4] at h4s
  unfold Tier2DualGapRegime.E_primal_t2 BwenBoxRegime.E_primal_hi UnifiedProb.unifiedObj
  have hnpNN : 0 ≤ (P.n : Rat) + (P.p : Rat) + 1 := r_add_nn (r_add_nn hnNN hpNN) (rn_le 0 1)
  have hnppNN : 0 ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 :=
    r_add_nn (r_add_nn (r_add_nn (Rat.mul_nonneg hnNN hpNN) hnNN) hpNN) (rn_le 0 1)
  have hFitTerm : (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 * T2.boxReg.M_fit ≤
      512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * (T2.boxReg.M_fit + T2.boxReg.M_reg) := by
    have h1le : (1 : Rat) ≤ (P.n : Rat) + (P.p : Rat) + 1 := r_le_add_l (r_add_nn hnNN hpNN)
    have hA1 : 128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8 ≤
        512 * ((P.n : Rat) + (P.p : Rat) + 1) := by
      have h8 : (8 : Rat) ≤ 8 * ((P.n : Rat) + (P.p : Rat) + 1) := by
        have h := r_mul_l (rn_le 0 8) h1le; rwa [Rat.mul_one] at h
      exact r_tr (r_al h8) (r_c_mul_add hnpNN (by rw [rn_add 128 8 136]; exact rn_le 136 512))
    have hA := r_mul_r hA1 u64_nn
    have hB : T2.boxReg.M_fit ≤ T2.boxReg.M_fit + T2.boxReg.M_reg :=
      r_le_add_r T2.boxReg.M_reg_nonneg
    exact rat_mul_le_mul_nn
      (Rat.mul_nonneg (r_add_nn (Rat.mul_nonneg (rn_le 0 128) hnpNN) (rn_le 0 8)) u64_nn)
      T2.boxReg.M_fit_nonneg hA hB
  have hRegTerm : (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8) *
      u64 * (T2.M_reg_t2 + 1) ≤
      256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have hsq : 0 ≤ (P.p : Rat) * (P.p : Rat) := Rat.mul_nonneg hpNN hpNN
    have hpoly : 48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8 ≤
        256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) := by
      have hL : 48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8 =
          128 * ((P.p : Rat) * (P.p : Rat)) + 176 * (P.p : Rat) + 8 := by
        rw [Rat.mul_add, Rat.mul_one, Rat.mul_assoc 128]
        rw [show 48 * (P.p : Rat) + (128 * ((P.p : Rat) * (P.p : Rat)) + 128 * (P.p : Rat)) + 8 =
          128 * ((P.p : Rat) * (P.p : Rat)) + (48 * (P.p : Rat) + 128 * (P.p : Rat)) + 8 by ac_rfl]
        rw [← Rat.add_mul, rn_add 48 128 176]
      have hR : 256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) =
          256 * ((P.p : Rat) * (P.p : Rat)) + 512 * (P.p : Rat) + 256 := by
        rw [Rat.mul_add (256 * ((P.p : Rat) + 1)), Rat.mul_one, Rat.mul_add 256, Rat.mul_one,
          Rat.add_mul (256 * (P.p : Rat)) 256, Rat.mul_assoc 256]
        rw [show 256 * ((P.p : Rat) * (P.p : Rat)) + 256 * (P.p : Rat) +
            (256 * (P.p : Rat) + 256) =
          256 * ((P.p : Rat) * (P.p : Rat)) + (256 * (P.p : Rat) + 256 * (P.p : Rat)) + 256 by
            ac_rfl]
        rw [← Rat.add_mul, rn_add 256 256 512]
      rw [hL, hR]
      exact r_add_le (r_add_le (r_c_mul_le hsq (rn_le 128 256)) (r_c_mul_le hpNN (rn_le 176 512)))
        (rn_le 8 256)
    exact r_mul_r (r_mul_r hpoly u64_nn) hMreg1_nn
  have hEta1 : 128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
      (T2.boxReg.M_r + 1) * eta64 + (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64) ≤
      512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (T2.boxReg.M_r + T2.boxReg.M_ρ + 1) * eta64 := by
    have hA : (P.p : Rat) ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 := by
      have hnn := r_add_nn (r_add_nn (Rat.mul_nonneg hnNN hpNN) hnNN) (rn_le 0 1)
      have h := r_le_add_r (a := (P.p : Rat)) hnn
      rwa [show (P.p : Rat) + ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + 1) =
        (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 by ac_rfl] at h
    have hB := r_mul_r hA (Rat.mul_nonneg (Rat.mul_nonneg (rn_le 0 32)
      (r_add_nn T2.R.hMρ (rn_le 0 1))) eta64_nn)
    have hC : 128 * (T2.boxReg.M_r + 1) + 32 * (T2.R.M_ρ + 1) ≤
        512 * (T2.boxReg.M_r + T2.R.M_ρ + 1) := by
      rw [Rat.mul_add, Rat.mul_one, Rat.mul_add, Rat.mul_one, Rat.mul_add, Rat.mul_add, Rat.mul_one]
      rw [show 128 * T2.boxReg.M_r + 128 + (32 * T2.R.M_ρ + 32) =
        128 * T2.boxReg.M_r + 32 * T2.R.M_ρ + (128 + 32) by ac_rfl, rn_add 128 32 160]
      exact r_add_le (r_add_le (r_c_mul_le T2.boxReg.M_r_nonneg (rn_le 128 512))
        (r_c_mul_le T2.R.hMρ (rn_le 32 512))) (rn_le 160 512)
    have hD := r_mul_l hnppNN (r_mul_r hC eta64_nn)
    have hL : ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        ((128 * (T2.boxReg.M_r + 1) + 32 * (T2.R.M_ρ + 1)) * eta64) =
        128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
          (T2.boxReg.M_r + 1) * eta64 +
        ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
          (32 * (T2.R.M_ρ + 1) * eta64) := by
      rw [Rat.add_mul (128 * (T2.boxReg.M_r + 1)) (32 * (T2.R.M_ρ + 1)),
        Rat.mul_add ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1)]
      congr 1 <;> ac_rfl
    have hR : ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (512 * (T2.boxReg.M_r + T2.R.M_ρ + 1) * eta64) =
        512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
          (T2.boxReg.M_r + T2.R.M_ρ + 1) * eta64 := by ac_rfl
    rw [hL, hR] at hD
    exact r_tr (r_al hB) hD
  have hEta2 : (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 4 * eta64 ≤
      256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
    have h1 : 0 ≤ T2.R.M_w + T2.R.M_β + 1 := r_add_nn (r_add_nn T2.R.hMw T2.R.hMβ) (rn_le 0 1)
    have h2 : 4 * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have h4le : (4 : Rat) ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) := by
        have h := r_mul_l (rn_le 0 128) (r_le_add_l (b := 1) (r_add_nn T2.R.hMw T2.R.hMβ))
        rw [Rat.mul_one] at h; exact r_tr (rn_le 4 128) h
      exact r_mul_r h4le eta64_nn
    have h3 : (128 * (P.p : Rat) + 128) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) ≤
        256 * ((P.p : Rat) + 1) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) := by
      have hc : 128 * (P.p : Rat) + 128 ≤ 256 * ((P.p : Rat) + 1) := by
        rw [Rat.mul_add, Rat.mul_one]
        exact r_add_le (r_c_mul_le hpNN (rn_le 128 256)) (rn_le 128 256)
      exact r_mul_r hc (Rat.mul_nonneg h1 eta64_nn)
    have hL : (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        (128 * (P.p : Rat) + 128) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) := by
      rw [Rat.add_mul (128 * (P.p : Rat)) 128]; congr 1 <;> ac_rfl
    have hR : 256 * ((P.p : Rat) + 1) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) =
        256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by ac_rfl
    rw [← hL, hR] at h3
    exact r_tr (r_al h2) h3
  have h128p : (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
      (P.p : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 8 * u64 * (T2.M_reg_t2 + 1) =
      (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8) * u64 * (T2.M_reg_t2 + 1) +
      (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64) +
      (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) := by
    rw [Rat.mul_add (P.p : Rat), Rat.mul_add (P.p : Rat),
      Rat.add_mul (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1)) 8 u64,
      Rat.add_mul (48 * (P.p : Rat)) (128 * (P.p : Rat) * ((P.p : Rat) + 1)) u64,
      Rat.add_mul _ _ (T2.M_reg_t2 + 1), Rat.add_mul _ _ (T2.M_reg_t2 + 1)]
    ac_rfl
  have hFitDist : 128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
      8 * u64 * T2.boxReg.M_fit =
      (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 * T2.boxReg.M_fit := by
    rw [Rat.add_mul, Rat.add_mul]
  have hRegS'' := r_tr hRegS' (r_al heffReg)
  have hBase := r_tr hpLe (r_ar (r_add_le (r_add_le hFitUb hRegS'') h4s))
  have hRe : (1 / 2) * normSq (P.res β) +
      128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
      128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) * (T2.boxReg.M_r + 1) *
        eta64 +
      (finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) +
        (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (P.p : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) +
      (8 * u64 * T2.boxReg.M_fit + 8 * u64 * (T2.M_reg_t2 + 1)) + 4 * eta64 =
      ((1 / 2) * normSq (P.res β) + finSum (fun k : Fin P.effNg => P.blockPen k β (s' k))) +
      ((128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
        8 * u64 * T2.boxReg.M_fit) +
        (128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
          (T2.boxReg.M_r + 1) * eta64 +
          ((P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
            (P.p : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
              128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 8 * u64 * (T2.M_reg_t2 + 1)) +
          4 * eta64)) := by ac_rfl
  rw [hRe, hFitDist, h128p] at hBase
  have hRe2 : (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 * T2.boxReg.M_fit +
      (128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (T2.boxReg.M_r + 1) * eta64 +
      ((48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8) * u64 * (T2.M_reg_t2 + 1) +
        (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64) +
        (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) + 4 * eta64) =
      (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 * T2.boxReg.M_fit +
      (128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (T2.boxReg.M_r + 1) * eta64 + (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64)) +
      (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8) * u64 * (T2.M_reg_t2 + 1) +
      ((P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 4 * eta64) := by ac_rfl
  rw [hRe2] at hBase
  exact r_tr hBase (r_al (r_add_le (r_add_le (r_add_le hFitTerm hEta1) hRegTerm) hEta2))

#assert_std3 t2_final_P_hi_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath
