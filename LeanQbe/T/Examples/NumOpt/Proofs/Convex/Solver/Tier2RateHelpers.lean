/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2PreNormRate
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2RateHelpers`: Shared Tier-2 Drift, Sublevel & Block-Step Kit

Shared zero-duplication pure library (`<= std3`, zero FrameCalc) imported by `Tier2ElitistRate`,
`Tier2SglRate`, and `Tier2BlockRate`:
1. `tier2DriftBound R j`: closed-form residual drift bound across a full Tier-2 block sweep.
2. `tier2_pow2_bounds`: uniform no-overflow bounds (`< pow2Z 900 < ivMaxFinP`) for all intermediate
   quantities of `Tier2BlockRegime P`.
3. `tier2_res_abs_le`, `tier2_refresh_residual_drift`, `tier2_dot_precond_corr`,
   `tier2_axpy_drift_step`: exact IEEE-754 residual & dot-product discharge lemmas under
   `Tier2BlockRegime P`.
4. `ProxInputsOptGood` & `vsolvScalarProxStep_opt_err`: extended `Option Rat` scalar prox accuracy
   lemma covering finite, half-infinite, and unconstrained boxes.
5. `Tier2Headroom`, `normBounds_update_nonSgl`, and the unified **`Tier2GroupStepOk`** contract
   satisfied by BOTH `bwen_vsolv_update_group_elitist` AND `bwen_vsolv_update_group_sgl`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open Float.Model

/-! ## 1. Pure `pow2Z` & `Rat.abs` Helpers -/

public theorem rat_abs_of_nn {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rw [rat_abs_eq]; simp [h]

public theorem rat_mul_le_mul_nn {a b c d : Rat}
    (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcd ha0)
    (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans hc0 hcd))

public theorem finSum_abs_le_z {n : Nat} (f : Fin n → Rat) :
    (finSum f).abs ≤ finSum (fun i => (f i).abs) := by
  have h1 : finSum f ≤ finSum (fun i => (f i).abs) :=
    finSum_le fun i => by rw [rat_abs_eq]; split <;> grind
  have h2 : -(finSum f) ≤ finSum (fun i => (f i).abs) := by
    have hneg : -(finSum f) = finSum (fun i => -(f i)) := by
      have h0 := finSum_add (fun i => f i) (fun i => -(f i))
      have hz : finSum (fun i => f i + -(f i)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by grind), finSum_zero]
      grind
    rw [hneg]
    exact finSum_le fun i => by rw [rat_abs_eq]; split <;> grind
  rw [rat_abs_le_iff]; exact ⟨by grind, h1⟩

public theorem pow2Z_nat_eq (k : Nat) : pow2Z (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [pow2Z_ofNat, pow2Nat_eq_natCast]

public theorem pow2Z_neg_nat_eq (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) := by
  have hlt : ¬((0 : Int) ≤ -(k : Int)) := by omega
  unfold pow2Z
  simp only [hlt, ↓reduceIte, Int.neg_neg, Int.toNat_natCast, pow2Nat_eq_natCast]

public theorem pow2Z_lt_of_lt_z {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have hle : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (by omega)
  rw [pow2Z_add_one] at hle
  have hp := pow2Z_pos a; grind

public theorem pow2Z_mul_le_z {x y : Rat} {a b c : Int}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (habc : a + b ≤ c) :
    x * y ≤ pow2Z c := by
  have h1 := rat_mul_le_mul_nn hx0 hy0 hx hy
  rw [← pow2Z_add] at h1
  exact Rat.le_trans h1 (pow2Z_le_of_le habc)

public theorem pow2Z_sum_le_z {x y : Rat} {a b k c : Int}
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hak : a ≤ k) (hbk : b ≤ k) (hkc : k + 1 ≤ c) :
    x + y ≤ pow2Z c := by
  have hx' := Rat.le_trans hx (pow2Z_le_of_le hak)
  have hy' := Rat.le_trans hy (pow2Z_le_of_le hbk)
  have h2 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one]; grind
  have h3 := pow2Z_le_of_le hkc
  grind

public theorem pow2Z_two_mul_le_z {x : Rat} {a c : Int} (hx : x ≤ pow2Z a) (hac : a + 1 ≤ c) :
    2 * x ≤ pow2Z c := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx (by decide : (0 : Rat) ≤ 2)
  rw [← pow2Z_add_one] at h1
  exact Rat.le_trans h1 (pow2Z_le_of_le hac)

public theorem dim_le_pow2Z20_z {m : Nat} (h : m ≤ bwenMaxDim) : (m : Rat) ≤ pow2Z 20 := by
  unfold bwenMaxDim at h
  have h20 : pow2Z 20 = ((1048576 : Nat) : Rat) := pow2Z_nat_eq 20
  rw [h20]; exact Rat.natCast_le_natCast.mpr h

public theorem pow2Z_le_lt_maxFinP_z {x : Rat} {a : Int} (hx : x ≤ pow2Z a) (ha : a ≤ 900) :
    x < f64ValRat ivMaxFinP := by
  have h1 := Rat.le_trans hx (pow2Z_le_of_le ha)
  have h2 := pow2Z_900_lt_maxFinP; grind

public theorem u64_le_half_z : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)

public theorem u64_le_pow2Z_z : u64 ≤ pow2Z (-53) := by
  unfold u64; exact Rat.le_refl

public theorem eta64_le_pow2Z_z : eta64 ≤ pow2Z (-1075) := by
  unfold eta64; exact Rat.le_refl

private theorem f64Abs_parts (w : BitVec 64) :
    let aw := w &&& 0x7FFFFFFFFFFFFFFF#64
    f64Sign aw = false ∧ f64Exp aw = f64Exp w ∧ f64Mant aw = f64Mant w := by
  intro aw
  have hs : f64Sign aw = false := by unfold aw f64Sign; simp
  have htoNat : aw.toNat = w.toNat % 2 ^ 63 := f64AbsBits_toNat w
  have hd1 := f64_toNat_decomp aw
  have hd2 := f64_toNat_decomp w
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hd1
  have hm1 := f64Mant_lt aw; have hm2 := f64Mant_lt w
  have he1 : f64Exp aw < 2048 := by
    unfold f64Exp; have : ((aw >>> 52) &&& 0x7FF#64).toNat ≤ (0x7FF#64 : BitVec 64).toNat :=
      Nat.and_le_right
    have h2047 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl; omega
  have he2 : f64Exp w < 2048 := by
    unfold f64Exp; have : ((w >>> 52) &&& 0x7FF#64).toNat ≤ (0x7FF#64 : BitVec 64).toNat :=
      Nat.and_le_right
    have h2047 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl; omega
  have hpow : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
  have hmod : aw.toNat = f64Exp w * 2 ^ 52 + f64Mant w := by
    rw [htoNat, hd2]
    cases f64Sign w <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.add_assoc, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hs, ?_, ?_⟩ <;> omega

public theorem f64IsFinite_abs_word {w : BitVec 64} (hf : f64IsFinite w = true) :
    f64IsFinite (w &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
  rw [f64IsFinite_iff_exp_lt] at hf ⊢
  rw [(f64Abs_parts w).2.1]; exact hf

public theorem f64ValRat_abs_word (w : BitVec 64) :
    f64ValRat (w &&& 0x7FFFFFFFFFFFFFFF#64) = (f64ValRat w).abs := by
  have ⟨hs, he, hm⟩ := f64Abs_parts w
  have hmag : f64MagRat (w &&& 0x7FFFFFFFFFFFFFFF#64) = f64MagRat w := by
    unfold f64MagRat; rw [he, hm]
  unfold f64ValRat; rw [hs, hmag]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hnn := f64MagRat_nonneg w
  cases f64Sign w
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (rat_abs_of_nn hnn).symm
  · simp only [↓reduceIte]; rw [rat_abs_neg, rat_abs_of_nn hnn]

public theorem not_iv_is_nan_of_fin {x : BitVec 64} (hf : f64IsFinite x = true) :
    ¬((9218868437227405312 : Nat) < x.toNat % 2 ^ 63) := by
  intro hlt
  have hand : (x &&& 9223372036854775807#64).toNat = x.toNat % 2 ^ 63 := by
    have : (9223372036854775807#64 : BitVec 64).toNat = 2 ^ 63 - 1 := rfl
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  have hbv : ivExpMask < (x &&& ivAbsMask) := BitVec.lt_def.mpr (hand.symm ▸ hlt)
  have hnan : isFloatNaN .d x = true := (f64IsNaN_iff x).mpr hbv
  have hfn := isFloatNaN_of_f64IsFinite_true hf
  rw [hnan] at hfn; nomatch hfn

public theorem not_iv_is_nan_of_lo {loW : BitVec 64} {loOpt : Option Rat}
    (h : decodeLoBound loW = some loOpt) :
    ¬((9218868437227405312 : Nat) < loW.toNat % 2 ^ 63) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite loW = true
  · exact not_iv_is_nan_of_fin hf
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · have heq : loW = 0xFFF0000000000000#64 := beq_iff_eq.mp ‹_›
      rw [heq]; decide
    · cases h

public theorem not_iv_is_nan_of_hi {hiW : BitVec 64} {hiOpt : Option Rat}
    (h : decodeHiBound hiW = some hiOpt) :
    ¬((9218868437227405312 : Nat) < hiW.toNat % 2 ^ 63) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite hiW = true
  · exact not_iv_is_nan_of_fin hf
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · have heq : hiW = 0x7FF0000000000000#64 := beq_iff_eq.mp ‹_›
      rw [heq]; decide
    · cases h

/-! ## 2. Closed-Form Residual Drift Bound (`tier2DriftBound`) & No-Overflow Envelope -/

/-- Closed-form IEEE-754 residual drift bound after `j` coordinate axpy updates in a Tier-2
cycle. -/
@[expose] public def tier2DriftBound {P : UnifiedProb} (R : Tier2BlockRegime P) (j : Nat) : Rat :=
  ratPow (1 + u64) j * (R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64))

public theorem tier2DriftBound_zero {P : UnifiedProb} (R : Tier2BlockRegime P) :
    tier2DriftBound R 0 = R.δ_r0 := by
  unfold tier2DriftBound; rw [ratPow_zero]
  change 1 * (R.δ_r0 + (0 : Rat) * _) = R.δ_r0; grind

public theorem tier2DriftBound_nonneg {P : UnifiedProb} (R : Tier2BlockRegime P) (j : Nat) :
    0 ≤ tier2DriftBound R j := by
  unfold tier2DriftBound
  have hAr : 0 ≤ 4 * u64 * R.M_r + eta64 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg
    have := eta64_pos; grind
  exact Rat.mul_nonneg (ratPow_nonneg (by have := u64_pos; grind) j)
    (by have := R.δ_r0_nonneg; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hAr; grind)

public theorem tier2DriftBound_mono {P : UnifiedProb} (R : Tier2BlockRegime P)
    {j k : Nat} (hjk : j ≤ k) :
    tier2DriftBound R j ≤ tier2DriftBound R k := by
  unfold tier2DriftBound
  have hAr : 0 ≤ 4 * u64 * R.M_r + eta64 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg
    have := eta64_pos; grind
  have hpow := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hjk
  have hlin : R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64) ≤
      R.δ_r0 + (k : Rat) * (4 * u64 * R.M_r + eta64) := by
    have hm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hjk) hAr; grind
  have hnn1 : 0 ≤ ratPow (1 + u64) j := ratPow_nonneg (by have := u64_pos; grind) j
  have hnn2 : 0 ≤ R.δ_r0 + (j : Rat) * (4 * u64 * R.M_r + eta64) := by
    have := R.δ_r0_nonneg; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hAr; grind
  exact rat_mul_le_mul_nn hnn1 hnn2 hpow hlin

public theorem tier2DriftBound_le_δ_rMax {P : UnifiedProb} (R : Tier2BlockRegime P)
    {j : Nat} (hj : j ≤ P.p) :
    tier2DriftBound R j ≤ R.δ_rMax := by
  refine Rat.le_trans (tier2DriftBound_mono R hj) ?_
  unfold tier2DriftBound Tier2BlockRegime.δ_r0 Tier2BlockRegime.δ_rMax
  have hp21 : P.p ≤ 2 ^ 21 := by have := P.hp.2; unfold bwenMaxDim at this; omega
  have hpow := ratPow_one_add_u64_le_two hp21
  have hinner : 0 ≤ (2 * (P.p : Rat) * u64 * R.M_r + 2 * (P.p : Rat) * eta64) +
      (P.p : Rat) * (4 * u64 * R.M_r + eta64) := by
    have h1 := R.δ_r0_nonneg; unfold Tier2BlockRegime.δ_r0 at h1
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_r_nonneg; have := eta64_pos; grind :
        0 ≤ 4 * u64 * R.M_r + eta64)
    grind
  have hm := Rat.mul_le_mul_of_nonneg_right hpow hinner; grind

/-- Uniform a priori no-overflow bounds for ALL quantities in `Tier2BlockRegime P`. -/
public theorem tier2_pow2_bounds {P : UnifiedProb} (R : Tier2BlockRegime P) :
    R.M_r ≤ pow2Z 221 ∧
    R.δ_rMax ≤ pow2Z 193 ∧
    R.M_rHat ≤ pow2Z 222 ∧
    R.c_max ≤ pow2Z 222 ∧
    R.M_g ≤ pow2Z 344 ∧
    R.M_z ≤ pow2Z 402 ∧
    R.δ_col ≤ pow2Z 190 ∧
    R.δ_dot ≤ pow2Z 312 ∧
    R.δ_drift ≤ pow2Z 314 ∧
    R.δ_diag ≤ pow2Z 293 ∧
    R.δ_c ≤ pow2Z 317 ∧
    R.δ_sg ≤ pow2Z 92 ∧
    R.δ_lam_elit ≤ pow2Z 195 ∧
    R.δ_a_elit ≤ pow2Z 192 ∧
    R.δ_z ≤ pow2Z 352 ∧
    R.T0_sgl ≤ pow2Z 474 ∧
    2 * R.M_r + 2 * (P.p : Rat) * eta64 < pow2Z 900 ∧
    2 * (P.n : Rat) * R.M_X * R.M_rHat + 2 * (P.n : Rat) * eta64 < pow2Z 900 := by
  have hnM := P.hn.2; have hpM := P.hp.2
  have ⟨hMXb, hMyb, hMβb, hMlamb, hMρb, hMwb, hρMinb, hwMinb, hLmaxb, _⟩ := R.hNoOverflow
  have hn20 := dim_le_pow2Z20_z hnM
  have hp20 := dim_le_pow2Z20_z hpM
  have h1u : 1 + u64 ≤ pow2Z 1 := by
    have h2 : pow2Z 1 = (2 : Rat) := pow2Z_nat_eq 1
    have := u64_le_half_z; rw [h2]; grind
  have hMX2 : ratSq R.M_X ≤ pow2Z 200 :=
    pow2Z_mul_le_z R.hMX R.hMX hMXb hMXb (c := 200) (by omega)
  have hnMX2 : (P.n : Rat) * ratSq R.M_X ≤ pow2Z 220 :=
    pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X) hn20 hMX2 (by omega)
  have hMr : R.M_r ≤ pow2Z 221 := by
    unfold Tier2BlockRegime.M_r
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) R.hMX hp20 hMXb (c := 120) (by omega)
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMX) R.hMβ
      h1 hMβb (c := 220) (by omega)
    exact pow2Z_sum_le_z hMyb h2 (k := 220) (c := 221) (by omega) (by omega) (by omega)
  have hδrMax : R.δ_rMax ≤ pow2Z 193 := by
    unfold Tier2BlockRegime.δ_rMax
    have h12 : (12 : Rat) ≤ pow2Z 4 := by
      have h4 : pow2Z 4 = (16 : Rat) := pow2Z_nat_eq 4
      rw [h4]; decide
    have h6 : (6 : Rat) ≤ pow2Z 3 := by
      have h3 : pow2Z 3 = (8 : Rat) := pow2Z_nat_eq 3
      rw [h3]; decide
    have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 12) (Rat.natCast_nonneg (a := P.p))
      h12 hp20 (c := 24) (by omega)
    have hb := pow2Z_mul_le_z (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.p)))
      (Rat.le_of_lt u64_pos) ha u64_le_pow2Z_z (c := -29) (by omega)
    have hc := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) R.M_r_nonneg hb hMr
      (c := 192) (by omega)
    have hd1 := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 6) (Rat.natCast_nonneg (a := P.p))
      h6 hp20 (c := 23) (by omega)
    have hd2 := pow2Z_mul_le_z (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.p)))
      (Rat.le_of_lt eta64_pos) hd1 eta64_le_pow2Z_z (c := -1052) (by omega)
    exact pow2Z_sum_le_z hc hd2 (k := 192) (c := 193) (by omega) (by omega) (by omega)
  have hMrHat : R.M_rHat ≤ pow2Z 222 :=
    pow2Z_sum_le_z hMr hδrMax (k := 221) (c := 222) (by omega) (by omega) (by omega)
  have hcmax : R.c_max ≤ pow2Z 222 := by
    unfold Tier2BlockRegime.c_max
    have h1 := pow2Z_sum_le_z hnMX2 hMρb (k := 220) (c := 221) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le_z h1 hMwb (k := 221) (c := 222) (by omega) (by omega) (by omega)
  have hnMX : (P.n : Rat) * R.M_X ≤ pow2Z 120 :=
    pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) R.hMX hn20 hMXb (by omega)
  have hMg : R.M_g ≤ pow2Z 344 := by
    unfold Tier2BlockRegime.M_g
    have h1 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X))
      R.hMβ hnMX2 hMβb (c := 320) (by omega)
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX)
      R.M_r_nonneg hnMX hMr (c := 341) (by omega)
    exact pow2Z_sum_le_z h1 h2 (k := 341) (c := 344) (by omega) (by omega) (by omega)
  have hMz : R.M_z ≤ pow2Z 402 := by
    unfold Tier2BlockRegime.M_z
    have h1 := pow2Z_mul_le_z (Rat.le_of_lt R.hLmaxPos) R.hMβ hLmaxb hMβb (c := 400) (by omega)
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX)
      R.M_r_nonneg hnMX hMr (c := 341) (by omega)
    exact pow2Z_sum_le_z h1 h2 (k := 400) (c := 402) (by omega) (by omega) (by omega)
  have h2nu : 2 * (P.n : Rat) * u64 ≤ pow2Z (-32) := by
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt u64_pos)
      hn20 u64_le_pow2Z_z (c := -33) (by omega)
    have h2 := pow2Z_two_mul_le_z h1 (c := -32) (by omega); grind
  have h2ne : 2 * (P.n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
      hn20 eta64_le_pow2Z_z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le_z h1 (c := -1054) (by omega); grind
  have h2pe : 2 * (P.p : Rat) * eta64 ≤ pow2Z (-1054) := by
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      hp20 eta64_le_pow2Z_z (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le_z h1 (c := -1054) (by omega); grind
  have h2nuNN : 0 ≤ 2 * (P.n : Rat) * u64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.n)))
      (Rat.le_of_lt u64_pos)
  have hδcol : R.δ_col ≤ pow2Z 190 := by
    unfold Tier2BlockRegime.δ_col
    have ha : 2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X =
        (2 * (P.n : Rat) * u64) * ((P.n : Rat) * ratSq R.M_X) := by grind
    rw [ha]
    have h1 := pow2Z_mul_le_z h2nuNN
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X)) h2nu hnMX2
      (c := 188) (by omega)
    exact pow2Z_sum_le_z h1 h2ne (k := 188) (c := 190) (by omega) (by omega) (by omega)
  have hδdot : R.δ_dot ≤ pow2Z 312 := by
    unfold Tier2BlockRegime.δ_dot
    have ha : 2 * (P.n : Rat) * (P.n : Rat) * u64 * R.M_X * R.M_rHat =
        (2 * (P.n : Rat) * u64) * (((P.n : Rat) * R.M_X) * R.M_rHat) := by grind
    rw [ha]
    have hprod := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX)
      R.M_rHat_nonneg hnMX hMrHat (c := 342) (by omega)
    have h1 := pow2Z_mul_le_z h2nuNN
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.M_rHat_nonneg)
      h2nu hprod (c := 310) (by omega)
    exact pow2Z_sum_le_z h1 h2ne (k := 310) (c := 312) (by omega) (by omega) (by omega)
  have hδdrift : R.δ_drift ≤ pow2Z 314 := by
    unfold Tier2BlockRegime.δ_drift
    exact pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.δ_rMax_nonneg
      hnMX hδrMax (c := 314) (by omega)
  have hδdiag : R.δ_diag ≤ pow2Z 293 := by
    unfold Tier2BlockRegime.δ_diag
    have h1a := pow2Z_mul_le_z (by have := u64_pos; grind : 0 ≤ 1 + u64) R.δ_col_nonneg
      h1u hδcol (c := 191) (by omega)
    have h1 := pow2Z_mul_le_z (Rat.mul_nonneg (by have := u64_pos; grind) R.δ_col_nonneg) R.hMβ
      h1a hMβb (c := 291) (by omega)
    have h2a := pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X))
      u64_le_pow2Z_z hnMX2 (c := 167) (by omega)
    have h2 : u64 * (P.n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 267 := by
      have heq : u64 * (P.n : Rat) * ratSq R.M_X * R.M_β =
          (u64 * ((P.n : Rat) * ratSq R.M_X)) * R.M_β := by grind
      rw [heq]
      exact pow2Z_mul_le_z (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X)))
        R.hMβ h2a hMβb (c := 267) (by omega)
    have h12 := pow2Z_sum_le_z h1 h2 (k := 291) (c := 292) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le_z h12 eta64_le_pow2Z_z (k := 292) (c := 293) (by omega) (by omega) (by omega)
  have hδc : R.δ_c ≤ pow2Z 317 := by
    unfold Tier2BlockRegime.δ_c
    have ha := pow2Z_sum_le_z hδdot hδdrift (k := 314) (c := 315) (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le_z ha hδdiag (k := 315) (c := 316) (by omega) (by omega) (by omega)
    have hc := pow2Z_mul_le_z (by have := u64_pos; grind : 0 ≤ 1 + u64)
      (by have := R.δ_dot_nonneg; have := R.δ_drift_nonneg; have := R.δ_diag_nonneg; grind)
      h1u hb (c := 317) (by omega)
    have hd := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.M_g_nonneg u64_le_pow2Z_z hMg
      (c := 291) (by omega)
    -- tight sum: `(1 + u64) * (2^312 + 2^314 + 2^293) + 2^291 ≤ 2^317`
    have ha' := pow2Z_sum_le_z hδdot hδdiag (k := 312) (c := 313) (by omega) (by omega) (by omega)
    have hb' : R.δ_dot + R.δ_drift + R.δ_diag ≤ pow2Z 315 := by
      have := pow2Z_sum_le_z ha' hδdrift (k := 314) (c := 315) (by omega) (by omega) (by omega)
      grind
    have hc' := pow2Z_mul_le_z (by have := u64_pos; grind : 0 ≤ 1 + u64)
      (by have := R.δ_dot_nonneg; have := R.δ_drift_nonneg; have := R.δ_diag_nonneg; grind)
      h1u hb' (c := 316) (by omega)
    exact pow2Z_sum_le_z hc' hd (k := 316) (c := 317) (by omega) (by omega) (by omega)
  have hδsg : R.δ_sg ≤ pow2Z 92 := by
    unfold Tier2BlockRegime.δ_sg
    have h16 : (16 : Rat) = pow2Z 4 := (pow2Z_nat_eq 4).symm
    have h8 : (8 : Rat) = pow2Z 3 := (pow2Z_nat_eq 3).symm
    have hp2 : (P.p : Rat) * (P.p : Rat) ≤ pow2Z 40 :=
      pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p)) hp20 hp20
        (by omega)
    have h1 : 16 * (P.p : Rat) * (P.p : Rat) * u64 * R.M_β ≤ pow2Z 91 := by
      have heq : 16 * (P.p : Rat) * (P.p : Rat) * u64 * R.M_β =
          (16 * ((P.p : Rat) * (P.p : Rat))) * (u64 * R.M_β) := by grind
      rw [heq]
      have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 16)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p)))
        (by rw [h16]; exact Rat.le_refl) hp2 (c := 44) (by omega)
      have hb := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.hMβ u64_le_pow2Z_z hMβb
        (c := 47) (by omega)
      have h16pNN : 0 ≤ 16 * ((P.p : Rat) * (P.p : Rat)) :=
        Rat.mul_nonneg (by decide)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p)))
      exact pow2Z_mul_le_z h16pNN (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMβ) ha hb
        (c := 91) (by omega)
    have h2 : 8 * (P.p : Rat) * eta64 ≤ pow2Z (-1052) := by
      have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 8) (Rat.natCast_nonneg (a := P.p))
        (by rw [h8]; exact Rat.le_refl) hp20 (c := 23) (by omega)
      exact pow2Z_mul_le_z (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt eta64_pos) ha eta64_le_pow2Z_z (c := -1052) (by omega)
    exact pow2Z_sum_le_z h1 h2 (k := 91) (c := 92) (by omega) (by omega) (by omega)
  have hδlam : R.δ_lam_elit ≤ pow2Z 195 := by
    unfold Tier2BlockRegime.δ_lam_elit
    have hpMb := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) R.hMβ hp20 hMβb
      (c := 120) (by omega)
    have hpMbSg := pow2Z_sum_le_z hpMb hδsg (k := 120) (c := 121) (by omega) (by omega) (by omega)
    have ha1 := pow2Z_mul_le_z R.hMw R.δ_sg_nonneg hMwb hδsg (c := 192) (by omega)
    have ha2a := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.hMw u64_le_pow2Z_z hMwb
      (c := 47) (by omega)
    have hpMbSgNN : 0 ≤ (P.p : Rat) * R.M_β + R.δ_sg := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
      have := R.δ_sg_nonneg; grind
    have ha2 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMw)
      hpMbSgNN ha2a hpMbSg (c := 168) (by omega)
    have ha2e := pow2Z_sum_le_z ha2 eta64_le_pow2Z_z (k := 168) (c := 169)
      (by omega) (by omega) (by omega)
    have ha' :
        R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 ≤ pow2Z 193 := by
      have := pow2Z_sum_le_z ha1 ha2e (k := 192) (c := 193) (by omega) (by omega) (by omega)
      grind
    have haNN : 0 ≤ R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
      have h1 := Rat.mul_nonneg R.hMw R.δ_sg_nonneg
      have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMw) hpMbSgNN
      have h3 := eta64_pos; grind
    have hterm1' := pow2Z_mul_le_z (by have := u64_pos; grind : 0 ≤ 1 + u64)
      haNN h1u ha' (c := 194) (by omega)
    have hb1 : R.M_w * (P.p : Rat) * R.M_β ≤ pow2Z 220 := by
      have heq : R.M_w * (P.p : Rat) * R.M_β = R.M_w * ((P.p : Rat) * R.M_β) := by grind
      rw [heq]; exact pow2Z_mul_le_z R.hMw (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ)
        hMwb hpMb (c := 220) (by omega)
    have hb2 := pow2Z_sum_le_z hMlamb hb1 (k := 220) (c := 221) (by omega) (by omega) (by omega)
    have hterm2 := pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
      (by have := R.hMlam
          have := Rat.mul_nonneg (Rat.mul_nonneg R.hMw (Rat.natCast_nonneg (a := P.p))) R.hMβ
          grind)
      u64_le_pow2Z_z hb2 (c := 168) (by omega)
    exact pow2Z_sum_le_z hterm1' hterm2 (k := 194) (c := 195) (by omega) (by omega) (by omega)
  have hδa : R.δ_a_elit ≤ pow2Z 192 := by
    unfold Tier2BlockRegime.δ_a_elit
    have h2 := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.c_max_nonneg u64_le_pow2Z_z hcmax
      (c := 169) (by omega)
    have h1u_col := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.δ_col_nonneg u64_le_pow2Z_z hδcol
      (c := 137) (by omega)
    have hinner1 : (1 + u64) * R.δ_col + u64 * R.c_max ≤ pow2Z 191 := by
      have ha := pow2Z_sum_le_z h1u_col h2 (k := 169) (c := 170) (by omega) (by omega) (by omega)
      have hb := pow2Z_sum_le_z hδcol ha (k := 190) (c := 191) (by omega) (by omega) (by omega)
      grind
    have hterm1 : (1 + u64) * ((1 + u64) * R.δ_col + u64 * R.c_max) ≤
        pow2Z 191 + pow2Z 138 := by
      have ha := pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) R.δ_col_nonneg
            have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.c_max_nonneg; grind)
        u64_le_pow2Z_z hinner1 (c := 138) (by omega)
      grind
    have hc_col := pow2Z_sum_le_z hcmax hδcol (k := 222) (c := 223) (by omega) (by omega) (by omega)
    have hterm2 := pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
      (by have := R.c_max_nonneg; have := R.δ_col_nonneg; grind) u64_le_pow2Z_z hc_col
      (c := 170) (by omega)
    have htail := pow2Z_sum_le_z (Rat.le_refl : pow2Z 138 ≤ pow2Z 138) hterm2 (k := 170) (c := 171)
      (by omega) (by omega) (by omega)
    have hsum := pow2Z_sum_le_z (Rat.le_refl : pow2Z 191 ≤ pow2Z 191) htail (k := 191) (c := 192)
      (by omega) (by omega) (by omega)
    grind
  have hδz : R.δ_z ≤ pow2Z 352 := by
    unfold Tier2BlockRegime.δ_z
    have ha := pow2Z_sum_le_z hδdot hδdrift (k := 314) (c := 315) (by omega) (by omega) (by omega)
    have hLM := pow2Z_mul_le_z (Rat.le_of_lt R.hLmaxPos) R.hMβ hLmaxb hMβb (c := 400) (by omega)
    have huLM : u64 * R.L_max * R.M_β ≤ pow2Z 347 := by
      have heq : u64 * R.L_max * R.M_β = u64 * (R.L_max * R.M_β) := by grind
      rw [heq]; exact pow2Z_mul_le_z (Rat.le_of_lt u64_pos)
        (Rat.mul_nonneg (Rat.le_of_lt R.hLmaxPos) R.hMβ) u64_le_pow2Z_z hLM (c := 347) (by omega)
    have hb := pow2Z_sum_le_z huLM eta64_le_pow2Z_z (k := 347) (c := 348)
      (by omega) (by omega) (by omega)
    have hab : R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64 ≤ pow2Z 349 := by
      have := pow2Z_sum_le_z ha hb (k := 348) (c := 349) (by omega) (by omega) (by omega); grind
    have hterm1 := pow2Z_mul_le_z (by have := u64_pos; grind : 0 ≤ 1 + u64)
      (by have := R.δ_dot_nonneg; have := R.δ_drift_nonneg
          have := Rat.mul_nonneg
            (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt R.hLmaxPos)) R.hMβ
          have := eta64_pos; grind)
      h1u hab (c := 350) (by omega)
    have hterm2 := pow2Z_mul_le_z (Rat.le_of_lt u64_pos) R.M_z_nonneg u64_le_pow2Z_z hMz
      (c := 349) (by omega)
    exact pow2Z_sum_le_z hterm1 hterm2 (k := 350) (c := 352) (by omega) (by omega) (by omega)
  have hT0 : R.T0_sgl ≤ pow2Z 474 := by
    unfold Tier2BlockRegime.T0_sgl
    have hMzρ : R.M_z / R.ρMin ≤ pow2Z 452 := by
      rw [rat_div_le_iff R.hρMinPos]
      have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt (pow2Z_pos 452))
      rw [← pow2Z_add] at h1; exact Rat.le_trans hMz h1
    have ha := pow2Z_sum_le_z hMzρ hMβb (k := 452) (c := 453) (by omega) (by omega) (by omega)
    have hb := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p))
      (by have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
      hp20 ha (c := 473) (by omega)
    exact pow2Z_sum_le_z hb (by rw [← pow2Z_zero]; exact Rat.le_refl) (k := 473) (c := 474)
      (by omega) (by omega) (by omega)
  have hRef : 2 * R.M_r + 2 * (P.p : Rat) * eta64 < pow2Z 900 := by
    have h1 := pow2Z_sum_le_z (pow2Z_two_mul_le_z hMr (c := 222) (by omega)) h2pe
      (k := 222) (c := 223) (by omega) (by omega) (by omega)
    have h2 := pow2Z_lt_of_lt_z (show (223 : Int) < 900 by omega); grind
  have hCorr : 2 * (P.n : Rat) * R.M_X * R.M_rHat + 2 * (P.n : Rat) * eta64 < pow2Z 900 := by
    have h1 := pow2Z_mul_le_z (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX)
      R.M_rHat_nonneg hnMX hMrHat (c := 342) (by omega)
    have h2 : 2 * (P.n : Rat) * R.M_X * R.M_rHat ≤ pow2Z 343 := by
      have := pow2Z_two_mul_le_z h1 (c := 343) (by omega); grind
    have h3 := pow2Z_sum_le_z h2 h2ne (k := 343) (c := 344) (by omega) (by omega) (by omega)
    have h4 := pow2Z_lt_of_lt_z (show (344 : Int) < 900 by omega); grind
  exact ⟨hMr, hδrMax, hMrHat, hcmax, hMg, hMz, hδcol, hδdot, hδdrift, hδdiag, hδc,
    hδsg, hδlam, hδa, hδz, hT0, hRef, hCorr⟩

/-! ## 3. Shared Residual, Refresh, Dot & Axpy Drift Lemmas -/

public theorem tier2_res_abs_le {P : UnifiedProb} (R : Tier2BlockRegime P)
    {β : RVec P.p} (hβ : ∀ j : Fin P.p, (β j).abs ≤ R.M_β) (i : Fin P.n) :
    (P.y i).abs + finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ R.M_r ∧
    (P.res β i).abs ≤ R.M_r := by
  have hsum : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ (P.p : Rat) * R.M_X * R.M_β := by
    have h1 : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
        finSum (fun _ : Fin P.p => R.M_X * R.M_β) :=
      finSum_le fun j => by
        rw [rat_abs_mul]; exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _)
          (R.hX i j) (hβ j)
    rw [finSum_const] at h1; grind
  have h1 : (P.y i).abs + finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ R.M_r := by
    unfold Tier2BlockRegime.M_r; have := R.hy i; grind
  refine ⟨h1, ?_⟩
  unfold UnifiedProb.res UnifiedProb.matVec vecSub
  have htri := rat_abs_add_le (P.y i) (-(finSum (fun j : Fin P.p => P.X i j * β j)))
  rw [show P.y i + -(finSum (fun j : Fin P.p => P.X i j * β j)) =
      P.y i - finSum (fun j : Fin P.p => P.X i j * β j) by grind, rat_abs_neg] at htri
  have hfs := finSum_abs_le_z (fun j : Fin P.p => P.X i j * β j)
  grind

public theorem tier2_refresh_residual_drift {P : UnifiedProb} (R : Tier2BlockRegime P)
    {betaWs : List (BitVec 64)}
    (hβBd : ∀ j : Fin P.p, (f64ValRat (betaWs.getD j.val 0#64)).abs ≤ R.M_β) :
    0 ≤ R.M_r ∧
    (∀ i : Fin P.n, (P.y i).abs +
      finSum (fun j : Fin P.p => (P.X i j * f64ValRat (betaWs.getD j.val 0#64)).abs) ≤ R.M_r) ∧
    2 * R.M_r + 2 * (P.p : Rat) * eta64 < pow2Z 900 ∧
    ∀ rWs : List (BitVec 64),
      (∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) -
          P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i).abs ≤
          2 * (P.p : Rat) * u64 * R.M_r + 2 * (P.p : Rat) * eta64) →
      ∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) -
          P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i).abs ≤ tier2DriftBound R 0 := by
  have hpow := tier2_pow2_bounds R
  refine ⟨R.M_r_nonneg, fun i => (tier2_res_abs_le R hβBd i).1,
    hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun rWs hr i => ?_⟩
  rw [tier2DriftBound_zero R]; exact hr i

public theorem tier2_dot_precond_corr {P : UnifiedProb} (R : Tier2BlockRegime P)
    {β : RVec P.p} {rWs : List (BitVec 64)} {j : Fin P.p} {k : Nat}
    (hk : k ≤ P.p) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤
      tier2DriftBound R k) :
    let absDot := finSum (fun i : Fin P.n => (P.X i j * f64ValRat (rWs.getD i.val 0#64)).abs)
    absDot ≤ (P.n : Rat) * R.M_X * R.M_rHat ∧
    2 * absDot + 2 * (P.n : Rat) * eta64 < pow2Z 900 ∧
    (dot (P.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β j).abs ≤ R.δ_drift ∧
    (2 * (P.n : Rat) * u64 * absDot + 2 * (P.n : Rat) * eta64 ≤ R.δ_dot) := by
  intro absDot
  have hpow := tier2_pow2_bounds R
  have hdk := tier2DriftBound_le_δ_rMax R hk
  have hrAbs : ∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64)).abs ≤ R.M_rHat := fun i => by
    have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - P.res β i) (P.res β i)
    rw [show f64ValRat (rWs.getD i.val 0#64) - P.res β i + P.res β i =
        f64ValRat (rWs.getD i.val 0#64) by grind] at htri
    have hres := (tier2_res_abs_le R hβBd i).2
    have hd := hrDrift i
    unfold Tier2BlockRegime.M_rHat; grind
  have habsLe : absDot ≤ (P.n : Rat) * R.M_X * R.M_rHat := by
    have h1 : absDot ≤ finSum (fun _ : Fin P.n => R.M_X * R.M_rHat) :=
      finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrAbs i)
    rw [finSum_const] at h1; grind
  have h900 : 2 * absDot + 2 * (P.n : Rat) * eta64 < pow2Z 900 := by
    have := hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; grind
  have hdrift : (dot (P.col j) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β j).abs ≤
      R.δ_drift := by
    unfold UnifiedProb.corr UnifiedProb.col dot
    rw [← finSum_sub]
    have h1 : (finSum (fun i : Fin P.n => P.X i j * f64ValRat (rWs.getD i.val 0#64) -
        P.X i j * P.res β i)).abs ≤
        finSum (fun i : Fin P.n =>
          (P.X i j * (f64ValRat (rWs.getD i.val 0#64) - P.res β i)).abs) := by
      have hc : finSum (fun i : Fin P.n => P.X i j * f64ValRat (rWs.getD i.val 0#64) -
            P.X i j * P.res β i) =
          finSum (fun i : Fin P.n => P.X i j * (f64ValRat (rWs.getD i.val 0#64) - P.res β i)) :=
        finSum_congr fun i => by grind
      rw [hc]; exact finSum_abs_le_z _
    have h2 : finSum (fun i : Fin P.n =>
          (P.X i j * (f64ValRat (rWs.getD i.val 0#64) - P.res β i)).abs) ≤
        finSum (fun _ : Fin P.n => R.M_X * R.δ_rMax) :=
      finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (Rat.le_trans (hrDrift i) hdk)
    rw [finSum_const] at h2
    unfold Tier2BlockRegime.δ_drift; grind
  have hdot : 2 * (P.n : Rat) * u64 * absDot + 2 * (P.n : Rat) * eta64 ≤ R.δ_dot := by
    unfold Tier2BlockRegime.δ_dot
    have hm := Rat.mul_le_mul_of_nonneg_left habsLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
        (Rat.le_of_lt u64_pos))
    grind
  exact ⟨habsLe, h900, hdrift, hdot⟩

/-- Exact single-coordinate `diff = newB - oldB` & `axpy(r, X_j, -diff, n)` drift propagation
under `Tier2BlockRegime P` (shared by Elitist, singleton SGL, and SGL Loop 2!). -/
public theorem tier2_axpy_drift_step {P : UnifiedProb} (R : Tier2BlockRegime P)
    {β : RVec P.p} {rWs : List (BitVec 64)} {oldB newB : BitVec 64}
    {xCol : Fin P.n → BitVec 64} (j : Fin P.p)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (holdF : f64IsFinite oldB = true) (holdEq : f64ValRat oldB = β j)
    (hnewF : f64IsFinite newB = true) (hnewBd : (f64ValRat newB).abs ≤ R.M_β)
    (hrFin : ∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤
      tier2DriftBound R j.val)
    (hxCol : ∀ i : Fin P.n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = P.X i j) :
    let diff := f64Sub newB oldB
    let β' := setCoord β j (f64ValRat newB)
    (UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
    f64IsFinite diff = true ∧
    (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB) ∧
    (∀ i : Fin P.n,
      if f64ValRat diff = 0 then
        f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound R (j.val + 1)
      else
        f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) = true ∧
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          P.res β' i).abs ≤ tier2DriftBound R (j.val + 1)) := by
  intro diff β'
  have ⟨hMXb, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hMrHat222 := hpow.2.2.1
  have hβ'Bd : ∀ c : Fin P.p, (β' c).abs ≤ R.M_β := fun c => by
    dsimp only [β']; unfold setCoord; split
    · exact hnewBd
    · exact hβBd c
  have hdiffExAbs : (f64ValRat newB - f64ValRat oldB).abs ≤ 2 * R.M_β := by
    have htri := rat_abs_add_le (f64ValRat newB) (-f64ValRat oldB)
    rw [show f64ValRat newB + -f64ValRat oldB = f64ValRat newB - f64ValRat oldB by grind,
      rat_abs_neg, holdEq] at htri
    have := hβBd j; grind
  have ⟨hsubNN, hsubNO⟩ := fsub_nearestOrOverflow hnewF holdF
  have hdiffF : f64IsFinite diff = true :=
    f64IsFinite_of_nearestOrOverflow_lt hsubNO
      (pow2Z_le_lt_maxFinP_z
        (Rat.le_trans hdiffExAbs (pow2Z_two_mul_le_z hMβb (c := 101) (by omega))) (by omega))
  have hdiffRel := fsub_exact_subnormal_relErr hnewF holdF hdiffF
  have hdiffZ := fsub_eq_zero_iff_valRat_eq hnewF holdF hdiffF
  have hdiffAbsLe : (f64ValRat diff).abs ≤ 4 * R.M_β := by
    have htri := rat_abs_add_le (f64ValRat diff - (f64ValRat newB - f64ValRat oldB))
      (f64ValRat newB - f64ValRat oldB)
    rw [show f64ValRat diff - (f64ValRat newB - f64ValRat oldB) +
        (f64ValRat newB - f64ValRat oldB) = f64ValRat diff by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half_z
      (rat_abs_nonneg (f64ValRat newB - f64ValRat oldB))
    dsimp only [diff] at htri ⊢
    have h1 : (f64ValRat (f64Sub newB oldB) - (f64ValRat newB - f64ValRat oldB)).abs ≤
        (1 / 2) * (f64ValRat newB - f64ValRat oldB).abs := Rat.le_trans hdiffRel hm
    have := R.hMβ; grind
  refine ⟨hsubNN, hdiffF, hdiffZ, fun i => ?_⟩
  by_cases hdz : f64ValRat diff = 0
  · simp only [hdz, ↓reduceIte]
    have heq : f64ValRat newB = β j := (hdiffZ.mp hdz).trans holdEq
    have hβeq : β' = β := by
      funext c; dsimp only [β']; unfold setCoord; split
      · next hc => subst hc; exact heq
      · rfl
    rw [hβeq]
    exact ⟨hrFin i, Rat.le_trans (hrDrift i) (tier2DriftBound_mono R (Nat.le_succ _))⟩
  · simp only [hdz, ↓reduceIte]
    have hndF : f64IsFinite (diff ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hdiffF
    have hndV : f64ValRat (diff ^^^ ivSignMask) = -f64ValRat diff := by
      rw [ivSignMask, f64ValRat_neg]
    have hxiF := (hxCol i).1; have hxiV := (hxCol i).2; have hriF := hrFin i
    have hriAbsLe : (f64ValRat (rWs.getD i.val 0#64)).abs ≤ R.M_rHat := by
      have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - P.res β i) (P.res β i)
      rw [show f64ValRat (rWs.getD i.val 0#64) - P.res β i + P.res β i =
          f64ValRat (rWs.getD i.val 0#64) by grind] at htri
      have hres := (tier2_res_abs_le R hβBd i).2
      have hdk := tier2DriftBound_le_δ_rMax R (Nat.le_of_lt j.isLt)
      have hd := hrDrift i
      unfold Tier2BlockRegime.M_rHat; grind
    let zExact : Rat :=
      f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i) + f64ValRat (rWs.getD i.val 0#64)
    have ⟨_, hfmaNO⟩ := ffma_nearestOrOverflow hndF hxiF hriF
    have hzFin :
        f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hfmaNO ?_
      have htri := rat_abs_add_le (f64ValRat (diff ^^^ ivSignMask) * f64ValRat (xCol i))
        (f64ValRat (rWs.getD i.val 0#64))
      rw [rat_abs_mul, hndV, rat_abs_neg, hxiV] at htri
      have h4Mb : 4 * R.M_β ≤ pow2Z 102 := by
        have h1 := pow2Z_two_mul_le_z hMβb (c := 101) (by omega)
        have h2 := pow2Z_two_mul_le_z h1 (c := 102) (by omega); grind
      have hprod := pow2Z_mul_le_z (rat_abs_nonneg _) (rat_abs_nonneg _)
        (Rat.le_trans hdiffAbsLe h4Mb) (Rat.le_trans (R.hX i j) hMXb) (c := 202) (by omega)
      have hsum := pow2Z_sum_le_z hprod (Rat.le_trans hriAbsLe hMrHat222) (k := 222) (c := 223)
        (by omega) (by omega) (by omega)
      rw [hndV, hxiV]
      exact pow2Z_le_lt_maxFinP_z (Rat.le_trans htri hsum) (by omega)
    refine ⟨hzFin, ?_⟩
    have hfmaMix := ffma_mixedRnErr hndF hxiF hriF hzFin
    unfold MixedRnErr at hfmaMix
    have hresId : P.res β' i = P.res β i - (f64ValRat newB - β j) * P.X i j := by
      unfold UnifiedProb.res UnifiedProb.matVec
      have hmv : finSum (fun c : Fin P.p => P.X i c * β' c) -
          finSum (fun c : Fin P.p => P.X i c * β c) = (f64ValRat newB - β j) * P.X i j := by
        rw [← finSum_sub]
        have hc : finSum (fun c : Fin P.p => P.X i c * β' c - P.X i c * β c) =
            finSum (fun c : Fin P.p => if c = j then (f64ValRat newB - β j) * P.X i j else 0) :=
          finSum_congr fun c => by
            dsimp only [β']; unfold setCoord
            by_cases hcj : c = j
            · subst hcj; simp only [↓reduceIte]; grind
            · simp only [hcj, ↓reduceIte]; grind
        rw [hc, finSum_ite_eq]
      change P.y i - finSum (fun c : Fin P.p => P.X i c * β' c) =
        P.y i - finSum (fun c : Fin P.p => P.X i c * β c) - (f64ValRat newB - β j) * P.X i j
      grind
    have hzDiff : (zExact - P.res β' i).abs ≤
        tier2DriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have heq : zExact - P.res β' i =
          (f64ValRat (rWs.getD i.val 0#64) - P.res β i) -
          (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * P.X i j := by
        dsimp only [zExact]; rw [hndV, hxiV, hresId, holdEq]; grind
      rw [heq]
      have htri := rat_abs_add_le (f64ValRat (rWs.getD i.val 0#64) - P.res β i)
        (-((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * P.X i j))
      rw [rat_abs_neg, rat_abs_mul] at htri
      have h1 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs ≤ 2 * u64 * R.M_β := by
        have hm := Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt u64_pos); grind
      have h2 : (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)).abs * (P.X i j).abs ≤
          2 * u64 * R.M_X * R.M_β := by
        have hm := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j); grind
      have h3 := hrDrift i
      have hsub : f64ValRat (rWs.getD i.val 0#64) - P.res β i +
          -((f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * P.X i j) =
          f64ValRat (rWs.getD i.val 0#64) - P.res β i -
          (f64ValRat diff - (f64ValRat newB - f64ValRat oldB)) * P.X i j := by grind
      rw [hsub] at htri; grind
    have hzAbs : zExact.abs ≤ R.M_r + tier2DriftBound R j.val + 2 * u64 * R.M_X * R.M_β := by
      have htri := rat_abs_add_le (zExact - P.res β' i) (P.res β' i)
      rw [show zExact - P.res β' i + P.res β' i = zExact by grind] at htri
      have hres' := (tier2_res_abs_le R hβ'Bd i).2; grind
    have hstepTri :
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          P.res β' i).abs ≤
        (1 + u64) * tier2DriftBound R j.val +
          (u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64) := by
      have htri := rat_abs_add_le
        (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) - zExact)
        (zExact - P.res β' i)
      rw [show f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) - zExact +
          (zExact - P.res β' i) =
          f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
          P.res β' i by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hzAbs (Rat.le_of_lt u64_pos)
      dsimp only [zExact] at hfmaMix hm htri; grind
    have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
      unfold Tier2BlockRegime.M_r
      have hp1R : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hm := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.mul_nonneg R.hMX R.hMβ)
      have := R.hMy; grind
    have hArBd : u64 * R.M_r + (1 + u64) * (2 * u64 * R.M_X * R.M_β) + eta64 ≤
        4 * u64 * R.M_r + eta64 := by
      have h1u : (1 + u64) * 2 ≤ 3 := by have := u64_le_half_z; grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hMxMbLe (Rat.le_of_lt u64_pos)
      have hm2 := rat_mul_le_mul_nn (by have := u64_pos; grind : 0 ≤ (1 + u64) * 2)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg R.hMX R.hMβ)) h1u hm1
      grind
    have hArNN : 0 ≤ 4 * u64 * R.M_r + eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
        R.M_r_nonneg
      have := eta64_pos; grind
    have hpowGe1 : 1 ≤ ratPow (1 + u64) (j.val + 1) := by
      have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64)
        (Nat.zero_le (j.val + 1))
      rwa [ratPow_zero] at h
    have hArMul := Rat.mul_le_mul_of_nonneg_right hpowGe1 hArNN
    have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
    unfold tier2DriftBound at hstepTri ⊢
    rw [ratPow_succ, hcast]
    rw [ratPow_succ] at hArMul; grind

/-! ## 4. Extended `Option Rat` `ProxInputsOptGood` & `vsolvScalarProxStep` Bridge -/

/-- Extended no-overflow / non-NaN precondition ensuring `bwen_vsolv_scalar_prox_step` equals
`vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ` for arbitrary `Option Rat` boxes (`some`/`none`). -/
@[expose] public def ProxInputsOptGood (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : Prop :=
  f64IsFinite cJ = true ∧ f64IsFinite aJ = true ∧ 0 < f64ValRat aJ ∧
  f64IsFinite lpJ = true ∧ f64IsFinite lnJ = true ∧
  ¬((9218868437227405312 : Nat) < loJ.toNat % 2 ^ 63) ∧
  ¬((9218868437227405312 : Nat) < hiJ.toNat % 2 ^ 63) ∧
  (f64ValRat lpJ < f64ValRat cJ →
    (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
    f64IsFinite (f64Sub cJ lpJ) = true ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
      false ∧
    f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true) ∧
  (f64ValRat cJ < -f64ValRat lnJ →
    (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
    f64IsFinite (f64Add cJ lnJ) = true ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
      false ∧
    f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true)

/-- Discharges `ProxInputsOptGood` AND bounds `|vsolvScalarProxStep - optClamp(ratSoftAsym / dEx)|`
for ANY `Option Rat` box and simultaneous perturbations `(δc, δa, δl)`! -/
public theorem vsolvScalarProxStep_opt_err
    {cJ aJ lpJ lnJ loJ hiJ : BitVec 64} {loOpt hiOpt : Option Rat}
    {gEx dEx lpEx lnEx δc δa δl : Rat}
    (hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true)
    (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloD : decodeLoBound loJ = some loOpt) (hhiD : decodeHiBound hiJ = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true)
    (hlpNN : 0 ≤ f64ValRat lpJ) (hlnNN : 0 ≤ f64ValRat lnJ)
    (hlam2 : 0 ≤ lpEx + lnEx)
    (haPos : 0 < f64ValRat aJ) (hdPos : 0 < dEx)
    (hδc : (f64ValRat cJ - gEx).abs ≤ δc)
    (hδa : (f64ValRat aJ - dEx).abs ≤ δa)
    (hδlp : (f64ValRat lpJ - lpEx).abs ≤ δl) (hδln : (f64ValRat lnJ - lnEx).abs ≤ δl)
    (hcBd : (f64ValRat cJ).abs ≤ pow2Z 420)
    (hdivBd : (1 + u64) * (f64ValRat cJ).abs / f64ValRat aJ ≤ pow2Z 800) :
    let newB := vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ
    let sC := ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat cJ)
    let sEx := ratSoftAsym lpEx lnEx gEx
    ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ ∧
    f64IsFinite newB = true ∧
    (loSat loOpt (f64ValRat newB) ∧ hiSat hiOpt (f64ValRat newB)) ∧
    (f64ValRat newB - optClamp loOpt hiOpt (sEx / dEx)).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ +
      u64 * sC.abs / f64ValRat aJ +
      (δc + δl) / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx) + eta64 := by
  intro newB sC sEx
  have h1u : 1 + u64 ≤ 2 := by have := u64_le_half_z; grind
  have haNe0 : f64ValRat aJ ≠ 0 := by grind
  have hBrP : f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Sub cJ lpJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true := by
    intro hlt
    have hnumAbs : (f64ValRat cJ - f64ValRat lpJ).abs ≤ (f64ValRat cJ).abs := by
      rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat cJ - f64ValRat lpJ),
        rat_abs_of_nn (by grind : 0 ≤ f64ValRat cJ)]; grind
    have ⟨hsubNN, hsubNO⟩ := fsub_nearestOrOverflow hcF hlpF
    have hsubF : f64IsFinite (f64Sub cJ lpJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hsubNO
        (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by omega))
    have hsubRel := fsub_exact_subnormal_relErr hcF hlpF hsubF
    have hsubAbs : (f64ValRat (f64Sub cJ lpJ)).abs ≤ (1 + u64) * (f64ValRat cJ).abs := by
      have htri := rat_abs_add_le (f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ))
        (f64ValRat cJ - f64ValRat lpJ)
      rw [show f64ValRat (f64Sub cJ lpJ) - (f64ValRat cJ - f64ValRat lpJ) +
          (f64ValRat cJ - f64ValRat lpJ) = f64ValRat (f64Sub cJ lpJ) by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hnumAbs (by have := u64_pos; grind : 0 ≤ 1 + u64)
      grind
    have ⟨hdivNN, hdivNO⟩ := fdiv_nearestOrOverflow hsubF haF haNe0
    have hqAbs : (f64ValRat (f64Sub cJ lpJ) / f64ValRat aJ).abs ≤ pow2Z 800 := by
      have haAbs := rat_abs_of_nn (Rat.le_of_lt haPos)
      have heq : (f64ValRat (f64Sub cJ lpJ) / f64ValRat aJ).abs =
          (f64ValRat (f64Sub cJ lpJ)).abs / f64ValRat aJ := by
        have hm := rat_abs_mul (f64ValRat (f64Sub cJ lpJ) / f64ValRat aJ) (f64ValRat aJ)
        rw [haAbs, show f64ValRat (f64Sub cJ lpJ) / f64ValRat aJ * f64ValRat aJ =
          f64ValRat (f64Sub cJ lpJ) by grind] at hm
        grind
      rw [heq]; exact Rat.le_trans (rat_div_le_div_of_nonneg_right hsubAbs haPos) hdivBd
    have hdivF : f64IsFinite (f64Div (f64Sub cJ lpJ) aJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hdivNO (pow2Z_le_lt_maxFinP_z hqAbs (by omega))
    exact ⟨hsubNN, hsubF, hdivNN, hdivF⟩
  have hBrN : f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true ∧
      (UnpackedFloat.div .binary64 (unpackFloat .d (f64Add cJ lnJ)) (unpackFloat .d aJ)).isNaN =
        false ∧
      f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true := by
    intro hlt
    have hnumAbs : (f64ValRat cJ + f64ValRat lnJ).abs ≤ (f64ValRat cJ).abs := by
      have h1 : f64ValRat cJ + f64ValRat lnJ < 0 := by grind
      have h2 : f64ValRat cJ < 0 := by grind
      rw [rat_abs_eq, rat_abs_eq]
      simp only [show ¬(0 ≤ f64ValRat cJ + f64ValRat lnJ) by grind,
        show ¬(0 ≤ f64ValRat cJ) by grind, ↓reduceIte]; grind
    have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow hcF hlnF
    have haddF : f64IsFinite (f64Add cJ lnJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt haddNO
        (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by omega))
    have haddRel := fadd_exact_subnormal_relErr hcF hlnF haddF
    have haddAbs : (f64ValRat (f64Add cJ lnJ)).abs ≤ (1 + u64) * (f64ValRat cJ).abs := by
      have htri := rat_abs_add_le (f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ))
        (f64ValRat cJ + f64ValRat lnJ)
      rw [show f64ValRat (f64Add cJ lnJ) - (f64ValRat cJ + f64ValRat lnJ) +
          (f64ValRat cJ + f64ValRat lnJ) = f64ValRat (f64Add cJ lnJ) by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hnumAbs (by have := u64_pos; grind : 0 ≤ 1 + u64)
      grind
    have ⟨hdivNN, hdivNO⟩ := fdiv_nearestOrOverflow haddF haF haNe0
    have hqAbs : (f64ValRat (f64Add cJ lnJ) / f64ValRat aJ).abs ≤ pow2Z 800 := by
      have haAbs := rat_abs_of_nn (Rat.le_of_lt haPos)
      have heq : (f64ValRat (f64Add cJ lnJ) / f64ValRat aJ).abs =
          (f64ValRat (f64Add cJ lnJ)).abs / f64ValRat aJ := by
        have hm := rat_abs_mul (f64ValRat (f64Add cJ lnJ) / f64ValRat aJ) (f64ValRat aJ)
        rw [haAbs, show f64ValRat (f64Add cJ lnJ) / f64ValRat aJ * f64ValRat aJ =
          f64ValRat (f64Add cJ lnJ) by grind] at hm
        grind
      rw [heq]; exact Rat.le_trans (rat_div_le_div_of_nonneg_right haddAbs haPos) hdivBd
    have hdivF : f64IsFinite (f64Div (f64Add cJ lnJ) aJ) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hdivNO (pow2Z_le_lt_maxFinP_z hqAbs (by omega))
    exact ⟨haddNN, haddF, hdivNN, hdivF⟩
  have hGood : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ :=
    ⟨hcF, haF, haPos, hlpF, hlnF, not_iv_is_nan_of_lo hloD, not_iv_is_nan_of_hi hhiD, hBrP, hBrN⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  have hUnc : ∃ numFl quotFl : BitVec 64,
      f64IsFinite numFl = true ∧
      (f64ValRat numFl - sC).abs ≤ u64 * sC.abs ∧
      f64IsFinite quotFl = true ∧ quotFl = f64Div numFl aJ ∧
      f64IsFinite newB = true ∧ f64ValRat newB = optClamp loOpt hiOpt (f64ValRat quotFl) := by
    by_cases hgt : fcmpLeaf .gt .d cJ lpJ = true
    · have hgtR : f64ValRat lpJ < f64ValRat cJ := (fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt
      have ⟨_, hsubF, _, hqF⟩ := hBrP hgtR
      have hnewDef : newB = (if fcmpLeaf .lt .d (f64Div (f64Sub cJ lpJ) aJ) loJ then loJ
          else if fcmpLeaf .gt .d (f64Div (f64Sub cJ lpJ) aJ) hiJ then hiJ
          else f64Div (f64Sub cJ lpJ) aJ) := by
        dsimp only [newB]; unfold vsolvScalarProxStep
        simp only [haGt0, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hclF, hclV⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
      rw [← hnewDef] at hclF hclV
      have hsC : sC = f64ValRat cJ - f64ValRat lpJ := by
        dsimp only [sC]; unfold ratSoftAsym; simp only [hgtR, ↓reduceIte]
      refine ⟨f64Sub cJ lpJ, f64Div (f64Sub cJ lpJ) aJ, hsubF, ?_, hqF, rfl, hclF, hclV⟩
      rw [hsC]; exact fsub_exact_subnormal_relErr hcF hlpF hsubF
    · have hgtF : fcmpLeaf .gt .d cJ lpJ = false := Bool.eq_false_iff.mpr hgt
      have hngtR : ¬(f64ValRat lpJ < f64ValRat cJ) := fun h =>
        hgt ((fcmpLeaf_eq_rat_gt hcF hlpF).mpr h)
      have hnegLnF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
      by_cases hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
      · have hltR : f64ValRat cJ < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hcF hnegLnF).mp hlt
          rwa [ivSignMask, f64ValRat_neg] at this
        have ⟨_, haddF, _, hqF⟩ := hBrN hltR
        have hnewDef : newB = (if fcmpLeaf .lt .d (f64Div (f64Add cJ lnJ) aJ) loJ then loJ
            else if fcmpLeaf .gt .d (f64Div (f64Add cJ lnJ) aJ) hiJ then hiJ
            else f64Div (f64Add cJ lnJ) aJ) := by
          dsimp only [newB]; unfold vsolvScalarProxStep
          simp only [haGt0, hgtF, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hclF, hclV⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
        rw [← hnewDef] at hclF hclV
        have hsC : sC = f64ValRat cJ + f64ValRat lnJ := by
          dsimp only [sC]; unfold ratSoftAsym; simp only [hngtR, hltR, ↓reduceIte]
        refine ⟨f64Add cJ lnJ, f64Div (f64Add cJ lnJ) aJ, haddF, ?_, hqF, rfl, hclF, hclV⟩
        rw [hsC]; exact fadd_exact_subnormal_relErr hcF hlnF haddF
      · have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
        have hnltR : ¬(f64ValRat cJ < -f64ValRat lnJ) := fun h => by
          have h1 : f64ValRat cJ < f64ValRat (lnJ ^^^ ivSignMask) := by
            rwa [ivSignMask, f64ValRat_neg]
          exact hlt ((fcmpLeaf_eq_rat_lt hcF hnegLnF).mpr h1)
        have hnewDef : newB = (if fcmpLeaf .lt .d 0#64 loJ then loJ
            else if fcmpLeaf .gt .d 0#64 hiJ then hiJ
            else 0#64) := by
          dsimp only [newB]; unfold vsolvScalarProxStep
          simp only [haGt0, hgtF, hltF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hclF, hclV⟩ := ivClampOpt_eq_optClamp f64IsFinite_zero hloD hhiD hbox
        rw [← hnewDef] at hclF hclV
        have hsC : sC = 0 := by
          dsimp only [sC]; unfold ratSoftAsym; simp only [hngtR, hnltR, ↓reduceIte]
        have hdiv0 : f64IsFinite (f64Div 0#64 aJ) = true ∧ f64ValRat (f64Div 0#64 aJ) = 0 := by
          have ⟨_, hno⟩ := fdiv_nearestOrOverflow f64IsFinite_zero haF haNe0
          rw [f64ValRat_zero] at hno
          have hf : f64IsFinite (f64Div 0#64 aJ) = true :=
            f64IsFinite_of_nearestOrOverflow_lt hno (by
              have : (0 / f64ValRat aJ).abs = 0 := by
                rw [show (0 : Rat) / f64ValRat aJ = 0 by grind]; decide
              rw [this]; exact pow2Z_le_lt_maxFinP_z (Rat.le_of_lt (pow2Z_pos 0)) (by omega))
          have hmix := fdiv_mixedRnErr f64IsFinite_zero haF haNe0 hf
          -- `f64Div 0#64 aJ` is exact `0`: `0 / aJ = 0` is representable!
          have hzero : f64ValRat (f64Div 0#64 aJ) = 0 := by
            have hnear := fdiv_isNearestF64 f64IsFinite_zero haF haNe0 hf
            have h0eq : (0 : Rat) / f64ValRat aJ = 0 := by grind
            rw [f64ValRat_zero, h0eq] at hnear
            have hle := hnear.2 0#64 f64IsFinite_zero
            rw [f64ValRat_zero] at hle
            have h0abs : ((0 : Rat) - 0).abs = 0 := by
              rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
            rw [h0abs] at hle
            have hnn := rat_abs_nonneg (f64ValRat (f64Div 0#64 aJ) - 0)
            have hze : (f64ValRat (f64Div 0#64 aJ) - 0).abs = 0 := by grind
            rw [rat_abs_eq] at hze; split at hze <;> grind
          exact ⟨hf, hzero⟩
        refine ⟨0#64, f64Div 0#64 aJ, f64IsFinite_zero, ?_, hdiv0.1, rfl, hclF, ?_⟩
        · rw [f64ValRat_zero, hsC, show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
          grind
        · rw [hdiv0.2, ← f64ValRat_zero]; exact hclV
  rcases hUnc with ⟨numFl, quotFl, hnumF, hnumErr, hquotF, hquotEq, hnewF, hnewEq⟩
  have hmain := scalar_prox_step_opt_ieee754_err hcF haF
    (by grind : 0 ≤ f64ValRat lpJ + f64ValRat lnJ)
    hlam2 hbox haPos hdPos hδc hδa hδlp hδln hnumF hnumErr hquotF hquotEq hnewEq
  exact ⟨hGood, hnewF, hmain.1, hmain.2⟩

/-! ## 5. Sublevel Headroom, Non-SGL NormBounds Update, & Unified `Tier2GroupStepOk` -/

/-- Uniform objective headroom invariant ensuring every intermediate iterate stays inside
`{ β | ∀ c, |β c| ≤ R.M_β }` even without finite box bounds! -/
@[expose] public def Tier2Headroom {P : UnifiedProb} (R : Tier2BlockRegime P)
    (remCoords remBlocks : Nat) (β : RVec P.p) (s : Fin P.effNg → Rat) : Prop :=
  P.BoxFeas β ∧ P.NormBounds β s ∧
  P.unifiedObj β s + (remCoords : Rat) * R.E_step_blk +
    (remBlocks : Rat) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ≤
  (R.ρMin / 2) * ratSq R.M_β

public theorem tier2Headroom_abs_le {P : UnifiedProb} {R : Tier2BlockRegime P}
    {remCoords remBlocks : Nat} {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hH : Tier2Headroom R remCoords remBlocks β s) (c : Fin P.p) :
    (β c).abs ≤ R.M_β := by
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := remCoords)) R.E_step_blk_nonneg
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := remBlocks))
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
  exact P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ hH.2.1 (by have := hH.2.2; grind) c

public theorem tier2Headroom_weaken {P : UnifiedProb} {R : Tier2BlockRegime P}
    {rc1 rc2 rb1 rb2 : Nat} {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hrc : rc2 ≤ rc1) (hrb : rb2 ≤ rb1)
    (hH : Tier2Headroom R rc1 rb1 β s) : Tier2Headroom R rc2 rb2 β s := by
  refine ⟨hH.1, hH.2.1, ?_⟩
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hrc) R.E_step_blk_nonneg
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hrb)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
  have := hH.2.2; grind

/-- Updating `s` at a non-active-SGL block `g` (`bwen` / `elitist` / `gWeight = 0`) preserves
`NormBounds` and leaves `unifiedObj` identically unchanged! -/
public theorem normBounds_update_nonSgl (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    {β β' : RVec P.p} {s : Fin P.effNg → Rat}
    (hs : P.NormBounds β s)
    (hLoc : ∀ c : Fin P.p, ¬(P.g0 g ≤ c.val ∧ c.val < P.g1 g) → β' c = β c)
    {sg' : Rat} (hsgNN : 0 ≤ sg') (hsgBd : P.blockNormSq g β' ≤ ratSq sg') :
    let s' : Fin P.effNg → Rat := fun g' => if g' = g then sg' else s g'
    P.NormBounds β' s' ∧ P.unifiedObj β' s' = P.unifiedObj β' s := by
  intro s'
  have hdisj : ∀ (g' : Fin P.effNg) (c : Fin P.p), g' ≠ g →
      P.g0 g' ≤ c.val → c.val < P.g1 g' → ¬(P.g0 g ≤ c.val ∧ c.val < P.g1 g) := by
    intro g' c hne hc0 hc1 hIn
    have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
      fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
    by_cases hlt : g'.val < g.val
    · have := hle g'.succ g.castSucc (by simp; omega)
      unfold UnifiedProb.g1 at hc1; unfold UnifiedProb.g0 at hIn; omega
    · have hgt : g.val < g'.val := by
        have : g'.val ≠ g.val := fun h => hne (Fin.ext h); omega
      have := hle g.succ g'.castSucc (by simp; omega)
      unfold UnifiedProb.g0 at hc0; unfold UnifiedProb.g1 at hIn; omega
  refine ⟨fun g' => ?_, ?_⟩
  · by_cases heq : g' = g
    · subst heq; simp only [s', ↓reduceIte]; exact ⟨hsgNN, hsgBd⟩
    · simp only [s', heq, ↓reduceIte]
      have hcongr : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun j hj0 hj1 => by rw [hLoc j (hdisj g' j heq hj0 hj1)]
      rw [hcongr]; exact hs g'
  · unfold UnifiedProb.unifiedObj
    congr 1
    refine finSum_congr fun g' => ?_
    by_cases heq : g' = g
    · subst heq; simp only [s', ↓reduceIte]
      unfold UnifiedProb.blockPen
      rcases hkind with hk | hk | h0
      · simp [hk]
      · simp [hk]
      · cases P.gKind g' <;> simp [h0]
    · simp only [s', heq, ↓reduceIte]

/-- **Unified Tier-2 Block-Update Progress Contract (`<= std3`):**
Satisfied identically by BOTH `bwen_vsolv_update_group_elitist` (when `bwen` / `elitist` / `gw = 0`)
AND `bwen_vsolv_update_group_sgl` (when `groupSgl`), so `bwen_vsolv_monotone_block_cycle` composes
heterogeneous Tier-2 blocks uniformly! -/
@[expose] public def Tier2GroupStepOk (P : UnifiedProb) (g : Fin P.effNg)
    (cn2Ws gfrobWs betaWs rWs betaWs' rWs' : List (BitVec 64)) : Prop :=
  (∀ c : Fin P.p, ¬(P.g0 g ≤ c.val ∧ c.val < P.g1 g) →
    betaWs'.getD c.val 0#64 = betaWs.getD c.val 0#64) ∧
  ∀ (R : Tier2BlockRegime P) (s : Fin P.effNg → Rat),
    ColNorm2Tier2Ok P cn2Ws →
    (P.gKind g = .groupSgl → 0 < P.gWeight g → GrpFrobOk P R.M_X gfrobWs) →
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
    (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) →
    (∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
    (∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤
      tier2DriftBound R (P.g0 g)) →
    Tier2Headroom R (P.g1 g - P.g0 g) 1 β s →
    (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
    P.BoxFeas β' ∧
    (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) ∧
    (∀ i : Fin P.n, (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤
      tier2DriftBound R (P.g1 g)) ∧
    ∃ (s' : Fin P.effNg → Rat) (wBlk : RVec P.p) (sw_g : Rat),
      P.NormBounds β' s' ∧
      (∀ g' : Fin P.effNg, g' ≠ g → s' g' = s g') ∧
      (0 ≤ sw_g ∧ P.blockNormSq g wBlk ≤ ratSq sw_g) ∧
      (∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g →
        (wBlk c).abs ≤ R.M_β ∧
        loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
        (β' c - wBlk c).abs ≤ R.ε_blk) ∧
      (P.gKind g = .groupSgl →
        s' g - sw_g ≤ rangeSum (P.g0 g) (P.g1 g) (fun j => (β' j - wBlk j).abs)) ∧
      P.unifiedObj β' s' ≤
        P.unifiedObj β s + ((P.g1 g - P.g0 g : Nat) : Rat) * R.E_step_blk +
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
      P.blockNormSq g (vecSub β' β) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
        ((P.g1 g - P.g0 g : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
        (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
      ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        (∀ c : Fin P.p, c.val < P.g0 g → β c = βFinal c) →
        (∀ c : Fin P.p, P.g0 g ≤ c.val → β c = β0 c) →
        (∀ c : Fin P.p, P.g0 g ≤ c.val → c.val < P.g1 g →
          βFinal c = β' c ∧ w c = wBlk c) →
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        let D_cyc := normSq (vecSub βFinal β0)
        let Δ2 := normSq (vecSub βFinal w)
        let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
        P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
          -(1 / (2 * R.ρMin)) *
            (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
             4 * ratSq R.L_max *
               (P.blockNormSq g (vecSub β' β) + 2 * P.blockNormSq g (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100)

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
