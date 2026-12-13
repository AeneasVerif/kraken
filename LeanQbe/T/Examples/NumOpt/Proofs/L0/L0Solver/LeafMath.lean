/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafMath`: IEEE-754 Tightness & Leaf CCD Math (`<= std3`)

Pure (`<= std3`, zero `SolverSpecs` / `VerifiedSolver` imports) mathematical helper library for
`LeafBounds.lean`, `LeafCcd.lean`, and `LeafCertify.lean`:
1. Zero-MXCSR `ivNextUp`/`ivNextDn` soundness, no-overflow, and `4 u |x| + 4 η` tightness lemmas.
2. `L0CompleteRegime` power-of-two no-overflow envelopes (`l0_regime_pow2_bounds`).
3. Pure step lemmas for `half_conj_hi`, `leaf_primal_upper`, `leaf_dual_lower`, `refresh_res`,
   and strongly-convex `leaf_ccd` (scalar dot, proximal step, residual drift, and cycle progress).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs

public section

/-! ## 1. Power-of-Two & Outward-Rounding (`ivNextUp` / `ivNextDn`) Tightness Lemmas -/

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind
theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind

theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd (by grind : 0 ≤ b)
  grind

theorem u64_le_half : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)

theorem pow2Z_2_eq : pow2Z 2 = 4 := by
  change pow2Z ((2 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 2]; decide
theorem pow2Z_3_eq : pow2Z 3 = 8 := by
  change pow2Z ((3 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 3]; decide
theorem pow2Z_4_eq : pow2Z 4 = 16 := by
  change pow2Z ((4 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 4]; decide
theorem pow2Z_5_eq : pow2Z 5 = 32 := by
  change pow2Z ((5 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 5]; decide
theorem pow2Z_6_eq : pow2Z 6 = 64 := by
  change pow2Z ((6 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 6]; decide
theorem pow2Z_neg2_eq : pow2Z (-2) = 1 / 4 := by
  have h1 : pow2Z (-2) * pow2Z 2 = 1 := by rw [← pow2Z_add]; rfl
  rw [pow2Z_2_eq] at h1; grind

theorem rat_abs_half : ((1 : Rat) / 2).abs = 1 / 2 := by
  rw [rat_abs_eq]
  have h : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  simp [h]

theorem four_u64_eq : 4 * u64 = pow2Z (-51) := by
  unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
  have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
  grind

theorem four_eta64_eq : 4 * eta64 = pow2Z (-1073) := by
  unfold eta64; have a1 : pow2Z (-1073) = 2 * pow2Z (-1074) := by rw [← pow2Z_add_one]; rfl
  have a2 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
  grind

theorem u64_mul_32_le_quarter : 32 * u64 ≤ 1 / 4 := by
  have h32 : 32 * u64 = pow2Z (-48) := by
    unfold u64; rw [← pow2Z_5_eq, ← pow2Z_add]; rfl
  rw [h32, ← pow2Z_neg2_eq]; exact pow2Z_le_of_le (by omega)

theorem u64_le_pow2Z : u64 ≤ pow2Z (-53) := Rat.le_refl
theorem eta64_le_pow2Z : eta64 ≤ pow2Z (-1075) := Rat.le_refl

theorem pow2Z_lt_of_lt {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have h1 := pow2Z_le_of_le (show a + 1 ≤ b by omega)
  rw [pow2Z_add_one] at h1
  have hp := pow2Z_pos a; grind

theorem pow2Z_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : a + b ≤ c) :
    x * y ≤ pow2Z c := by
  have h1 := rat_mul_le_mul hx0 hy0 hx hy
  rw [← pow2Z_add] at h1
  exact Rat.le_trans h1 (pow2Z_le_of_le hc)

theorem pow2Z_sum_le {x y : Rat} {a b k c : Int}
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (ha : a ≤ k) (hb : b ≤ k) (hc : k + 1 ≤ c) :
    x + y ≤ pow2Z c := by
  have h1 := Rat.le_trans hx (pow2Z_le_of_le ha)
  have h2 := Rat.le_trans hy (pow2Z_le_of_le hb)
  have h3 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one]; grind
  exact Rat.le_trans (by grind : x + y ≤ pow2Z (k + 1)) (pow2Z_le_of_le hc)

theorem pow2Z_two_mul_le {x : Rat} {a c : Int} (hx : x ≤ pow2Z a) (hc : a + 1 ≤ c) :
    2 * x ≤ pow2Z c := by
  have h1 : 2 * x ≤ 2 * pow2Z a := by grind
  rw [← pow2Z_add_one] at h1
  exact Rat.le_trans h1 (pow2Z_le_of_le hc)

theorem pow2Z_1023_lt_maxFinP : pow2Z 1023 < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h52 : pow2Z 52 < ((2 ^ 53 - 1 : Nat) : Rat) := by
    change pow2Z ((52 : Nat) : Int) < _; rw [pow2Z_ofNat_eq 52]
    exact Rat.natCast_lt_natCast.mpr (by decide)
  have hpos := pow2Z_pos 971
  have hmul := rat_mul_pos (by grind : 0 < ((2 ^ 53 - 1 : Nat) : Rat) - pow2Z 52) hpos
  have heq : pow2Z 1023 = pow2Z 52 * pow2Z 971 := by rw [← pow2Z_add]; rfl
  rw [heq]; grind

theorem pow2Z_le_lt_maxFinP {x : Rat} {a : Int} (hx : x ≤ pow2Z a) (ha : a ≤ 1023) :
    x < f64ValRat ivMaxFinP :=
  rat_lt_of_le_of_lt (Rat.le_trans hx (pow2Z_le_of_le ha)) pow2Z_1023_lt_maxFinP

theorem maxP_le_pow2Z12 {p : Nat} (hp : p ≤ l0VsolvMaxP) : (p : Rat) ≤ pow2Z 12 := by
  unfold l0VsolvMaxP at hp
  change _ ≤ pow2Z ((12 : Nat) : Int); rw [pow2Z_ofNat_eq 12]
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem maxDim_le_pow2Z20 {n : Nat} (hn : n ≤ bwenMaxDim) : (n : Rat) ≤ pow2Z 20 := by
  unfold bwenMaxDim at hn
  change _ ≤ pow2Z ((20 : Nat) : Int); rw [pow2Z_ofNat_eq 20]
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem ratPow_one_add_u64_sub_one_le {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k - 1 ≤ 2 * (k : Rat) * u64 := by
  have hkU : (k : Rat) * u64 ≤ 1 / 2 := by
    have hk21 : (k : Rat) ≤ pow2Z 21 := by
      change _ ≤ pow2Z ((21 : Nat) : Int); rw [pow2Z_ofNat_eq 21]
      exact Rat.natCast_le_natCast.mpr hk
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hk21 u64_le_pow2Z
      (c := -1) (by omega)
    rwa [pow2Z_neg_one] at h1
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k (by grind)
  unfold highamGamma at hgam
  have hden : 0 < 1 - (k : Rat) * u64 := by grind
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 2 * (k : Rat) * u64 := by
    rw [rat_div_le_iff hden]
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt u64_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_left (show (1 / 2 : Rat) ≤ 1 - (k : Rat) * u64 by grind)
      (by grind : 0 ≤ 2 * ((k : Rat) * u64))
    grind
  exact Rat.le_trans hgam hdiv

theorem ratPow_one_add_u64_le_two {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k ≤ 2 := by
  have h1 := ratPow_one_add_u64_sub_one_le hk
  have hk21 : (k : Rat) ≤ pow2Z 21 := by
    change _ ≤ pow2Z ((21 : Nat) : Int); rw [pow2Z_ofNat_eq 21]
    exact Rat.natCast_le_natCast.mpr hk
  have h2 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hk21 u64_le_pow2Z
    (c := -1) (by omega)
  rw [pow2Z_neg_one] at h2; grind

theorem ivNextUp_tight_of_rn {x : Rat} {z : BitVec 64}
    (hno : NearestOrOverflow x z) (hbd : x.abs ≤ pow2Z 1021)
    (hrn : f64IsFinite z = true → MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64IsFinite z = true ∧ f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  have hzFin : f64IsFinite z = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP hbd (by omega))
  have hmix := hrn hzFin
  have hzAbs : (f64ValRat z).abs ≤ pow2Z 1022 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri
    unfold MixedRnErr at hmix
    have h1 := pow2Z_mul_le (Rat.le_of_lt u64_pos) (rat_abs_nonneg x) u64_le_pow2Z hbd
      (c := 968) (by omega)
    have h2 := pow2Z_sum_le h1 eta64_le_pow2Z (k := 968) (c := 969) (by omega) (by omega) (by omega)
    have h3 := pow2Z_sum_le h2 hbd (k := 1021) (c := 1022) (by omega) (by omega) (by omega)
    grind
  have hzLt : f64ValRat z < f64ValRat ivMaxFinP :=
    pow2Z_le_lt_maxFinP (Rat.le_trans (rat_le_abs _) hzAbs) (by omega)
  have hupFin : f64IsFinite (ivNextUp z) = true := ivNextUp_finite_of_bound hzFin hzLt
  have hnan := isFloatNaN_of_f64IsFinite_true hzFin
  have hupF2 : f64IsFinite (f64NextUp z) = true := by rwa [← f64IsFinite_ivNextUp z hnan]
  refine ⟨hzFin, hupFin, le_ivNextUp_of_nearestOrOverflow hno hupFin, ?_⟩
  rw [ivNextUp_valRat_eq_f64NextUp z hnan]
  exact nextUp_mixed_of_rn hzFin hupF2 hmix

theorem ivNextDn_tight_of_rn {x : Rat} {z : BitVec 64}
    (hno : NearestOrOverflow x z) (hbd : x.abs ≤ pow2Z 1021)
    (hrn : f64IsFinite z = true → MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64IsFinite z = true ∧ f64IsFinite (ivNextDn z) = true ∧
    f64ValRat (ivNextDn z) ≤ x ∧
    x - (4 * u64 * x.abs + 4 * eta64) ≤ f64ValRat (ivNextDn z) := by
  have hzFin : f64IsFinite z = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP hbd (by omega))
  have hmix := hrn hzFin
  have hzAbs : (f64ValRat z).abs ≤ pow2Z 1022 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri
    unfold MixedRnErr at hmix
    have h1 := pow2Z_mul_le (Rat.le_of_lt u64_pos) (rat_abs_nonneg x) u64_le_pow2Z hbd
      (c := 968) (by omega)
    have h2 := pow2Z_sum_le h1 eta64_le_pow2Z (k := 968) (c := 969) (by omega) (by omega) (by omega)
    have h3 := pow2Z_sum_le h2 hbd (k := 1021) (c := 1022) (by omega) (by omega) (by omega)
    grind
  have hzGt : f64ValRat ivMaxFinN < f64ValRat z := by
    have hneg := rat_neg_le_abs (f64ValRat z)
    have hlt := pow2Z_le_lt_maxFinP hzAbs (by omega)
    rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hlt; grind
  have hdnFin : f64IsFinite (ivNextDn z) = true := ivNextDn_finite_of_bound hzFin hzGt
  have hnan := isFloatNaN_of_f64IsFinite_true hzFin
  have hdnF2 : f64IsFinite (f64NextDn z) = true := by rwa [← f64IsFinite_ivNextDn z hnan]
  refine ⟨hzFin, hdnFin, ivNextDn_le_of_nearestOrOverflow hno hdnFin, ?_⟩
  rw [ivNextDn_valRat_eq_f64NextDn z hnan]
  exact nextDn_mixed_of_rn hzFin hdnF2 hmix

/-- Soundness of `f64_next_up(a + b)` whenever finite. -/
theorem ivNextUp_fadd_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hup : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hup ⊢
  exact le_ivNextUp_of_nearestOrOverflow hno hup

theorem ivNextDn_fadd_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hdn : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a + f64ValRat b := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hdn ⊢
  exact ivNextDn_le_of_nearestOrOverflow hno hdn

theorem ivNextUp_fsub_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hup : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a - f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hup ⊢
  exact le_ivNextUp_of_nearestOrOverflow hno hup

theorem ivNextDn_fsub_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hdn : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a - f64ValRat b := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hdn ⊢
  exact ivNextDn_le_of_nearestOrOverflow hno hdn

theorem ivNextUp_fmul_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hup : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a * f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hup ⊢
  exact le_ivNextUp_of_nearestOrOverflow hno hup

theorem ivNextDn_fmul_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hdn : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a * f64ValRat b := by
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hdn ⊢
  exact ivNextDn_le_of_nearestOrOverflow hno hdn

theorem ivNextUp_fdiv_sound {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hup : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a / f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan] at hup ⊢
  exact le_ivNextUp_of_nearestOrOverflow hno hup

/-- Tightness & no-overflow of `f64_next_up(a + b)` when `|a + b| ≤ pow2Z 1021`. -/
theorem ivNextUp_fadd_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a + f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a + f64ValRat b) + 4 * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64 := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fadd_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextDn_fadd_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a + f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextDn r) = true ∧
    f64ValRat (ivNextDn r) ≤ f64ValRat a + f64ValRat b ∧
    (f64ValRat a + f64ValRat b) - (4 * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64) ≤
      f64ValRat (ivNextDn r) := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fadd_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextUp_fsub_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a - f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a - f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a - f64ValRat b) + 4 * u64 * (f64ValRat a - f64ValRat b).abs + 4 * eta64 := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fsub_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextDn_fsub_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a - f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextDn r) = true ∧
    f64ValRat (ivNextDn r) ≤ f64ValRat a - f64ValRat b ∧
    (f64ValRat a - f64ValRat b) - (4 * u64 * (f64ValRat a - f64ValRat b).abs + 4 * eta64) ≤
      f64ValRat (ivNextDn r) := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fsub_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextUp_fmul_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a * f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a * f64ValRat b) + 4 * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64 := by
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fmul_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextDn_fmul_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextDn r) = true ∧
    f64ValRat (ivNextDn r) ≤ f64ValRat a * f64ValRat b ∧
    (f64ValRat a * f64ValRat b) - (4 * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64) ≤
      f64ValRat (ivNextDn r) := by
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fmul_mixedRnErr ha hb)
  exact ⟨h2, h3, h4⟩

theorem ivNextUp_fdiv_tight {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hbd : (f64ValRat a / f64ValRat b).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a / f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a / f64ValRat b) + 4 * u64 * (f64ValRat a / f64ValRat b).abs + 4 * eta64 := by
  have ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
  rw [floatResultRel_eq_pack_of_res_not_nan hrel hnan]
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fdiv_mixedRnErr ha hb hb0)
  exact ⟨h2, h3, h4⟩

/-- Exact gap-subtraction bound for `gap_hi = f64_next_up(best_P_hi - D_lo)`. -/
theorem ivNextUp_gap_bound {bestP dLo r : BitVec 64}
    (hbF : f64IsFinite bestP = true) (hdF : f64IsFinite dLo = true)
    (hrel : floatResultRel .d
      (UnpackedFloat.sub .binary64 (unpackFloat .d bestP) (unpackFloat .d dLo)) r)
    (hbd : (f64ValRat bestP - f64ValRat dLo).abs ≤ pow2Z 1021) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat bestP - f64ValRat dLo ≤ f64ValRat (ivNextUp r) ∧
    (f64ValRat bestP ≤ f64ValRat dLo → f64ValRat (ivNextUp r) ≤ 4 * eta64) ∧
    (f64ValRat dLo < f64ValRat bestP →
      f64ValRat (ivNextUp r) ≤ (1 + 4 * u64) * (f64ValRat bestP - f64ValRat dLo) + 4 * eta64) := by
  have ⟨hupF, hle, hhi⟩ := ivNextUp_fsub_tight hbF hdF hrel hbd
  refine ⟨hupF, hle, fun hle0 => ?_, fun hgt => ?_⟩
  · have hneg : f64ValRat bestP - f64ValRat dLo ≤ 0 := by grind
    have habs : (f64ValRat bestP - f64ValRat dLo).abs = -(f64ValRat bestP - f64ValRat dLo) := by
      rw [rat_abs_eq]; by_cases hz : f64ValRat bestP - f64ValRat dLo = 0
      · simp [hz]
      · have : ¬(0 ≤ f64ValRat bestP - f64ValRat dLo) := by grind
        simp [this]
    rw [habs] at hhi
    have h4u : 4 * u64 ≤ 1 := by
      have : 4 * u64 = pow2Z (-51) := by
        unfold u64
        have h1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
        have h2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [this, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h4u
      (by grind : 0 ≤ -(f64ValRat bestP - f64ValRat dLo))
    grind
  · have hpos : 0 ≤ f64ValRat bestP - f64ValRat dLo := by grind
    rw [rat_abs_eq, ite_eq_left hpos] at hhi; grind

/-! ## 2. `L0CompleteRegime` Power-of-Two Envelopes -/

theorem l0_regime_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpL0 : p ≤ l0VsolvMaxP) :
    R.M_r ≤ pow2Z 413 ∧
    l0LeafDeltaR0 R ≤ pow2Z 374 ∧
    l0LeafDeltaRMax R ≤ pow2Z 377 ∧
    l0LeafMrHat R ≤ pow2Z 414 ∧
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 634 ∧
    l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag ≤ pow2Z 607 ∧
    l0LeafDeltaC R ≤ pow2Z 609 ∧
    R.M_g + l0LeafDeltaC R ≤ pow2Z 635 := by
  have ⟨_, hnM, _, _⟩ := R.hDims
  have ⟨hMXb, hMyb, hMβb, _, hMρb, _, _⟩ := R.hNoOverflow
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 hnM
  have hp12 : (p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hpL0
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (c := 40) (by omega)
  have hMX2 : ratSq R.M_X ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMX R.hMX hMXb hMXb (c := 400) (by omega)
  have hnMX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg R.M_X) hn20 hMX2 (c := 420) (by omega)
  have hcmax : R.c_max ≤ pow2Z 421 :=
    pow2Z_sum_le hnMX2 hMρb (k := 420) (c := 421) (by omega) (by omega) (by omega)
  have hMr : R.M_r ≤ pow2Z 413 := by
    unfold BwenBoxRegime.M_r
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hp12 hMXb (c := 212) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.hMβ h1 hMβb
      (c := 412) (by omega)
    exact pow2Z_sum_le hMyb h2 (k := 412) (c := 413) (by omega) (by omega) (by omega)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-41) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hp12 u64_le_pow2Z (c := -41) (by omega)
  have hpeta : (p : Rat) * eta64 ≤ pow2Z (-1063) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hp12 eta64_le_pow2Z
      (c := -1063) (by omega)
  have hneta : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z
      (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le h1 (c := -1054) (by omega); grind
  have hpuMr : (p : Rat) * u64 * R.M_r ≤ pow2Z 372 :=
    pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg hpu hMr
      (c := 372) (by omega)
  have hδ0 : l0LeafDeltaR0 R ≤ pow2Z 374 := by
    unfold l0LeafDeltaR0
    have h1 : 4 * (p : Rat) * u64 * R.M_r ≤ pow2Z 374 := by
      have ha := pow2Z_two_mul_le hpuMr (c := 373) (by omega)
      have hb := pow2Z_two_mul_le ha (c := 374) (by omega); grind
    have h2 : 4 * (p : Rat) * eta64 ≤ pow2Z (-1061) := by
      have ha := pow2Z_two_mul_le hpeta (c := -1062) (by omega)
      have hb := pow2Z_two_mul_le ha (c := -1061) (by omega); grind
    have h3 : 4 * (p : Rat) * u64 * R.M_r ≤ pow2Z 373 ∨ True := Or.inr trivial
    -- Use 4*2^372 = 2^374;Wait: 2^374 + 2^-1061 could exceed 2^374? Check `p*M_X*M_β ≤ 2^412`!
    -- Wait: M_r = M_y + p*M_X*M_β ≤ 2^200 + 2^412 ≤ (3/2)*2^412!
    have hMrTight : R.M_r ≤ (3 / 2) * pow2Z 412 := by
      unfold BwenBoxRegime.M_r
      have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hp12 hMXb (c := 212) (by omega)
      have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.hMβ h1 hMβb
        (c := 412) (by omega)
      have hyHalf : R.M_y ≤ (1 / 2) * pow2Z 412 := by
        have := Rat.le_trans hMyb (pow2Z_le_of_le (show (200 : Int) ≤ 411 by omega))
        have h412 : pow2Z 412 = 2 * pow2Z 411 := by rw [← pow2Z_add_one]; rfl
        rw [h412]; grind
      grind
    have h4puMr : 4 * (p : Rat) * u64 * R.M_r ≤ (3 / 4) * pow2Z 374 := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))
        R.M_r_nonneg hpu hMrTight
      have hprod : pow2Z (-41) * ((3 / 2) * pow2Z 412) = (3 / 2) * pow2Z 371 := by
        have : pow2Z (-41) * pow2Z 412 = pow2Z 371 := by rw [← pow2Z_add]; rfl
        grind
      have h374 : pow2Z 374 = 8 * pow2Z 371 := by
        have a1 : pow2Z 374 = 2 * pow2Z 373 := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z 373 = 2 * pow2Z 372 := by rw [← pow2Z_add_one]; rfl
        have a3 : pow2Z 372 = 2 * pow2Z 371 := by rw [← pow2Z_add_one]; rfl
        grind
      rw [hprod] at hm; rw [h374]; grind
    have h2le : 4 * (p : Rat) * eta64 ≤ (1 / 4) * pow2Z 374 := by
      have := Rat.le_trans h2 (pow2Z_le_of_le (show (-1061 : Int) ≤ 372 by omega))
      have h374 : pow2Z 374 = 4 * pow2Z 372 := by
        have a1 : pow2Z 374 = 2 * pow2Z 373 := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z 373 = 2 * pow2Z 372 := by rw [← pow2Z_add_one]; rfl
        grind
      rw [h374]; grind
    grind
  have hδrm : l0LeafDeltaRMax R ≤ pow2Z 377 := by
    unfold l0LeafDeltaRMax
    have h12 : (12 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; decide
    have hMrTight : R.M_r ≤ (3 / 2) * pow2Z 412 := by
      unfold BwenBoxRegime.M_r
      have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hp12 hMXb (c := 212) (by omega)
      have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.hMβ h1 hMβb
        (c := 412) (by omega)
      have hyHalf : R.M_y ≤ (1 / 2) * pow2Z 412 := by
        have := Rat.le_trans hMyb (pow2Z_le_of_le (show (200 : Int) ≤ 411 by omega))
        have h412 : pow2Z 412 = 2 * pow2Z 411 := by rw [← pow2Z_add_one]; rfl
        rw [h412]; grind
      grind
    have h1 : 24 * (p : Rat) * u64 * R.M_r ≤ (9 / 16) * pow2Z 377 := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))
        R.M_r_nonneg hpu hMrTight
      have hprod : pow2Z (-41) * ((3 / 2) * pow2Z 412) = (3 / 2) * pow2Z 371 := by
        have : pow2Z (-41) * pow2Z 412 = pow2Z 371 := by rw [← pow2Z_add]; rfl
        grind
      have h377 : pow2Z 377 = 64 * pow2Z 371 := by
        have : pow2Z 377 = pow2Z 6 * pow2Z 371 := by rw [← pow2Z_add]; rfl
        rw [this, pow2Z_6_eq]
      rw [hprod] at hm; rw [h377]; grind
    have h2 : 12 * (p : Rat) * eta64 ≤ (1 / 16) * pow2Z 377 := by
      have ha := pow2Z_mul_le (by decide : (0 : Rat) ≤ 12)
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)) h12 hpeta
        (c := -1059) (by omega)
      have hb := Rat.le_trans ha (pow2Z_le_of_le (show (-1059 : Int) ≤ 373 by omega))
      have h377 : pow2Z 377 = 16 * pow2Z 373 := by
        have : pow2Z 377 = pow2Z 4 * pow2Z 373 := by rw [← pow2Z_add]; rfl
        rw [this, pow2Z_4_eq]
      rw [h377]; grind
    have hpos377 := pow2Z_pos 377; grind
  have hmrh : l0LeafMrHat R ≤ pow2Z 414 :=
    pow2Z_sum_le hMr hδrm (k := 413) (c := 414) (by omega) (by omega) (by omega)
  have hδcol : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have ha := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) (by omega)
    have hb := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos)) (ratSq_nonneg R.M_X) ha hMX2 (c := 387) (by omega)
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by
      have := pow2Z_two_mul_le hb (c := 388) (by omega); grind
    exact pow2Z_sum_le h1 hneta (k := 388) (c := 389) (by omega) (by omega) (by omega)
  have hMg : R.M_g ≤ pow2Z 634 := by
    unfold BwenBoxRegime.M_g
    have h1 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X)) R.hMβ
      hnMX2 hMβb (c := 620) (by omega)
    have h2a := pow2Z_mul_le Rat.natCast_nonneg R.hMX hn20 hMXb (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.M_r_nonneg h2a hMr
      (c := 633) (by omega)
    exact pow2Z_sum_le h1 h2 (k := 633) (c := 634) (by omega) (by omega) (by omega)
  have hdd : l0LeafDeltaDot R ≤ pow2Z 603 := by
    unfold l0LeafDeltaDot
    have ha := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) (by omega)
    have hb := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos)) R.hMX ha hMXb (c := 187) (by omega)
    have hc := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)) R.hMX) (l0LeafMrHat_nonneg R)
      hb hmrh (c := 601) (by omega)
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R ≤ pow2Z 602 := by
      have := pow2Z_two_mul_le hc (c := 602) (by omega); grind
    exact pow2Z_sum_le h1 hneta (k := 602) (c := 603) (by omega) (by omega) (by omega)
  have hdr : l0LeafDeltaDrift R ≤ pow2Z 597 := by
    unfold l0LeafDeltaDrift
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hn20 hMXb (c := 220) (by omega)
    have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
      unfold l0LeafDeltaRMax
      have a1 := Rat.mul_nonneg (Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 24 * (p : Rat))
        (Rat.le_of_lt u64_pos)) R.M_r_nonneg
      have a2 := Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 12 * (p : Rat))
        (Rat.le_of_lt eta64_pos)
      grind
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) hδrmNN h1 hδrm
      (c := 597) (by omega)
  have hdg : R.δ_diag ≤ pow2Z 591 := by
    unfold BwenBoxRegime.δ_diag
    have h1u : 1 + u64 ≤ pow2Z 1 := by
      rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; have := u64_le_half; grind
    have ha := pow2Z_mul_le (by have := u64_pos; grind) R.δ_col_nonneg h1u hδcol
      (c := 390) (by omega)
    have h1 := pow2Z_mul_le (Rat.mul_nonneg (by have := u64_pos; grind) R.δ_col_nonneg) R.hMβ
      ha hMβb (c := 590) (by omega)
    have h2a := pow2Z_mul_le (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X)) u64_le_pow2Z hnMX2
      (c := 367) (by omega)
    have h2b := pow2Z_mul_le (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X))) R.hMβ h2a hMβb
      (c := 567) (by omega)
    have h2 : u64 * (n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 567 := by grind
    have h23 := pow2Z_sum_le h2 eta64_le_pow2Z (k := 567) (c := 568)
      (by omega) (by omega) (by omega)
    have htot := pow2Z_sum_le h1 h23 (k := 590) (c := 591) (by omega) (by omega) (by omega)
    grind
  have hsum : l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag ≤ pow2Z 607 := by
    have h12 := pow2Z_sum_le hdd hdr (k := 603) (c := 604) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h12 hdg (k := 604) (c := 607) (by omega) (by omega) (by omega)
  have hdc : l0LeafDeltaC R ≤ pow2Z 609 := by
    unfold l0LeafDeltaC
    have h1u : 1 + u64 ≤ pow2Z 1 := by
      rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; have := u64_le_half; grind
    have hnn : 0 ≤ l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag := by
      have ha : 0 ≤ l0LeafDeltaDot R := by
        unfold l0LeafDeltaDot
        have a1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX) (l0LeafMrHat_nonneg R)
        have a2 := Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.le_of_lt eta64_pos)
        grind
      have hb : 0 ≤ l0LeafDeltaDrift R := by
        unfold l0LeafDeltaDrift l0LeafDeltaRMax
        have a1 := Rat.mul_nonneg (Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 24 * (p : Rat))
          (Rat.le_of_lt u64_pos)) R.M_r_nonneg
        have a2 := Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 12 * (p : Rat))
          (Rat.le_of_lt eta64_pos)
        exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX)
          (by grind : 0 ≤ 24 * (p : Rat) * u64 * R.M_r + 12 * (p : Rat) * eta64)
      have hc : 0 ≤ R.δ_diag := by
        unfold BwenBoxRegime.δ_diag
        have a1 := Rat.mul_nonneg
          (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) R.δ_col_nonneg) R.hMβ
        have a2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := n))) (ratSq_nonneg R.M_X)) R.hMβ
        have := eta64_pos; grind
      grind
    have h1 := pow2Z_mul_le (by have := u64_pos; grind) hnn h1u hsum (c := 608) (by omega)
    have h2 := pow2Z_mul_le (Rat.le_of_lt u64_pos) R.M_g_nonneg u64_le_pow2Z hMg
      (c := 581) (by omega)
    exact pow2Z_sum_le h1 h2 (k := 608) (c := 609) (by omega) (by omega) (by omega)
  have hMgdc : R.M_g + l0LeafDeltaC R ≤ pow2Z 635 :=
    pow2Z_sum_le hMg hdc (k := 634) (c := 635) (by omega) (by omega) (by omega)
  exact ⟨hMr, hδ0, hδrm, hmrh, hnMX2, hcmax, hδcol, hMg, hsum, hdc, hMgdc⟩

/-! ## 3. Pure Step Lemmas for `half_conj_hi`, `leaf_primal_upper`, & `leaf_dual_lower` -/

/-- Exact soundness for the endpoint branch (`barC ≥ rho * b`) of `bwen_l0_vsolv_half_conj_hi`. -/
theorem half_conj_end_ineq {c barC rho b x : Rat}
    (hρ : 0 < rho) (hc : c ≤ barC) (hrb : rho * b ≤ barC) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (rho / 2) * ratSq x ≤ barC * b - (rho / 2) * ratSq b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hx0
  have hdiff : (barC * b - (rho / 2) * ratSq b) - (barC * x - (rho / 2) * ratSq x) =
      (b - x) * (barC - rho * b) + (rho / 2) * ratSq (b - x) := by
    unfold ratSq; grind
  have ha := Rat.mul_nonneg (by grind : 0 ≤ b - x) (by grind : 0 ≤ barC - rho * b)
  have hb := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2))
    (ratSq_nonneg (b - x))
  grind

/-- Exact soundness for the interior quadratic branch (`barC^2 / (2 * rho)`) of `half_conj_hi`. -/
theorem half_conj_quad_ineq {c barC rho x : Rat}
    (hρ : 0 < rho) (hc : c ≤ barC) (hx0 : 0 ≤ x) :
    c * x - (rho / 2) * ratSq x ≤ ratSq barC / (2 * rho) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hx0
  have hsq := ratSq_nonneg (barC - rho * x)
  have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * rho)
  have halg : ratSq (barC - rho * x) / (2 * rho) =
      ratSq barC / (2 * rho) - (barC * x - (rho / 2) * ratSq x) := by
    unfold ratSq; have : rho ≠ 0 := by grind
    grind
  grind

/-- Tightness & no-overflow of `bwen_l0_vsolv_half_conj_hi`'s endpoint branch (`barC ≥ rb_hi`). -/
theorem half_conj_end_tight {barC rhoJ b rLin rB2 rRb2 rQ rOut : BitVec 64}
    {M_ρ M_β M_bar : Rat}
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true) (hbF : f64IsFinite b = true)
    (hbarPos : 0 < f64ValRat barC) (hrhoPos : 0 < f64ValRat rhoJ)
    (hrhoLe : f64ValRat rhoJ ≤ M_ρ) (hMρ : M_ρ ≤ pow2Z 200)
    (hbPos : 0 < f64ValRat b) (hbLe : f64ValRat b ≤ M_β) (hMβ : M_β ≤ pow2Z 200)
    (hbarLe : (f64ValRat barC).abs ≤ M_bar) (hMbar : M_bar ≤ pow2Z 645)
    (hrbLe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat barC)
    (hLin : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d barC)
      (unpackFloat .d b)) rLin)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d b)
      (unpackFloat .d b)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ)
      (unpackFloat .d (ivNextDn rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d 0x3FE0000000000000#64)
      (unpackFloat .d (ivNextDn rRb2))) rQ)
    (hOut : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d (ivNextUp rLin))
      (unpackFloat .d (ivNextDn rQ))) rOut) :
    let M_lin := M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β
    f64IsFinite (ivNextUp rOut) = true ∧ 0 ≤ f64ValRat (ivNextUp rOut) ∧
    f64ValRat (ivNextUp rOut) ≤
      l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) +
        (32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64) := by
  intro M_lin
  have hMρNN : 0 ≤ M_ρ := Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoLe
  have hMβNN : 0 ≤ M_β := Rat.le_trans (Rat.le_of_lt hbPos) hbLe
  have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarLe
  have hbarAbs : (f64ValRat barC).abs = f64ValRat barC := by
    rw [rat_abs_eq]; simp [Rat.le_of_lt hbarPos]
  have hlinNN : 0 ≤ f64ValRat barC * f64ValRat b :=
    Rat.mul_nonneg (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbPos)
  have hlinLeM : f64ValRat barC * f64ValRat b ≤ M_bar * M_β :=
    rat_mul_le_mul (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbPos) (hbarAbs ▸ hbarLe) hbLe
  have hlinBd : (f64ValRat barC * f64ValRat b).abs ≤ pow2Z 845 := by
    rw [rat_abs_eq, ite_eq_left hlinNN]
    exact Rat.le_trans hlinLeM (pow2Z_mul_le hMbarNN hMβNN hMbar hMβ (c := 845) (by omega))
  have ⟨hlinF, hlinLo, hlinHi⟩ :=
    ivNextUp_fmul_tight hbarF hbF hLin (Rat.le_trans hlinBd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hlinNN] at hlinHi
  have hb2NN : 0 ≤ f64ValRat b * f64ValRat b := ratSq_nonneg _
  have hb2LeM : ratSq (f64ValRat b) ≤ ratSq M_β :=
    rat_mul_le_mul (Rat.le_of_lt hbPos) (Rat.le_of_lt hbPos) hbLe hbLe
  have hb2Bd : (f64ValRat b * f64ValRat b).abs ≤ pow2Z 400 := by
    rw [rat_abs_eq, ite_eq_left hb2NN]
    exact Rat.le_trans hb2LeM (pow2Z_mul_le hMβNN hMβNN hMβ hMβ (c := 400) (by omega))
  have ⟨hb2F, hb2Hi, hb2Lo⟩ :=
    ivNextDn_fmul_tight hbF hbF hB2 (Rat.le_trans hb2Bd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hb2NN] at hb2Lo
  have hb2Abs : (f64ValRat (ivNextDn rB2)).abs ≤ pow2Z 401 := by
    have h1 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 4 * u64) hb2NN
      (show 4 * u64 ≤ pow2Z (-51) by
        unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
        grind) (Rat.le_trans hb2LeM (pow2Z_mul_le hMβNN hMβNN hMβ hMβ (c := 400) (by omega)))
      (c := 349) (by omega)
    have h2 := pow2Z_sum_le h1 (show 4 * eta64 ≤ pow2Z (-1073) by
      unfold eta64; have a1 : pow2Z (-1073) = 2 * pow2Z (-1074) := by rw [← pow2Z_add_one]; rfl
      have a2 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
      grind) (k := 349) (c := 350) (by omega) (by omega) (by omega)
    have h3 : (f64ValRat b * f64ValRat b) ≤ pow2Z 400 :=
      Rat.le_trans hb2LeM (pow2Z_mul_le hMβNN hMβNN hMβ hMβ (c := 400) (by omega))
    have h4 := pow2Z_sum_le h3 h2 (k := 400) (c := 401) (by omega) (by omega) (by omega)
    rw [rat_abs_le_iff]; constructor <;> grind
  have hrb2Bd : (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤ pow2Z 601 := by
    rw [rat_abs_mul, rat_abs_eq (f64ValRat rhoJ), ite_eq_left (Rat.le_of_lt hrhoPos)]
    exact pow2Z_mul_le (Rat.le_of_lt hrhoPos) (rat_abs_nonneg _) (Rat.le_trans hrhoLe hMρ) hb2Abs
      (c := 601) (by omega)
  have ⟨hrb2F, hrb2Hi, hrb2Lo⟩ :=
    ivNextDn_fmul_tight hrhoF hb2F hRb2 (Rat.le_trans hrb2Bd (pow2Z_le_of_le (by omega)))
  have hrb2Abs : (f64ValRat (ivNextDn rRb2)).abs ≤ pow2Z 602 := by
    have h4uLe51 : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
    have h4eLe : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
    have h1 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 4 * u64) (rat_abs_nonneg _)
      h4uLe51 hrb2Bd (c := 550) (by omega)
    have h2 := pow2Z_sum_le h1 h4eLe (k := 550) (c := 551)
      (by omega) (by omega) (by omega)
    have h3 := pow2Z_sum_le hrb2Bd h2 (k := 601) (c := 602) (by omega) (by omega) (by omega)
    have hpos551 := pow2Z_pos 551
    have hneg : -(f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤
        f64ValRat rhoJ * f64ValRat (ivNextDn rB2) := by
      have := (rat_abs_le_iff (x := f64ValRat rhoJ * f64ValRat (ivNextDn rB2))
        (b := (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs)).mp Rat.le_refl
      exact this.1
    have hpos : f64ValRat rhoJ * f64ValRat (ivNextDn rB2) ≤
        (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs := by
      have := (rat_abs_le_iff (x := f64ValRat rhoJ * f64ValRat (ivNextDn rB2))
        (b := (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs)).mp Rat.le_refl
      exact this.2
    have h4uNN := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (rat_abs_nonneg (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)))
    have := eta64_pos
    rw [rat_abs_le_iff]; constructor <;> grind
  have hHalfF : f64IsFinite 0x3FE0000000000000#64 = true := by decide
  have hqBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextDn rRb2)).abs ≤ pow2Z 602 := by
    rw [f64ValRat_half, rat_abs_mul, rat_abs_half]
    have := pow2Z_pos 602; grind
  have ⟨hqF, hqHi, hqLo⟩ :=
    ivNextDn_fmul_tight hHalfF hrb2F hQ (Rat.le_trans hqBd (pow2Z_le_of_le (by omega)))
  rw [f64ValRat_half] at hqHi hqLo
  -- Bound `q_lo ≥ (rho/2) b^2 - err_q` cleanly using `M_ρ * b^2 ≤ M_ρ * M_β^2`:
  have hρb2Le : f64ValRat rhoJ * ratSq (f64ValRat b) ≤ M_ρ * ratSq M_β :=
    rat_mul_le_mul (Rat.le_of_lt hrhoPos) (ratSq_nonneg _) hrhoLe hb2LeM
  have hρb2NN : 0 ≤ f64ValRat rhoJ * ratSq (f64ValRat b) :=
    Rat.mul_nonneg (Rat.le_of_lt hrhoPos) (ratSq_nonneg _)
  have h4uLe : 4 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have hqLoExact : (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) -
      (16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((7 / 2) * M_ρ + 10) * eta64) ≤
      f64ValRat (ivNextDn rQ) := by
    have hmulB2 := Rat.mul_le_mul_of_nonneg_left hb2Lo (Rat.le_of_lt hrhoPos)
    have hmulB2Hi := Rat.mul_le_mul_of_nonneg_left hb2Hi (Rat.le_of_lt hrhoPos)
    have hρb2Abs : (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤
        f64ValRat rhoJ * ratSq (f64ValRat b) + f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b) +
          4 * eta64) := by
      have hnn := Rat.mul_nonneg (Rat.le_of_lt hrhoPos)
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
              (ratSq_nonneg (f64ValRat b))
            have := eta64_pos; grind : 0 ≤ 4 * u64 * ratSq (f64ValRat b) + 4 * eta64)
      rw [rat_abs_le_iff]; constructor <;> unfold ratSq at * <;> grind
    have h4uRb2 : 4 * u64 * (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤
        5 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hρb2Abs (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h1 : 4 * u64 * (f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b))) ≤
          u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)) := by
        have hm := Rat.mul_le_mul_of_nonneg_right h4uLe
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hρb2NN)
        grind
      have h2 : 4 * u64 * (f64ValRat rhoJ * (4 * eta64)) ≤ M_ρ * eta64 := by
        have h16u : 16 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
        have hm := Rat.mul_le_mul_of_nonneg_right h16u
          (Rat.mul_nonneg hMρNN (Rat.le_of_lt eta64_pos))
        have hr := Rat.mul_le_mul_of_nonneg_right hrhoLe (Rat.le_of_lt eta64_pos)
        have hmul := Rat.mul_le_mul_of_nonneg_left hr (by have := u64_pos; grind : 0 ≤ 16 * u64)
        grind
      have h3 := Rat.mul_le_mul_of_nonneg_left hρb2Le (by have := u64_pos; grind : 0 ≤ 5 * u64)
      grind
    have hrb2Lo2 : f64ValRat rhoJ * ratSq (f64ValRat b) -
        (9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64) ≤ f64ValRat (ivNextDn rRb2) := by
      have hr1 := Rat.mul_le_mul_of_nonneg_left hρb2Le (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have hr2 := Rat.mul_le_mul_of_nonneg_right hrhoLe
        (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
      have halg : f64ValRat rhoJ * (f64ValRat b * f64ValRat b -
          (4 * u64 * (f64ValRat b * f64ValRat b) + 4 * eta64)) =
          f64ValRat rhoJ * ratSq (f64ValRat b) -
          4 * u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)) - f64ValRat rhoJ * (4 * eta64) := by
        unfold ratSq; grind
      rw [halg] at hmulB2; grind
    have hrb2Abs2 : (f64ValRat (ivNextDn rRb2)).abs ≤
        M_ρ * ratSq M_β + (9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64) := by
      have hnn1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 9 * u64)
        (Rat.mul_nonneg hMρNN (ratSq_nonneg M_β))
      have hnn2 := Rat.mul_nonneg (by grind : 0 ≤ 5 * M_ρ + 4) (Rat.le_of_lt eta64_pos)
      have hhiM : f64ValRat (ivNextDn rRb2) ≤ M_ρ * ratSq M_β := by
        unfold ratSq at hρb2Le ⊢; grind
      rw [rat_abs_le_iff]; constructor <;> grind
    have hqAbs : ((1 / 2) * f64ValRat (ivNextDn rRb2)).abs ≤
        (1 / 2) * M_ρ * ratSq M_β + (5 * u64 * (M_ρ * ratSq M_β) + (3 * M_ρ + 2) * eta64) := by
      rw [rat_abs_mul, rat_abs_half]
      have hnn1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρNN (ratSq_nonneg M_β))
      have hnn2 := Rat.mul_nonneg hMρNN (Rat.le_of_lt eta64_pos)
      have hnn3 := eta64_pos
      grind
    have h4uQ : 4 * u64 * ((1 / 2) * f64ValRat (ivNextDn rRb2)).abs ≤
        7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + (M_ρ + 1) * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hqAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h1 : 4 * u64 * (5 * u64 * (M_ρ * ratSq M_β)) ≤
          3 * u64 * ((1 / 2) * M_ρ * ratSq M_β) := by
        have h20 : 20 * u64 ≤ 3 / 2 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
        have hmul := Rat.mul_le_mul_of_nonneg_right h20
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρNN (ratSq_nonneg M_β)))
        grind
      have h2 : 4 * u64 * ((3 * M_ρ + 2) * eta64) ≤ (M_ρ + 1) * eta64 := by
        have h12u : 12 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
        have ha := Rat.mul_le_mul_of_nonneg_right h12u
          (Rat.mul_nonneg hMρNN (Rat.le_of_lt eta64_pos))
        have hb := Rat.mul_le_mul_of_nonneg_right (show 8 * u64 ≤ 1 by
          have := u64_mul_32_le_quarter; have := u64_pos; grind) (Rat.le_of_lt eta64_pos)
        grind
      grind
    have hMρEta := Rat.mul_nonneg hMρNN (Rat.le_of_lt eta64_pos)
    have hEta := eta64_pos
    have hnnU := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρNN (ratSq_nonneg M_β))
    grind
  have hdiffNN : 0 ≤ f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hrbLe (Rat.le_of_lt hbPos)
    have h2 : 0 ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrhoPos) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg _)
    unfold ratSq at h2 ⊢; grind
  have hdiffLo : 0 ≤ f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) := by
    have hqLe : f64ValRat (ivNextDn rQ) ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hb2Hi (Rat.le_of_lt hrhoPos)
      unfold ratSq; grind
    grind
  have hMlinNN : 0 ≤ M_lin := by
    dsimp only [M_lin]
    have h1 := Rat.mul_nonneg hMbarNN hMβNN
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
      (by decide : (0 : Rat) < 2)) hMρNN) (ratSq_nonneg M_β)
    grind
  have hMlinBd : M_lin ≤ pow2Z 846 := by
    dsimp only [M_lin]
    have h1 := pow2Z_mul_le hMbarNN hMβNN hMbar hMβ (c := 845) (by omega)
    have h2a := pow2Z_mul_le hMβNN hMβNN hMβ hMβ (c := 400) (by omega)
    have h2b := pow2Z_mul_le hMρNN (ratSq_nonneg M_β) hMρ h2a (c := 600) (by omega)
    have h2 : (1 / 2) * M_ρ * ratSq M_β ≤ pow2Z 600 := by
      have := pow2Z_pos 600; grind
    exact pow2Z_sum_le h1 h2 (k := 845) (c := 846) (by omega) (by omega) (by omega)
  have hdiffHi : f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) ≤
      (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
      (20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hlinLeM (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h2 : (1 / 2) * M_ρ * ratSq M_β ≤ M_lin := by
      dsimp only [M_lin]; have := Rat.mul_nonneg hMbarNN hMβNN; grind
    have h3 : M_bar * M_β ≤ M_lin := by
      dsimp only [M_lin]
      have := Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
        (by decide : (0 : Rat) < 2)) hMρNN) (ratSq_nonneg M_β)
      grind
    have h4 := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 16 * u64)
    have h5 := Rat.mul_le_mul_of_nonneg_left h3 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hdiffLeM : f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) ≤
      M_lin + (20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64) := by
    have h0 : 0 ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrhoPos) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg _)
    have h3 : M_bar * M_β ≤ M_lin := by
      dsimp only [M_lin]
      have := Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
        (by decide : (0 : Rat) < 2)) hMρNN) (ratSq_nonneg M_β)
      grind
    grind
  have hdiffBd : (f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ)).abs ≤ pow2Z 847 := by
    rw [rat_abs_eq, ite_eq_left hdiffLo]
    have h20u : 20 * u64 ≤ 1 / 2 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right h20u hMlinNN
    have h2 : ((7 / 2) * M_ρ + 14) * eta64 ≤ pow2Z (-870) := by
      have ha : (7 / 2) * M_ρ + 14 ≤ pow2Z 203 := by
        have h4m : (7 / 2) * M_ρ ≤ pow2Z 202 := by
          have := pow2Z_two_mul_le hMρ (c := 201) (by omega)
          have := pow2Z_two_mul_le this (c := 202) (by omega); grind
        have h14 : (14 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; decide
        exact pow2Z_sum_le h4m h14 (k := 202) (c := 203) (by omega) (by omega) (by omega)
      exact pow2Z_mul_le (by grind) (Rat.le_of_lt eta64_pos) ha eta64_le_pow2Z
        (c := -870) (by omega)
    have h3 : M_lin + 20 * u64 * M_lin ≤ (3 / 2) * pow2Z 846 := by grind
    have h4 : ((7 / 2) * M_ρ + 14) * eta64 ≤ (1 / 2) * pow2Z 846 := by
      have := Rat.le_trans h2 (pow2Z_le_of_le (show (-870 : Int) ≤ 845 by omega))
      have : pow2Z 846 = 2 * pow2Z 845 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h847 : pow2Z 847 = 2 * pow2Z 846 := by rw [← pow2Z_add_one]; rfl
    rw [h847]; grind
  have ⟨houtF, houtLo, houtHi⟩ :=
    ivNextUp_fsub_tight hlinF hqF hOut (Rat.le_trans hdiffBd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hdiffLo] at houtHi
  have h4uOut : 4 * u64 * (f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ)) ≤
      12 * u64 * M_lin + ((1 / 2) * M_ρ + 14) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hdiffLeM (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 : 4 * u64 * (20 * u64 * M_lin) ≤ 8 * u64 * M_lin := by
      have h20 : 20 * u64 ≤ 2 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have := Rat.mul_le_mul_of_nonneg_right h20
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMlinNN)
      grind
    have h2 : 4 * u64 * (((7 / 2) * M_ρ + 14) * eta64) ≤ ((1 / 2) * M_ρ + 14) * eta64 := by
      have h14u : 14 * u64 ≤ 1 / 2 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have ha := Rat.mul_le_mul_of_nonneg_right h14u (Rat.mul_nonneg hMρNN (Rat.le_of_lt eta64_pos))
      have hb := Rat.mul_le_mul_of_nonneg_right (show 4 * u64 ≤ 1 by grind)
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 14) (Rat.le_of_lt eta64_pos))
      grind
    grind
  have hexact : l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) =
      f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
    unfold l0HalfConjExact
    have hnot : ¬(f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) := by grind
    simp [hnot, hrbLe]
  rw [hexact]
  refine ⟨houtF, by grind, ?_⟩
  have hEta := eta64_pos; grind

/-- Tightness & no-overflow of `bwen_l0_vsolv_half_conj_hi`'s interior branch
(`0 < barC < rb_hi`). -/
theorem half_conj_int_tight {barC rhoJ b rTwoRho rC2 rOut : BitVec 64}
    {ρMin M_ρ M_β : Rat}
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbarPos : 0 < f64ValRat barC) (hbPos : 0 < f64ValRat b)
    (hρMinPos : 0 < ρMin) (hρMin200 : pow2Z (-200) ≤ ρMin)
    (hrhoLo : ρMin ≤ f64ValRat rhoJ) (hrhoLe : f64ValRat rhoJ ≤ M_ρ) (hMρ : M_ρ ≤ pow2Z 200)
    (hbLe : f64ValRat b ≤ M_β) (hMβ : M_β ≤ pow2Z 200)
    (hbarLtRbHi : f64ValRat barC ≤
      f64ValRat rhoJ * f64ValRat b + 4 * u64 * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64)
    (hTwoRho : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4000000000000000#64) (unpackFloat .d rhoJ)) rTwoRho)
    (hC2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d barC) (unpackFloat .d barC)) rC2)
    (hOut : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d (ivNextUp rC2)) (unpackFloat .d (ivNextDn rTwoRho))) rOut) :
    let M_rb := M_ρ * M_β
    let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin)
    let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin
    let intErr := 32 * u64 * M_int + (32 + 4 / ρMin) * eta64
    f64IsFinite (ivNextDn rTwoRho) = true ∧ 0 < f64ValRat (ivNextDn rTwoRho) ∧
    f64IsFinite (ivNextUp rOut) = true ∧ 0 ≤ f64ValRat (ivNextUp rOut) ∧
    f64ValRat (ivNextUp rOut) ≤
      l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) + bdyErr + intErr := by
  intro M_rb bdyErr M_int intErr
  have hrhoPos : 0 < f64ValRat rhoJ := rat_lt_of_lt_of_le hρMinPos hrhoLo
  have hMρNN : 0 ≤ M_ρ := Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoLe
  have hMβNN : 0 ≤ M_β := Rat.le_trans (Rat.le_of_lt hbPos) hbLe
  have hMrbNN : 0 ≤ M_rb := Rat.mul_nonneg hMρNN hMβNN
  have hMrbBd : M_rb ≤ pow2Z 400 := pow2Z_mul_le hMρNN hMβNN hMρ hMβ (c := 400) (by omega)
  have hrbLeMrb : f64ValRat rhoJ * f64ValRat b ≤ M_rb :=
    rat_mul_le_mul (Rat.le_of_lt hrhoPos) (Rat.le_of_lt hbPos) hrhoLe hbLe
  have hbarLeTop : f64ValRat barC ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hrbLeMrb (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hTopBd : M_rb + 4 * u64 * M_rb + 4 * eta64 ≤ pow2Z 401 := by
    have h1 : 4 * u64 * M_rb ≤ (1 / 2) * pow2Z 400 := by
      have h4u : 4 * u64 ≤ 1 / 2 := by
        have : 4 * u64 = pow2Z (-51) := by
          unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
          have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
          grind
        rw [this, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      exact rat_mul_le_mul (by have := u64_pos; grind) hMrbNN h4u hMrbBd
    have h2 : 4 * eta64 ≤ (1 / 2) * pow2Z 400 := by
      have ha : 4 * eta64 ≤ pow2Z (-1073) := by
        unfold eta64; have a1 : pow2Z (-1073) = 2 * pow2Z (-1074) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
        grind
      have hb := Rat.le_trans ha (pow2Z_le_of_le (show (-1073 : Int) ≤ 399 by omega))
      have : pow2Z 400 = 2 * pow2Z 399 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h401 : pow2Z 401 = 2 * pow2Z 400 := by rw [← pow2Z_add_one]; rfl
    rw [h401]; grind
  -- 1. `two_rho_lo = ivNextDn (2.0 * rhoJ)`
  have hTwoF : f64IsFinite 0x4000000000000000#64 = true := by decide
  have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤ pow2Z 201 := by
    rw [f64ValRat_two, rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)]
    exact pow2Z_two_mul_le (Rat.le_trans hrhoLe hMρ) (c := 201) (by omega)
  have ⟨h2rF, h2rHi, h2rLo⟩ :=
    ivNextDn_fmul_tight hTwoF hrhoF hTwoRho (Rat.le_trans h2rBd (pow2Z_le_of_le (by omega)))
  rw [f64ValRat_two] at h2rHi h2rLo
  rw [rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)] at h2rLo
  have h4etaLeU : 4 * eta64 ≤ u64 * (2 * f64ValRat rhoJ) := by
    have hb : pow2Z (-253) ≤ u64 * (2 * f64ValRat rhoJ) := by
      have h1 : pow2Z (-253) = u64 * pow2Z (-200) := by unfold u64; rw [← pow2Z_add]; rfl
      rw [h1]
      exact Rat.mul_le_mul_of_nonneg_left (by grind : pow2Z (-200) ≤ 2 * f64ValRat rhoJ)
        (Rat.le_of_lt u64_pos)
    rw [four_eta64_eq]
    exact Rat.le_trans (pow2Z_le_of_le (show (-1073 : Int) ≤ -253 by omega)) hb
  have h2rGe : (1 - 5 * u64) * (2 * f64ValRat rhoJ) ≤ f64ValRat (ivNextDn rTwoRho) := by grind
  have h5uLe : 5 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h2rGeRho : f64ValRat rhoJ ≤ f64ValRat (ivNextDn rTwoRho) := by
    have hm := Rat.mul_le_mul_of_nonneg_right (show (1 / 2 : Rat) ≤ 1 - 5 * u64 by grind)
      (by grind : 0 ≤ 2 * f64ValRat rhoJ)
    grind
  have h2rPos : 0 < f64ValRat (ivNextDn rTwoRho) := rat_lt_of_lt_of_le hrhoPos h2rGeRho
  -- 2. `c2_hi = ivNextUp (barC * barC)`
  have hbarSqNN : 0 ≤ f64ValRat barC * f64ValRat barC :=
    Rat.mul_nonneg (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbarPos)
  have hc2SqLe : ratSq (f64ValRat barC) ≤ ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) :=
    rat_mul_le_mul (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbarPos) hbarLeTop hbarLeTop
  have hc2Bd : (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 802 := by
    rw [rat_abs_eq, ite_eq_left hbarSqNN]
    have hTopNN : 0 ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrbNN
      have := eta64_pos; grind
    exact Rat.le_trans hc2SqLe (pow2Z_mul_le hTopNN hTopNN hTopBd hTopBd (c := 802) (by omega))
  have ⟨hc2F, hc2Lo, hc2Hi⟩ :=
    ivNextUp_fmul_tight hbarF hbarF hC2 (Rat.le_trans hc2Bd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hbarSqNN] at hc2Hi
  have hc2NN : 0 ≤ f64ValRat (ivNextUp rC2) := Rat.le_trans hbarSqNN hc2Lo
  -- 3. `out = ivNextUp (c2_hi / two_rho_lo)`
  have hqNN : 0 ≤ f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho) :=
    rat_div_nonneg hc2NN h2rPos
  have hqBd : (f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho)).abs ≤ pow2Z 1003 := by
    rw [rat_abs_eq, ite_eq_left hqNN, rat_div_le_iff h2rPos]
    have hc2Le803 : f64ValRat (ivNextUp rC2) ≤ pow2Z 803 := by
      have h1 : (1 + 4 * u64) * (f64ValRat barC * f64ValRat barC) ≤ (3 / 2) * pow2Z 802 := by
        have h1u : 1 + 4 * u64 ≤ 3 / 2 := by grind
        have hsq : f64ValRat barC * f64ValRat barC ≤ pow2Z 802 := by
          rw [rat_abs_eq, ite_eq_left hbarSqNN] at hc2Bd; exact hc2Bd
        exact rat_mul_le_mul (by have := u64_pos; grind) hbarSqNN h1u hsq
      have h2 : 4 * eta64 ≤ (1 / 2) * pow2Z 802 := by
        have hb : 4 * eta64 ≤ pow2Z 801 := by
          rw [four_eta64_eq]; exact pow2Z_le_of_le (show (-1073 : Int) ≤ 801 by omega)
        have : pow2Z 802 = 2 * pow2Z 801 := by rw [← pow2Z_add_one]; rfl
        rw [this]; grind
      have h803 : pow2Z 803 = 2 * pow2Z 802 := by rw [← pow2Z_add_one]; rfl
      rw [h803]; grind
    have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 1003)) (Rat.le_of_lt (pow2Z_pos (-200)))
      Rat.le_refl (Rat.le_trans hρMin200 (Rat.le_trans hrhoLo h2rGeRho))
    rw [← pow2Z_add, show (1003 : Int) + -200 = 803 by omega] at hmul
    exact Rat.le_trans hc2Le803 hmul
  have ⟨houtF, houtLo, houtHi⟩ :=
    ivNextUp_fdiv_tight hc2F h2rF (by grind) hOut (Rat.le_trans hqBd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hqNN] at houtHi
  -- 4. Tightness: `c2_hi / two_rho_lo ≤ barC^2 / (2 * rhoJ) + 16*u64*M_int + (3/ρMin)*eta64`
  have hinv : 1 / f64ValRat (ivNextDn rTwoRho) ≤ (1 + 10 * u64) / (2 * f64ValRat rhoJ) := by
    have h1 := rat_one_div_le_one_div (rat_mul_pos (by grind : 0 < 1 - 5 * u64)
      (by grind : 0 < 2 * f64ValRat rhoJ)) h2rGe
    have h2 : 1 / ((1 - 5 * u64) * (2 * f64ValRat rhoJ)) ≤
        (1 + 10 * u64) / (2 * f64ValRat rhoJ) := by
      rw [rat_div_le_iff (rat_mul_pos (by grind : 0 < 1 - 5 * u64)
        (by grind : 0 < 2 * f64ValRat rhoJ))]
      have hne : 2 * f64ValRat rhoJ ≠ 0 := by grind
      have heq : (1 + 10 * u64) / (2 * f64ValRat rhoJ) *
          ((1 - 5 * u64) * (2 * f64ValRat rhoJ)) =
          (1 + 10 * u64) * (1 - 5 * u64) := by grind
      rw [heq]
      have hsq := Rat.mul_le_mul_of_nonneg_left (show 10 * u64 ≤ 1 by grind)
        (by have := u64_pos; grind : 0 ≤ 5 * u64)
      grind
    exact Rat.le_trans h1 h2
  have hdivTight : f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho) ≤
      ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) +
        (16 * u64 * M_int + (3 / ρMin) * eta64) := by
    have hq1 : f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho) =
        f64ValRat (ivNextUp rC2) * (1 / f64ValRat (ivNextDn rTwoRho)) := by grind
    rw [hq1]
    have hmul1 := Rat.mul_le_mul_of_nonneg_left hinv hc2NN
    have hmul2 := Rat.mul_le_mul_of_nonneg_right hc2Hi
      (rat_div_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 10 * u64)
        (by grind : 0 < 2 * f64ValRat rhoJ))
    have hle1 : f64ValRat (ivNextUp rC2) * (1 / f64ValRat (ivNextDn rTwoRho)) ≤
        (ratSq (f64ValRat barC) * (1 + 4 * u64) + 4 * eta64) *
          ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) := by
      unfold ratSq; grind
    have hsqDiv : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ M_int := by
      dsimp only [M_int]
      have h1 := rat_div_le_div_of_nonneg_right hc2SqLe (by grind : 0 < 2 * f64ValRat rhoJ)
      have hinv2 := rat_one_div_le_one_div hρMinPos (by grind : ρMin ≤ 2 * f64ValRat rhoJ)
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv2
        (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64))
      have he1 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) * (1 / (2 * f64ValRat rhoJ)) =
          ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / (2 * f64ValRat rhoJ) := by grind
      have he2 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) * (1 / ρMin) =
          ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin := by grind
      rw [he1, he2] at h2; exact Rat.le_trans h1 h2
    have hcoeff : (1 + 4 * u64) * (1 + 10 * u64) ≤ 1 + 16 * u64 := by
      have : 4 * u64 * (10 * u64) ≤ 2 * u64 := by
        have := Rat.mul_le_mul_of_nonneg_left (show 20 * u64 ≤ 1 by grind)
          (by have := u64_pos; grind : 0 ≤ 2 * u64)
        grind
      grind
    have hterm1 : (ratSq (f64ValRat barC) * (1 + 4 * u64)) *
        ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) ≤
        ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) + 16 * u64 * M_int := by
      have heq : (ratSq (f64ValRat barC) * (1 + 4 * u64)) *
          ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) =
          ((1 + 4 * u64) * (1 + 10 * u64)) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) := by
        grind
      rw [heq]
      have hm1 := Rat.mul_le_mul_of_nonneg_right hcoeff
        (rat_div_nonneg (ratSq_nonneg (f64ValRat barC)) (by grind : 0 < 2 * f64ValRat rhoJ))
      have hm2 := Rat.mul_le_mul_of_nonneg_left hsqDiv (by have := u64_pos; grind : 0 ≤ 16 * u64)
      grind
    have hterm2 : (4 * eta64) * ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) ≤ (3 / ρMin) * eta64 := by
      have h20u : 2 + 20 * u64 ≤ 3 := by grind
      have hinv1 := rat_one_div_le_one_div hρMinPos hrhoLo
      have hm := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 2 + 20 * u64)
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hrhoPos) h20u hinv1
      have he1 : (2 + 20 * u64) * (1 / f64ValRat rhoJ) =
          4 * (1 + 10 * u64) / (2 * f64ValRat rhoJ) := by
        have : f64ValRat rhoJ ≠ 0 := by grind
        grind
      have he2 : 3 * (1 / ρMin) = 3 / ρMin := by grind
      rw [he1, he2] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt eta64_pos)
      have he3 : (4 * eta64) * ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) =
          (4 * (1 + 10 * u64) / (2 * f64ValRat rhoJ)) * eta64 := by grind
      rwa [he3]
    grind
  -- 5. Combine with outer `ivNextUp` and compare `ratSq barC / (2 * rhoJ)` to `l0HalfConjExact`
  have hMintNN : 0 ≤ M_int := rat_div_nonneg (ratSq_nonneg _) hρMinPos
  have hsqDivLe : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ M_int := by
    dsimp only [M_int]
    have h1 := rat_div_le_div_of_nonneg_right hc2SqLe (by grind : 0 < 2 * f64ValRat rhoJ)
    have hinv2 := rat_one_div_le_one_div hρMinPos (by grind : ρMin ≤ 2 * f64ValRat rhoJ)
    have h2 := Rat.mul_le_mul_of_nonneg_left hinv2
      (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64))
    have he1 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) * (1 / (2 * f64ValRat rhoJ)) =
        ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / (2 * f64ValRat rhoJ) := by grind
    have he2 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) * (1 / ρMin) =
        ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin := by grind
    rw [he1, he2] at h2; exact Rat.le_trans h1 h2
  have h4uOut : 4 * u64 * (f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho)) ≤
      16 * u64 * M_int + (1 / ρMin) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (Rat.le_trans hdivTight (by grind : _ ≤ M_int + (16 * u64 * M_int + (3 / ρMin) * eta64)))
      (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 : 4 * u64 * (16 * u64 * M_int) ≤ 12 * u64 * M_int := by
      have := Rat.mul_le_mul_of_nonneg_right (show 16 * u64 ≤ 3 by grind)
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMintNN)
      grind
    have h2 : 4 * u64 * ((3 / ρMin) * eta64) ≤ (1 / ρMin) * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right (show 12 * u64 ≤ 1 by grind)
        (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρMinPos)
          (Rat.le_of_lt eta64_pos))
      grind
    grind
  have hbdyDiff : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
      l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) + bdyErr := by
    unfold l0HalfConjExact
    have hnot : ¬(f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) := by grind
    simp only [hnot, ↓reduceIte]
    by_cases hge : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat barC
    · simp only [hge, ↓reduceIte]
      have hid : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) -
          (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) =
          ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) / (2 * f64ValRat rhoJ) := by
        unfold ratSq; have : f64ValRat rhoJ ≠ 0 := by grind
        grind
      have hdiffLe : f64ValRat barC - f64ValRat rhoJ * f64ValRat b ≤
          4 * u64 * M_rb + 4 * eta64 := by
        have := Rat.mul_le_mul_of_nonneg_left hrbLeMrb (by have := u64_pos; grind : 0 ≤ 4 * u64)
        grind
      have hsqLe : ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) ≤
          ratSq (4 * u64 * M_rb + 4 * eta64) :=
        rat_mul_le_mul (by grind) (by grind) hdiffLe hdiffLe
      have hdivLe : ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) / (2 * f64ValRat rhoJ) ≤
          bdyErr := by
        dsimp only [bdyErr]
        have h1 := rat_div_le_div_of_nonneg_right hsqLe (by grind : 0 < 2 * f64ValRat rhoJ)
        have hinv2 := rat_one_div_le_one_div (by grind : 0 < 2 * ρMin)
          (by grind : 2 * ρMin ≤ 2 * f64ValRat rhoJ)
        have h2 := Rat.mul_le_mul_of_nonneg_left hinv2 (ratSq_nonneg (4 * u64 * M_rb + 4 * eta64))
        have he1 : ratSq (4 * u64 * M_rb + 4 * eta64) * (1 / (2 * f64ValRat rhoJ)) =
            ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * f64ValRat rhoJ) := by grind
        have he2 : ratSq (4 * u64 * M_rb + 4 * eta64) * (1 / (2 * ρMin)) =
            ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin) := by grind
        rw [he1, he2] at h2; exact Rat.le_trans h1 h2
      grind
    · simp only [hge, ↓reduceIte]
      have hbdyNN : 0 ≤ bdyErr := rat_div_nonneg (ratSq_nonneg _) (by grind)
      grind
  refine ⟨h2rF, h2rPos, houtF, Rat.le_trans hqNN houtLo, ?_⟩
  dsimp only [intErr]; have := eta64_pos; grind

/-- Generic signed interval accumulation step for `s_lo = ivNextDn(s_lo + ivNextDn(a * b))`
and `s_hi = ivNextUp(s_hi + ivNextUp(a * b))` (used by `leaf_primal_upper` rows & `leaf_dual_lower`
dot products). -/
theorem iv_signed_pair_step {sLo sHi a b pVal rLo rHi : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsLoF : f64IsFinite sLo = true) (hsHiF : f64IsFinite sHi = true)
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrLoRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sLo)
      (unpackFloat .d (ivNextDn pVal))) rLo)
    (hrHiRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sHi)
      (unpackFloat .d (ivNextUp pVal))) rHi)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld + f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevLo : exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat sLo)
    (hPrevLoU : f64ValRat sLo ≤ exactOld)
    (hPrevHiL : exactOld ≤ f64ValRat sHi)
    (hPrevHi : f64ValRat sHi ≤ exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64)) :
    let exactNew := exactOld + f64ValRat a * f64ValRat b
    f64IsFinite (ivNextDn pVal) = true ∧ f64IsFinite (ivNextUp pVal) = true ∧
    f64IsFinite (ivNextDn rLo) = true ∧ f64IsFinite (ivNextUp rHi) = true ∧
    exactNew - ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat (ivNextDn rLo) ∧
    f64ValRat (ivNextDn rLo) ≤ exactNew ∧
    exactNew ≤ f64ValRat (ivNextUp rHi) ∧
    f64ValRat (ivNextUp rHi) ≤ exactNew + ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) := by
  intro exactNew
  have ⟨hpDnF, hpDnU, hpDnL⟩ :=
    ivNextDn_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have ⟨hpUpF, hpUpL, hpUpU⟩ :=
    ivNextUp_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M :=
    Rat.mul_le_mul_of_nonneg_left hProd (by have := u64_pos; grind)
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hk20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hk20 h1
      (c := -1050) (by omega)
  have h4uLe : 4 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h4eta : 4 * eta64 ≤ pow2Z (-1073) := four_eta64_eq ▸ Rat.le_refl
  have hErrBound : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    have ha := Rat.mul_le_mul_of_nonneg_right hku hM0
    have hb := Rat.mul_le_mul_of_nonneg_right h4uLe hM0
    have hc := pow2Z_sum_le hkEta h4eta (k := -1050) (c := -1049) (by omega) (by omega) (by omega)
    grind
  have hsLoSumAbs : (f64ValRat sLo + f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hsHiSumAbs : (f64ValRat sHi + f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hSum901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 := by
    have h1 : (3 / 2) * M ≤ (3 / 2) * pow2Z 900 := by grind
    have h2 : pow2Z (-1049) ≤ (1 / 2) * pow2Z 900 := by
      have := pow2Z_le_of_le (show (-1049 : Int) ≤ 899 by omega)
      have : pow2Z 900 = 2 * pow2Z 899 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h901 : pow2Z 901 = 2 * pow2Z 900 := by rw [← pow2Z_add_one]; rfl
    rw [h901]; grind
  have ⟨hrLoF, hrLoU, hrLoL⟩ :=
    ivNextDn_fadd_tight hsLoF hpDnF hrLoRel
      (Rat.le_trans hsLoSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have ⟨hrHiF, hrHiL, hrHiU⟩ :=
    ivNextUp_fadd_tight hsHiF hpUpF hrHiRel
      (Rat.le_trans hsHiSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    have h1 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      have h4u : 4 * u64 = pow2Z (-51) := by
        unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [h4u, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have h4uLo := Rat.mul_le_mul_of_nonneg_left hsLoSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uHi := Rat.mul_le_mul_of_nonneg_left hsHiSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have hM_u := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hM0
  have hEta := eta64_pos
  refine ⟨hpDnF, hpUpF, hrLoF, hrHiF, ?_, ?_, ?_, ?_⟩ <;> dsimp only [exactNew] <;> grind

/-- Signed subtraction variant of `iv_signed_pair_step` (for `r_lo = ivNextDn(r_lo - p_hi)`,
`r_hi = ivNextUp(r_hi - p_lo)` in `leaf_primal_upper`). -/
theorem iv_signed_sub_pair_step {sLo sHi a b pVal rLo rHi : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsLoF : f64IsFinite sLo = true) (hsHiF : f64IsFinite sHi = true)
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrLoRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d sLo)
      (unpackFloat .d (ivNextUp pVal))) rLo)
    (hrHiRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d sHi)
      (unpackFloat .d (ivNextDn pVal))) rHi)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld - f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevLo : exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat sLo)
    (hPrevLoU : f64ValRat sLo ≤ exactOld)
    (hPrevHiL : exactOld ≤ f64ValRat sHi)
    (hPrevHi : f64ValRat sHi ≤ exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64)) :
    let exactNew := exactOld - f64ValRat a * f64ValRat b
    f64IsFinite (ivNextDn pVal) = true ∧ f64IsFinite (ivNextUp pVal) = true ∧
    f64IsFinite (ivNextDn rLo) = true ∧ f64IsFinite (ivNextUp rHi) = true ∧
    exactNew - ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat (ivNextDn rLo) ∧
    f64ValRat (ivNextDn rLo) ≤ exactNew ∧
    exactNew ≤ f64ValRat (ivNextUp rHi) ∧
    f64ValRat (ivNextUp rHi) ≤ exactNew + ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) := by
  intro exactNew
  have ⟨hpDnF, hpDnU, hpDnL⟩ :=
    ivNextDn_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have ⟨hpUpF, hpUpL, hpUpU⟩ :=
    ivNextUp_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M :=
    Rat.mul_le_mul_of_nonneg_left hProd (by have := u64_pos; grind)
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hk20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hk20 h1
      (c := -1050) (by omega)
  have h4uLe : 4 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h4eta : 4 * eta64 ≤ pow2Z (-1073) := four_eta64_eq ▸ Rat.le_refl
  have hErrBound : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    have ha := Rat.mul_le_mul_of_nonneg_right hku hM0
    have hb := Rat.mul_le_mul_of_nonneg_right h4uLe hM0
    have hc := pow2Z_sum_le hkEta h4eta (k := -1050) (c := -1049) (by omega) (by omega) (by omega)
    grind
  have hsLoSumAbs : (f64ValRat sLo - f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hsHiSumAbs : (f64ValRat sHi - f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hSum901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 := by
    have h1 : (3 / 2) * M ≤ (3 / 2) * pow2Z 900 := by grind
    have h2 : pow2Z (-1049) ≤ (1 / 2) * pow2Z 900 := by
      have := pow2Z_le_of_le (show (-1049 : Int) ≤ 899 by omega)
      have : pow2Z 900 = 2 * pow2Z 899 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h901 : pow2Z 901 = 2 * pow2Z 900 := by rw [← pow2Z_add_one]; rfl
    rw [h901]; grind
  have ⟨hrLoF, hrLoU, hrLoL⟩ :=
    ivNextDn_fsub_tight hsLoF hpUpF hrLoRel
      (Rat.le_trans hsLoSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have ⟨hrHiF, hrHiL, hrHiU⟩ :=
    ivNextUp_fsub_tight hsHiF hpDnF hrHiRel
      (Rat.le_trans hsHiSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    have h1 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      have h4u : 4 * u64 = pow2Z (-51) := by
        unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [h4u, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have h4uLo := Rat.mul_le_mul_of_nonneg_left hsLoSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uHi := Rat.mul_le_mul_of_nonneg_left hsHiSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have hM_u := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hM0
  have hEta := eta64_pos
  refine ⟨hpDnF, hpUpF, hrLoF, hrHiF, ?_, ?_, ?_, ?_⟩ <;> dsimp only [exactNew] <;> grind

/-- Generic nonnegative outward-upward accumulation step: `acc_{k+1} = ivNextUp(acc_k + termHi)`. -/
theorem iv_nonneg_sum_up_step {acc termHi r : BitVec 64}
    {exactOld term M termErr addErr : Rat} {k K : Nat}
    (haccF : f64IsFinite acc = true) (htermF : f64IsFinite termHi = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d acc)
      (unpackFloat .d termHi)) r)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 1018)
    (hex0 : 0 ≤ exactOld) (ht0 : 0 ≤ term) (hsumM : exactOld + term ≤ M)
    (htErr0 : 0 ≤ termErr) (haddErr : 8 * u64 * M + 8 * eta64 ≤ addErr)
    (hTotErr : (k : Rat) * (termErr + addErr) + termErr ≤ M)
    (hPrevL : exactOld ≤ f64ValRat acc)
    (hPrevU : f64ValRat acc ≤ exactOld + (k : Rat) * (termErr + addErr))
    (hTermL : term ≤ f64ValRat termHi) (hTermU : f64ValRat termHi ≤ term + termErr) :
    f64IsFinite (ivNextUp r) = true ∧
    exactOld + term ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤ exactOld + term + ((k + 1 : Nat) : Rat) * (termErr + addErr) := by
  have hsumNN : 0 ≤ f64ValRat acc + f64ValRat termHi := by grind
  have hsumLe2M : f64ValRat acc + f64ValRat termHi ≤ 2 * M := by grind
  have hsumAbs : (f64ValRat acc + f64ValRat termHi).abs ≤ pow2Z 1019 := by
    rw [rat_abs_eq, ite_eq_left hsumNN]
    exact Rat.le_trans hsumLe2M (pow2Z_two_mul_le hM (c := 1019) (by omega))
  have ⟨hupF, hupL, hupU⟩ :=
    ivNextUp_fadd_tight haccF htermF hrel (Rat.le_trans hsumAbs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hsumNN] at hupU
  have h4u := Rat.mul_le_mul_of_nonneg_left hsumLe2M (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have _ := hkLt; have _ := hK; have _ := hM0; have _ := htErr0; have := eta64_pos
  exact ⟨hupF, by grind, by grind⟩

/-- Generic nonnegative outward-downward accumulation step:
`acc_{k+1} = ivNextDn(acc_k + termLo)`. -/
theorem iv_nonneg_sum_dn_step {acc termLo r : BitVec 64}
    {exactOld term M : Rat} {k K : Nat}
    (haccF : f64IsFinite acc = true) (htermF : f64IsFinite termLo = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d acc)
      (unpackFloat .d termLo)) r)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 1018)
    (hex0 : 0 ≤ exactOld) (ht0 : 0 ≤ term) (hsumM : exactOld + term ≤ M)
    (hPrevL : exactOld - (k : Rat) * (8 * u64 * M + 8 * eta64) ≤ f64ValRat acc)
    (hPrevU : f64ValRat acc ≤ exactOld)
    (hTermEq : f64ValRat termLo = term) :
    f64IsFinite (ivNextDn r) = true ∧
    exactOld + term - ((k + 1 : Nat) : Rat) * (8 * u64 * M + 8 * eta64) ≤ f64ValRat (ivNextDn r) ∧
    f64ValRat (ivNextDn r) ≤ exactOld + term := by
  have hku : (k : Rat) * (8 * u64) ≤ 1 := by
    have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      unfold u64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hk20 h8u
      (c := -30) (by omega)
    exact Rat.le_trans h1 (pow2Z_zero ▸ pow2Z_le_of_le (by omega))
  have hkEta : (k : Rat) * (8 * eta64) ≤ pow2Z (-1052) := by
    have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
    have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
      unfold eta64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hk20 h8e
      (c := -1052) (by omega)
  have hsumAbs : (f64ValRat acc + f64ValRat termLo).abs ≤ M + pow2Z (-1052) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hku hM0
    have hpos := pow2Z_pos (-1052)
    rw [rat_abs_le_iff]; constructor <;> grind
  have hsumBd : M + pow2Z (-1052) ≤ pow2Z 1019 :=
    pow2Z_sum_le hM Rat.le_refl (k := 1018) (c := 1019) (by omega) (by omega) (by omega)
  have ⟨hdnF, hdnU, hdnL⟩ :=
    ivNextDn_fadd_tight haccF htermF hrel
      (Rat.le_trans hsumAbs (Rat.le_trans hsumBd (pow2Z_le_of_le (by omega))))
  have h4uSum : 4 * u64 * (M + pow2Z (-1052)) ≤ 4 * u64 * M + eta64 := by
    have h1 : 4 * u64 * pow2Z (-1052) ≤ eta64 := by
      have h4u : 4 * u64 = pow2Z (-51) := by
        unfold u64; have a1 : pow2Z (-51) = 2 * pow2Z (-52) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-52) = 2 * pow2Z (-53) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [h4u, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have h4u := Rat.mul_le_mul_of_nonneg_left hsumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have hMu := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hM0
  have hEta := eta64_pos
  exact ⟨hdnF, by grind, by grind⟩

end

#assert_std3 ivNextUp_fadd_tight
#assert_std3 ivNextUp_gap_bound
#assert_std3 l0_regime_pow2_bounds
#assert_std3 half_conj_end_tight
#assert_std3 half_conj_int_tight
#assert_std3 iv_signed_pair_step
#assert_std3 iv_signed_sub_pair_step
#assert_std3 iv_nonneg_sum_up_step
#assert_std3 iv_nonneg_sum_dn_step

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
