/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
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

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_add_eq (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_nat_add (a b c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, h]
private theorem r_nat_mul (a b c : Nat) (h : a * b = c) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, h]
private theorem r_frac_nn (a b : Nat) : (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) ≤ (a : Rat) / (b : Rat)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl
  · exact rat_div_nonneg (@r_nn a) (Rat.natCast_pos.mpr hb)
private theorem r_frac_pos (a b : Nat) (h : (Nat.ble 1 a && Nat.ble 1 b) = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  exact rat_div_pos (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true ha))
    (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_frac_le_frac (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), Rat.div_def, Rat.mul_assoc,
    Rat.mul_comm ((d : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_frac_le_nat (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_frac_lt_nat (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble (a + 1) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c := by
  have ⟨hb, hlt⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) < (c : Rat)
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true hlt)
private theorem r_frac_eq_nat (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_frac_mul_nat (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_frac_eq_nat (a * c) b d h
private theorem r_nat_mul_frac (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_frac_mul_nat a b c d h
private theorem r_frac_add_frac (a b d c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, h]
private theorem r_frac_add_nat (a d b c : Nat) (h : (Nat.ble 1 d && (a + b * d == c)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (d : Rat) + (b : Rat) = (c : Rat) / (d : Rat)
  have hb : (b : Rat) = ((b * d : Nat) : Rat) / (d : Rat) :=
    (r_frac_eq_nat (b * d) d b (Bool.and_eq_true_iff.mpr ⟨hd, beq_iff_eq.mpr rfl⟩)).symm
  rw [hb]; exact r_frac_add_frac a (b * d) d c (beq_iff_eq.mp heq)
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nat_add 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_mul_le_of_le_one {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_half_mul_two (a : Rat) : (1 / 2) * (2 * a) = a := by
  rw [← Rat.mul_assoc, r_frac_mul_nat 1 2 2 1 rfl, Rat.one_mul]
private theorem r_add_half (a : Rat) : a + (1 / 2) * a = (3 / 2) * a := by
  have h : (1 : Rat) + 1 / 2 = 3 / 2 := by rw [Rat.add_comm]; exact r_frac_add_nat 1 2 1 3 rfl
  rw [← h, Rat.add_mul, Rat.one_mul]
private theorem r_half_add_self (a : Rat) : (1 / 2) * a + a = (3 / 2) * a := by
  rw [Rat.add_comm]; exact r_add_half a
private theorem r_div_eq_mul_one_div (a b : Rat) : a / b = a * (1 / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_cu_nn (c : Nat) : 0 ≤ OfNat.ofNat c * u64 :=
  Rat.mul_nonneg (@r_nn c) r_u64_nn
private theorem r_ce_nn (c : Nat) : 0 ≤ OfNat.ofNat c * eta64 :=
  Rat.mul_nonneg (@r_nn c) r_eta_nn
private theorem r_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_of_band {x e M d : Rat} (he : e.abs ≤ M)
    (hlo : e - d ≤ x) (hhi : x ≤ e + d) : x.abs ≤ M + d := by
  have ⟨he1, he2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar he2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub_le he1 Rat.le_refl) hlo
private theorem p2_nat_le (m k : Nat) (h : Nat.ble m (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) m ≤ pow2Z (k : Int) := by
  change (m : Rat) ≤ pow2Z (k : Int)
  rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem p2_half_of_le {x : Rat} {a b : Int} (hx : x ≤ pow2Z a)
    (h : decide (a + 1 ≤ b) = true) : x ≤ (1 / 2) * pow2Z b := by
  have h1 : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (of_decide_eq_true h)
  rw [pow2Z_add_one] at h1; have h2 := r_ml h1 (r_frac_nn 1 2)
  rw [r_half_mul_two] at h2; exact r_tr hx h2
private theorem p2_quarter_of_le {x : Rat} {a b : Int} (hx : x ≤ pow2Z a)
    (h : decide (a + 2 ≤ b) = true) : x ≤ (1 / 4) * pow2Z b := by
  have h1 : pow2Z (a + 2) ≤ pow2Z b := pow2Z_le_of_le (of_decide_eq_true h)
  rw [show pow2Z (a + 2) = 4 * pow2Z a by
    rw [Int.add_comm, pow2Z_add, show pow2Z 2 = 4 by
      change pow2Z ((2 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 2]; decide]] at h1
  have h2 := r_ml h1 (r_frac_nn 1 4)
  rw [← Rat.mul_assoc, r_frac_mul_nat 1 4 4 1 rfl, Rat.one_mul] at h2; exact r_tr hx h2
private theorem p2_add_3half_half {x y : Rat} {a b : Int} (hx : x ≤ (3 / 2) * pow2Z a)
    (hy : y ≤ (1 / 2) * pow2Z a) (hab : decide (a + 1 ≤ b) = true) : x + y ≤ pow2Z b := by
  refine r_tr ?_ (pow2Z_le_of_le (of_decide_eq_true hab)); rw [pow2Z_add_one]
  exact r_tr (r_add_le hx hy) (by
    rw [← Rat.add_mul, r_frac_add_frac 3 1 2 4 rfl, r_frac_eq_nat 4 2 2 rfl]; exact Rat.le_refl)
private theorem p2_add_3q_1q {x y : Rat} {a : Int}
    (hx : x ≤ (3 / 4) * pow2Z a) (hy : y ≤ (1 / 4) * pow2Z a) : x + y ≤ pow2Z a :=
  r_tr (r_add_le hx hy) (by
    rw [← Rat.add_mul, r_frac_add_frac 3 1 4 4 rfl, r_frac_eq_nat 4 4 1 rfl, Rat.one_mul]
    exact Rat.le_refl)
private theorem u64_128_le_one : (128 : Rat) * u64 ≤ 1 := by
  have heq : (128 : Rat) * u64 = pow2Z (-46) := by
    unfold u64
    rw [show (128 : Rat) = pow2Z ((7 : Nat) : Int) by rw [pow2Z_ofNat_eq 7]; decide,
      ← pow2Z_add]; rfl
  rw [heq, ← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
private theorem u64_scale_nat_le (c b : Nat) (h : Nat.ble c (128 * b) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat b := by
  change (c : Rat) * u64 ≤ (b : Rat)
  have h1 := r_mr (Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)) r_u64_nn
  rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm (b : Rat) u64, ← Rat.mul_assoc] at h1
  exact r_tr h1 (r_mul_le_of_le_one u64_128_le_one r_nn)
private theorem u64_scale_frac_le (c num den : Nat)
    (h : (Nat.ble 1 den && Nat.ble (c * den) (128 * num)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have ⟨hden, hle⟩ := Bool.and_eq_true_iff.mp h; change (c : Rat) * u64 ≤ (num : Rat) / (den : Rat)
  rw [rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hden)),
    show (c : Rat) * u64 * (den : Rat) = ((c * den : Nat) : Rat) * u64 by
      rw [Rat.natCast_mul]; ac_rfl]
  exact u64_scale_nat_le (c * den) num hle

public section

/-! ## 1. Power-of-Two & Outward-Rounding (`ivNextUp` / `ivNextDn`) Tightness Lemmas -/

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)

theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := r_tr (r_mr hab hc)
    (r_ml hcd (r_tr ha hab))

theorem u64_le_half : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)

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
  rw [pow2Z_2_eq] at h1; have h2 := congrArg (· * (1 / 4 : Rat)) h1
  rwa [Rat.mul_assoc, r_nat_mul_frac 4 1 4 1 rfl, Rat.mul_one, Rat.one_mul] at h2

theorem rat_abs_half : ((1 : Rat) / 2).abs = 1 / 2 := r_abs_of_nonneg (r_frac_nn 1 2)

theorem four_u64_eq : 4 * u64 = pow2Z (-51) := by
  unfold u64; rw [← pow2Z_2_eq, ← pow2Z_add]; rfl

theorem four_eta64_eq : 4 * eta64 = pow2Z (-1073) := by
  unfold eta64; rw [← pow2Z_2_eq, ← pow2Z_add]; rfl

theorem u64_mul_32_le_quarter : 32 * u64 ≤ 1 / 4 := by
  have h32 : 32 * u64 = pow2Z (-48) := by
    unfold u64; rw [← pow2Z_5_eq, ← pow2Z_add]; rfl
  rw [h32, ← pow2Z_neg2_eq]; exact pow2Z_le_of_le (by decide)

theorem u64_le_pow2Z : u64 ≤ pow2Z (-53) := Rat.le_refl
theorem eta64_le_pow2Z : eta64 ≤ pow2Z (-1075) := Rat.le_refl

theorem pow2Z_lt_of_lt {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have h1 := pow2Z_le_of_le (Int.add_one_le_of_lt h); rw [pow2Z_add_one, r_two_mul] at h1
  have hlt : pow2Z a < pow2Z a + pow2Z a := by
    have := Rat.add_lt_add_left (c := pow2Z a).mpr (pow2Z_pos a); rwa [Rat.add_zero] at this
  exact rat_lt_of_lt_of_le hlt h1

theorem pow2Z_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : a + b ≤ c) :
    x * y ≤ pow2Z c := by
  have h1 := rat_mul_le_mul hx0 hy0 hx hy; rw [← pow2Z_add] at h1
  exact r_tr h1 (pow2Z_le_of_le hc)

theorem pow2Z_sum_le {x y : Rat} {a b k c : Int}
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (ha : a ≤ k) (hb : b ≤ k) (hc : k + 1 ≤ c) :
    x + y ≤ pow2Z c := by
  have h1 := r_tr hx (pow2Z_le_of_le ha); have h2 := r_tr hy (pow2Z_le_of_le hb)
  have h3 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one, r_two_mul]
  exact r_tr (h3 ▸ r_add_le h1 h2) (pow2Z_le_of_le hc)

theorem pow2Z_two_mul_le {x : Rat} {a c : Int} (hx : x ≤ pow2Z a) (hc : a + 1 ≤ c) :
    2 * x ≤ pow2Z c := by
  have h1 := r_ml hx (by decide : (0 : Rat) ≤ 2)
  rw [← pow2Z_add_one] at h1; exact r_tr h1 (pow2Z_le_of_le hc)

private theorem p2_m {x y : Rat} {a b : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a)
    (hy : y ≤ pow2Z b) (c : Int) (h : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  pow2Z_mul_le hx0 hy0 hx hy (c := c) (of_decide_eq_true h)
private theorem p2_s {x y : Rat} {a b : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (c : Int)
    (h : decide (a ≤ c - 1 ∧ b ≤ c - 1 ∧ (c - 1) + 1 ≤ c) = true) : x + y ≤ pow2Z c :=
  have ⟨h1, h2, h3⟩ := of_decide_eq_true h; pow2Z_sum_le hx hy (k := c - 1) (c := c) h1 h2 h3

theorem pow2Z_1023_lt_maxFinP : pow2Z 1023 < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h52 : pow2Z 52 < ((2 ^ 53 - 1 : Nat) : Rat) := by
    change pow2Z ((52 : Nat) : Int) < _; rw [pow2Z_ofNat_eq 52]
    exact Rat.natCast_lt_natCast.mpr (by decide)
  rw [show pow2Z 1023 = pow2Z 52 * pow2Z 971 by rw [← pow2Z_add]; rfl]
  exact Rat.mul_lt_mul_of_pos_right h52 (pow2Z_pos 971)

theorem pow2Z_le_lt_maxFinP {x : Rat} {a : Int} (hx : x ≤ pow2Z a) (ha : a ≤ 1023) :
    x < f64ValRat ivMaxFinP :=
  rat_lt_of_le_of_lt (r_tr hx (pow2Z_le_of_le ha)) pow2Z_1023_lt_maxFinP

theorem maxP_le_pow2Z12 {p : Nat} (hp : p ≤ l0VsolvMaxP) : (p : Rat) ≤ pow2Z 12 := by
  change _ ≤ pow2Z ((12 : Nat) : Int); rw [pow2Z_ofNat_eq 12]; exact Rat.natCast_le_natCast.mpr hp

theorem maxDim_le_pow2Z20 {n : Nat} (hn : n ≤ bwenMaxDim) : (n : Rat) ≤ pow2Z 20 := by
  change _ ≤ pow2Z ((20 : Nat) : Int); rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hn

theorem ratPow_one_add_u64_sub_one_le {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k - 1 ≤ 2 * (k : Rat) * u64 := by
  have hkU : (k : Rat) * u64 ≤ 1 / 2 := by
    have hk21 : (k : Rat) ≤ pow2Z 21 := by
      change _ ≤ pow2Z ((21 : Nat) : Int); rw [pow2Z_ofNat_eq 21]
      exact Rat.natCast_le_natCast.mpr hk
    have h1 := p2_m r_nn r_u64_nn hk21 u64_le_pow2Z (-1) rfl; rwa [pow2Z_neg_one] at h1
  have hgam := one_add_pow_sub_one_le_gamma r_u64_nn k
    (rat_lt_of_le_of_lt hkU (r_frac_lt_nat 1 2 1 rfl))
  unfold highamGamma at hgam
  have hhalf : (1 / 2 : Rat) ≤ 1 - (k : Rat) * u64 := by
    have h1 := r_sub_le (Rat.le_refl (a := (1 : Rat))) hkU
    have heq : (1 : Rat) - 1 / 2 = 1 / 2 := by
      have h12 : (1 : Rat) = 1 / 2 + 1 / 2 := by
        rw [r_frac_add_frac 1 1 2 2 rfl, r_frac_eq_nat 2 2 1 rfl]
      conv => lhs; lhs; rw [h12]
      exact Rat.add_sub_cancel
    rwa [heq] at h1
  have hden : 0 < 1 - (k : Rat) * u64 := rat_lt_of_lt_of_le (r_frac_pos 1 2 rfl) hhalf
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 2 * (k : Rat) * u64 := by
    rw [rat_div_le_iff hden, Rat.mul_assoc (2 : Rat)]; have hnn := r_mn (@r_nn k) r_u64_nn
    have h1 := r_ml hhalf (r_mn (by decide : (0 : Rat) ≤ 2) hnn)
    rwa [Rat.mul_comm (2 * ((k : Rat) * u64)) (1 / 2), r_half_mul_two] at h1
  exact r_tr hgam hdiv

theorem ratPow_one_add_u64_le_two {k : Nat} (hk : k ≤ 2 ^ 21) :
    ratPow (1 + u64) k ≤ 2 := by
  have h1 := ratPow_one_add_u64_sub_one_le hk
  have hk21 : (k : Rat) ≤ pow2Z 21 := by
    change _ ≤ pow2Z ((21 : Nat) : Int); rw [pow2Z_ofNat_eq 21]
    exact Rat.natCast_le_natCast.mpr hk
  have h2 := p2_m r_nn r_u64_nn hk21 u64_le_pow2Z (-1) rfl; rw [pow2Z_neg_one] at h2
  have h3 := r_ml h2 (by decide : (0 : Rat) ≤ 2)
  rw [← Rat.mul_assoc, r_nat_mul_frac 2 1 2 1 rfl] at h3; have h4 := r_tr h1 h3
  rw [Rat.sub_right_le_iff_le_add, r_nat_add 1 1 2 rfl] at h4; exact h4

private theorem rn_abs_le_1022 {x : Rat} {z : BitVec 64}
    (hbd : x.abs ≤ pow2Z 1021) (hmix : MixedRnErr u64 eta64 x (f64ValRat z)) :
    (f64ValRat z).abs ≤ pow2Z 1022 := by
  have htri := rat_abs_add_le (f64ValRat z - x) x; rw [Rat.sub_add_cancel] at htri
  unfold MixedRnErr at hmix; have h1 := p2_m r_u64_nn (rat_abs_nonneg x) u64_le_pow2Z hbd 968 rfl
  have h2 := p2_s h1 eta64_le_pow2Z 969 rfl; have h3 := p2_s h2 hbd 1022 rfl
  exact r_tr htri (r_tr (r_add_le hmix Rat.le_refl) h3)

theorem ivNextUp_tight_of_rn {x : Rat} {z : BitVec 64}
    (hno : NearestOrOverflow x z) (hbd : x.abs ≤ pow2Z 1021)
    (hrn : f64IsFinite z = true → MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64IsFinite z = true ∧ f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  have hzFin : f64IsFinite z = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP hbd (by decide))
  have hmix := hrn hzFin; have hzAbs := rn_abs_le_1022 hbd hmix
  have hzLt : f64ValRat z < f64ValRat ivMaxFinP :=
    pow2Z_le_lt_maxFinP (r_tr (rat_le_abs _) hzAbs) (by decide)
  have hupFin : f64IsFinite (ivNextUp z) = true := ivNextUp_finite_of_bound hzFin hzLt
  have hnan := isFloatNaN_of_f64IsFinite_true hzFin
  have hupF2 : f64IsFinite (f64NextUp z) = true := by rwa [← f64IsFinite_ivNextUp z hnan]
  refine ⟨hzFin, hupFin, le_ivNextUp_of_nearestOrOverflow hno hupFin, ?_⟩
  rw [ivNextUp_valRat_eq_f64NextUp z hnan]; exact nextUp_mixed_of_rn hzFin hupF2 hmix

theorem ivNextDn_tight_of_rn {x : Rat} {z : BitVec 64}
    (hno : NearestOrOverflow x z) (hbd : x.abs ≤ pow2Z 1021)
    (hrn : f64IsFinite z = true → MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64IsFinite z = true ∧ f64IsFinite (ivNextDn z) = true ∧
    f64ValRat (ivNextDn z) ≤ x ∧
    x - (4 * u64 * x.abs + 4 * eta64) ≤ f64ValRat (ivNextDn z) := by
  have hzFin : f64IsFinite z = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP hbd (by decide))
  have hmix := hrn hzFin; have hzAbs := rn_abs_le_1022 hbd hmix
  have hzGt : f64ValRat ivMaxFinN < f64ValRat z := by
    have hlt := pow2Z_le_lt_maxFinP hzAbs (by decide); rw [f64ValRat_maxFinN, ← f64ValRat_maxFinP]
    exact Rat.neg_lt_iff.mpr (rat_lt_of_le_of_lt (rat_neg_le_abs _) hlt)
  have hdnFin : f64IsFinite (ivNextDn z) = true := ivNextDn_finite_of_bound hzFin hzGt
  have hnan := isFloatNaN_of_f64IsFinite_true hzFin
  have hdnF2 : f64IsFinite (f64NextDn z) = true := by rwa [← f64IsFinite_ivNextDn z hnan]
  refine ⟨hzFin, hdnFin, ivNextDn_le_of_nearestOrOverflow hno hdnFin, ?_⟩
  rw [ivNextDn_valRat_eq_f64NextDn z hnan]; exact nextDn_mixed_of_rn hzFin hdnF2 hmix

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
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fadd_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fadd_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fsub_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fsub_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  have ⟨_, h2, h3, h4⟩ := ivNextUp_tight_of_rn hno hbd (fmul_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  have ⟨_, h2, h3, h4⟩ := ivNextDn_tight_of_rn hno hbd (fmul_mixedRnErr ha hb); exact ⟨h2, h3, h4⟩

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
  · have hneg : f64ValRat bestP - f64ValRat dLo ≤ 0 := by
      rw [Rat.sub_right_le_iff_le_add, Rat.zero_add]; exact hle0
    have hnn : 0 ≤ -(f64ValRat bestP - f64ValRat dLo) := by
      have := Rat.neg_le_neg hneg; rwa [show -(0 : Rat) = 0 from rfl] at this
    rw [Rat.abs_of_nonpos hneg] at hhi
    have hm := r_mul_le_of_le_one (u64_scale_nat_le 4 1 rfl) hnn
    have hsum0 : (f64ValRat bestP - f64ValRat dLo) +
        4 * u64 * -(f64ValRat bestP - f64ValRat dLo) ≤ 0 := by
      have h1 := Rat.add_le_add_left (c := f64ValRat bestP - f64ValRat dLo).mpr hm
      rwa [Rat.add_neg_cancel] at h1
    exact r_tr hhi (by
      have := Rat.add_le_add_right (c := 4 * eta64).mpr hsum0; rwa [Rat.zero_add] at this)
  · have hpos : 0 ≤ f64ValRat bestP - f64ValRat dLo :=
      Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp hgt)
    rw [r_abs_of_nonneg hpos] at hhi; rwa [Rat.add_mul, Rat.one_mul]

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
  have ⟨_, hnM, _, _⟩ := R.hDims; have ⟨hMXb, hMyb, hMβb, _, hMρb, _, _⟩ := R.hNoOverflow
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 hnM
  have hp12 : (p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hpL0
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn; have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 := p2_m hnNN hnNN hn20 hn20 40 rfl
  have hMX2 : ratSq R.M_X ≤ pow2Z 400 := p2_m R.hMX R.hMX hMXb hMXb 400 rfl
  have hnMX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    p2_m hnNN (ratSq_nonneg R.M_X) hn20 hMX2 420 rfl
  have hcmax : R.c_max ≤ pow2Z 421 := p2_s hnMX2 hMρb 421 rfl
  have hpMX : (p : Rat) * R.M_X ≤ pow2Z 212 := p2_m hpNN R.hMX hp12 hMXb 212 rfl
  have hpMXβ : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 412 :=
    p2_m (r_mn hpNN R.hMX) R.hMβ hpMX hMβb 412 rfl
  have hMr : R.M_r ≤ pow2Z 413 := p2_s hMyb hpMXβ 413 rfl
  have hMrTight : R.M_r ≤ (3 / 2) * pow2Z 412 := by
    unfold BwenBoxRegime.M_r; have h1 := r_add_le (p2_half_of_le hMyb (b := 412) rfl) hpMXβ
    rwa [r_half_add_self] at h1
  have hpu : (p : Rat) * u64 ≤ pow2Z (-41) := p2_m hpNN r_u64_nn hp12 u64_le_pow2Z (-41) rfl
  have hpeta : (p : Rat) * eta64 ≤ pow2Z (-1063) :=
    p2_m hpNN r_eta_nn hp12 eta64_le_pow2Z (-1063) rfl
  have hneta : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
    rw [Rat.mul_assoc]
    exact pow2Z_two_mul_le (p2_m hnNN r_eta_nn hn20 eta64_le_pow2Z (-1055) rfl)
      (c := -1054) (by decide)
  have hpuMrTight : (p : Rat) * u64 * R.M_r ≤ (3 / 2) * pow2Z 371 := by
    have hm := rat_mul_le_mul (r_mn hpNN r_u64_nn) R.M_r_nonneg hpu hMrTight
    have hprod : pow2Z (-41) * ((3 / 2) * pow2Z 412) = (3 / 2) * pow2Z 371 := by
      rw [show pow2Z (-41) * ((3 / 2) * pow2Z 412) = (3 / 2) * (pow2Z (-41) * pow2Z 412) by ac_rfl,
        ← pow2Z_add]; rfl
    rwa [hprod] at hm
  have hδ0 : l0LeafDeltaR0 R ≤ pow2Z 374 := by
    unfold l0LeafDeltaR0
    have h1 : 4 * (p : Rat) * u64 * R.M_r ≤ (3 / 4) * pow2Z 374 := by
      have hm := r_ml hpuMrTight (by decide : (0 : Rat) ≤ 4)
      have hL : 4 * ((p : Rat) * u64 * R.M_r) = 4 * (p : Rat) * u64 * R.M_r := by ac_rfl
      have hR : 4 * ((3 / 2) * pow2Z 371) = (3 / 4) * pow2Z 374 := by
        rw [show pow2Z 374 = 8 * pow2Z 371 by rw [← pow2Z_3_eq, ← pow2Z_add]; rfl,
          ← Rat.mul_assoc, ← Rat.mul_assoc, r_nat_mul_frac 4 3 2 6 rfl, r_frac_mul_nat 3 4 8 6 rfl]
      rwa [hL, hR] at hm
    have h2 : 4 * (p : Rat) * eta64 ≤ (1 / 4) * pow2Z 374 := by
      rw [Rat.mul_assoc 4]
      exact p2_quarter_of_le (p2_m (by decide) (r_mn hpNN r_eta_nn)
        (p2_nat_le 4 2 rfl) hpeta (-1061) rfl) (b := 374) rfl
    exact p2_add_3q_1q h1 h2
  have hδrm : l0LeafDeltaRMax R ≤ pow2Z 377 := by
    unfold l0LeafDeltaRMax
    have h1 : 24 * (p : Rat) * u64 * R.M_r ≤ (3 / 4) * pow2Z 377 := by
      have hm := r_ml hpuMrTight (by decide : (0 : Rat) ≤ 24)
      have hL : 24 * ((p : Rat) * u64 * R.M_r) = 24 * (p : Rat) * u64 * R.M_r := by ac_rfl
      rw [hL, ← Rat.mul_assoc, r_nat_mul_frac 24 3 2 36 rfl] at hm
      have hR : (3 / 4) * pow2Z 377 = 48 * pow2Z 371 := by
        rw [show pow2Z 377 = 64 * pow2Z 371 by rw [← pow2Z_6_eq, ← pow2Z_add]; rfl,
          ← Rat.mul_assoc, r_frac_mul_nat 3 4 64 48 rfl]
      rw [hR]; exact r_tr hm (r_mr (by decide) (Rat.le_of_lt (pow2Z_pos 371)))
    have h2 : 12 * (p : Rat) * eta64 ≤ (1 / 4) * pow2Z 377 := by
      rw [Rat.mul_assoc 12]
      exact p2_quarter_of_le (p2_m (by decide) (r_mn hpNN r_eta_nn)
        (p2_nat_le 12 4 rfl) hpeta (-1059) rfl) (b := 377) rfl
    exact p2_add_3q_1q h1 h2
  have hmrh : l0LeafMrHat R ≤ pow2Z 414 := p2_s hMr hδrm 414 rfl
  have hn2u : (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-13) :=
    p2_m (r_mn hnNN hnNN) r_u64_nn hn2 u64_le_pow2Z (-13) rfl
  have hδcol : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have hb := p2_m (r_mn (r_mn hnNN hnNN) r_u64_nn) (ratSq_nonneg R.M_X) hn2u hMX2 387 rfl
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by
      rw [show 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X =
        2 * ((n : Rat) * (n : Rat) * u64 * ratSq R.M_X) by ac_rfl]
      exact pow2Z_two_mul_le hb (c := 388) (by decide)
    exact p2_s h1 hneta 389 rfl
  have hnMX : (n : Rat) * R.M_X ≤ pow2Z 220 := p2_m hnNN R.hMX hn20 hMXb 220 rfl
  have hMg : R.M_g ≤ pow2Z 634 := by
    unfold BwenBoxRegime.M_g
    have h1 := p2_m (r_mn hnNN (ratSq_nonneg R.M_X)) R.hMβ hnMX2 hMβb 620 rfl
    have h2 := p2_m (r_mn hnNN R.hMX) R.M_r_nonneg hnMX hMr 633 rfl; exact p2_s h1 h2 634 rfl
  have hdd : l0LeafDeltaDot R ≤ pow2Z 603 := by
    unfold l0LeafDeltaDot; have hb := p2_m (r_mn (r_mn hnNN hnNN) r_u64_nn) R.hMX hn2u hMXb 187 rfl
    have hc := p2_m (r_mn (r_mn (r_mn hnNN hnNN) r_u64_nn)
      R.hMX) (l0LeafMrHat_nonneg R) hb hmrh 601 rfl
    have h1 : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R ≤ pow2Z 602 := by
      rw [show 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R =
        2 * ((n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R) by ac_rfl]
      exact pow2Z_two_mul_le hc (c := 602) (by decide)
    exact p2_s h1 hneta 603 rfl
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := r_an
    (r_mn (r_mn (r_mn (by decide) hpNN) r_u64_nn) R.M_r_nonneg)
    (r_mn (r_mn (by decide) hpNN) r_eta_nn)
  have hdr : l0LeafDeltaDrift R ≤ pow2Z 597 := p2_m (r_mn hnNN R.hMX) hδrmNN hnMX hδrm 597 rfl
  have h1uNN : 0 ≤ 1 + u64 := r_an (by decide) r_u64_nn
  have h1u2 : 1 + u64 ≤ pow2Z 1 := by
    rw [show pow2Z 1 = 2 by rw [show (1 : Int) = (1 : Nat) from rfl, pow2Z_ofNat_eq 1]; rfl]
    exact r_tr (r_al (r_tr u64_le_half (r_frac_le_nat 1 2 1 rfl)))
      (by rw [r_nat_add 1 1 2 rfl]; exact Rat.le_refl)
  have hdg : R.δ_diag ≤ pow2Z 591 := by
    unfold BwenBoxRegime.δ_diag; have ha := p2_m h1uNN R.δ_col_nonneg h1u2 hδcol 390 rfl
    have h1 := p2_m (r_mn h1uNN R.δ_col_nonneg) R.hMβ ha hMβb 590 rfl
    have h2a := p2_m r_u64_nn (r_mn hnNN (ratSq_nonneg R.M_X)) u64_le_pow2Z hnMX2 367 rfl
    have h2b := p2_m (r_mn r_u64_nn (r_mn hnNN (ratSq_nonneg R.M_X))) R.hMβ h2a hMβb 567 rfl
    rw [← Rat.mul_assoc u64] at h2b; have h23 := p2_s h2b eta64_le_pow2Z 568 rfl
    rw [Rat.add_assoc]; exact p2_s h1 h23 591 rfl
  have hsum : l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag ≤ pow2Z 607 :=
    p2_s (p2_s hdd hdr 604 rfl) hdg 607 rfl
  have hdc : l0LeafDeltaC R ≤ pow2Z 609 := by
    unfold l0LeafDeltaC
    have hddNN : 0 ≤ l0LeafDeltaDot R := r_an (r_mn (r_mn (r_mn (r_mn
        (r_mn (by decide) hnNN) hnNN) r_u64_nn) R.hMX) (l0LeafMrHat_nonneg R))
      (r_mn (r_mn (by decide) hnNN) r_eta_nn)
    have hdrNN : 0 ≤ l0LeafDeltaDrift R := r_mn (r_mn hnNN R.hMX) hδrmNN
    have hdgNN : 0 ≤ R.δ_diag := r_an (r_an (r_mn (r_mn h1uNN R.δ_col_nonneg) R.hMβ)
      (r_mn (r_mn (r_mn r_u64_nn hnNN) (ratSq_nonneg R.M_X)) R.hMβ))
      r_eta_nn
    have h1 := p2_m h1uNN (r_an (r_an hddNN hdrNN) hdgNN) h1u2 hsum 608 rfl
    have h2 := p2_m r_u64_nn R.M_g_nonneg u64_le_pow2Z hMg 581 rfl; exact p2_s h1 h2 609 rfl
  have hMgdc : R.M_g + l0LeafDeltaC R ≤ pow2Z 635 := p2_s hMg hdc 635 rfl
  exact ⟨hMr, hδ0, hδrm, hmrh, hnMX2, hcmax, hδcol, hMg, hsum, hdc, hMgdc⟩

/-! ## 3. Pure Step Lemmas for `half_conj_hi`, `leaf_primal_upper`, & `leaf_dual_lower` -/

/-- Exact soundness for the endpoint branch (`barC ≥ rho * b`) of `bwen_l0_vsolv_half_conj_hi`. -/
theorem half_conj_end_ineq {c barC rho b x : Rat}
    (hρ : 0 < rho) (hc : c ≤ barC) (hrb : rho * b ≤ barC) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (rho / 2) * ratSq x ≤ barC * b - (rho / 2) * ratSq b := by
  have h1 := r_sub_le (r_mr hc hx0) (Rat.le_refl (a := (rho / 2) * ratSq x))
  have hbx : 0 ≤ b - x := (Rat.le_iff_sub_nonneg x b).mp hxb
  have hmid : (rho / 2) * (b + x) ≤ barC := by
    have h2b : b + x ≤ 2 * b := by rw [r_two_mul]; exact r_al hxb
    have hm := r_ml h2b (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2))
    have hEq : (rho / 2) * (2 * b) = rho * b := by
      rw [show (rho / 2) * (2 * b) = (rho / 2 * 2) * b by ac_rfl, Rat.div_mul_cancel (by decide)]
    exact r_tr (hEq ▸ hm) hrb
  have hprod : 0 ≤ (b - x) * (barC - (rho / 2) * (b + x)) :=
    r_mn hbx ((Rat.le_iff_sub_nonneg _ _).mp hmid)
  have hid : (b - x) * (barC - (rho / 2) * (b + x)) =
      (barC * b - (rho / 2) * ratSq b) - (barC * x - (rho / 2) * ratSq x) := by
    unfold ratSq
    have hdiffSq : (b - x) * (b + x) = b * b - x * x := by
      rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm x b,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc (b * x),
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rw [r_mul_sub, r_sub_mul, Rat.mul_comm b barC, Rat.mul_comm x barC,
      show (b - x) * ((rho / 2) * (b + x)) = (rho / 2) * ((b - x) * (b + x)) by ac_rfl,
      hdiffSq, r_mul_sub]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hid] at hprod; exact r_tr h1 ((Rat.le_iff_sub_nonneg _ _).mpr hprod)

/-- Exact soundness for the interior quadratic branch (`barC^2 / (2 * rho)`) of `half_conj_hi`. -/
theorem half_conj_quad_ineq {c barC rho x : Rat}
    (hρ : 0 < rho) (hc : c ≤ barC) (hx0 : 0 ≤ x) :
    c * x - (rho / 2) * ratSq x ≤ ratSq barC / (2 * rho) := by
  have h1 := r_sub_le (r_mr hc hx0) (Rat.le_refl (a := (rho / 2) * ratSq x))
  have h2ρ : 0 < 2 * rho := rat_mul_pos (by decide) hρ
  have h2 : barC * x - (rho / 2) * ratSq x ≤ ratSq barC / (2 * rho) := by
    rw [rat_le_div_iff h2ρ]; have hsq : 0 ≤ (barC - rho * x) * (barC - rho * x) := ratSq_nonneg _
    have hid : (barC - rho * x) * (barC - rho * x) =
        ratSq barC - (barC * x - (rho / 2) * ratSq x) * (2 * rho) := by
      unfold ratSq
      have hq : (rho / 2) * (x * x) * (2 * rho) = rho * x * (rho * x) := by
        rw [show (rho / 2) * (x * x) * (2 * rho) = (rho / 2 * 2) * (rho * x * x) by ac_rfl,
          Rat.div_mul_cancel (by decide)]
        ac_rfl
      have hlin : barC * x * (2 * rho) = barC * (rho * x) + rho * x * barC := by
        rw [show barC * x * (2 * rho) = 2 * (barC * (rho * x)) by ac_rfl, r_two_mul]
        congr 1; ac_rfl
      rw [r_sub_mul (barC * x), hq, hlin, r_sub_mul, r_mul_sub, r_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hid] at hsq; exact (Rat.le_iff_sub_nonneg _ _).mpr hsq
  exact r_tr h1 h2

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
    f64ValRat (ivNextUp rOut) ≤ l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) +
        (32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64) := by
  intro M_lin; have hbarNN := Rat.le_of_lt hbarPos
  have hrhoNN := Rat.le_of_lt hrhoPos; have hbNN := Rat.le_of_lt hbPos
  have hMρNN : 0 ≤ M_ρ := r_tr hrhoNN hrhoLe; have hMβNN : 0 ≤ M_β := r_tr hbNN hbLe
  have hMbarNN : 0 ≤ M_bar := r_tr (rat_abs_nonneg _) hbarLe
  have hbarLeM : f64ValRat barC ≤ M_bar := r_abs_of_nonneg hbarNN ▸ hbarLe
  have hlinNN : 0 ≤ f64ValRat barC * f64ValRat b := r_mn hbarNN hbNN
  have hlinLeM : f64ValRat barC * f64ValRat b ≤ M_bar * M_β :=
    rat_mul_le_mul hbarNN hbNN hbarLeM hbLe
  have hlinBd : (f64ValRat barC * f64ValRat b).abs ≤ pow2Z 845 := by
    rw [r_abs_of_nonneg hlinNN]; exact r_tr hlinLeM (p2_m hMbarNN hMβNN hMbar hMβ 845 rfl)
  have ⟨hlinF, hlinLo, hlinHi⟩ :=
    ivNextUp_fmul_tight hbarF hbF hLin (r_tr hlinBd (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hlinNN] at hlinHi
  have hb2NN : 0 ≤ f64ValRat b * f64ValRat b := ratSq_nonneg _
  have hb2LeM : ratSq (f64ValRat b) ≤ ratSq M_β := rat_mul_le_mul hbNN hbNN hbLe hbLe
  have hMβ2Bd : ratSq M_β ≤ pow2Z 400 := p2_m hMβNN hMβNN hMβ hMβ 400 rfl
  have hb2Le400 : f64ValRat b * f64ValRat b ≤ pow2Z 400 := r_tr hb2LeM hMβ2Bd
  have hb2Bd : (f64ValRat b * f64ValRat b).abs ≤ pow2Z 400 := by
    rw [r_abs_of_nonneg hb2NN]; exact hb2Le400
  have ⟨hb2F, hb2Hi, hb2Lo⟩ :=
    ivNextDn_fmul_tight hbF hbF hB2 (r_tr hb2Bd (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hb2NN] at hb2Lo
  have h4uLe51 : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
  have h4eLe : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
  have hb2Abs : (f64ValRat (ivNextDn rB2)).abs ≤ pow2Z 401 := by
    have h1 := p2_m (r_cu_nn 4) hb2NN h4uLe51 hb2Le400 349 rfl; have h2 := p2_s h1 h4eLe 350 rfl
    have h3 := r_abs_of_band hb2Bd hb2Lo
      (r_tr hb2Hi (r_le_add_r (r_an (r_mn (r_cu_nn 4) hb2NN) (r_ce_nn 4))))
    exact r_tr h3 (r_tr (r_al h2) (p2_s Rat.le_refl Rat.le_refl 401 rfl))
  have hrb2Bd : (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤ pow2Z 601 := by
    rw [rat_abs_mul, r_abs_of_nonneg hrhoNN]
    exact p2_m hrhoNN (rat_abs_nonneg _) (r_tr hrhoLe hMρ) hb2Abs 601 rfl
  have ⟨hrb2F, hrb2Hi, hrb2Lo⟩ :=
    ivNextDn_fmul_tight hrhoF hb2F hRb2 (r_tr hrb2Bd (pow2Z_le_of_le (by decide)))
  have hrb2Abs : (f64ValRat (ivNextDn rRb2)).abs ≤ pow2Z 602 := by
    have h1 := p2_m (r_cu_nn 4) (rat_abs_nonneg _) h4uLe51 hrb2Bd 550 rfl
    have h2 := p2_s h1 h4eLe 551 rfl
    have h3 := r_abs_of_band hrb2Bd hrb2Lo (r_tr hrb2Hi (r_le_add_r (r_an
        (r_mn (r_cu_nn 4) (rat_abs_nonneg _)) (r_ce_nn 4))))
    exact r_tr h3 (r_tr (r_al h2) (p2_s Rat.le_refl Rat.le_refl 602 rfl))
  have hHalfF : f64IsFinite 0x3FE0000000000000#64 = true := by decide
  have hqBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextDn rRb2)).abs ≤ pow2Z 602 := by
    rw [f64ValRat_half, rat_abs_mul, rat_abs_half]
    exact r_tr (r_ml hrb2Abs (r_frac_nn 1 2))
      (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (Rat.le_of_lt (pow2Z_pos 602)))
  have ⟨hqF, hqHi, hqLo⟩ :=
    ivNextDn_fmul_tight hHalfF hrb2F hQ (r_tr hqBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_half] at hqHi hqLo
  have hρb2Le : f64ValRat rhoJ * ratSq (f64ValRat b) ≤ M_ρ * ratSq M_β :=
    rat_mul_le_mul hrhoNN (ratSq_nonneg _) hrhoLe hb2LeM
  have hρb2NN : 0 ≤ f64ValRat rhoJ * ratSq (f64ValRat b) := r_mn hrhoNN (ratSq_nonneg _)
  have hMρβ2NN : 0 ≤ M_ρ * ratSq M_β := r_mn hMρNN (ratSq_nonneg M_β)
  have hqLoExact : (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) -
      (16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((7 / 2) * M_ρ + 10) * eta64) ≤
      f64ValRat (ivNextDn rQ) := by
    have hmulB2 := r_ml hb2Lo hrhoNN; have hmulB2Hi := r_ml hb2Hi hrhoNN; rw [r_mul_sub] at hmulB2
    have hρb2Abs : (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤
        f64ValRat rhoJ * ratSq (f64ValRat b) +
          f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b) + 4 * eta64) := by
      have h1 : (f64ValRat rhoJ * ratSq (f64ValRat b)).abs ≤
          f64ValRat rhoJ * ratSq (f64ValRat b) := by rw [r_abs_of_nonneg hρb2NN]; exact Rat.le_refl
      have hnn := r_mn hrhoNN (r_an (r_mn (r_cu_nn 4) (ratSq_nonneg (f64ValRat b))) (r_ce_nn 4))
      exact r_abs_of_band h1 hmulB2 (r_tr hmulB2Hi (r_le_add_r hnn))
    have h4uRb2 : 4 * u64 * (f64ValRat rhoJ * f64ValRat (ivNextDn rB2)).abs ≤
        5 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64 := by
      have hm1 := r_ml hρb2Abs (r_cu_nn 4)
      rw [Rat.mul_add, Rat.mul_add (f64ValRat rhoJ), Rat.mul_add (4 * u64)] at hm1
      have hA : 4 * u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)) ≤ 4 * u64 * (M_ρ * ratSq M_β) :=
        r_ml hρb2Le (r_cu_nn 4)
      have hB : 4 * u64 * (f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b))) ≤
          1 * u64 * (M_ρ * ratSq M_β) := by
        rw [show 4 * u64 * (f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b))) =
          (4 * u64) * (4 * (u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)))) by ac_rfl]
        have h2 := r_mr (u64_scale_frac_le 4 1 4 rfl)
          (r_mn (by decide : (0 : Rat) ≤ 4) (r_mn r_u64_nn hρb2NN))
        have hq4 : (1 : Rat) / 4 * (4 * (u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)))) =
            1 * u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)) := by
          rw [← Rat.mul_assoc, r_frac_mul_nat 1 4 4 1 rfl, Rat.mul_assoc]
        change 4 * u64 * (4 * (u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)))) ≤ _ at h2
        rw [hq4] at h2; exact r_tr h2 (r_ml hρb2Le (r_cu_nn 1))
      have hC : 4 * u64 * (f64ValRat rhoJ * (4 * eta64)) ≤ M_ρ * eta64 := by
        rw [show 4 * u64 * (f64ValRat rhoJ * (4 * eta64)) =
          (16 * u64) * (f64ValRat rhoJ * eta64) by rw [← r_nat_mul 4 4 16 rfl]; ac_rfl]
        exact r_tr (r_mul_le_of_le_one (u64_scale_nat_le 16 1 rfl) (r_mn hrhoNN r_eta_nn))
          (r_mr hrhoLe r_eta_nn)
      have hAB := r_add_le hA hB; rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 1 5 rfl] at hAB
      exact r_tr hm1 (by rw [← Rat.add_assoc]; exact r_add_le hAB hC)
    have hrb2Lo2 : f64ValRat rhoJ * ratSq (f64ValRat b) -
        (9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64) ≤ f64ValRat (ivNextDn rRb2) := by
      rw [Rat.mul_add] at hmulB2
      have hE1 :
          f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b)) ≤ 4 * u64 * (M_ρ * ratSq M_β) := by
        rw [show f64ValRat rhoJ * (4 * u64 * ratSq (f64ValRat b)) =
          4 * u64 * (f64ValRat rhoJ * ratSq (f64ValRat b)) by ac_rfl]
        exact r_ml hρb2Le (r_cu_nn 4)
      have hE2 : f64ValRat rhoJ * (4 * eta64) ≤ 4 * M_ρ * eta64 := by
        rw [show f64ValRat rhoJ * (4 * eta64) = 4 * f64ValRat rhoJ * eta64 by ac_rfl]
        exact r_mr (r_ml hrhoLe (by decide : (0 : Rat) ≤ 4)) r_eta_nn
      have h1 := r_tr (r_sub_le (r_sub_le hmulB2 h4uRb2) (Rat.le_refl (a := 4 * eta64)))
        (by rw [r_sub_add_eq]; exact hrb2Lo)
      have h2 := r_sub_le (Rat.le_refl (a := f64ValRat rhoJ * ratSq (f64ValRat b)))
        (r_add_le (r_add_le (r_add_le hE1 hE2)
          (Rat.le_refl (a := 5 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64)))
          (Rat.le_refl (a := 4 * eta64)))
      rw [r_sub_add_eq, r_sub_add_eq] at h1
      have hsumEq : 4 * u64 * (M_ρ * ratSq M_β) + 4 * M_ρ * eta64 +
          (5 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64) + 4 * eta64 =
          9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64 := by
        have h9 : 4 * u64 * (M_ρ * ratSq M_β) + 5 * u64 * (M_ρ * ratSq M_β) =
            9 * u64 * (M_ρ * ratSq M_β) := by
          rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 5 9 rfl]
        have h5 : 4 * M_ρ * eta64 + M_ρ * eta64 + 4 * eta64 = (5 * M_ρ + 4) * eta64 := by
          rw [← Rat.add_mul (4 * M_ρ), ← Rat.add_mul, show 4 * M_ρ + M_ρ = 5 * M_ρ by
              rw [← r_nat_add 4 1 5 rfl, Rat.add_mul, Rat.one_mul]]
        rw [← h9, ← h5]; ac_rfl
      rw [hsumEq] at h2
      rw [← Rat.add_assoc (f64ValRat rhoJ * _ + f64ValRat rhoJ * (4 * eta64))] at h1
      exact r_tr h2 h1
    have hrb2HiM : f64ValRat (ivNextDn rRb2) ≤ M_ρ * ratSq M_β :=
      r_tr hrb2Hi (r_tr hmulB2Hi hρb2Le)
    have hErrRb2NN : 0 ≤ 9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64 :=
      r_an (r_mn (r_cu_nn 9) hMρβ2NN) (r_mn (r_an (r_mn (by decide) hMρNN) (by decide)) r_eta_nn)
    have hrb2Abs2 : (f64ValRat (ivNextDn rRb2)).abs ≤
        M_ρ * ratSq M_β + (9 * u64 * (M_ρ * ratSq M_β) + (5 * M_ρ + 4) * eta64) := by
      refine rat_abs_le_iff.mpr ⟨?_, r_tr hrb2HiM (r_le_add_r hErrRb2NN)⟩
      rw [Rat.neg_add, ← Rat.sub_eq_add_neg]
      have hneg0 : -(M_ρ * ratSq M_β) ≤ f64ValRat rhoJ * ratSq (f64ValRat b) :=
        r_tr (Rat.neg_le_iff.mpr (by rw [show -(0 : Rat) = 0 from rfl]; exact hMρβ2NN)) hρb2NN
      exact r_tr (r_sub_le hneg0 Rat.le_refl) hrb2Lo2
    have hqAbs : ((1 / 2) * f64ValRat (ivNextDn rRb2)).abs ≤ (1 / 2) * (M_ρ * ratSq M_β) +
          (5 * u64 * (M_ρ * ratSq M_β) + (3 * M_ρ + 2) * eta64) := by
      rw [rat_abs_mul, rat_abs_half]; have hm := r_ml hrb2Abs2 (r_frac_nn 1 2)
      rw [Rat.mul_add, Rat.mul_add] at hm
      have h1 : (1 / 2) * (9 * u64 * (M_ρ * ratSq M_β)) ≤ 5 * u64 * (M_ρ * ratSq M_β) := by
        rw [← Rat.mul_assoc (1 / 2) (9 * u64), ← Rat.mul_assoc (1 / 2) 9 u64,
          show (1 : Rat) / 2 * 9 = 9 / 2 by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
        exact r_mr (r_mr (r_frac_le_nat 9 2 5 rfl) r_u64_nn) hMρβ2NN
      have h2 : (1 / 2) * ((5 * M_ρ + 4) * eta64) ≤ (3 * M_ρ + 2) * eta64 := by
        rw [← Rat.mul_assoc]; refine r_mr ?_ r_eta_nn
        rw [Rat.mul_add, ← Rat.mul_assoc, r_frac_mul_nat 1 2 4 2 rfl,
          show (1 : Rat) / 2 * 5 = 5 / 2 by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
        exact r_ar (r_mr (r_frac_le_nat 5 2 3 rfl) hMρNN)
      exact r_tr hm (r_al (r_add_le h1 h2))
    have h4uQ : 4 * u64 * ((1 / 2) * f64ValRat (ivNextDn rRb2)).abs ≤
        7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + (M_ρ + 1) * eta64 := by
      have hm := r_ml hqAbs (r_cu_nn 4); rw [Rat.mul_add, Rat.mul_add] at hm
      have hA : 4 * u64 * ((1 / 2) * (M_ρ * ratSq M_β)) ≤
          4 * u64 * ((1 / 2) * M_ρ * ratSq M_β) := by
        rw [Rat.mul_assoc (1 / 2)]; exact Rat.le_refl
      have hB : 4 * u64 * (5 * u64 * (M_ρ * ratSq M_β)) ≤
          3 * u64 * ((1 / 2) * M_ρ * ratSq M_β) := by
        rw [show 4 * u64 * (5 * u64 * (M_ρ * ratSq M_β)) =
          (20 * u64) * (u64 * (M_ρ * ratSq M_β)) by rw [← r_nat_mul 4 5 20 rfl]; ac_rfl]
        have h1 := r_mr (u64_scale_frac_le 20 3 2 rfl) (r_mn r_u64_nn hMρβ2NN)
        rwa [show (3 : Rat) / 2 * (u64 * (M_ρ * ratSq M_β)) =
          3 * u64 * ((1 / 2) * M_ρ * ratSq M_β) by
          rw [show (3 : Rat) / 2 = 3 * (1 / 2) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]]; ac_rfl] at h1
      have hC : 4 * u64 * ((3 * M_ρ + 2) * eta64) ≤ (M_ρ + 1) * eta64 := by
        rw [Rat.add_mul, Rat.mul_add]
        have h1 : 4 * u64 * (3 * M_ρ * eta64) ≤ M_ρ * eta64 := by
          rw [show 4 * u64 * (3 * M_ρ * eta64) = (12 * u64) * (M_ρ * eta64) by
            rw [← r_nat_mul 4 3 12 rfl]; ac_rfl]
          exact r_mul_le_of_le_one (u64_scale_nat_le 12 1 rfl) (r_mn hMρNN r_eta_nn)
        have h2 : 4 * u64 * (2 * eta64) ≤ 1 * eta64 := by
          rw [show 4 * u64 * (2 * eta64) = (8 * u64) * eta64 by
            rw [← r_nat_mul 4 2 8 rfl]; ac_rfl, Rat.one_mul]
          exact r_mul_le_of_le_one (u64_scale_nat_le 8 1 rfl) r_eta_nn
        rw [Rat.add_mul]; exact r_add_le h1 h2
      have hAB := r_add_le hA hB; rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 3 7 rfl] at hAB
      exact r_tr hm (by rw [← Rat.add_assoc]; exact r_add_le hAB hC)
    have hmHalf := r_ml hrb2Lo2 (r_frac_nn 1 2); rw [r_mul_sub, Rat.mul_add] at hmHalf
    have hHalfEq : (1 / 2) * (f64ValRat rhoJ * ratSq (f64ValRat b)) =
        (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
      rw [Rat.div_def 1, Rat.div_def (f64ValRat rhoJ), Rat.one_mul]; ac_rfl
    rw [hHalfEq] at hmHalf
    have hStep := r_tr (r_sub_le (r_sub_le hmHalf h4uQ) (Rat.le_refl (a := 4 * eta64)))
      (by rw [r_sub_add_eq]; exact hqLo)
    rw [r_sub_add_eq, r_sub_add_eq] at hStep; refine r_tr ?_ hStep; refine r_sub_le Rat.le_refl ?_
    have h1 : (1 / 2) * (9 * u64 * (M_ρ * ratSq M_β)) = 9 * u64 * ((1 / 2) * M_ρ * ratSq M_β) := by
      ac_rfl
    have h2 : (1 / 2) * ((5 * M_ρ + 4) * eta64) = ((5 / 2) * M_ρ + 2) * eta64 := by
      rw [← Rat.mul_assoc, Rat.mul_add, ← Rat.mul_assoc,
        show (1 : Rat) / 2 * 4 = 2 from r_frac_mul_nat 1 2 4 2 rfl,
        show (1 : Rat) / 2 * 5 = 5 / 2 by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
    rw [h1, h2]
    have htot : (9 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((5 / 2) * M_ρ + 2) * eta64) +
        (7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + (M_ρ + 1) * eta64 + 4 * eta64) =
        16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((7 / 2) * M_ρ + 7) * eta64 := by
      have h16 : 9 * u64 * ((1 / 2) * M_ρ * ratSq M_β) +
          7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) = 16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) := by
        rw [← Rat.add_mul, ← Rat.add_mul, show (9 : Rat) + 7 = 16 from r_nat_add 9 7 16 rfl]
      have h7 : ((5 / 2) * M_ρ + 2) * eta64 + (M_ρ + 1) * eta64 + 4 * eta64 =
          ((7 / 2) * M_ρ + 7) * eta64 := by
        rw [← Rat.add_mul, ← Rat.add_mul]; refine congrArg (· * eta64) ?_
        have h57 : (5 / 2) * M_ρ + M_ρ = (7 / 2) * M_ρ := by
          rw [← show (5 : Rat) / 2 + 1 = 7 / 2 from r_frac_add_nat 5 2 1 7 rfl,
            Rat.add_mul, Rat.one_mul]
        rw [show (5 / 2) * M_ρ + 2 + (M_ρ + 1) + 4 =
          ((5 / 2) * M_ρ + M_ρ) + (2 + 1 + 4) by ac_rfl, h57,
          show (2 : Rat) + 1 = 3 from r_nat_add 2 1 3 rfl,
          show (3 : Rat) + 4 = 7 from r_nat_add 3 4 7 rfl]
      rw [← h16, ← h7]; ac_rfl
    rw [show 9 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((5 / 2) * M_ρ + 2) * eta64 +
      ((7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + (M_ρ + 1) * eta64) + 4 * eta64) =
      (9 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((5 / 2) * M_ρ + 2) * eta64) +
      (7 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + (M_ρ + 1) * eta64 + 4 * eta64) by ac_rfl, htot]
    exact r_al (r_mr (r_al (by decide : (7 : Rat) ≤ 10)) r_eta_nn)
  have hdiffNN : 0 ≤ f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
    have h1 := r_mr hrbLe hbNN
    have h2 : (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) ≤
        f64ValRat rhoJ * f64ValRat b * f64ValRat b := by
      unfold ratSq
      rw [show (f64ValRat rhoJ / 2) * (f64ValRat b * f64ValRat b) =
        (1 / 2) * (f64ValRat rhoJ * f64ValRat b * f64ValRat b) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
      exact r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_mn (r_mn hrhoNN hbNN) hbNN)
    exact (Rat.le_iff_sub_nonneg _ _).mp (r_tr h2 h1)
  have hqLeExact : f64ValRat (ivNextDn rQ) ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
    have h1 := r_ml hb2Hi hrhoNN; have h2 := r_ml (r_tr hrb2Hi h1) (r_frac_nn 1 2)
    have heq : (1 / 2) * (f64ValRat rhoJ * (f64ValRat b * f64ValRat b)) =
        (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
      unfold ratSq; rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl
    exact r_tr hqHi (heq ▸ h2)
  have hdiffLo : 0 ≤ f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) :=
    r_tr hdiffNN (r_sub_le hlinLo hqLeExact)
  have hT1NN : 0 ≤ M_bar * M_β := r_mn hMbarNN hMβNN
  have hT2NN : 0 ≤ (1 / 2) * M_ρ * ratSq M_β :=
    r_mn (r_mn (r_frac_nn 1 2) hMρNN) (ratSq_nonneg M_β)
  have hMlinNN : 0 ≤ M_lin := r_an hT1NN hT2NN
  have hMlinBd : M_lin ≤ pow2Z 846 := by
    have h1 := p2_m hMbarNN hMβNN hMbar hMβ 845 rfl
    have h2b := p2_m hMρNN (ratSq_nonneg M_β) hMρ hMβ2Bd 600 rfl
    have h2 : (1 / 2) * M_ρ * ratSq M_β ≤ pow2Z 600 := by
      rw [Rat.mul_assoc]; exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) hMρβ2NN) h2b
    exact p2_s h1 h2 846 rfl
  have hdiffHi : f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) ≤
      (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
      (20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64) := by
    have h1 := r_ml (r_tr hlinLeM (r_le_add_r hT2NN)) (r_cu_nn 4)
    have h2 := r_ml (r_le_add_l (b := (1 / 2) * M_ρ * ratSq M_β) hT1NN) (r_cu_nn 16)
    have hSub := r_sub_le hlinHi hqLoExact
    have hE := r_add_le (r_add_le h1 (Rat.le_refl (a := 4 * eta64)))
      (r_add_le h2 (Rat.le_refl (a := ((7 / 2) * M_ρ + 10) * eta64)))
    have hLHS : f64ValRat barC * f64ValRat b + 4 * u64 * (f64ValRat barC * f64ValRat b) +
        4 * eta64 - ((f64ValRat rhoJ / 2) * ratSq (f64ValRat b) -
          (16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((7 / 2) * M_ρ + 10) * eta64)) =
        (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
        ((4 * u64 * (f64ValRat barC * f64ValRat b) + 4 * eta64) +
          (16 * u64 * ((1 / 2) * M_ρ * ratSq M_β) + ((7 / 2) * M_ρ + 10) * eta64)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have hRHS : (4 * u64 * M_lin + 4 * eta64) + (16 * u64 * M_lin + ((7 / 2) * M_ρ + 10) * eta64) =
        20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64 := by
      have h20 : 4 * u64 * M_lin + 16 * u64 * M_lin = 20 * u64 * M_lin := by
        rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 16 20 rfl]
      have h14 : 4 * eta64 + ((7 / 2) * M_ρ + 10) * eta64 = ((7 / 2) * M_ρ + 14) * eta64 := by
        rw [← Rat.add_mul]; refine congrArg (· * eta64) ?_
        rw [Rat.add_comm 4, Rat.add_assoc, show (10 : Rat) + 4 = 14 from r_nat_add 10 4 14 rfl]
      rw [← h20, ← h14]; ac_rfl
    rw [hLHS] at hSub; rw [hRHS] at hE; exact r_tr hSub (r_al hE)
  have hdiffLeM : f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ) ≤
      M_lin + (20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64) := by
    have hqNN : 0 ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) :=
      r_mn (rat_div_nonneg hrhoNN (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    exact r_tr hdiffHi (r_ar (r_tr (r_sub_le_self hqNN) (r_tr hlinLeM (r_le_add_r hT2NN))))
  have hdiffBd : (f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ)).abs ≤ pow2Z 847 := by
    rw [r_abs_of_nonneg hdiffLo]; have h1 := r_mr (u64_scale_frac_le 20 1 2 rfl) hMlinNN
    have h2 : ((7 / 2) * M_ρ + 14) * eta64 ≤ pow2Z (-870) := by
      have h4m : (7 / 2) * M_ρ ≤ pow2Z 202 := r_tr (r_mr (r_frac_le_nat 7 2 4 rfl) hMρNN)
          (p2_m (by decide) hMρNN (p2_nat_le 4 2 rfl) hMρ 202 rfl)
      have ha := p2_s h4m (p2_nat_le 14 4 rfl) 203 rfl
      exact p2_m (r_an (r_mn (r_frac_nn 7 2) hMρNN) (by decide))
        r_eta_nn ha eta64_le_pow2Z (-870) rfl
    have h3 : M_lin + 20 * u64 * M_lin ≤ (3 / 2) * pow2Z 846 := by
      have ha := Rat.add_le_add_left (c := M_lin).mpr h1; rw [r_add_half] at ha
      exact r_tr ha (r_ml hMlinBd (r_frac_nn 3 2))
    exact r_tr hdiffLeM (by
      rw [← Rat.add_assoc]; exact p2_add_3half_half h3 (p2_half_of_le h2 (b := 846) rfl) rfl)
  have ⟨houtF, houtLo, houtHi⟩ :=
    ivNextUp_fsub_tight hlinF hqF hOut (r_tr hdiffBd (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hdiffLo] at houtHi
  have h4uOut : 4 * u64 * (f64ValRat (ivNextUp rLin) - f64ValRat (ivNextDn rQ)) ≤
      12 * u64 * M_lin + ((1 / 2) * M_ρ + 14) * eta64 := by
    have h1 : 4 * u64 * (20 * u64 * M_lin) ≤ 8 * u64 * M_lin := by
      rw [show 4 * u64 * (20 * u64 * M_lin) = (20 * u64) * (4 * u64 * M_lin) by ac_rfl]
      have ha : 20 * u64 * (4 * u64 * M_lin) ≤ 2 * (4 * u64 * M_lin) :=
        r_mr (u64_scale_nat_le 20 2 rfl) (r_mn (r_cu_nn 4) hMlinNN)
      rwa [show 2 * (4 * u64 * M_lin) = 8 * u64 * M_lin by
        rw [← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
          show (2 : Rat) * 4 = 8 from r_nat_mul 2 4 8 rfl]] at ha
    have h2 : 4 * u64 * (((7 / 2) * M_ρ + 14) * eta64) ≤ ((1 / 2) * M_ρ + 14) * eta64 := by
      rw [Rat.add_mul, Rat.mul_add, Rat.add_mul]
      have ha : 4 * u64 * ((7 / 2) * M_ρ * eta64) ≤ (1 / 2) * M_ρ * eta64 := by
        rw [show 4 * u64 * ((7 / 2) * M_ρ * eta64) = (14 * u64) * (M_ρ * eta64) by
          rw [← show (4 : Rat) * (7 / 2) = 14 from r_nat_mul_frac 4 7 2 14 rfl]; ac_rfl]
        have h1 : 14 * u64 * (M_ρ * eta64) ≤ (1 / 2) * (M_ρ * eta64) :=
          r_mr (u64_scale_frac_le 14 1 2 rfl) (r_mn hMρNN r_eta_nn)
        rwa [← Rat.mul_assoc (1 / 2) M_ρ eta64] at h1
      have hb : 4 * u64 * (14 * eta64) ≤ 14 * eta64 :=
        r_mul_le_of_le_one (u64_scale_nat_le 4 1 rfl) (r_ce_nn 14)
      exact r_add_le ha hb
    have h12 := r_add_le (Rat.le_refl (a := 4 * u64 * M_lin)) h1
    rw [← Rat.add_mul, ← Rat.add_mul, show (4 : Rat) + 8 = 12 from r_nat_add 4 8 12 rfl] at h12
    have hm1 := r_ml hdiffLeM (r_cu_nn 4)
    rw [Rat.mul_add (4 * u64) M_lin, Rat.mul_add (4 * u64) (20 * u64 * M_lin),
      ← Rat.add_assoc (4 * u64 * M_lin)] at hm1
    exact r_tr hm1 (r_add_le h12 h2)
  have hexact : l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) =
      f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
    unfold l0HalfConjExact
    have hnot : ¬(f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) :=
      fun h => h.elim (Rat.not_le.mpr hbarPos) (Rat.ne_of_gt hbPos)
    simp [hnot, hrbLe]
  rw [hexact]; refine ⟨houtF, r_tr hdiffLo houtLo, ?_⟩
  have hfin := r_tr houtHi (r_add_le (r_add_le hdiffHi h4uOut) (Rat.le_refl (a := 4 * eta64)))
  refine r_tr hfin ?_
  have hRHS : (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
      (20 * u64 * M_lin + ((7 / 2) * M_ρ + 14) * eta64) +
      (12 * u64 * M_lin + ((1 / 2) * M_ρ + 14) * eta64) + 4 * eta64 =
      (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
      (32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64) := by
    have h32 : 20 * u64 * M_lin + 12 * u64 * M_lin = 32 * u64 * M_lin := by
      rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 20 12 32 rfl]
    have he32 : ((7 / 2) * M_ρ + 14) * eta64 + ((1 / 2) * M_ρ + 14) * eta64 + 4 * eta64 =
        (32 + 4 * M_ρ) * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul]; refine congrArg (· * eta64) ?_
      have h4m : (7 / 2) * M_ρ + (1 / 2) * M_ρ = 4 * M_ρ := by
        rw [← Rat.add_mul, show (7 : Rat) / 2 + 1 / 2 = 4 by
          rw [show (7 : Rat) / 2 + 1 / 2 = 8 / 2 from r_frac_add_frac 7 1 2 8 rfl,
            show (8 : Rat) / 2 = 4 from r_frac_eq_nat 8 2 4 rfl]]
      rw [show (7 / 2) * M_ρ + 14 + ((1 / 2) * M_ρ + 14) + 4 =
        (14 + 14 + 4) + ((7 / 2) * M_ρ + (1 / 2) * M_ρ) by ac_rfl,
        h4m, show (14 : Rat) + 14 = 28 from r_nat_add 14 14 28 rfl,
        show (28 : Rat) + 4 = 32 from r_nat_add 28 4 32 rfl]
    rw [← h32, ← he32]; ac_rfl
  rw [hRHS]; exact Rat.le_refl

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
  have hbarNN := Rat.le_of_lt hbarPos; have hrhoNN := Rat.le_of_lt hrhoPos
  have hbNN := Rat.le_of_lt hbPos; have hMρNN : 0 ≤ M_ρ := r_tr hrhoNN hrhoLe
  have hMβNN : 0 ≤ M_β := r_tr hbNN hbLe; have hMrbNN : 0 ≤ M_rb := r_mn hMρNN hMβNN
  have hMrbBd : M_rb ≤ pow2Z 400 := p2_m hMρNN hMβNN hMρ hMβ 400 rfl
  have hrbLeMrb : f64ValRat rhoJ * f64ValRat b ≤ M_rb := rat_mul_le_mul hrhoNN hbNN hrhoLe hbLe
  have h4eLe : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
  have hbarLeTop : f64ValRat barC ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 :=
    r_tr hbarLtRbHi (r_ar (r_add_le hrbLeMrb (r_ml hrbLeMrb (r_cu_nn 4))))
  have hTopBd : M_rb + 4 * u64 * M_rb + 4 * eta64 ≤ pow2Z 401 := by
    have h1 := r_add_le hMrbBd (rat_mul_le_mul (r_cu_nn 4) hMrbNN
      (u64_scale_frac_le 4 1 2 rfl) hMrbBd)
    rw [r_add_half] at h1; exact p2_add_3half_half h1 (p2_half_of_le h4eLe (b := 400) rfl) rfl
  -- 1. `two_rho_lo = ivNextDn (2.0 * rhoJ)`
  have hTwoF : f64IsFinite 0x4000000000000000#64 = true := by decide
  have h2rPos0 : 0 < 2 * f64ValRat rhoJ := rat_mul_pos (by decide) hrhoPos
  have h2rNN := Rat.le_of_lt h2rPos0
  have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤ pow2Z 201 := by
    rw [f64ValRat_two, r_abs_of_nonneg h2rNN]
    exact pow2Z_two_mul_le (r_tr hrhoLe hMρ) (c := 201) (by decide)
  have ⟨h2rF, h2rHi, h2rLo⟩ :=
    ivNextDn_fmul_tight hTwoF hrhoF hTwoRho (r_tr h2rBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_two] at h2rHi h2rLo; rw [r_abs_of_nonneg h2rNN] at h2rLo
  have h4etaLeU : 4 * eta64 ≤ u64 * (2 * f64ValRat rhoJ) := by
    have hb : pow2Z (-253) ≤ u64 * (2 * f64ValRat rhoJ) := by
      rw [show pow2Z (-253) = u64 * pow2Z (-200) by unfold u64; rw [← pow2Z_add]; rfl]
      have hr2 : pow2Z (-200) ≤ 2 * f64ValRat rhoJ := by
        rw [r_two_mul]; exact r_tr (r_tr hρMin200 hrhoLo) (r_le_add_r hrhoNN)
      exact r_ml hr2 r_u64_nn
    rw [four_eta64_eq]; exact r_tr (pow2Z_le_of_le (by decide)) hb
  have h2rGe : (1 - 5 * u64) * (2 * f64ValRat rhoJ) ≤ f64ValRat (ivNextDn rTwoRho) := by
    rw [r_sub_mul, Rat.one_mul]
    have h1 : 4 * u64 * (2 * f64ValRat rhoJ) + 4 * eta64 ≤ 5 * u64 * (2 * f64ValRat rhoJ) := by
      have := Rat.add_le_add_left (c := 4 * u64 * (2 * f64ValRat rhoJ)).mpr h4etaLeU
      have heq : 4 * u64 * (2 * f64ValRat rhoJ) + u64 * (2 * f64ValRat rhoJ) =
          5 * u64 * (2 * f64ValRat rhoJ) := by
        rw [← r_nat_add 4 1 5 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
      rwa [heq] at this
    exact r_tr (r_sub_le Rat.le_refl h1) h2rLo
  have h5uLe : 5 * u64 ≤ 1 / 4 := u64_scale_frac_le 5 1 4 rfl
  have h1m5u : (1 / 2 : Rat) ≤ 1 - 5 * u64 := by
    have h1 := r_sub_le (Rat.le_refl (a := (1 : Rat))) h5uLe
    have h2 : (1 : Rat) / 2 ≤ 1 - 1 / 4 := by
      have h14 : (1 : Rat) - 1 / 4 = 3 / 4 := by
        have h44 : (1 : Rat) = 3 / 4 + 1 / 4 := by
          rw [r_frac_add_frac 3 1 4 4 rfl, r_frac_eq_nat 4 4 1 rfl]
        conv => lhs; lhs; rw [h44]
        exact Rat.add_sub_cancel
      rw [h14]; exact r_frac_le_frac 1 2 3 4 rfl
    exact r_tr h2 h1
  have h2rGeRho : f64ValRat rhoJ ≤ f64ValRat (ivNextDn rTwoRho) := by
    have hm := r_mr h1m5u h2rNN; rw [r_half_mul_two] at hm; exact r_tr hm h2rGe
  have h2rPos : 0 < f64ValRat (ivNextDn rTwoRho) := rat_lt_of_lt_of_le hrhoPos h2rGeRho
  -- 2. `c2_hi = ivNextUp (barC * barC)`
  have hbarSqNN : 0 ≤ f64ValRat barC * f64ValRat barC := r_mn hbarNN hbarNN
  have hc2SqLe : ratSq (f64ValRat barC) ≤ ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) :=
    rat_mul_le_mul hbarNN hbarNN hbarLeTop hbarLeTop
  have hTopNN : 0 ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 :=
    r_an (r_an hMrbNN (r_mn (r_cu_nn 4) hMrbNN)) (r_ce_nn 4)
  have hc2Le802 : f64ValRat barC * f64ValRat barC ≤ pow2Z 802 :=
    r_tr hc2SqLe (p2_m hTopNN hTopNN hTopBd hTopBd 802 rfl)
  have hc2Bd : (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 802 := by
    rw [r_abs_of_nonneg hbarSqNN]; exact hc2Le802
  have ⟨hc2F, hc2Lo, hc2Hi⟩ :=
    ivNextUp_fmul_tight hbarF hbarF hC2 (r_tr hc2Bd (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hbarSqNN] at hc2Hi
  have hc2NN : 0 ≤ f64ValRat (ivNextUp rC2) := r_tr hbarSqNN hc2Lo
  -- 3. `out = ivNextUp (c2_hi / two_rho_lo)`
  have hqNN : 0 ≤ f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho) :=
    rat_div_nonneg hc2NN h2rPos
  have hqBd : (f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho)).abs ≤ pow2Z 1003 := by
    rw [r_abs_of_nonneg hqNN, rat_div_le_iff h2rPos]
    have hc2Le803 : f64ValRat (ivNextUp rC2) ≤ pow2Z 803 := by
      have h1u : 1 + 4 * u64 ≤ 3 / 2 := by
        have h : 1 + 4 * u64 ≤ 1 + 1 / 2 := r_al (u64_scale_frac_le 4 1 2 rfl)
        rwa [Rat.add_comm 1 (1 / 2),
          show (1 : Rat) / 2 + 1 = 3 / 2 from r_frac_add_nat 1 2 1 3 rfl] at h
      have h1 : f64ValRat barC * f64ValRat barC +
          4 * u64 * (f64ValRat barC * f64ValRat barC) ≤ (3 / 2) * pow2Z 802 := by
        rw [show f64ValRat barC * f64ValRat barC + 4 * u64 * (f64ValRat barC * f64ValRat barC) =
          (1 + 4 * u64) * (f64ValRat barC * f64ValRat barC) by rw [Rat.add_mul, Rat.one_mul]]
        exact rat_mul_le_mul (r_an (by decide) (r_cu_nn 4)) hbarSqNN h1u hc2Le802
      exact r_tr hc2Hi (p2_add_3half_half h1 (p2_half_of_le h4eLe (b := 802) rfl) rfl)
    have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 1003)) (Rat.le_of_lt (pow2Z_pos (-200)))
      Rat.le_refl (r_tr hρMin200 (r_tr hrhoLo h2rGeRho))
    rw [← pow2Z_add] at hmul; exact r_tr hc2Le803 hmul
  have ⟨houtF, houtLo, houtHi⟩ := ivNextUp_fdiv_tight hc2F h2rF (Rat.ne_of_gt h2rPos) hOut
      (r_tr hqBd (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hqNN] at houtHi
  -- 4. Tightness
  have h1m5uPos : 0 < 1 - 5 * u64 := rat_lt_of_lt_of_le (r_frac_pos 1 2 rfl) h1m5u
  have hinv : 1 / f64ValRat (ivNextDn rTwoRho) ≤ (1 + 10 * u64) / (2 * f64ValRat rhoJ) := by
    have h1 := rat_one_div_le_one_div (rat_mul_pos h1m5uPos h2rPos0) h2rGe
    have h2 : 1 / ((1 - 5 * u64) * (2 * f64ValRat rhoJ)) ≤
        (1 + 10 * u64) / (2 * f64ValRat rhoJ) := by
      rw [rat_div_le_iff (rat_mul_pos h1m5uPos h2rPos0)]
      have heq : (1 + 10 * u64) / (2 * f64ValRat rhoJ) *
          ((1 - 5 * u64) * (2 * f64ValRat rhoJ)) = (1 + 10 * u64) * (1 - 5 * u64) := by
        rw [Rat.mul_comm (1 - 5 * u64), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt h2rPos0)]
      rw [heq, Rat.add_mul, r_mul_sub, Rat.one_mul, r_mul_sub, Rat.mul_one]
      have hsq : 10 * u64 * (5 * u64) ≤ 5 * u64 :=
        r_mul_le_of_le_one (u64_scale_nat_le 10 1 rfl) (r_cu_nn 5)
      have hdiff : 0 ≤ 10 * u64 - 5 * u64 - 10 * u64 * (5 * u64) := by
        have h105 : 10 * u64 - 5 * u64 = 5 * u64 := by
          rw [show (10 : Rat) * u64 = 5 * u64 + 5 * u64 by
            rw [← Rat.add_mul, r_nat_add 5 5 10 rfl], Rat.add_sub_cancel]
        rw [h105]; exact (Rat.le_iff_sub_nonneg _ _).mp hsq
      have hle := r_le_add_r (a := (1 : Rat)) hdiff
      rw [show 1 + (10 * u64 - 5 * u64 - 10 * u64 * (5 * u64)) =
        (1 - 5 * u64) + (10 * u64 - 10 * u64 * (5 * u64)) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at hle
      rwa [show 1 - 1 * (5 * u64) + (10 * u64 - 10 * u64 * (5 * u64)) =
        (1 - 5 * u64) + (10 * u64 - 10 * u64 * (5 * u64)) by rw [Rat.one_mul]]
    exact r_tr h1 h2
  have hsqDiv : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ M_int := by
    dsimp only [M_int]; have h1 := rat_div_le_div_of_nonneg_right hc2SqLe h2rPos0
    have hρ2 : ρMin ≤ 2 * f64ValRat rhoJ := by
      rw [r_two_mul]; exact r_tr hrhoLo (r_le_add_r hrhoNN)
    have h2 := r_ml (rat_one_div_le_one_div hρMinPos hρ2)
      (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64))
    rw [← r_div_eq_mul_one_div, ← r_div_eq_mul_one_div] at h2; exact r_tr h1 h2
  have hMintNN : 0 ≤ M_int := rat_div_nonneg (ratSq_nonneg _) hρMinPos
  have hdivTight : f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho) ≤
      ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) + (16 * u64 * M_int + (3 / ρMin) * eta64) := by
    rw [r_div_eq_mul_one_div]; have h10uNN : 0 ≤ 1 + 10 * u64 := r_an (by decide) (r_cu_nn 10)
    have hmul := r_tr (r_ml hinv hc2NN) (r_mr hc2Hi (rat_div_nonneg h10uNN h2rPos0))
    have hc2Eq : f64ValRat barC * f64ValRat barC + 4 * u64 * (f64ValRat barC * f64ValRat barC) =
        ratSq (f64ValRat barC) * (1 + 4 * u64) := by
      unfold ratSq; rw [Rat.mul_add, Rat.mul_one, Rat.mul_comm (4 * u64)]
    rw [hc2Eq, Rat.add_mul] at hmul
    have hcoeff : (1 + 4 * u64) * (1 + 10 * u64) ≤ 1 + 16 * u64 := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one]
      have hsq : 4 * u64 * (10 * u64) ≤ 2 * u64 := by
        rw [show 4 * u64 * (10 * u64) = (20 * u64) * (2 * u64) by
          rw [show 4 * u64 * (10 * u64) = (4 * 10) * (u64 * u64) by ac_rfl,
            show (20 : Rat) * u64 * (2 * u64) = (20 * 2) * (u64 * u64) by ac_rfl,
            show (4 : Rat) * 10 = 40 from r_nat_mul 4 10 40 rfl,
            show (20 : Rat) * 2 = 40 from r_nat_mul 20 2 40 rfl]]
        exact r_mul_le_of_le_one (u64_scale_nat_le 20 1 rfl) (r_cu_nn 2)
      have ha := Rat.add_le_add_left (c := 1 + 10 * u64 + 4 * u64).mpr hsq
      have h16 : 1 + 10 * u64 + 4 * u64 + 2 * u64 = 1 + 16 * u64 := by
        rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_mul 4 2,
          show (4 : Rat) + 2 = 6 from r_nat_add 4 2 6 rfl,
          ← Rat.add_mul 10 6, show (10 : Rat) + 6 = 16 from r_nat_add 10 6 16 rfl]
      rw [h16] at ha; rwa [← Rat.add_assoc (1 + 10 * u64)]
    have hterm1 : ratSq (f64ValRat barC) * (1 + 4 * u64) *
        ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) ≤
        ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) + 16 * u64 * M_int := by
      have heq : ratSq (f64ValRat barC) * (1 + 4 * u64) * ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) =
          ((1 + 4 * u64) * (1 + 10 * u64)) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) := by
        rw [Rat.div_def, Rat.div_def]; ac_rfl
      rw [heq]; have hm1 := r_mr hcoeff (rat_div_nonneg (ratSq_nonneg (f64ValRat barC)) h2rPos0)
      rw [Rat.add_mul (1 : Rat) (16 * u64), Rat.one_mul] at hm1
      exact r_tr hm1 (r_al (r_ml hsqDiv (r_cu_nn 16)))
    have hterm2 : 4 * eta64 * ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) ≤ (3 / ρMin) * eta64 := by
      have h20u : 2 + 20 * u64 ≤ 3 := by
        have := Rat.add_le_add_left (c := (2 : Rat)).mpr (u64_scale_nat_le 20 1 rfl)
        rwa [r_nat_add 2 1 3 rfl] at this
      have hm := rat_mul_le_mul (r_an (by decide) (r_cu_nn 20))
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hrhoPos) h20u
        (rat_one_div_le_one_div hρMinPos hrhoLo)
      rw [← r_div_eq_mul_one_div 3 ρMin] at hm
      have he1 : (2 + 20 * u64) * (1 / f64ValRat rhoJ) * eta64 =
          4 * eta64 * ((1 + 10 * u64) / (2 * f64ValRat rhoJ)) := by
        have h42 : (4 : Rat) * (2 : Rat)⁻¹ * (1 + 10 * u64) = 2 + 20 * u64 := by
          rw [show (4 : Rat) * (2 : Rat)⁻¹ = 2 from r_frac_eq_nat 4 2 2 rfl,
            Rat.mul_add, Rat.mul_one,
            ← Rat.mul_assoc, show (2 : Rat) * 10 = 20 from r_nat_mul 2 10 20 rfl]
        rw [Rat.div_def 1, Rat.div_def (1 + 10 * u64), Rat.one_mul, Rat.inv_mul_rev, ← h42]; ac_rfl
      exact he1 ▸ r_mr hm r_eta_nn
    exact r_tr hmul (by rw [← Rat.add_assoc]; exact r_add_le hterm1 hterm2)
  have h4uOut : 4 * u64 * (f64ValRat (ivNextUp rC2) / f64ValRat (ivNextDn rTwoRho)) ≤
      16 * u64 * M_int + (1 / ρMin) * eta64 := by
    have hle := r_tr hdivTight (r_ar hsqDiv)
    have hm := r_ml hle (r_cu_nn 4); rw [Rat.mul_add, Rat.mul_add] at hm
    have h1 : 4 * u64 * (16 * u64 * M_int) ≤ 12 * u64 * M_int := by
      rw [show 4 * u64 * (16 * u64 * M_int) = (16 * u64) * (4 * u64 * M_int) by ac_rfl]
      have ha : 16 * u64 * (4 * u64 * M_int) ≤ 3 * (4 * u64 * M_int) :=
        r_mr (u64_scale_nat_le 16 3 rfl) (r_mn (r_cu_nn 4) hMintNN)
      rwa [show 3 * (4 * u64 * M_int) = 12 * u64 * M_int by
        rw [← Rat.mul_assoc 3, ← Rat.mul_assoc 3,
          show (3 : Rat) * 4 = 12 from r_nat_mul 3 4 12 rfl]] at ha
    have h2 : 4 * u64 * ((3 / ρMin) * eta64) ≤ (1 / ρMin) * eta64 := by
      rw [show 4 * u64 * ((3 / ρMin) * eta64) = (12 * u64) * ((1 / ρMin) * eta64) by
        rw [Rat.div_def 3, Rat.div_def 1, Rat.one_mul, ← r_nat_mul 4 3 12 rfl]; ac_rfl]
      exact r_mul_le_of_le_one (u64_scale_nat_le 12 1 rfl)
        (r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρMinPos) r_eta_nn)
    have h16 := r_add_le (Rat.le_refl (a := 4 * u64 * M_int)) h1
    rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 12 16 rfl] at h16
    exact r_tr hm (by rw [← Rat.add_assoc]; exact r_add_le h16 h2)
  have hbdyDiff : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
      l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) + bdyErr := by
    unfold l0HalfConjExact
    have hnot : ¬(f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) :=
      fun h => h.elim (Rat.not_le.mpr hbarPos) (Rat.ne_of_gt hbPos)
    simp only [hnot, ↓reduceIte]
    by_cases hge : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat barC
    · simp only [hge, ↓reduceIte]
      have hid : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) =
          (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) +
          ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) / (2 * f64ValRat rhoJ) := by
        have hne := Rat.ne_of_gt h2rPos0
        have hmul : (f64ValRat barC * f64ValRat b - (f64ValRat rhoJ / 2) * ratSq (f64ValRat b)) *
            (2 * f64ValRat rhoJ) + ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) =
            ratSq (f64ValRat barC) := by
          unfold ratSq
          have hq : (f64ValRat rhoJ / 2) * (f64ValRat b * f64ValRat b) * (2 * f64ValRat rhoJ) =
              f64ValRat rhoJ * f64ValRat b * (f64ValRat rhoJ * f64ValRat b) := by
            rw [show (f64ValRat rhoJ / 2) * (f64ValRat b * f64ValRat b) * (2 * f64ValRat rhoJ) =
              (f64ValRat rhoJ / 2 * 2) * (f64ValRat rhoJ * f64ValRat b * f64ValRat b) by ac_rfl,
              Rat.div_mul_cancel (by decide)]
            ac_rfl
          have hlin : f64ValRat barC * f64ValRat b * (2 * f64ValRat rhoJ) =
              f64ValRat barC * (f64ValRat rhoJ * f64ValRat b) +
              f64ValRat rhoJ * f64ValRat b * f64ValRat barC := by
            rw [show f64ValRat barC * f64ValRat b * (2 * f64ValRat rhoJ) =
              2 * (f64ValRat barC * (f64ValRat rhoJ * f64ValRat b)) by ac_rfl, r_two_mul]
            exact congrArg (f64ValRat barC * (f64ValRat rhoJ * f64ValRat b) + ·) (by ac_rfl)
          rw [r_sub_mul (f64ValRat barC * f64ValRat b), hq, hlin, r_sub_mul, r_mul_sub, r_mul_sub]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          have hcancel : ∀ x y z : Rat,
              (y + z + -x) + ((f64ValRat barC * f64ValRat barC + -y) + (-z + x)) =
              f64ValRat barC * f64ValRat barC := fun x y z => by
            calc (y + z + -x) + ((f64ValRat barC * f64ValRat barC + -y) + (-z + x))
                = f64ValRat barC * f64ValRat barC + ((y + -y) + ((z + -z) + (-x + x))) := by ac_rfl
              _ = f64ValRat barC * f64ValRat barC := by
                  rw [Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.neg_add_cancel,
                    Rat.add_zero, Rat.add_zero, Rat.add_zero]
          exact hcancel _ _ _
        have hdiv := congrArg (· / (2 * f64ValRat rhoJ)) hmul
        rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def, Rat.mul_div_cancel hne] at hdiv
        exact hdiv.symm
      rw [hid]
      have hdiffNN : 0 ≤ f64ValRat barC - f64ValRat rhoJ * f64ValRat b :=
        (Rat.le_iff_sub_nonneg _ _).mp hge
      have hdiffLe : f64ValRat barC - f64ValRat rhoJ * f64ValRat b ≤
          4 * u64 * M_rb + 4 * eta64 := by
        rw [Rat.sub_right_le_iff_le_add]; have h1 := r_ml hrbLeMrb (r_cu_nn 4)
        exact r_tr hbarLtRbHi (by
          rw [show 4 * u64 * M_rb + 4 * eta64 + f64ValRat rhoJ * f64ValRat b =
            f64ValRat rhoJ * f64ValRat b + 4 * u64 * M_rb + 4 * eta64 by ac_rfl]
          exact r_ar (r_al h1))
      have hsqLe : ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) ≤
          ratSq (4 * u64 * M_rb + 4 * eta64) := rat_mul_le_mul hdiffNN hdiffNN hdiffLe hdiffLe
      have hdivLe : ratSq (f64ValRat barC - f64ValRat rhoJ * f64ValRat b) / (2 * f64ValRat rhoJ) ≤
          bdyErr := by
        dsimp only [bdyErr]; have h1 := rat_div_le_div_of_nonneg_right hsqLe h2rPos0
        have h2 := r_ml (rat_one_div_le_one_div (rat_mul_pos (by decide) hρMinPos)
            (r_ml hrhoLo (by decide : (0 : Rat) ≤ 2)))
          (ratSq_nonneg (4 * u64 * M_rb + 4 * eta64))
        rw [← r_div_eq_mul_one_div, ← r_div_eq_mul_one_div] at h2; exact r_tr h1 h2
      exact r_al hdivLe
    · simp only [hge, ↓reduceIte]
      exact r_le_add_r (rat_div_nonneg (ratSq_nonneg _) (rat_mul_pos (by decide) hρMinPos))
  refine ⟨h2rF, h2rPos, houtF, r_tr hqNN houtLo, ?_⟩
  have hstep := r_tr houtHi (r_add_le (r_add_le (r_tr hdivTight (r_ar hbdyDiff)) h4uOut)
      (Rat.le_refl (a := 4 * eta64)))
  refine r_tr hstep ?_
  have hRHS : l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) + bdyErr +
      (16 * u64 * M_int + (3 / ρMin) * eta64) +
      (16 * u64 * M_int + (1 / ρMin) * eta64) + 4 * eta64 =
      l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) + bdyErr +
      (32 * u64 * M_int + (4 + 4 / ρMin) * eta64) := by
    have h32 : 16 * u64 * M_int + 16 * u64 * M_int = 32 * u64 * M_int := by
      rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 16 16 32 rfl]
    have h4r : (3 / ρMin) * eta64 + (1 / ρMin) * eta64 + 4 * eta64 = (4 + 4 / ρMin) * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul]; refine congrArg (· * eta64) ?_
      rw [Rat.div_def 3, Rat.div_def 1, ← Rat.add_mul,
        show (3 : Rat) + 1 = 4 from r_nat_add 3 1 4 rfl,
        ← Rat.div_def, Rat.add_comm]
    rw [← h32, ← h4r]; ac_rfl
  rw [hRHS]; dsimp only [intErr]
  exact r_al (r_al (r_mr (r_ar (by decide : (4 : Rat) ≤ 32)) r_eta_nn))

private theorem iv_signed_err_prep {M : Rat} {k K : Nat}
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900) :
    (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) ∧
    (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 ∧
    4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (Nat.le_trans (Nat.le_of_lt hkLt) hK)
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h1 := p2_m (by decide : (0 : Rat) ≤ 20) r_u64_nn
      (p2_nat_le 20 5 rfl) u64_le_pow2Z (-48) rfl
    have h2 := p2_m r_nn (r_cu_nn 20) hk20 h1 (-28) rfl
    exact r_tr h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by decide))
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h1 := p2_m (by decide : (0 : Rat) ≤ 20) r_eta_nn
      (p2_nat_le 20 5 rfl) eta64_le_pow2Z (-1070) rfl
    exact p2_m r_nn (r_ce_nn 20) hk20 h1 (-1050) rfl
  have h4eLe : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
  have hErr : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    rw [Rat.mul_add, ← Rat.mul_assoc (k : Rat) (20 * u64)]; have ha := r_mr hku hM0
    have hb := r_mr (u64_scale_frac_le 4 1 4 rfl) hM0
    have hc := p2_s hkEta h4eLe (-1049) rfl; have h1 := r_add_le (r_add_le ha hb) hc
    have hqq : (1 : Rat) / 4 * M + (1 : Rat) / 4 * M = (1 / 2) * M := by
      rw [← Rat.add_mul, r_frac_add_frac 1 1 4 2 rfl, show (2 : Rat) / 4 = 1 / 2 by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, ← r_nat_mul 2 2 4 rfl, Rat.inv_mul_rev,
            ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]]
    change ((k : Rat) * (20 * u64) * M + 4 * u64 * M) + ((k : Rat) * (20 * eta64) + 4 * eta64) ≤
      (1 / 4 * M + 1 / 4 * M) + pow2Z (-1049) at h1
    rw [hqq] at h1; refine r_tr ?_ h1
    rw [show (k : Rat) * (20 * u64) * M + (k : Rat) * (20 * eta64) + (4 * u64 * M + 4 * eta64) =
      ((k : Rat) * (20 * u64) * M + 4 * u64 * M) + ((k : Rat) * (20 * eta64) + 4 * eta64) by
      ac_rfl]
    exact Rat.le_refl
  have h901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 :=
    p2_add_3half_half (r_ml hM (r_frac_nn 3 2)) (p2_half_of_le Rat.le_refl (b := 900) rfl) rfl
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    rw [Rat.mul_add]
    have h1 : 4 * u64 * ((3 / 2) * M) = 6 * u64 * M := by
      rw [show 4 * u64 * ((3 / 2) * M) = (4 * (3 / 2)) * (u64 * M) by ac_rfl,
        r_nat_mul_frac 4 3 2 6 rfl, Rat.mul_assoc]
    have h2 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    rw [h1]; exact r_al h2
  exact ⟨hErr, h901, h4uSum⟩

private theorem iv_err_bump {M : Rat} (hM0 : 0 ≤ M) :
    (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) ≤ 20 * u64 * M + 20 * eta64 := by
  have h10 : 4 * u64 * M + 6 * u64 * M = 10 * u64 * M := by
    rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 6 10 rfl]
  have h9 : 4 * eta64 + eta64 + 4 * eta64 = 9 * eta64 := by
    rw [show 4 * eta64 + eta64 + 4 * eta64 = (4 + 1 + 4) * eta64 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], r_nat_add 4 1 5 rfl, r_nat_add 5 4 9 rfl]
  rw [show (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) =
    (4 * u64 * M + 6 * u64 * M) + (4 * eta64 + eta64 + 4 * eta64) by ac_rfl, h10, h9]
  exact r_add_le (r_mr (r_mr (by decide) r_u64_nn) hM0) (r_mr (by decide) r_eta_nn)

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
  have ⟨hpDnF, hpDnU, hpDnL⟩ := ivNextDn_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have ⟨hpUpF, hpUpL, hpUpU⟩ := ivNextUp_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M := r_ml hProd (r_cu_nn 4)
  have ⟨hErrBound, hSum901, h4uSum⟩ := iv_signed_err_prep hkLt hK hM0 hM
  have hSumLoU : f64ValRat sLo + f64ValRat (ivNextDn pVal) ≤ exactNew := r_add_le hPrevLoU hpDnU
  have hSumLoL : exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) ≤
      f64ValRat sLo + f64ValRat (ivNextDn pVal) := by
    have h1 := r_add_le hPrevLo (r_tr (r_sub_le Rat.le_refl (r_ar h4uProd)) hpDnL)
    rwa [show exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) +
      (f64ValRat a * f64ValRat b - (4 * u64 * M + 4 * eta64)) =
      exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
  have hSumHiL : exactNew ≤ f64ValRat sHi + f64ValRat (ivNextUp pVal) := r_add_le hPrevHiL hpUpL
  have hSumHiU : f64ValRat sHi + f64ValRat (ivNextUp pVal) ≤
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) := by
    have h1 := r_add_le hPrevHi (r_tr hpUpU (r_ar (r_al h4uProd)))
    rwa [show exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64) +
      (f64ValRat a * f64ValRat b + 4 * u64 * M + 4 * eta64) =
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; ac_rfl] at h1
  have h3halfEq : M + ((1 / 2) * M + pow2Z (-1049)) = (3 / 2) * M + pow2Z (-1049) := by
    rw [← Rat.add_assoc, r_add_half]
  have hErrNN : 0 ≤ (1 / 2) * M + pow2Z (-1049) :=
    r_an (r_mn (r_frac_nn 1 2) hM0) (Rat.le_of_lt (pow2Z_pos _))
  have hsLoSumAbs : (f64ValRat sLo + f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le Rat.le_refl hErrBound) hSumLoL)
      (r_tr hSumLoU (r_le_add_r hErrNN))
  have hsHiSumAbs : (f64ValRat sHi + f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le_self hErrNN) hSumHiL)
      (r_tr hSumHiU (r_al hErrBound))
  have ⟨hrLoF, hrLoU, hrLoL⟩ := ivNextDn_fadd_tight hsLoF hpDnF hrLoRel
    (r_tr hsLoSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have ⟨hrHiF, hrHiL, hrHiU⟩ := ivNextUp_fadd_tight hsHiF hpUpF hrHiRel
    (r_tr hsHiSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have h4uLo := r_tr (r_ml hsLoSumAbs (r_cu_nn 4)) h4uSum
  have h4uHi := r_tr (r_ml hsHiSumAbs (r_cu_nn 4)) h4uSum
  refine ⟨hpDnF, hpUpF, hrLoF, hrHiF, ?_, r_tr hrLoU hSumLoU, r_tr hSumHiL hrHiL, ?_⟩
  · have h1 := r_tr (r_sub_le hSumLoL (r_ar h4uLo)) hrLoL
    rw [r_sub_add_eq, Rat.add_assoc] at h1
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    exact r_tr (r_sub_le Rat.le_refl (r_al (iv_err_bump hM0))) h1
  · have h1 := r_tr hrHiU (by
      rw [Rat.add_assoc]; exact r_add_le hSumHiU (r_ar h4uHi))
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    rw [Rat.add_assoc exactNew, Rat.add_assoc ((k : Rat) * _)] at h1
    exact r_tr h1 (r_al (r_al (iv_err_bump hM0)))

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
  have ⟨hpDnF, hpDnU, hpDnL⟩ := ivNextDn_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have ⟨hpUpF, hpUpL, hpUpU⟩ := ivNextUp_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M := r_ml hProd (r_cu_nn 4)
  have ⟨hErrBound, hSum901, h4uSum⟩ := iv_signed_err_prep hkLt hK hM0 hM
  have hSumLoU : f64ValRat sLo - f64ValRat (ivNextUp pVal) ≤ exactNew := r_sub_le hPrevLoU hpUpL
  have hSumLoL : exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) ≤
      f64ValRat sLo - f64ValRat (ivNextUp pVal) := by
    have h1 := r_sub_le hPrevLo (r_tr hpUpU (r_ar (r_al h4uProd)))
    rwa [show exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) -
      (f64ValRat a * f64ValRat b + 4 * u64 * M + 4 * eta64) =
      exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
  have hSumHiL : exactNew ≤ f64ValRat sHi - f64ValRat (ivNextDn pVal) := r_sub_le hPrevHiL hpDnU
  have hSumHiU : f64ValRat sHi - f64ValRat (ivNextDn pVal) ≤
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) := by
    have h1 := r_sub_le hPrevHi (r_tr (r_sub_le Rat.le_refl (r_ar h4uProd)) hpDnL)
    rwa [show exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64) -
      (f64ValRat a * f64ValRat b - (4 * u64 * M + 4 * eta64)) =
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1
  have h3halfEq : M + ((1 / 2) * M + pow2Z (-1049)) = (3 / 2) * M + pow2Z (-1049) := by
    rw [← Rat.add_assoc, r_add_half]
  have hErrNN : 0 ≤ (1 / 2) * M + pow2Z (-1049) :=
    r_an (r_mn (r_frac_nn 1 2) hM0) (Rat.le_of_lt (pow2Z_pos _))
  have hsLoSumAbs : (f64ValRat sLo - f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le Rat.le_refl hErrBound) hSumLoL)
      (r_tr hSumLoU (r_le_add_r hErrNN))
  have hsHiSumAbs : (f64ValRat sHi - f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le_self hErrNN) hSumHiL)
      (r_tr hSumHiU (r_al hErrBound))
  have ⟨hrLoF, hrLoU, hrLoL⟩ := ivNextDn_fsub_tight hsLoF hpUpF hrLoRel
    (r_tr hsLoSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have ⟨hrHiF, hrHiL, hrHiU⟩ := ivNextUp_fsub_tight hsHiF hpDnF hrHiRel
    (r_tr hsHiSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have h4uLo := r_tr (r_ml hsLoSumAbs (r_cu_nn 4)) h4uSum
  have h4uHi := r_tr (r_ml hsHiSumAbs (r_cu_nn 4)) h4uSum
  refine ⟨hpDnF, hpUpF, hrLoF, hrHiF, ?_, r_tr hrLoU hSumLoU, r_tr hSumHiL hrHiL, ?_⟩
  · have h1 := r_tr (r_sub_le hSumLoL (r_ar h4uLo)) hrLoL
    rw [r_sub_add_eq, Rat.add_assoc] at h1
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    exact r_tr (r_sub_le Rat.le_refl (r_al (iv_err_bump hM0))) h1
  · have h1 := r_tr hrHiU (by
      rw [Rat.add_assoc]; exact r_add_le hSumHiU (r_ar h4uHi))
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    rw [Rat.add_assoc exactNew, Rat.add_assoc ((k : Rat) * _)] at h1
    exact r_tr h1 (r_al (r_al (iv_err_bump hM0)))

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
  have _ := hkLt; have _ := hK; have _ := hM0; have _ := htErr0
  have hsumNN : 0 ≤ f64ValRat acc + f64ValRat termHi := r_an (r_tr hex0 hPrevL) (r_tr ht0 hTermL)
  have hsumU : f64ValRat acc + f64ValRat termHi ≤
      exactOld + term + ((k : Rat) * (termErr + addErr) + termErr) := by
    have h1 := r_add_le hPrevU hTermU
    rwa [show exactOld + (k : Rat) * (termErr + addErr) + (term + termErr) =
      exactOld + term + ((k : Rat) * (termErr + addErr) + termErr) by ac_rfl] at h1
  have hsumLe2M : f64ValRat acc + f64ValRat termHi ≤ 2 * M :=
    r_tr hsumU (by rw [r_two_mul]; exact r_add_le hsumM hTotErr)
  have hsumAbs : (f64ValRat acc + f64ValRat termHi).abs ≤ pow2Z 1019 := by
    rw [r_abs_of_nonneg hsumNN]; exact r_tr hsumLe2M (pow2Z_two_mul_le hM (c := 1019) (by decide))
  have ⟨hupF, hupL, hupU⟩ :=
    ivNextUp_fadd_tight haccF htermF hrel (r_tr hsumAbs (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hsumNN] at hupU
  have h4u : 4 * u64 * (f64ValRat acc + f64ValRat termHi) + 4 * eta64 ≤ addErr := by
    have h1 := r_ml hsumLe2M (r_cu_nn 4)
    rw [show 4 * u64 * (2 * M) = 8 * u64 * M by rw [← r_nat_mul 4 2 8 rfl]; ac_rfl] at h1
    have h2 : 4 * eta64 ≤ 8 * eta64 := r_mr (by decide) r_eta_nn
    exact r_tr (r_add_le h1 h2) haddErr
  refine ⟨hupF, r_tr (r_add_le hPrevL hTermL) hupL, ?_⟩
  have hfin := r_tr hupU (by rw [Rat.add_assoc]; exact r_add_le hsumU h4u)
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  rwa [show exactOld + term + ((k : Rat) * (termErr + addErr) + termErr) + addErr =
    exactOld + term + ((k : Rat) * (termErr + addErr) + (termErr + addErr)) by ac_rfl] at hfin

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
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (Nat.le_trans (Nat.le_of_lt hkLt) hK)
  have hku : (k : Rat) * (8 * u64) ≤ 1 := by
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      unfold u64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
    have h1 := p2_m r_nn (r_cu_nn 8) hk20 h8u (-30) rfl
    exact r_tr h1 (pow2Z_zero ▸ pow2Z_le_of_le (by decide))
  have hkEta : (k : Rat) * (8 * eta64) ≤ pow2Z (-1052) := by
    have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
      unfold eta64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
    exact p2_m r_nn (r_ce_nn 8) hk20 h8e (-1052) rfl
  have hErrLe : (k : Rat) * (8 * u64 * M + 8 * eta64) ≤ M + pow2Z (-1052) := by
    rw [Rat.mul_add, ← Rat.mul_assoc (k : Rat) (8 * u64)]
    exact r_add_le (r_mul_le_of_le_one hku hM0) hkEta
  have hSumU : f64ValRat acc + f64ValRat termLo ≤ exactOld + term := hTermEq ▸ r_ar hPrevU
  have hSumL : exactOld + term - (k : Rat) * (8 * u64 * M + 8 * eta64) ≤
      f64ValRat acc + f64ValRat termLo := by
    rw [hTermEq]; have h1 := Rat.add_le_add_right (c := term).mpr hPrevL
    rwa [show exactOld - (k : Rat) * (8 * u64 * M + 8 * eta64) + term =
      exactOld + term - (k : Rat) * (8 * u64 * M + 8 * eta64) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h1
  have hsumAbs : (f64ValRat acc + f64ValRat termLo).abs ≤ M + pow2Z (-1052) := by
    refine rat_abs_le_iff.mpr ⟨?_, r_tr hSumU (r_tr hsumM
      (r_le_add_r (Rat.le_of_lt (pow2Z_pos _))))⟩
    have h1 := r_sub_le (r_an hex0 ht0) hErrLe; rw [Rat.sub_eq_add_neg, Rat.zero_add] at h1
    exact r_tr h1 hSumL
  have hsumBd : M + pow2Z (-1052) ≤ pow2Z 1019 := p2_s hM Rat.le_refl 1019 rfl
  have ⟨hdnF, hdnU, hdnL⟩ := ivNextDn_fadd_tight haccF htermF hrel
    (r_tr hsumAbs (r_tr hsumBd (pow2Z_le_of_le (by decide))))
  have h4uSum : 4 * u64 * (M + pow2Z (-1052)) ≤ 4 * u64 * M + eta64 := by
    rw [Rat.mul_add]
    have h1 : 4 * u64 * pow2Z (-1052) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    exact r_al h1
  have h4u := r_tr (r_ml hsumAbs (r_cu_nn 4)) h4uSum; refine ⟨hdnF, ?_, r_tr hdnU hSumU⟩
  have hfin := r_tr (r_sub_le hSumL (r_ar h4u)) hdnL
  rw [r_sub_add_eq] at hfin; refine r_tr ?_ hfin
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  refine r_sub_le Rat.le_refl (r_al ?_)
  rw [Rat.add_assoc]
  exact r_add_le (r_mr (r_mr (by decide) r_u64_nn) hM0)
    (by rw [show eta64 + 4 * eta64 = 5 * eta64 by
          rw [← r_nat_add 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
        exact r_mr (by decide) r_eta_nn)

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
