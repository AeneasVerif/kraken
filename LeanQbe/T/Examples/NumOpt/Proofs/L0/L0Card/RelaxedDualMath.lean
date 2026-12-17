/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedDualMath`: Pure Support-`K` Dual-Lower Rounding Lemmas (`<= std3`)

Pure rational & binary64 outward-rounding error envelopes (`<= std3`, zero `sorry`, zero C0
stepping) factored out of `RelaxedDualComp.lean` (`dualK_pow2_envelopes`, `dualFitK_ub`,
`lam0_sum_lo_step_K`, `conj_sum_hi_step_K`, `leaf_dual_exit_bound_K`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3 {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add (r_add h1 h2) h3
private theorem r_add4 {a1 b1 a2 b2 a3 b3 a4 b4 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) : a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 :=
  r_add (r_add3 h1 h2 h3) h4
private theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_le1_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_1le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qadd_n (a d b c : Nat) (h : (Nat.ble 1 d && (a + b * d == c)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (d : Rat) + (b : Rat) = (c : Rat) / (d : Rat)
  have hb : (b : Rat) = ((b * d : Nat) : Rat) / (d : Rat) :=
    (r_qeq_n (b * d) d b (Bool.and_eq_true_iff.mpr ⟨hd, beq_iff_eq.mpr rfl⟩)).symm
  rw [hb, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_qadd_q (a b d c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_band {x e M d : Rat} (he : e.abs ≤ M) (hlo : e - d ≤ x) (hhi : x ≤ e + d) :
    x.abs ≤ M + d := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar h2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub h1 Rat.le_refl) hlo
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg, ← rat_abs_neg b]; exact rat_abs_add_le a (-b)
private theorem r_p2_nat_le (c k : Nat) (h : Nat.ble c (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) c ≤ pow2Z (k : Int) := by
  change (c : Rat) ≤ pow2Z (k : Int); rw [pow2Z_ofNat_eq k]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_p2_scale {x : Rat} (c k : Nat) (e r : Int) (hx : x ≤ pow2Z e)
    (h1 : Nat.ble c (2 ^ k) = true) (h2 : decide ((k : Int) + e ≤ r) = true) :
    OfNat.ofNat c * x ≤ pow2Z r := by
  have h1' : OfNat.ofNat c * x ≤ pow2Z (k : Int) * pow2Z e :=
    r_tr (r_ml hx (r_nle 0 c rfl)) (r_mr (r_p2_nat_le c k h1) (Rat.le_of_lt (pow2Z_pos e)))
  rw [← pow2Z_add] at h1'; exact r_tr h1' (pow2Z_le_of_le (of_decide_eq_true h2))
private theorem r_p2_add1 {x : Rat} {k c : Int} (hx : x ≤ pow2Z k)
    (hk : decide (0 ≤ k) = true) (hc : decide (k + 1 ≤ c) = true) : x + 1 ≤ pow2Z c := by
  have h1 : (1 : Rat) ≤ pow2Z k := pow2Z_zero ▸ pow2Z_le_of_le (of_decide_eq_true hk)
  refine r_tr ?_ (pow2Z_le_of_le (of_decide_eq_true hc))
  rw [pow2Z_add_one, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]; exact r_add hx h1
private theorem r_p2_le1 {k : Int} (hk : decide (k ≤ 0) = true) : pow2Z k ≤ 1 := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
private theorem r_p2_sum3 {x y z : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hy : y ≤ pow2Z k)
    (hz : z ≤ pow2Z k) (hkc : decide (2 + k ≤ c) = true) : x + y + z ≤ pow2Z c := by
  have h3 : x + y + z ≤ 3 * pow2Z k := by
    rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    exact r_add3 hx hy hz
  exact r_tr h3 (r_p2_scale 3 2 k c Rat.le_refl rfl hkc)
private theorem r_hu4 : 4 * u64 ≤ 1 / 8 := by
  have h := r_ml u64_mul_32_le_quarter (r_qnn 1 8 rfl)
  rw [← Rat.mul_assoc, r_qmul_n 1 8 32 4 rfl] at h
  refine r_tr h ?_
  rw [Rat.mul_comm]
  exact r_le1_mul (r_qle_n 1 4 1 rfl) (r_qnn 1 8 rfl)
private theorem r_4u_le1 : 4 * u64 ≤ 1 := r_tr r_hu4 (r_qle_n 1 8 1 rfl)
private theorem r_4u_nn : (0 : Rat) ≤ 4 * u64 := r_mn (r_nle 0 4 rfl) r_u
private theorem r_4u_mul_le {c : Nat} {x : Rat} (hc : Nat.ble c 8 = true) (hx : 0 ≤ x) :
    4 * u64 * (OfNat.ofNat c * x) ≤ x := by
  refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 c rfl) hx)) ?_
  rw [← Rat.mul_assoc]
  have h1 : (1 / 8 : Rat) * OfNat.ofNat c ≤ 1 := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def]
    exact r_qle_n c 8 1 (Bool.and_eq_true_iff.mpr ⟨rfl, by simpa [Nat.one_mul] using hc⟩)
  exact r_le1_mul h1 hx
private theorem r_nat_s1 (c : Nat) (x : Rat) : ((c + 1 : Nat) : Rat) * x = (c : Rat) * x + x := by
  rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
private theorem r_p2_neg1 : pow2Z (-1) = (1 : Rat) / 2 := pow2Z_neg_one
private theorem r_p2_neg2 : pow2Z (-2) = (1 : Rat) / 4 := pow2Z_neg2_eq
private theorem r_p2_one_le {k : Int} (hk : decide (0 ≤ k) = true) : (1 : Rat) ≤ pow2Z k :=
  pow2Z_zero ▸ pow2Z_le_of_le (of_decide_eq_true hk)

/-! ## 1. Pure Support-`K` Dual-Lower Outward-Rounding Lemmas (`<= std3`) -/

public theorem dualK_mrHat_le_416 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β ≤ pow2Z 416 :=
  Rat.le_trans (l0LeafMrHatK_le_card Rg hKp) (l0_card_regime_pow2_bounds Rg hpM).2.2.1

public theorem dualK_pow2_envelopes {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat}
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200) :
    let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
    let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
    let M_v := l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β
    let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
    let cj1 := Rg.M_β * (M_v + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
    let M_cj := (K : Rat) * cj1
    let M_l0 := (K : Rat) * M_lam0
    M_rh ≤ pow2Z 416 ∧ M_df ≤ pow2Z 854 ∧ cj1 ≤ pow2Z 846 ∧ M_cj ≤ pow2Z 860 ∧
    0 ≤ δ_c ∧ δ_c ≤ pow2Z 840 ∧ (K : Rat) * δ_c ≤ pow2Z 854 ∧ M_l0 ≤ pow2Z 214 ∧
    (n : Rat) ≤ pow2Z 20 ∧ (K : Rat) ≤ pow2Z 14 := by
  have hMr416 := dualK_mrHat_le_416 Rg hpM hKp
  have hMrNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hK14 : (K : Rat) ≤ pow2Z 14 :=
    r_tr (Rat.natCast_le_natCast.mpr hKp) (cardMaxP_le_pow2Z14 hpM)
  have hMvBds := l0CardDualMvK_pow2_bounds Rg hpM hKp
  have hMdf854 : (n : Rat) * (Rg.M_y * l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β +
      ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)) ≤ pow2Z 854 := by
    have h1 := pow2Z_mul_le Rg.hMy hMrNN Rg.hNoOverflow.2.1 hMr416 (c := 616) (by decide)
    have h2 : ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) ≤ pow2Z 832 :=
      pow2Z_mul_le hMrNN hMrNN hMr416 hMr416 (c := 832) (by decide)
    have h3 := pow2Z_sum_le h1 h2 (k := 832) (c := 834) (by decide) (by decide) (by decide)
    exact pow2Z_mul_le r_nn (r_an (r_mn Rg.hMy hMrNN) (ratSq_nonneg _)) hn20 h3 (c := 854)
      (by decide)
  have hcj1_846 : Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β ≤ pow2Z 846 := by
    have h1 := pow2Z_sum_le hMvBds.2.1 Rg.hNoOverflow.2.2.2.1 (k := 644) (c := 645) (by decide)
      (by decide) (by decide)
    have h2 := pow2Z_mul_le Rg.hMβ (r_an hMvBds.1 Rg.hMlam) Rg.hNoOverflow.2.2.1 h1 (c := 845)
      (by decide)
    have hsq : ratSq Rg.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le Rg.hMβ Rg.hMβ Rg.hNoOverflow.2.2.1 Rg.hNoOverflow.2.2.1 (c := 400) (by decide)
    have h3 := pow2Z_mul_le Rg.hMρ (ratSq_nonneg Rg.M_β) Rg.hNoOverflow.2.2.2.2.1 hsq (c := 600)
      (by decide)
    exact pow2Z_sum_le h2 h3 (k := 845) (c := 846) (by decide) (by decide) (by decide)
  have hcj1NN : 0 ≤ Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β :=
    r_an (r_mn Rg.hMβ (r_an hMvBds.1 Rg.hMlam)) (r_mn Rg.hMρ (ratSq_nonneg Rg.M_β))
  have hMcj860 : (K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β) ≤ pow2Z 860 :=
    pow2Z_mul_le r_nn hcj1NN hK14 hcj1_846 (c := 860) (by decide)
  have hδcNN : 0 ≤ l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ := by
    unfold l0CardDualConjDeltaK coordConjDeltaGen
    exact r_an (r_an (r_an (r_mn (r_mn (r_nle 0 4 rfl) Rg.hMβ) hMvBds.2.2.1)
      (r_mn (r_mn (r_nle 0 128 rfl) r_u) hcj1NN))
      (r_mn (r_mn (r_nle 0 128 rfl) (r_an (r_an Rg.hMβ Rg.hMρ) (r_nle 0 1 rfl))) r_e))
      (r_mn (r_nle 0 128 rfl) (Rat.le_of_lt (pow2Z_pos (-870))))
  have hδc840 : l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ ≤ pow2Z 840 := by
    unfold l0CardDualConjDeltaK coordConjDeltaGen
    have h4b : 4 * Rg.M_β ≤ pow2Z 202 := r_p2_scale 4 2 200 202 Rg.hNoOverflow.2.2.1 rfl rfl
    have h1 := pow2Z_mul_le (r_mn (r_nle 0 4 rfl) Rg.hMβ) hMvBds.2.2.1 h4b hMvBds.2.2.2 (c := 818)
      (by decide)
    have h128u : 128 * u64 ≤ pow2Z (-46) := r_p2_scale 128 7 (-53) (-46) u64_le_pow2Z rfl rfl
    have h2 := pow2Z_mul_le (r_mn (r_nle 0 128 rfl) r_u) hcj1NN h128u hcj1_846
      (c := 800) (by decide)
    have hbr : Rg.M_β + Rg.M_ρ + 1 ≤ pow2Z 202 :=
      r_p2_sum3 Rg.hNoOverflow.2.2.1 Rg.hNoOverflow.2.2.2.2.1 (r_p2_one_le rfl) rfl
    have h128e : 128 * eta64 ≤ pow2Z (-1068) :=
      r_p2_scale 128 7 (-1075) (-1068) eta64_le_pow2Z rfl rfl
    have h3a : 128 * (Rg.M_β + Rg.M_ρ + 1) * eta64 ≤ pow2Z (-866) := by
      rw [show 128 * (Rg.M_β + Rg.M_ρ + 1) * eta64 =
        (Rg.M_β + Rg.M_ρ + 1) * (128 * eta64) by ac_rfl]
      exact pow2Z_mul_le (r_an (r_an Rg.hMβ Rg.hMρ) (r_nle 0 1 rfl))
        (r_mn (r_nle 0 128 rfl) r_e) hbr h128e (c := -866) (by decide)
    have h3b : 128 * pow2Z (-870) ≤ pow2Z (-863) :=
      r_p2_scale 128 7 (-870) (-863) Rat.le_refl rfl rfl
    have h12 := pow2Z_sum_le h1 h2 (k := 818) (c := 820) (by decide) (by decide) (by decide)
    have h123a := pow2Z_sum_le h12 h3a (k := 820) (c := 822) (by decide) (by decide) (by decide)
    exact pow2Z_sum_le h123a h3b (k := 822) (c := 840) (by decide) (by decide) (by decide)
  have hKδ854 := pow2Z_mul_le r_nn hδcNN hK14 hδc840 (c := 854) (by decide)
  have hMl0_214 := pow2Z_mul_le r_nn hMl0NN hK14 hMl0200 (c := 214) (by decide)
  exact ⟨hMr416, hMdf854, hcj1_846, hMcj860, hδcNN, hδc840, hKδ854, hMl0_214, hn20, hK14⟩

public theorem dualFitK_ub {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {θ : RVec n}
    (hθ : ∀ i : Fin n, (θ i).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    {lo1 hi2 : BitVec 64}
    (hlo1Lo : dot B.y θ - 32 * (n : Rat) * u64 * ((n : Rat) * Rg.M_y *
        l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) - 32 * (n : Rat) * eta64 ≤ f64ValRat lo1)
    (hlo1Hi : f64ValRat lo1 ≤ dot B.y θ)
    (hhi2Lo : normSq θ ≤ f64ValRat hi2)
    (hhi2Hi : f64ValRat hi2 ≤ normSq θ + 32 * (n : Rat) * u64 *
        ((n : Rat) * ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)) + 32 * (n : Rat) * eta64) :
    let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
    let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
    ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 ∧
    ∀ halfTt : BitVec 64,
      (1 / 2) * f64ValRat hi2 ≤ f64ValRat halfTt →
      f64ValRat halfTt ≤ (1 / 2) * f64ValRat hi2 + 4 * u64 * ((1 / 2) * f64ValRat hi2).abs + 4 *
        eta64 →
      (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 ∧
      ∀ dFit : BitVec 64,
        f64ValRat lo1 - f64ValRat halfTt - 4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs - 4 *
          eta64 ≤
          f64ValRat dFit →
        f64ValRat dFit ≤ f64ValRat lo1 - f64ValRat halfTt →
        f64ValRat dFit ≤ dot B.y θ - (1 / 2) * normSq θ ∧
        dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * M_df -
          80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dFit := by
  intro M_rh M_df
  have hEnv := dualK_pow2_envelopes Rg hpM hKp (M_lam0 := 0) Rat.le_refl
    (Rat.le_of_lt (pow2Z_pos 200))
  have hMdf854 := hEnv.2.1; have hn20 := hEnv.2.2.2.2.2.2.2.2.1
  have hMrNN : 0 ≤ M_rh := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hdotAbs : (dot B.y θ).abs ≤ (n : Rat) * Rg.M_y * M_rh := by
    unfold dot; refine r_tr (finSum_abs_le_l1 _) ?_; unfold l1Norm
    have h1 := finSum_le (f := fun i : Fin n => (B.y i * θ i).abs)
      (g := fun _ : Fin n => Rg.M_y * M_rh) fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hy i) (hθ i)
    rw [finSum_const, ← Rat.mul_assoc] at h1; exact h1
  have hnsUb : normSq θ ≤ (n : Rat) * ratSq M_rh := by
    unfold normSq; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := θ i) (b := M_rh)
      (by rw [r_abs_nn hMrNN]; exact hθ i)
  have hnsNN : 0 ≤ normSq θ := normSq_nonneg θ
  have h32n25 : 32 * (n : Rat) ≤ pow2Z 25 := r_p2_scale 32 5 20 25 hn20 rfl rfl
  have h32nNN : 0 ≤ 32 * (n : Rat) := r_mn (r_nle 0 32 rfl) r_nn
  have h32nu : 32 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h2 := pow2Z_mul_le h32nNN r_u h32n25 u64_le_pow2Z (c := -28) (by decide)
    exact r_tr h2 (r_p2_neg2 ▸ pow2Z_le_of_le (by decide))
  have h32ne : 32 * (n : Rat) * eta64 ≤ pow2Z 854 :=
    r_tr (pow2Z_mul_le h32nNN r_e h32n25 eta64_le_pow2Z (c := -1050) (by decide))
      (pow2Z_le_of_le (by decide))
  have hMdfNN : 0 ≤ M_df := r_mn r_nn (r_an (r_mn Rg.hMy hMrNN) (ratSq_nonneg M_rh))
  have h1n : (n : Rat) * Rg.M_y * M_rh ≤ M_df := by
    dsimp only [M_df]; rw [Rat.mul_add, ← Rat.mul_assoc]
    exact r_le_add_r (r_mn r_nn (ratSq_nonneg M_rh))
  have h2n : (n : Rat) * ratSq M_rh ≤ M_df := by
    dsimp only [M_df]; rw [Rat.mul_add]
    exact r_le_add_l (r_mn r_nn (r_mn Rg.hMy hMrNN))
  have hhi2NN : 0 ≤ f64ValRat hi2 := r_tr hnsNN hhi2Lo
  have hhi2Ub : f64ValRat hi2 ≤ 2 * M_df + 32 * (n : Rat) * eta64 := by
    have h1 := r_tr hnsUb h2n
    have h2 := r_tr (r_mr h32nu (r_mn r_nn (ratSq_nonneg M_rh)))
      (r_tr (r_ml h2n (r_qnn 1 4 rfl)) (r_le1_mul (r_qle_n 1 4 1 rfl) hMdfNN))
    refine r_tr hhi2Hi (r_ar ?_)
    rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]; exact r_add h1 h2
  have hhi2Abs : (f64ValRat hi2).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 := by
    rw [r_abs_nn hhi2NN]; exact hhi2Ub
  have hhalf950 : ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 := by
    rw [rat_abs_mul, rat_abs_half]
    have h1 := r_tr (r_le1_mul (r_qle_n 1 2 1 rfl) (rat_abs_nonneg _)) hhi2Abs
    exact r_tr h1 (r_tr (r_add (r_ml hMdf854 (r_nle 0 2 rfl)) h32ne)
      (by rw [show 2 * pow2Z 854 + pow2Z 854 = 3 * pow2Z 854 by
            rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
          exact r_p2_scale 3 2 854 950 Rat.le_refl rfl rfl))
  refine ⟨hhalf950, fun halfTt hh1 hh2 => ?_⟩
  have hlo1Abs : (f64ValRat lo1).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 := by
    have h1 := r_tr hdotAbs h1n
    have h2 := r_tr (r_mr h32nu (r_mn (r_mn r_nn Rg.hMy) hMrNN))
      (r_tr (r_ml h1n (r_qnn 1 4 rfl)) (r_le1_mul (r_qle_n 1 4 1 rfl) hMdfNN))
    have hlo' : dot B.y θ - (M_df + 32 * (n : Rat) * eta64) ≤ f64ValRat lo1 := by
      rw [r_sub_sub] at hlo1Lo; exact r_tr (r_sub Rat.le_refl (r_ar h2)) hlo1Lo
    have hhi' : f64ValRat lo1 ≤ dot B.y θ + (M_df + 32 * (n : Rat) * eta64) :=
      r_tr hlo1Hi (r_le_add_r (r_an hMdfNN (r_mn h32nNN r_e)))
    have hb := r_abs_band h1 hlo' hhi'
    rwa [show M_df + (M_df + 32 * (n : Rat) * eta64) = 2 * M_df + 32 * (n : Rat) * eta64 by
      rw [← Rat.add_assoc, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]] at hb
  have hneNN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_e
  have habsH : ((1 / 2) * f64ValRat hi2).abs = (1 / 2) * f64ValRat hi2 := by
    rw [rat_abs_mul, rat_abs_half, r_abs_nn hhi2NN]
  rw [habsH] at hh2
  have hhalfNN : 0 ≤ f64ValRat halfTt := r_tr (r_mn (r_qnn 1 2 rfl) hhi2NN) hh1
  have hhalfAbs : (f64ValRat halfTt).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 + 4 * eta64 := by
    rw [r_abs_nn hhalfNN]
    have h4h : 4 * u64 * ((1 / 2) * f64ValRat hi2) ≤ (1 / 2) * f64ValRat hi2 :=
      r_le1_mul r_4u_le1 (r_mn (r_qnn 1 2 rfl) hhi2NN)
    have hsum : (1 / 2) * f64ValRat hi2 + 4 * u64 * ((1 / 2) * f64ValRat hi2) ≤ f64ValRat hi2 := by
      refine r_tr (r_al h4h) ?_
      rw [← Rat.add_mul, r_qadd_q 1 1 2 2 rfl, r_qeq_n 2 2 1 rfl, Rat.one_mul]; exact Rat.le_refl
    exact r_tr hh2 (r_ar (r_tr hsum hhi2Ub))
  have hsubAbs : (f64ValRat lo1 - f64ValRat halfTt).abs ≤
      4 * M_df + 64 * (n : Rat) * eta64 + 4 * eta64 := by
    refine r_tr (r_abs_sub_le _ _) (r_tr (r_add hlo1Abs hhalfAbs) ?_)
    rw [show 2 * M_df + 32 * (n : Rat) * eta64 + (2 * M_df + 32 * (n : Rat) * eta64 + 4 * eta64) =
      (2 + 2) * M_df + (32 + 32) * (n : Rat) * eta64 + 4 * eta64 by
        rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_nadd 2 2 4 rfl, r_nadd 32 32 64 rfl]
    exact Rat.le_refl
  have hsub950 : (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 := by
    have h4e : 4 * eta64 ≤ pow2Z 854 := r_p2_scale 4 2 (-1075) 854 eta64_le_pow2Z rfl rfl
    have h64 : 64 * (n : Rat) * eta64 ≤ 2 * pow2Z 854 := by
      rw [show 64 * (n : Rat) * eta64 = 2 * (32 * (n : Rat) * eta64) by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 32 64 rfl]]
      exact r_ml h32ne (r_nle 0 2 rfl)
    refine r_tr hsubAbs (r_tr (r_add3 (r_ml hMdf854 (r_nle 0 4 rfl)) h64 h4e) ?_)
    rw [show 4 * pow2Z 854 + 2 * pow2Z 854 + pow2Z 854 = 7 * pow2Z 854 by
      rw [← r_nadd 6 1 7 rfl, ← r_nadd 4 2 6 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
    exact r_p2_scale 7 3 854 950 Rat.le_refl rfl rfl
  refine ⟨hsub950, fun dFit hd1 hd2 => ⟨?_, ?_⟩⟩
  · exact r_tr hd2 (r_sub hlo1Hi (r_tr (r_ml hhi2Lo (r_qnn 1 2 rfl)) hh1))
  · have h4uh := r_ml hhi2Abs r_4u_nn
    have h4us := r_ml hsubAbs r_4u_nn
    have hnuNN : 0 ≤ (n : Rat) * u64 := r_mn r_nn r_u
    have hm1 : 32 * (n : Rat) * u64 * ((n : Rat) * Rg.M_y * M_rh) ≤
        32 * (n : Rat) * u64 * M_df :=
      r_ml h1n (r_mn (r_mn (r_nle 0 32 rfl) r_nn) r_u)
    have hm2 : 16 * (n : Rat) * u64 * ((n : Rat) * ratSq M_rh) ≤
        16 * (n : Rat) * u64 * M_df :=
      r_ml h2n (r_mn (r_mn (r_nle 0 16 rfl) r_nn) r_u)
    have hne4u : 4 * u64 * (64 * (n : Rat) * eta64 + 4 * eta64) ≤
        8 * (n : Rat) * eta64 + eta64 := by
      rw [Rat.mul_add]
      refine r_add ?_ (r_4u_mul_le (c := 4) rfl r_e)
      rw [show 4 * u64 * (64 * (n : Rat) * eta64) =
        (4 * u64) * (64 * ((n : Rat) * eta64)) by ac_rfl]
      refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 64 rfl) hneNN)) ?_
      rw [← Rat.mul_assoc, r_qmul_n 1 8 64 8 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
    have hne4h : 4 * u64 * ((1 / 2) * (32 * (n : Rat) * eta64)) ≤ 2 * (n : Rat) * eta64 := by
      rw [show (1 / 2 : Rat) * (32 * (n : Rat) * eta64) = 16 * ((n : Rat) * eta64) by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_qmul_n 1 2 32 16 rfl, Rat.mul_assoc]]
      refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 16 rfl) hneNN)) ?_
      rw [← Rat.mul_assoc, r_qmul_n 1 8 16 2 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
    have hhh : f64ValRat halfTt ≤ (1 / 2) * normSq θ +
        (16 * (n : Rat) * u64 + 4 * u64) * M_df + (18 * (n : Rat) * eta64 + 4 * eta64) := by
      have h1 : (1 / 2) * f64ValRat hi2 ≤ (1 / 2) * normSq θ +
          16 * (n : Rat) * u64 * M_df + 16 * (n : Rat) * eta64 := by
        refine r_tr (r_ml hhi2Hi (r_qnn 1 2 rfl)) ?_
        rw [Rat.mul_add, Rat.mul_add]
        refine r_add (r_al ?_) ?_
        · rw [show (1 / 2 : Rat) * (32 * (n : Rat) * u64 * ((n : Rat) * ratSq M_rh)) =
            16 * (n : Rat) * u64 * ((n : Rat) * ratSq M_rh) by
            rw [show (1 / 2 : Rat) * (32 * (n : Rat) * u64 * ((n : Rat) * ratSq M_rh)) =
              ((1 / 2) * 32) * (n : Rat) * u64 * ((n : Rat) * ratSq M_rh) by ac_rfl,
              r_qmul_n 1 2 32 16 rfl]]
          exact hm2
        · rw [show (1 / 2 : Rat) * (32 * (n : Rat) * eta64) = 16 * (n : Rat) * eta64 by
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_qmul_n 1 2 32 16 rfl]]
          exact Rat.le_refl
      have h2 : 4 * u64 * ((1 / 2) * f64ValRat hi2) ≤ 4 * u64 * M_df + 2 * (n : Rat) * eta64 := by
        have ha : 4 * u64 * ((1 / 2) * f64ValRat hi2) ≤
            4 * u64 * ((1 / 2) * (2 * M_df + 32 * (n : Rat) * eta64)) :=
          r_ml (r_ml hhi2Ub (r_qnn 1 2 rfl)) r_4u_nn
        refine r_tr ha ?_
        rw [Rat.mul_add, Rat.mul_add,
          show 4 * u64 * ((1 / 2) * (2 * M_df)) = 4 * u64 * M_df by
            rw [← Rat.mul_assoc (1 / 2), r_qmul_n 1 2 2 1 rfl, Rat.one_mul]]
        exact r_al hne4h
      refine r_tr hh2 (r_tr (r_ar (r_add h1 h2)) ?_)
      rw [show (1 / 2) * normSq θ + 16 * (n : Rat) * u64 * M_df + 16 * (n : Rat) * eta64 +
            (4 * u64 * M_df + 2 * (n : Rat) * eta64) + 4 * eta64 =
          (1 / 2) * normSq θ + (16 * (n : Rat) * u64 + 4 * u64) * M_df +
            ((16 + 2) * (n : Rat) * eta64 + 4 * eta64) by
            rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl,
        r_nadd 16 2 18 rfl]
      exact Rat.le_refl
    have h4s : 4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs ≤
        16 * u64 * M_df + (8 * (n : Rat) * eta64 + eta64) := by
      refine r_tr h4us ?_
      rw [Rat.add_assoc, Rat.mul_add, show 4 * u64 * (4 * M_df) = 16 * u64 * M_df by
        rw [show 4 * u64 * (4 * M_df) = (4 * 4) * u64 * M_df by ac_rfl, r_nmul 4 4 16 rfl]]
      exact r_al hne4u
    have hlo' : dot B.y θ - 32 * (n : Rat) * u64 * M_df - 32 * (n : Rat) * eta64 ≤ f64ValRat lo1 :=
      r_tr (r_sub (r_sub Rat.le_refl hm1) Rat.le_refl) hlo1Lo
    have hcomb := r_tr (r_sub (r_sub (r_sub hlo' hhh) h4s) Rat.le_refl) hd1
    refine r_tr ?_ hcomb
    have hrew : dot B.y θ - 32 * (n : Rat) * u64 * M_df - 32 * (n : Rat) * eta64 -
        ((1 / 2) * normSq θ + (16 * (n : Rat) * u64 + 4 * u64) * M_df +
          (18 * (n : Rat) * eta64 + 4 * eta64)) -
        (16 * u64 * M_df + (8 * (n : Rat) * eta64 + eta64)) - 4 * eta64 =
        dot B.y θ - (1 / 2) * normSq θ -
          ((48 * (n : Rat) + 20) * u64 * M_df + (58 * (n : Rat) + 9) * eta64) := by
      have hsub : ∀ a b1 b2 c d1 d2 d3 e1 e2 e3 : Rat,
          a - b1 - b2 - (c + d1 + d2) - (d3 + e1) - e2 =
            (a - c) - ((b1 + d1 + d3) + (b2 + d2 + e1 + e2)) := by
        intro a b1 b2 c d1 d2 d3 e1 e2 _
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add,
          Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add,
          Rat.neg_add]; ac_rfl
      rw [hsub _ _ _ _ _ _ _ _ _ 0]; congr 1; congr 1
      · have h1 : (48 : Rat) = 32 + 16 := (r_nadd 32 16 48 rfl).symm
        have h2 : (20 : Rat) = 4 + 16 := (r_nadd 4 16 20 rfl).symm
        have habs : ∀ x y : Rat, 32 * x + (16 * x + 4 * y) + 16 * y =
            (32 + 16) * x + (4 + 16) * y := fun x y => by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl
        have h1' : (48 * (n : Rat) + 20) * u64 * M_df =
            (32 + 16) * ((n : Rat) * u64 * M_df) + (4 + 16) * (u64 * M_df) := by
          rw [h1, h2, Rat.add_mul, Rat.add_mul,
            show (32 + 16 : Rat) * (n : Rat) * u64 * M_df =
              (32 + 16) * ((n : Rat) * u64 * M_df) by ac_rfl,
            show (4 + 16 : Rat) * u64 * M_df = (4 + 16) * (u64 * M_df) by ac_rfl]
        rw [h1', Rat.add_mul (16 * (n : Rat) * u64),
          show 32 * (n : Rat) * u64 * M_df = 32 * ((n : Rat) * u64 * M_df) by ac_rfl,
          show 16 * (n : Rat) * u64 * M_df = 16 * ((n : Rat) * u64 * M_df) by ac_rfl,
          show 4 * u64 * M_df = 4 * (u64 * M_df) by ac_rfl,
          show 16 * u64 * M_df = 16 * (u64 * M_df) by ac_rfl]
        exact habs _ _
      · have h3 : (58 : Rat) = 32 + 18 + 8 := by rw [r_nadd 32 18 50 rfl, r_nadd 50 8 58 rfl]
        have h4 : (9 : Rat) = 4 + 1 + 4 := by rw [r_nadd 4 1 5 rfl, r_nadd 5 4 9 rfl]
        have habs : ∀ x y : Rat, 32 * x + (18 * x + 4 * y) + (8 * x + y) + 4 * y =
            (32 + 18 + 8) * x + (4 + 1 + 4) * y := fun x y => by
          rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl
        rw [h3, h4, Rat.add_mul,
          show 32 * (n : Rat) * eta64 = 32 * ((n : Rat) * eta64) by ac_rfl,
          show 18 * (n : Rat) * eta64 = 18 * ((n : Rat) * eta64) by ac_rfl,
          show 8 * (n : Rat) * eta64 = 8 * ((n : Rat) * eta64) by ac_rfl,
          show (32 + 18 + 8) * (n : Rat) * eta64 = (32 + 18 + 8) * ((n : Rat) * eta64) by ac_rfl]
        exact habs _ _
    rw [r_sub_sub (dot B.y θ - (1 / 2) * normSq θ), hrew]; refine r_sub Rat.le_refl ?_
    have hnuM := r_mn hnuNN hMdfNN; have huM := r_mn r_u hMdfNN
    have hA : (48 * (n : Rat) + 20) * u64 * M_df ≤ 80 * ((n : Rat) + 1) * u64 * M_df := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]
      refine r_add ?_ ?_
      · rw [show 48 * (n : Rat) * u64 * M_df = 48 * ((n : Rat) * u64 * M_df) by ac_rfl,
          show 80 * (n : Rat) * u64 * M_df = 80 * ((n : Rat) * u64 * M_df) by ac_rfl]
        exact r_mr (r_nle 48 80 rfl) hnuM
      · rw [show 20 * u64 * M_df = 20 * (u64 * M_df) by ac_rfl,
          show 80 * u64 * M_df = 80 * (u64 * M_df) by ac_rfl]
        exact r_mr (r_nle 20 80 rfl) huM
    have hB : (58 * (n : Rat) + 9) * eta64 ≤ 80 * ((n : Rat) + 1) * eta64 := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul]
      refine r_add ?_ (r_mr (r_nle 9 80 rfl) r_e)
      rw [show 58 * (n : Rat) * eta64 = 58 * ((n : Rat) * eta64) by ac_rfl,
        show 80 * (n : Rat) * eta64 = 80 * ((n : Rat) * eta64) by ac_rfl]
      exact r_mr (r_nle 58 80 rfl) hneNN
    exact r_add hA hB

public theorem lam0_sum_lo_step_K {p K c j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) (hcLt : c < K) (hj : j < p)
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hfNN : ∀ k : Fin p, 0 ≤ f k) (hfUb : rangeSum 0 j f ≤ (c : Rat) * M_lam0)
    (hfJ : f ⟨j, hj⟩ ≤ M_lam0) {flLo lW : BitVec 64}
    (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hFlHi : f64ValRat flLo ≤ rangeSum 0 j f)
    (hFlLo : rangeSum 0 j f - (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
      f64ValRat flLo) :
    (f64ValRat flLo + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ flN : BitVec 64,
      f64ValRat flLo + f64ValRat lW - 4 * u64 * (f64ValRat flLo + f64ValRat lW).abs - 4 * eta64 ≤
        f64ValRat flN →
      f64ValRat flN ≤ f64ValRat flLo + f64ValRat lW →
      f64ValRat flN ≤ rangeSum 0 (j + 1) f ∧
      rangeSum 0 (j + 1) f - ((c + 1 : Nat) : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
        f64ValRat flN := by
  have hK14 : (K : Rat) ≤ pow2Z 14 :=
    r_tr (Rat.natCast_le_natCast.mpr hKp) (cardMaxP_le_pow2Z14 hpM)
  have h8K17 : 8 * (K : Rat) ≤ pow2Z 17 := r_p2_scale 8 3 14 17 hK14 rfl rfl
  have h8Ku : 8 * (K : Rat) * u64 ≤ 1 / 2 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 8 rfl) r_nn) r_u h8K17 u64_le_pow2Z (c := -36) (by decide))
      (r_p2_neg1 ▸ pow2Z_le_of_le (by decide))
  have h6Ku : 6 * (K : Rat) * u64 ≤ 1 / 2 :=
    r_tr (r_mr (r_mr (r_nle 6 8 rfl) r_nn) r_u) h8Ku
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hcLt)
  have hc1LeK : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hcLt
  have hMl0NN' : 0 ≤ (K : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hSumNN : 0 ≤ rangeSum 0 j f := finSum_nonneg fun k => by
    split; exact hfNN k; exact Rat.le_refl
  have hErrLe : (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
      (1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64 := by
    have h1 := r_mr hcLeK
      (r_an (r_mn (r_mn (r_nle 0 6 rfl) r_u) hMl0NN') (r_mn (r_nle 0 8 rfl) r_e))
    refine r_tr h1 ?_
    rw [Rat.mul_add, show (K : Rat) * (6 * u64 * ((K : Rat) * M_lam0)) =
        (6 * (K : Rat) * u64) * ((K : Rat) * M_lam0) by ac_rfl,
      show (K : Rat) * (8 * eta64) = 8 * (K : Rat) * eta64 by ac_rfl]
    exact r_ar (r_mr h6Ku hMl0NN')
  have hStep : rangeSum 0 (j + 1) f = rangeSum 0 j f + f ⟨j, hj⟩ :=
    rangeSum_step (Nat.zero_le j) hj f
  have hNextUb : rangeSum 0 (j + 1) f ≤ (K : Rat) * M_lam0 := by
    have h1 := r_mr hc1LeK hMl0NN; rw [r_nat_s1] at h1
    rw [hStep]; exact r_tr (r_add hfUb hfJ) h1
  have hNextNN : 0 ≤ rangeSum 0 (j + 1) f := by rw [hStep]; exact r_an hSumNN (hfNN ⟨j, hj⟩)
  have hAbs : (f64ValRat flLo + f64ValRat lW).abs ≤
      (3 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64 := by
    rw [hlV]
    have hlo' : rangeSum 0 (j + 1) f - ((1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64) ≤
        f64ValRat flLo + f ⟨j, hj⟩ := by
      rw [hStep, show rangeSum 0 j f + f ⟨j, hj⟩ - ((1 / 2) * ((K : Rat) * M_lam0) +
          8 * (K : Rat) * eta64) =
        (rangeSum 0 j f - ((1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64)) +
          f ⟨j, hj⟩ by rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
      exact r_ar (r_tr (r_sub Rat.le_refl hErrLe) hFlLo)
    have hhi' : f64ValRat flLo + f ⟨j, hj⟩ ≤
        rangeSum 0 (j + 1) f + ((1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64) :=
      r_tr (by rw [hStep]; exact r_ar hFlHi)
        (r_le_add_r (r_an (r_mn (r_qnn 1 2 rfl) hMl0NN') (r_mn (r_mn (r_nle 0 8 rfl) r_nn) r_e)))
    have hb := r_abs_band (by rw [r_abs_nn hNextNN]; exact hNextUb) hlo' hhi'
    rwa [show (K : Rat) * M_lam0 + ((1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64) =
      (3 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64 by
        rw [← Rat.add_assoc, show (K : Rat) * M_lam0 + (1 / 2) * ((K : Rat) * M_lam0) =
          (1 / 2 + 1) * ((K : Rat) * M_lam0) by rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
          r_qadd_n 1 2 1 3 rfl]] at hb
  have h950 : (f64ValRat flLo + f64ValRat lW).abs ≤ pow2Z 950 := by
    have hM214 := pow2Z_mul_le r_nn hMl0NN hK14 hMl0200 (c := 214) (by decide)
    have h8Ke : 8 * (K : Rat) * eta64 ≤ pow2Z 214 :=
      r_tr (pow2Z_mul_le (r_mn (r_nle 0 8 rfl) r_nn) r_e h8K17 eta64_le_pow2Z (c := -1058)
        (by decide)) (pow2Z_le_of_le (by decide))
    refine r_tr hAbs (r_tr (r_add (r_tr (r_mr (r_qle_n 3 2 2 rfl) hMl0NN')
      (r_ml hM214 (r_nle 0 2 rfl))) h8Ke) ?_)
    rw [show 2 * pow2Z 214 + pow2Z 214 = 3 * pow2Z 214 by
      rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
    exact r_p2_scale 3 2 214 950 Rat.le_refl rfl rfl
  refine ⟨h950, fun flN hge hle => ⟨by rw [hStep, ← hlV]; exact r_tr hle (r_ar hFlHi), ?_⟩⟩
  have h4uAbs := r_ml hAbs r_4u_nn
  have h4u8Ke : 4 * u64 * (8 * (K : Rat) * eta64) ≤ 4 * eta64 := by
    rw [show 4 * u64 * (8 * (K : Rat) * eta64) = (8 * (K : Rat) * u64) * (4 * eta64) by ac_rfl]
    exact r_le1_mul (r_tr h8Ku (r_qle_n 1 2 1 rfl)) (r_mn (r_nle 0 4 rfl) r_e)
  have h4uTerm : 4 * u64 * (f64ValRat flLo + f64ValRat lW).abs + 4 * eta64 ≤
      6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64 := by
    refine r_tr (r_ar h4uAbs) ?_
    rw [Rat.mul_add, Rat.add_assoc, show 4 * u64 * ((3 / 2) * ((K : Rat) * M_lam0)) =
      6 * u64 * ((K : Rat) * M_lam0) by
      rw [show 4 * u64 * ((3 / 2) * ((K : Rat) * M_lam0)) =
        (4 * (3 / 2)) * u64 * ((K : Rat) * M_lam0) by ac_rfl, r_nmul_q 4 3 2 6 rfl]]
    refine r_al (r_tr (r_ar h4u8Ke) ?_)
    rw [← Rat.add_mul, r_nadd 4 4 8 rfl]; exact Rat.le_refl
  rw [hStep, r_nat_s1]; rw [hlV] at hge h4uTerm
  refine r_tr ?_ hge
  rw [r_sub_sub, ← r_sub_sub]
  have hstep1 : rangeSum 0 j f + f ⟨j, hj⟩ -
      (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo + f ⟨j, hj⟩ := by
    rw [show rangeSum 0 j f + f ⟨j, hj⟩ - (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) =
      (rangeSum 0 j f - (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64)) + f ⟨j, hj⟩ by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
    exact r_ar hFlLo
  exact r_sub hstep1 h4uTerm

public theorem conj_sum_hi_step_K {n p K c j : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) (hcLt : c < K) (hj : j < p)
    {f : Fin p → Rat}
    (hfb : ∀ k : Fin p, (f k).abs ≤
      Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β)
    (hsumAbs : (rangeSum 0 j f).abs ≤
      (c : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
        Rg.M_ρ * ratSq Rg.M_β))
    {cjHi cjW : BitVec 64}
    (hcjLo : rangeSum 0 j f ≤ f64ValRat cjHi)
    (hcjHi : f64ValRat cjHi ≤ rangeSum 0 j f + (c : Rat) *
      ((3 / 2) * l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ +
        16 * u64 * ((K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
          Rg.M_ρ * ratSq Rg.M_β)) + 16 * eta64))
    (hwLo : f ⟨j, hj⟩ ≤ f64ValRat cjW)
    (hwHi : f64ValRat cjW ≤ f ⟨j, hj⟩ +
      l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ) :
    let cj1 := Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
    let M_cj := (K : Rat) * cj1
    let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
    (f64ValRat cjHi + f64ValRat cjW).abs ≤ pow2Z 950 ∧
    ∀ cjN : BitVec 64,
      f64ValRat cjHi + f64ValRat cjW ≤ f64ValRat cjN →
      f64ValRat cjN ≤ f64ValRat cjHi + f64ValRat cjW +
        4 * u64 * (f64ValRat cjHi + f64ValRat cjW).abs + 4 * eta64 →
      rangeSum 0 (j + 1) f ≤ f64ValRat cjN ∧
      f64ValRat cjN ≤ rangeSum 0 (j + 1) f +
        ((c + 1 : Nat) : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) := by
  intro cj1 M_cj δ_c
  have hEnv := dualK_pow2_envelopes Rg hpM hKp (M_lam0 := 0) Rat.le_refl
    (Rat.le_of_lt (pow2Z_pos 200))
  have hMcj860 := hEnv.2.2.2.1; have hδcNN := hEnv.2.2.2.2.1; have hδc840 := hEnv.2.2.2.2.2.1
  have hKδ854 := hEnv.2.2.2.2.2.2.1; have hK14 := hEnv.2.2.2.2.2.2.2.2.2
  have hcj1NN : 0 ≤ cj1 := r_tr (rat_abs_nonneg _) (hfb ⟨j, hj⟩)
  have hMcjNN : 0 ≤ M_cj := r_mn r_nn hcj1NN
  have hKu : (K : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le r_nn r_u hK14 u64_le_pow2Z (c := -39) (by decide)
  have h64Ku : 64 * (K : Rat) * u64 ≤ 1 := by
    rw [show 64 * (K : Rat) * u64 = 64 * ((K : Rat) * u64) by ac_rfl]
    exact r_tr (r_p2_scale 64 6 (-39) 0 hKu rfl rfl) (by rw [pow2Z_zero]; exact Rat.le_refl)
  have h16Ku : 16 * (K : Rat) * u64 ≤ 1 := r_tr (r_mr (r_mr (r_nle 16 64 rfl) r_nn) r_u) h64Ku
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hcLt)
  have hc1LeK : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hcLt
  have hStep : rangeSum 0 (j + 1) f = rangeSum 0 j f + f ⟨j, hj⟩ :=
    rangeSum_step (Nat.zero_le j) hj f
  have hNextAbs : (rangeSum 0 (j + 1) f).abs ≤ M_cj := by
    have ht := rat_abs_add_le (rangeSum 0 j f) (f ⟨j, hj⟩); rw [← hStep] at ht
    have h1 := r_mr hc1LeK hcj1NN; rw [r_nat_s1] at h1
    exact r_tr ht (r_tr (r_add hsumAbs (hfb ⟨j, hj⟩)) h1)
  have hErrNN : 0 ≤ (3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64 :=
    r_an (r_an (r_mn (r_qnn 3 2 rfl) hδcNN) (r_mn (r_mn (r_nle 0 16 rfl) r_u) hMcjNN))
      (r_mn (r_nle 0 16 rfl) r_e)
  have hErrK : (c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) ≤
      (3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 := by
    refine r_tr (r_mr hcLeK hErrNN) ?_
    rw [Rat.mul_add, Rat.mul_add, show (K : Rat) * ((3 / 2) * δ_c) = (3 / 2) * ((K : Rat) * δ_c)
        by ac_rfl,
      show (K : Rat) * (16 * u64 * M_cj) = (16 * (K : Rat) * u64) * M_cj by ac_rfl,
      show (K : Rat) * (16 * eta64) = 16 * (K : Rat) * eta64 by ac_rfl]
    exact r_ar (r_al (r_le1_mul h16Ku hMcjNN))
  have hAbs : (f64ValRat cjHi + f64ValRat cjW).abs ≤
      2 * M_cj + ((3 / 2) * (K : Rat) + 1) * δ_c + 16 * (K : Rat) * eta64 := by
    have hE : 0 ≤ (3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 + δ_c :=
      r_an (r_an (r_an (r_mn (r_qnn 3 2 rfl) (r_mn r_nn hδcNN)) hMcjNN)
        (r_mn (r_mn (r_nle 0 16 rfl) r_nn) r_e)) hδcNN
    have hlo' : rangeSum 0 (j + 1) f -
        ((3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 + δ_c) ≤
        f64ValRat cjHi + f64ValRat cjW :=
      r_tr (r_sub_le_self hE) (by rw [hStep]; exact r_add hcjLo hwLo)
    have hhi' : f64ValRat cjHi + f64ValRat cjW ≤ rangeSum 0 (j + 1) f +
        ((3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 + δ_c) := by
      refine r_tr (r_add hcjHi hwHi) ?_
      rw [hStep, show rangeSum 0 j f + (c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) +
          (f ⟨j, hj⟩ + δ_c) = (rangeSum 0 j f + f ⟨j, hj⟩) +
            ((c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) + δ_c) by ac_rfl]
      exact r_al (r_ar hErrK)
    have hb := r_abs_band hNextAbs hlo' hhi'
    rwa [show M_cj + ((3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 + δ_c) =
      2 * M_cj + ((3 / 2) * (K : Rat) + 1) * δ_c + 16 * (K : Rat) * eta64 by
        rw [Rat.add_mul, Rat.one_mul, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]; ac_rfl] at hb
  have h950 : (f64ValRat cjHi + f64ValRat cjW).abs ≤ pow2Z 950 := by
    have h16Ke : 16 * (K : Rat) * eta64 ≤ pow2Z 860 := by
      have h1 : 16 * (K : Rat) ≤ pow2Z 18 := r_p2_scale 16 4 14 18 hK14 rfl rfl
      exact r_tr (pow2Z_mul_le (r_mn (r_nle 0 16 rfl) r_nn) r_e h1 eta64_le_pow2Z (c := -1057)
        (by decide)) (pow2Z_le_of_le (by decide))
    have hKδ860 : (K : Rat) * δ_c ≤ pow2Z 860 := r_tr hKδ854 (pow2Z_le_of_le (by decide))
    have hδ860 : δ_c ≤ pow2Z 860 := r_tr hδc840 (pow2Z_le_of_le (by decide))
    have hmid : ((3 / 2) * (K : Rat) + 1) * δ_c ≤ 3 * pow2Z 860 := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc]
      refine r_tr (r_add (r_tr (r_mr (r_qle_n 3 2 2 rfl) (r_mn r_nn hδcNN))
        (r_ml hKδ860 (r_nle 0 2 rfl))) hδ860) ?_
      rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]; exact Rat.le_refl
    refine r_tr hAbs (r_tr (r_add3 (r_ml hMcj860 (r_nle 0 2 rfl)) hmid h16Ke) ?_)
    rw [show 2 * pow2Z 860 + 3 * pow2Z 860 + pow2Z 860 = 6 * pow2Z 860 by
      rw [← r_nadd 5 1 6 rfl, ← r_nadd 2 3 5 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
    exact r_p2_scale 6 3 860 950 Rat.le_refl rfl rfl
  refine ⟨h950, fun cjN hge hle => ⟨by rw [hStep]; exact r_tr (r_add hcjLo hwLo) hge, ?_⟩⟩
  have h4uAbs := r_ml hAbs r_4u_nn
  have h4uδ : 4 * u64 * (((3 / 2) * (K : Rat) + 1) * δ_c) ≤ (1 / 2) * δ_c := by
    have h1 : 4 * u64 * ((3 / 2) * (K : Rat) + 1) ≤ 1 / 2 := by
      rw [Rat.mul_add, Rat.mul_one, show 4 * u64 * ((3 / 2) * (K : Rat)) =
        6 * (K : Rat) * u64 by rw [show 4 * u64 * ((3 / 2) * (K : Rat)) =
          (4 * (3 / 2)) * (K : Rat) * u64 by ac_rfl, r_nmul_q 4 3 2 6 rfl]]
      have h6 : 6 * (K : Rat) * u64 ≤ 1 / 4 := by
        have h : 6 * (K : Rat) * u64 ≤ 16 * (K : Rat) * u64 := r_mr (r_mr (r_nle 6 16 rfl) r_nn) r_u
        have h16 : 16 * (K : Rat) * u64 ≤ 1 / 4 := by
          rw [show 16 * (K : Rat) * u64 = 16 * ((K : Rat) * u64) by ac_rfl]
          exact r_tr (r_p2_scale 16 4 (-39) (-2) hKu rfl rfl) (by rw [r_p2_neg2]; exact Rat.le_refl)
        exact r_tr h h16
      exact r_tr (r_add h6 (r_tr r_hu4 (r_qle 1 8 1 4 rfl)))
        (by rw [r_qadd_q 1 1 4 2 rfl]; exact r_qle 2 4 1 2 rfl)
    rw [← Rat.mul_assoc]; exact r_mr h1 hδcNN
  have h4uKe : 4 * u64 * (16 * (K : Rat) * eta64) ≤ 12 * eta64 := by
    rw [show 4 * u64 * (16 * (K : Rat) * eta64) = (64 * (K : Rat) * u64) * eta64 by
      rw [show 4 * u64 * (16 * (K : Rat) * eta64) = (4 * 16) * (K : Rat) * u64 * eta64 by ac_rfl,
        r_nmul 4 16 64 rfl]]
    exact r_tr (r_le1_mul h64Ku r_e) (r_1le_mul (r_nle 1 12 rfl) r_e)
  have h4uTot : 4 * u64 * (f64ValRat cjHi + f64ValRat cjW).abs + 4 * eta64 ≤
      (1 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64 := by
    refine r_tr (r_ar h4uAbs) ?_
    rw [Rat.mul_add, Rat.mul_add, show 4 * u64 * (2 * M_cj) = 8 * u64 * M_cj by
      rw [show 4 * u64 * (2 * M_cj) = (4 * 2) * u64 * M_cj by ac_rfl, r_nmul 4 2 8 rfl]]
    have h8le16 : 8 * u64 * M_cj ≤ 16 * u64 * M_cj :=
      r_mr (r_mr (r_nle 8 16 rfl) r_u) hMcjNN
    refine r_tr (r_ar (r_add3 h8le16 h4uδ h4uKe)) ?_
    rw [show 16 * u64 * M_cj + (1 / 2) * δ_c + 12 * eta64 + 4 * eta64 =
      (1 / 2) * δ_c + 16 * u64 * M_cj + (12 + 4) * eta64 by rw [Rat.add_mul]; ac_rfl,
      r_nadd 12 4 16 rfl]
    exact Rat.le_refl
  rw [hStep, r_nat_s1]
  have hle' : f64ValRat cjN ≤ (f64ValRat cjHi + f64ValRat cjW) +
      (4 * u64 * (f64ValRat cjHi + f64ValRat cjW).abs + 4 * eta64) := by
    rwa [← Rat.add_assoc]
  refine r_tr hle' (r_tr (r_add (r_add hcjHi hwHi) h4uTot) ?_)
  rw [show rangeSum 0 j f + (c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) +
      (f ⟨j, hj⟩ + δ_c) + ((1 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) =
      rangeSum 0 j f + f ⟨j, hj⟩ + ((c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) +
        ((1 / 2 + 1) * δ_c + 16 * u64 * M_cj + 16 * eta64)) by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
    r_qadd_n 1 2 1 3 rfl]
  exact Rat.le_refl

private theorem exitK_slack_bound {n K : Nat} {M_df M_l0 E_df E_l0 : Rat}
    (hMdfNN : 0 ≤ M_df) (hMl0NN : 0 ≤ M_l0)
    (h128nu : 128 * ((n : Rat) + 1) * u64 ≤ 1)
    (h16Ku : 16 * (K : Rat) * u64 ≤ 1)
    (h2uL0 : 2 * u64 * M_l0 ≤ 2 * (K : Rat) * u64 * M_l0)
    (hEdf : E_df = 128 * ((n : Rat) + 1) * u64 * M_df + 128 * ((n : Rat) + 1) * eta64)
    (hEl0 : E_l0 = (K : Rat) * (8 * u64 * M_l0 + 8 * eta64)) :
    4 * u64 * (4 * u64 * (M_df + E_df + M_l0 + E_l0) + 4 * eta64) ≤
      48 * ((n : Rat) + 1) * u64 * M_df + 48 * ((n : Rat) + 1) * eta64 +
        2 * (K : Rat) * u64 * M_l0 := by
  have hn1NN : (0 : Rat) ≤ (n : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have h1 : E_df ≤ M_df + 128 * ((n : Rat) + 1) * eta64 := by
    rw [hEdf]; exact r_ar (r_le1_mul h128nu hMdfNN)
  have h8Ku : 8 * (K : Rat) * u64 ≤ 1 := r_tr (r_mr (r_mr (r_nle 8 16 rfl) r_nn) r_u) h16Ku
  have h2 : E_l0 ≤ M_l0 + 8 * (K : Rat) * eta64 := by
    rw [hEl0, Rat.mul_add,
      show (K : Rat) * (8 * u64 * M_l0) = (8 * (K : Rat) * u64) * M_l0 by ac_rfl,
      show (K : Rat) * (8 * eta64) = 8 * (K : Rat) * eta64 by ac_rfl]
    exact r_ar (r_le1_mul h8Ku hMl0NN)
  have hMB : M_df + E_df + M_l0 + E_l0 ≤
      (2 * M_df + 2 * M_l0) + (128 * ((n : Rat) + 1) * eta64 + 8 * (K : Rat) * eta64) := by
    refine r_tr (r_add (r_ar (r_al h1)) h2) ?_
    rw [show M_df + (M_df + 128 * ((n : Rat) + 1) * eta64) + M_l0 + (M_l0 + 8 * (K : Rat) * eta64) =
      ((1 + 1) * M_df + (1 + 1) * M_l0) + (128 * ((n : Rat) + 1) * eta64 + 8 * (K : Rat) * eta64) by
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl,
      r_nadd 1 1 2 rfl]
    exact Rat.le_refl
  have h4u2 : 4 * u64 * (4 * u64) ≤ u64 := r_4u_mul_le (c := 4) rfl r_u
  have hm1 : 4 * u64 * (4 * u64 * (2 * M_df + 2 * M_l0)) ≤
      2 * u64 * M_df + 2 * (K : Rat) * u64 * M_l0 := by
    rw [← Rat.mul_assoc]
    refine r_tr (r_mr h4u2 (r_an (r_mn (r_nle 0 2 rfl) hMdfNN) (r_mn (r_nle 0 2 rfl) hMl0NN))) ?_
    rw [Rat.mul_add, show u64 * (2 * M_df) = 2 * u64 * M_df by ac_rfl,
      show u64 * (2 * M_l0) = 2 * u64 * M_l0 by ac_rfl]
    exact r_al h2uL0
  have hne1 : 4 * u64 * (4 * u64 * (128 * ((n : Rat) + 1) * eta64)) ≤
      2 * ((n : Rat) + 1) * eta64 := by
    have hn1e : 0 ≤ ((n : Rat) + 1) * eta64 := r_mn hn1NN r_e
    have h16 : 4 * u64 * (128 * ((n : Rat) + 1) * eta64) ≤ 16 * ((n : Rat) + 1) * eta64 := by
      rw [show 4 * u64 * (128 * ((n : Rat) + 1) * eta64) =
        (4 * u64) * (128 * (((n : Rat) + 1) * eta64)) by ac_rfl]
      refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 128 rfl) hn1e)) ?_
      rw [← Rat.mul_assoc, r_qmul_n 1 8 128 16 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
    refine r_tr (r_ml h16 r_4u_nn) ?_
    rw [show 4 * u64 * (16 * ((n : Rat) + 1) * eta64) =
      (4 * u64) * (16 * (((n : Rat) + 1) * eta64)) by ac_rfl]
    refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 16 rfl) hn1e)) ?_
    rw [← Rat.mul_assoc, r_qmul_n 1 8 16 2 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
  have hne2 : 4 * u64 * (4 * u64 * (8 * (K : Rat) * eta64)) ≤ eta64 := by
    rw [show 4 * u64 * (4 * u64 * (8 * (K : Rat) * eta64)) =
      (4 * u64) * ((16 * (K : Rat) * u64) * (2 * eta64)) by
        rw [show 4 * u64 * (4 * u64 * (8 * (K : Rat) * eta64)) =
          (4 * u64) * ((4 * 8) * (K : Rat) * u64 * eta64) by ac_rfl,
          show (4 * u64) * ((16 * (K : Rat) * u64) * (2 * eta64)) =
          (4 * u64) * ((16 * 2) * (K : Rat) * u64 * eta64) by ac_rfl,
          r_nmul 4 8 32 rfl, r_nmul 16 2 32 rfl]]
    refine r_tr (r_ml (r_le1_mul h16Ku (r_mn (r_nle 0 2 rfl) r_e)) r_4u_nn) ?_
    exact r_4u_mul_le (c := 2) rfl r_e
  have hne3 : 4 * u64 * (4 * eta64) ≤ eta64 := r_4u_mul_le (c := 4) rfl r_e
  have hL : 4 * u64 * (4 * u64 * (M_df + E_df + M_l0 + E_l0) + 4 * eta64) ≤
      (2 * u64 * M_df + 2 * (K : Rat) * u64 * M_l0) +
        (2 * ((n : Rat) + 1) * eta64 + 2 * eta64) := by
    have hsplit : ∀ c a b d : Rat, c * (c * (a + (b + d))) =
        c * (c * a) + (c * (c * b) + c * (c * d)) := fun c a b d => by
      rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    rw [Rat.mul_add]
    refine r_tr (r_add (r_ml (r_ml hMB r_4u_nn) r_4u_nn) hne3) ?_
    rw [hsplit (4 * u64)]
    refine r_tr (r_ar (r_add hm1 (r_add hne1 hne2))) ?_
    rw [show 2 * u64 * M_df + 2 * (K : Rat) * u64 * M_l0 +
          (2 * ((n : Rat) + 1) * eta64 + eta64) + eta64 =
        (2 * u64 * M_df + 2 * (K : Rat) * u64 * M_l0) +
          (2 * ((n : Rat) + 1) * eta64 + (1 + 1) * eta64) by
          rw [Rat.add_mul, Rat.one_mul]; ac_rfl, r_nadd 1 1 2 rfl]
    exact Rat.le_refl
  refine r_tr hL ?_
  have h1leN : (1 : Rat) ≤ (n : Rat) + 1 := r_le_add_l r_nn
  have hA : 2 * u64 * M_df ≤ 48 * ((n : Rat) + 1) * u64 * M_df := by
    have h1 := r_mr (r_tr (r_nle 2 48 rfl) (by
      rw [show (48 : Rat) = 48 * 1 by rw [Rat.mul_one]]; exact r_ml h1leN (r_nle 0 48 rfl)))
      (r_mn r_u hMdfNN)
    rwa [← Rat.mul_assoc, ← Rat.mul_assoc] at h1
  have hB : 2 * ((n : Rat) + 1) * eta64 + 2 * eta64 ≤ 48 * ((n : Rat) + 1) * eta64 := by
    have h2e : 2 * eta64 ≤ 2 * ((n : Rat) + 1) * eta64 := by
      rw [show 2 * eta64 = 2 * 1 * eta64 by rw [Rat.mul_one]]
      exact r_mr (r_ml h1leN (r_nle 0 2 rfl)) r_e
    refine r_tr (r_al h2e) ?_
    rw [show 2 * ((n : Rat) + 1) * eta64 + 2 * ((n : Rat) + 1) * eta64 =
      (2 + 2) * (((n : Rat) + 1) * eta64) by rw [Rat.add_mul]; ac_rfl, r_nadd 2 2 4 rfl]
    exact r_tr (r_mr (r_nle 4 48 rfl) (r_mn hn1NN r_e)) (by rw [← Rat.mul_assoc]; exact Rat.le_refl)
  rw [show (2 * u64 * M_df + 2 * (K : Rat) * u64 * M_l0) +
      (2 * ((n : Rat) + 1) * eta64 + 2 * eta64) =
      (2 * u64 * M_df + (2 * ((n : Rat) + 1) * eta64 + 2 * eta64)) +
        2 * (K : Rat) * u64 * M_l0 by ac_rfl]
  exact r_ar (r_add hA hB)

private theorem exitK_final_eq {df fl cj e1 e2 e3 e3' e4 e5 e6 e7 e8 e9 : Rat}
    (hEdf : e1 + e8 = e9) (hEl0 : e2 + e7 = e6) :
    (df + fl - (e1 + e2 + e3 + e4) - (cj + e5)) - (e3' + (e8 + e7) + e4) =
      (df + fl - cj) - (e9 + e6 + e5 + e3 + e4 + e3' + e4) := by
  rw [← hEdf, ← hEl0, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add,
    Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add,
    Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add]
  ac_rfl

private theorem exitK_sub_alg {cj k d m u e : Rat} :
    cj + k * ((3 / 2) * d + 16 * u * m + 16 * e) + 4 * e +
      ((1 / 2) * (k * d) + 12 * u * m + (2 * k * e + e)) + 4 * e =
      cj + (2 * k * d + (16 * k * u * m + 12 * u * m) + (18 * k * e + 9 * e)) := by
  have h2eq : 2 * k * d = k * ((3 / 2) * d) + (1 / 2) * (k * d) := by
    rw [show k * ((3 / 2) * d) + (1 / 2) * (k * d) = (3 / 2 + 1 / 2) * (k * d) by
      rw [Rat.add_mul]; ac_rfl, r_qadd_q 3 1 2 4 rfl, r_qeq_n 4 2 2 rfl, ← Rat.mul_assoc]
  have h18 : (18 : Rat) = 16 + 2 := (r_nadd 16 2 18 rfl).symm
  have h9 : (9 : Rat) = 4 + 1 + 4 := by rw [r_nadd 4 1 5 rfl, r_nadd 5 4 9 rfl]
  rw [Rat.mul_add, Rat.mul_add, h2eq, h18, h9, Rat.add_mul, Rat.add_mul, Rat.add_mul,
    Rat.add_mul, Rat.one_mul]
  ac_rfl

private theorem exitK_mul4u_split {u4 a b c d e : Rat} :
    u4 * (a + b + c + d + e) = u4 * a + u4 * b + u4 * c + u4 * (d + e) := by
  rw [Rat.add_assoc (a + b + c) d e, Rat.mul_add, Rat.mul_add, Rat.mul_add]

private theorem exitK_edfs_split {a b c d : Rat} :
    (80 * a * b * c + 80 * a * d) + (48 * a * b * c + 48 * a * d) =
      128 * a * b * c + 128 * a * d := by
  rw [← r_nadd 80 48 128 rfl, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl

private theorem exitK_el0s_split {k x y : Rat} :
    k * (6 * x + 8 * y) + 2 * k * x = k * (8 * x + 8 * y) := by
  have h8 : 8 * x = 6 * x + 2 * x := by rw [← Rat.add_mul, r_nadd 6 2 8 rfl]
  rw [h8, Rat.mul_add, Rat.mul_add, Rat.mul_add]; ac_rfl

private theorem r_a5_re1 (a b c d e : Rat) :
    a + (b + c + d + e) = a + b + c + d + e := by ac_rfl
private theorem r_a5_re2 (a b c d e : Rat) :
    a + b + c + d + e = (a + b) + (c + (d + e)) := by ac_rfl
private theorem r_a5_re3 (a b c d e : Rat) :
    a + b + c + (d + e) = a + d + e + b + c := by ac_rfl
private theorem r_a5_re4 (a b c d e : Rat) :
    a + b + c + d + e = ((a + b) + c) + (d + e) := by ac_rfl
private theorem r_a5_re5 (a b c d e : Rat) :
    a + b + c + d + e = (a + b + c) + (d + e) := by ac_rfl
private theorem r_mul_lcomm (a b c : Rat) : a * (b * c) = b * (a * c) := by ac_rfl
private theorem r_mul_a3 (a b c d : Rat) : a * (b * c * d) = b * a * c * d := by ac_rfl
private theorem r_mul_a4 (a b c d : Rat) : a * (b * c * d) = (b * a * c) * d := by ac_rfl

private theorem exitK_base_lo {df fl e1 e2 e3 e4 x y z : Rat}
    (h1 : df - e1 ≤ x) (h2 : fl - e2 ≤ y) (h3 : x + y - (e3 + e4) ≤ z) :
    df + fl - (e1 + e2 + e3 + e4) ≤ z := by
  refine r_tr ?_ (r_tr (r_sub (r_add h1 h2) Rat.le_refl) h3)
  rw [show df - e1 + (fl - e2) - (e3 + e4) = df + fl - (e1 + e2 + e3 + e4) by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add]; ac_rfl]
  exact Rat.le_refl

public theorem leaf_dual_exit_bound_K {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat}
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {θ : RVec n} {flSum cjSum : Rat} {dualFitLo flLo cjHi rMuHi : BitVec 64}
    (hθ : ∀ i : Fin n, (θ i).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    (hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ -
      80 * ((n : Rat) + 1) * u64 * ((n : Rat) * (Rg.M_y * l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β +
        ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β))) - 80 * ((n : Rat) + 1) * eta64 ≤
      f64ValRat dualFitLo)
    (hflNN : 0 ≤ flSum) (hflUb : flSum ≤ (K : Rat) * M_lam0)
    (hflHi : f64ValRat flLo ≤ flSum)
    (hflLo : flSum - (K : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hcjAbs : cjSum.abs ≤ (K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β +
      Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β))
    (hcjLo : cjSum ≤ f64ValRat cjHi)
    (hcjHi : f64ValRat cjHi ≤ cjSum + (K : Rat) *
      ((3 / 2) * l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ +
        16 * u64 * ((K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
          Rg.M_ρ * ratSq Rg.M_β)) + 16 * eta64))
    (hrmu0 : 0 ≤ f64ValRat rMuHi) (hrmu4e : f64ValRat rMuHi ≤ 4 * eta64) :
    (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 ∧
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ subHi baseLo : BitVec 64,
      f64ValRat cjHi + f64ValRat rMuHi ≤ f64ValRat subHi →
      f64ValRat subHi ≤ f64ValRat cjHi + f64ValRat rMuHi +
        4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs + 4 * eta64 →
      f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat baseLo - f64ValRat subHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat subHi →
        (f64ValRat dLo).abs ≤ pow2Z 900 ∧
        (dot B.y θ - (1 / 2) * normSq θ + flSum - cjSum) -
          l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ f64ValRat dLo := by
  let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
  let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
  let M_v := l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β
  let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
  let cj1 := Rg.M_β * (M_v + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
  let M_cj := (K : Rat) * cj1
  let M_l0 := (K : Rat) * M_lam0
  let E_df := 128 * ((n : Rat) + 1) * u64 * M_df + 128 * ((n : Rat) + 1) * eta64
  let E_l0 := (K : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let E_cj := 2 * (K : Rat) * δ_c + 64 * ((K : Rat) + 1) * u64 * M_cj + 64 * ((K : Rat) + 1) * eta64
  let M_base := M_df + E_df + M_l0 + E_l0
  have hEnv := dualK_pow2_envelopes Rg hpM hKp hMl0NN hMl0200
  have hMdf854 : M_df ≤ pow2Z 854 := hEnv.2.1
  have hMcj860 : M_cj ≤ pow2Z 860 := hEnv.2.2.2.1
  have hδcNN : 0 ≤ δ_c := hEnv.2.2.2.2.1
  have hKδ854 : (K : Rat) * δ_c ≤ pow2Z 854 := hEnv.2.2.2.2.2.2.1
  have hMl0_214 : M_l0 ≤ pow2Z 214 := hEnv.2.2.2.2.2.2.2.1
  have hn20 := hEnv.2.2.2.2.2.2.2.2.1; have hK14 := hEnv.2.2.2.2.2.2.2.2.2
  have hMrNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hMdfNN : 0 ≤ M_df := r_mn r_nn (r_an (r_mn Rg.hMy hMrNN) (ratSq_nonneg M_rh))
  have hMcjNN : 0 ≤ M_cj := r_tr (rat_abs_nonneg _) hcjAbs
  have hMl0NN' : 0 ≤ M_l0 := r_mn r_nn hMl0NN
  have hn1NN : (0 : Rat) ≤ (n : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hK1NN : (0 : Rat) ≤ (K : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hKu : (K : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le r_nn r_u hK14 u64_le_pow2Z (c := -39) (by decide)
  have h16Ku : 16 * (K : Rat) * u64 ≤ 1 := by
    rw [show 16 * (K : Rat) * u64 = 16 * ((K : Rat) * u64) by ac_rfl]
    exact r_tr (r_p2_scale 16 4 (-39) 0 hKu rfl rfl) (by rw [pow2Z_zero]; exact Rat.le_refl)
  have h8Ku : 8 * (K : Rat) * u64 ≤ 1 := r_tr (r_mr (r_mr (r_nle 8 16 rfl) r_nn) r_u) h16Ku
  have h128n28 : 128 * ((n : Rat) + 1) ≤ pow2Z 28 :=
    r_p2_scale 128 7 21 28 (r_p2_add1 hn20 rfl rfl) rfl rfl
  have h128nu : 128 * ((n : Rat) + 1) * u64 ≤ 1 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 128 rfl) hn1NN) r_u h128n28 u64_le_pow2Z
      (c := -25) (by decide)) (r_p2_le1 rfl)
  have h64K21 : 64 * ((K : Rat) + 1) ≤ pow2Z 21 :=
    r_p2_scale 64 6 15 21 (r_p2_add1 hK14 rfl rfl) rfl rfl
  have h64Ku : 64 * ((K : Rat) + 1) * u64 ≤ 1 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 64 rfl) hK1NN) r_u h64K21 u64_le_pow2Z (c := -32) (by decide))
      (r_p2_le1 rfl)
  have hfitAbs : (dot B.y θ - (1 / 2) * normSq θ).abs ≤ M_df := by
    have hdotA : (dot B.y θ).abs ≤ (n : Rat) * Rg.M_y * M_rh := by
      unfold dot; refine r_tr (finSum_abs_le_l1 _) ?_; unfold l1Norm
      have h1 := finSum_le (f := fun i : Fin n => (B.y i * θ i).abs)
        (g := fun _ : Fin n => Rg.M_y * M_rh) fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hy i) (hθ i)
      rw [finSum_const, ← Rat.mul_assoc] at h1; exact h1
    have hnsUb : normSq θ ≤ (n : Rat) * ratSq M_rh := by
      unfold normSq; rw [← finSum_const (n := n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := θ i) (b := M_rh)
        (by rw [r_abs_nn hMrNN]; exact hθ i)
    have hnsNN := normSq_nonneg θ
    have hhalfNs : ((1 / 2) * normSq θ).abs ≤ (n : Rat) * ratSq M_rh := by
      rw [r_abs_nn (r_mn (r_qnn 1 2 rfl) hnsNN)]
      exact r_tr (r_le1_mul (r_qle_n 1 2 1 rfl) hnsNN) hnsUb
    refine r_tr (r_abs_sub_le _ _) (r_tr (r_add hdotA hhalfNs) ?_)
    dsimp only [M_df]; rw [Rat.mul_add, Rat.mul_assoc]; exact Rat.le_refl
  have hEdfNN : 0 ≤ E_df :=
    r_an (r_mn (r_mn (r_mn (r_nle 0 128 rfl) hn1NN) r_u) hMdfNN)
      (r_mn (r_mn (r_nle 0 128 rfl) hn1NN) r_e)
  have hEl0NN : 0 ≤ E_l0 :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0NN') (r_mn (r_nle 0 8 rfl) r_e))
  have hEcjNN : 0 ≤ E_cj :=
    r_an (r_an (r_mn (r_mn (r_nle 0 2 rfl) r_nn) hδcNN)
      (r_mn (r_mn (r_mn (r_nle 0 64 rfl) hK1NN) r_u) hMcjNN))
      (r_mn (r_mn (r_nle 0 64 rfl) hK1NN) r_e)
  have hMbaseNN : 0 ≤ M_base := r_an (r_an (r_an hMdfNN hEdfNN) hMl0NN') hEl0NN
  have hdfErrLe : 80 * ((n : Rat) + 1) * u64 * M_df + 80 * ((n : Rat) + 1) * eta64 ≤ E_df :=
    r_add (r_mr (r_mr (r_mr (r_nle 80 128 rfl) hn1NN) r_u) hMdfNN)
      (r_mr (r_mr (r_nle 80 128 rfl) hn1NN) r_e)
  have hflErrLe : (K : Rat) * (6 * u64 * M_l0 + 8 * eta64) ≤ E_l0 :=
    r_ml (r_ar (r_mr (r_mr (r_nle 6 8 rfl) r_u) hMl0NN')) r_nn
  have hbaseInAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ M_base := by
    have hdfA : (f64ValRat dualFitLo).abs ≤ M_df + E_df :=
      r_abs_band hfitAbs (by rw [r_sub_sub] at hdfLo; exact r_tr (r_sub Rat.le_refl hdfErrLe) hdfLo)
        (r_tr hdfUb (r_le_add_r hEdfNN))
    have hflA : (f64ValRat flLo).abs ≤ M_l0 + E_l0 :=
      r_abs_band (by rw [r_abs_nn hflNN]; exact hflUb)
        (r_tr (r_sub Rat.le_refl hflErrLe) hflLo) (r_tr hflHi (r_le_add_r hEl0NN))
    refine r_tr (rat_abs_add_le _ _) (r_tr (r_add hdfA hflA) ?_)
    dsimp only [M_base]; rw [Rat.add_assoc (M_df + E_df)]; exact Rat.le_refl
  have hcjInErr : (K : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) + 4 * eta64 =
      (3 / 2) * ((K : Rat) * δ_c) + 16 * (K : Rat) * u64 * M_cj + 16 * (K : Rat) * eta64 +
        4 * eta64 := by
    rw [Rat.mul_add, Rat.mul_add, r_mul_lcomm (K : Rat) (3 / 2) δ_c,
      r_mul_a3 (K : Rat) 16 u64 M_cj, r_mul_lcomm (K : Rat) 16 eta64, ← Rat.mul_assoc 16]
  have hcjInNN : 0 ≤ (K : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) + 4 * eta64 :=
    r_an (r_mn r_nn (r_an (r_an (r_mn (r_qnn 3 2 rfl) hδcNN)
      (r_mn (r_mn (r_nle 0 16 rfl) r_u) hMcjNN)) (r_mn (r_nle 0 16 rfl) r_e)))
      (r_mn (r_nle 0 4 rfl) r_e)
  have hcjInAbs : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
      M_cj + (3 / 2) * ((K : Rat) * δ_c) + 16 * (K : Rat) * u64 * M_cj + 16 * (K : Rat) * eta64 +
        4 * eta64 := by
    have hlo' : cjSum - ((K : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) + 4 * eta64) ≤
        f64ValRat cjHi + f64ValRat rMuHi :=
      r_tr (r_sub_le_self hcjInNN) (by rw [← Rat.add_zero cjSum]; exact r_add hcjLo hrmu0)
    have hhi' : f64ValRat cjHi + f64ValRat rMuHi ≤
        cjSum + ((K : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) + 4 * eta64) := by
      rw [← Rat.add_assoc]; exact r_add hcjHi hrmu4e
    have hb := r_abs_band hcjAbs hlo' hhi'
    rw [hcjInErr, r_a5_re1] at hb; exact hb
  have hne854 : 128 * ((n : Rat) + 1) * eta64 ≤ pow2Z 854 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 128 rfl) hn1NN) r_e h128n28 eta64_le_pow2Z (c := -1047)
      (by decide)) (pow2Z_le_of_le (by decide))
  have hke854 : 64 * ((K : Rat) + 1) * eta64 ≤ pow2Z 854 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 64 rfl) hK1NN) r_e h64K21 eta64_le_pow2Z (c := -1054)
      (by decide)) (pow2Z_le_of_le (by decide))
  have hEdf856 : E_df ≤ pow2Z 856 := by
    have h1 := r_tr (r_le1_mul h128nu hMdfNN) hMdf854
    exact pow2Z_sum_le h1 hne854 (k := 854) (c := 856) (by decide) (by decide) (by decide)
  have hEl0856 : E_l0 ≤ pow2Z 856 := by
    have h1 : (K : Rat) * (8 * u64 * M_l0) ≤ pow2Z 854 := by
      rw [r_mul_a4 (K : Rat) 8 u64 M_l0]
      exact r_tr (r_le1_mul h8Ku hMl0NN') (r_tr hMl0_214 (pow2Z_le_of_le (by decide)))
    have h2 : (K : Rat) * (8 * eta64) ≤ pow2Z 854 := by
      have ha : 8 * (K : Rat) * eta64 ≤ 64 * ((K : Rat) + 1) * eta64 :=
        r_mr (r_tr (r_mr (r_nle 8 64 rfl) r_nn)
          (r_ml (r_le_add_r (r_nle 0 1 rfl)) (r_nle 0 64 rfl))) r_e
      rw [r_mul_lcomm (K : Rat) 8 eta64, ← Rat.mul_assoc]; exact r_tr ha hke854
    dsimp only [E_l0]; rw [Rat.mul_add]
    exact pow2Z_sum_le h1 h2 (k := 854) (c := 856) (by decide) (by decide) (by decide)
  have hMbase860 : M_base ≤ pow2Z 860 := by
    have h1 := pow2Z_sum_le hMdf854 hEdf856 (k := 856) (c := 857)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_sum_le hMl0_214 hEl0856 (k := 856) (c := 857)
      (by decide) (by decide) (by decide)
    dsimp only [M_base]; rw [Rat.add_assoc (M_df + E_df)]
    exact pow2Z_sum_le h1 h2 (k := 857) (c := 860) (by decide) (by decide) (by decide)
  have hEcj863 : E_cj ≤ pow2Z 863 := by
    have h1 : 2 * (K : Rat) * δ_c ≤ pow2Z 860 := by
      rw [Rat.mul_assoc]; exact r_p2_scale 2 1 854 860 hKδ854 rfl rfl
    have h2 : 64 * ((K : Rat) + 1) * u64 * M_cj ≤ pow2Z 860 := r_tr (r_le1_mul h64Ku hMcjNN) hMcj860
    have h3 : 64 * ((K : Rat) + 1) * eta64 ≤ pow2Z 860 := r_tr hke854 (pow2Z_le_of_le (by decide))
    exact r_p2_sum3 h1 h2 h3 rfl
  have hcj950 : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 := by
    have h1 : (3 / 2) * ((K : Rat) * δ_c) ≤ pow2Z 860 :=
      r_tr (r_mr (r_qle_n 3 2 2 rfl) (r_mn r_nn hδcNN))
        (r_p2_scale 2 1 854 860 hKδ854 rfl rfl)
    have h2 : 16 * (K : Rat) * u64 * M_cj ≤ pow2Z 860 := r_tr (r_le1_mul h16Ku hMcjNN) hMcj860
    have h3 : 16 * (K : Rat) * eta64 + 4 * eta64 ≤ pow2Z 860 := by
      have ha : 16 * (K : Rat) * eta64 + 4 * eta64 ≤ 64 * ((K : Rat) + 1) * eta64 := by
        rw [Rat.mul_add, Rat.mul_one, Rat.add_mul]
        exact r_add (r_mr (r_mr (r_nle 16 64 rfl) r_nn) r_e) (r_mr (r_nle 4 64 rfl) r_e)
      exact r_tr ha (r_tr hke854 (pow2Z_le_of_le (by decide)))
    have h12 := pow2Z_sum_le hMcj860 h1 (k := 860) (c := 861) (by decide) (by decide) (by decide)
    have h34 := pow2Z_sum_le h2 h3 (k := 860) (c := 861) (by decide) (by decide) (by decide)
    refine r_tr hcjInAbs ?_
    rw [r_a5_re2]
    exact pow2Z_sum_le h12 h34 (k := 861) (c := 950) (by decide) (by decide) (by decide)
  have hbase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 :=
    r_tr hbaseInAbs (r_tr hMbase860 (pow2Z_le_of_le (by decide)))
  refine ⟨hcj950, hbase950, fun subHi baseLo hsubGe hsubLe hbaseGe hbaseLe => ?_⟩
  have hsubUb : f64ValRat subHi ≤ cjSum + E_cj := by
    have hm4 := r_ml hcjInAbs r_4u_nn
    have h1 : 4 * u64 * ((3 / 2) * ((K : Rat) * δ_c)) ≤ (1 / 2) * ((K : Rat) * δ_c) := by
      have ha : 4 * u64 * ((3 / 2) * ((K : Rat) * δ_c)) ≤
          (1 / 8) * ((3 / 2) * ((K : Rat) * δ_c)) :=
        r_mr r_hu4 (r_mn (r_qnn 3 2 rfl) (r_mn r_nn hδcNN))
      refine r_tr ha ?_
      rw [← Rat.mul_assoc]
      have hq : (1 / 8 : Rat) * (3 / 2) ≤ 1 / 2 := by
        rw [Rat.div_def, Rat.div_def,
          show (1 : Rat) * 8⁻¹ * (3 * 2⁻¹) = (1 * 3) * (8⁻¹ * 2⁻¹) by ac_rfl, Rat.one_mul]
        have hinv : (8 : Rat)⁻¹ * (2 : Rat)⁻¹ = (16 : Rat)⁻¹ := by
          have hm : (16 : Rat) * ((8 : Rat)⁻¹ * (2 : Rat)⁻¹) = 1 := by
            rw [← r_nmul 8 2 16 rfl,
              show (8 : Rat) * 2 * (8⁻¹ * 2⁻¹) = (8 * 8⁻¹) * (2 * 2⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ (by decide), Rat.mul_inv_cancel _ (by decide), Rat.mul_one]
          have h := congrArg ((16 : Rat)⁻¹ * ·) hm
          rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.one_mul, Rat.mul_one] at h
        rw [hinv, ← Rat.div_def]; exact r_qle 3 16 1 2 rfl
      exact r_mr hq (r_mn r_nn hδcNN)
    have h2 : 4 * u64 * (16 * (K : Rat) * u64 * M_cj) ≤ 8 * u64 * M_cj := by
      rw [r_mul_lcomm (4 * u64) (16 * (K : Rat) * u64) M_cj]
      exact r_tr (r_le1_mul h16Ku (r_mn r_4u_nn hMcjNN)) (r_mr (r_mr (r_nle 4 8 rfl) r_u) hMcjNN)
    have h3 : 4 * u64 * (16 * (K : Rat) * eta64 + 4 * eta64) ≤ 2 * (K : Rat) * eta64 + eta64 := by
      rw [Rat.mul_add]
      refine r_add ?_ (r_4u_mul_le (c := 4) rfl r_e)
      rw [Rat.mul_assoc 16 (K : Rat) eta64]
      refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 16 rfl) (r_mn r_nn r_e))) ?_
      rw [← Rat.mul_assoc, r_qmul_n 1 8 16 2 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
    have h4uTot : 4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
        (1 / 2) * ((K : Rat) * δ_c) + 12 * u64 * M_cj + (2 * (K : Rat) * eta64 + eta64) := by
      refine r_tr hm4 ?_
      rw [exitK_mul4u_split]
      have h4m : 4 * u64 * M_cj + 8 * u64 * M_cj = 12 * u64 * M_cj := by
        rw [← r_nadd 4 8 12 rfl, Rat.add_mul, Rat.add_mul]
      refine r_tr (r_add (r_add3 Rat.le_refl h1 h2) h3) ?_
      rw [Rat.add_comm (4 * u64 * M_cj), Rat.add_assoc (1 / 2 * ((K : Rat) * δ_c)), h4m]
      exact Rat.le_refl
    refine r_tr hsubLe (r_tr (r_ar (r_add (r_add hcjHi hrmu4e) h4uTot)) ?_)
    rw [exitK_sub_alg]
    refine r_al ?_; dsimp only [E_cj]
    have hA : 16 * (K : Rat) * u64 * M_cj + 12 * u64 * M_cj ≤
        64 * ((K : Rat) + 1) * u64 * M_cj := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul]
      exact r_add (r_mr (r_mr (r_mr (r_nle 16 64 rfl) r_nn) r_u) hMcjNN)
        (r_mr (r_mr (r_nle 12 64 rfl) r_u) hMcjNN)
    have hB : 18 * (K : Rat) * eta64 + 9 * eta64 ≤ 64 * ((K : Rat) + 1) * eta64 := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul]
      exact r_add (r_mr (r_mr (r_nle 18 64 rfl) r_nn) r_e) (r_mr (r_nle 9 64 rfl) r_e)
    exact r_add (r_al hA) hB
  have hsubAbs : (f64ValRat subHi).abs ≤ M_cj + E_cj :=
    r_abs_band hcjAbs (r_tr (r_sub_le_self hEcjNN)
      (r_tr (by rw [← Rat.add_zero cjSum]; exact r_add hcjLo hrmu0) hsubGe)) hsubUb
  have hbaseAbs : (f64ValRat baseLo).abs ≤ M_base + 4 * u64 * M_base + 4 * eta64 := by
    have hm := r_ml hbaseInAbs r_4u_nn
    have hb := r_abs_band hbaseInAbs
      (r_tr (r_sub Rat.le_refl (r_ar hm)) (by rw [r_sub_sub] at hbaseGe; exact hbaseGe))
      (r_tr hbaseLe (r_le_add_r (r_an (r_mn r_4u_nn hMbaseNN) (r_mn (r_nle 0 4 rfl) r_e))))
    rwa [← Rat.add_assoc] at hb
  have hdiffAbs : (f64ValRat baseLo - f64ValRat subHi).abs ≤
      M_base + M_cj + E_cj + 4 * u64 * M_base + 4 * eta64 := by
    refine r_tr (r_abs_sub_le _ _) (r_tr (r_add hbaseAbs hsubAbs) ?_)
    rw [r_a5_re3]; exact Rat.le_refl
  have hdiff866 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 866 := by
    have h4uM : 4 * u64 * M_base ≤ pow2Z 863 :=
      r_tr (r_le1_mul r_4u_le1 hMbaseNN) (r_tr hMbase860 (pow2Z_le_of_le (by decide)))
    have h4e : 4 * eta64 ≤ pow2Z 863 := r_p2_scale 4 2 (-1075) 863 eta64_le_pow2Z rfl rfl
    have h1 := pow2Z_sum_le hMbase860 hMcj860 (k := 860) (c := 863)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_sum_le h4uM h4e (k := 863) (c := 864) (by decide) (by decide) (by decide)
    have h1e := pow2Z_sum_le h1 hEcj863 (k := 863) (c := 864) (by decide) (by decide) (by decide)
    refine r_tr hdiffAbs ?_
    rw [r_a5_re4]
    exact pow2Z_sum_le h1e h2 (k := 864) (c := 866) (by decide) (by decide) (by decide)
  have hdiff950 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 :=
    r_tr hdiff866 (pow2Z_le_of_le (by decide))
  refine ⟨hdiff950, fun dLo hdGe hdLe => ⟨?_, ?_⟩⟩
  · have h4uD : 4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 866 :=
      r_tr (r_le1_mul r_4u_le1 (rat_abs_nonneg _)) hdiff866
    have h4e : 4 * eta64 ≤ pow2Z 866 := r_p2_scale 4 2 (-1075) 866 eta64_le_pow2Z rfl rfl
    have hb := r_abs_band hdiff866 (by rw [r_sub_sub] at hdGe; exact hdGe)
      (r_tr hdLe (r_le_add_r (r_an (r_mn r_4u_nn (rat_abs_nonneg _)) (r_mn (r_nle 0 4 rfl) r_e))))
    refine r_tr hb (r_tr (r_al (r_add h4uD h4e)) ?_)
    rw [← Rat.add_assoc]
    exact r_p2_sum3 Rat.le_refl Rat.le_refl Rat.le_refl (k := 866) (c := 900) rfl
  · have h4uBase := r_ml hbaseInAbs r_4u_nn
    have h4uDiff := r_ml hdiffAbs r_4u_nn
    have h2uL0 : 2 * u64 * M_l0 ≤ 2 * (K : Rat) * u64 * M_l0 := by
      cases K with
      | zero =>
        dsimp only [M_l0]; rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.mul_zero,
          Rat.mul_zero]; exact Rat.le_refl
      | succ k' =>
        have h1 : (1 : Rat) ≤ ((k' + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos k')
        have h := r_mr h1 (r_mn (r_mn (r_nle 0 2 rfl) r_u) hMl0NN')
        rwa [Rat.one_mul, r_mul_a3 ((k' + 1 : Nat) : Rat) 2 u64 M_l0] at h
    have hSlack := exitK_slack_bound hMdfNN hMl0NN' h128nu h16Ku h2uL0 rfl rfl
    have hbaseLo' : dot B.y θ - (1 / 2) * normSq θ + flSum -
        ((80 * ((n : Rat) + 1) * u64 * M_df + 80 * ((n : Rat) + 1) * eta64) +
          (K : Rat) * (6 * u64 * M_l0 + 8 * eta64) + 4 * u64 * M_base + 4 * eta64) ≤
        f64ValRat baseLo := by
      rw [r_sub_sub] at hdfLo hbaseGe
      exact exitK_base_lo hdfLo hflLo (r_tr (r_sub Rat.le_refl (r_ar h4uBase)) hbaseGe)
    have h4uDiff' : 4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs ≤
        4 * u64 * (M_base + M_cj + E_cj) +
          ((48 * ((n : Rat) + 1) * u64 * M_df + 48 * ((n : Rat) + 1) * eta64) +
            2 * (K : Rat) * u64 * M_l0) := by
      refine r_tr h4uDiff ?_
      rw [r_a5_re5, Rat.mul_add]
      exact r_al hSlack
    rw [r_sub_sub] at hdGe
    have hcomb := r_tr (r_sub (r_sub hbaseLo' hsubUb) (r_ar h4uDiff')) hdGe
    have hEdfSplit : (80 * ((n : Rat) + 1) * u64 * M_df + 80 * ((n : Rat) + 1) * eta64) +
        (48 * ((n : Rat) + 1) * u64 * M_df + 48 * ((n : Rat) + 1) * eta64) = E_df :=
      exitK_edfs_split
    have hEl0Split : (K : Rat) * (6 * u64 * M_l0 + 8 * eta64) + 2 * (K : Rat) * u64 * M_l0 =
        E_l0 := by
      dsimp only [E_l0]
      have h := exitK_el0s_split (k := (K : Rat)) (x := u64 * M_l0) (y := eta64)
      rwa [← Rat.mul_assoc 6, ← Rat.mul_assoc 8, ← Rat.mul_assoc (2 * (K : Rat))] at h
    have hfpDef : l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 =
        E_df + E_l0 + E_cj + 4 * u64 * M_base + 4 * eta64 +
          4 * u64 * (M_base + M_cj + E_cj) + 4 * eta64 := rfl
    rw [hfpDef, ← exitK_final_eq hEdfSplit hEl0Split]
    exact hcomb


#assert_std3 dualK_mrHat_le_416
#assert_std3 dualK_pow2_envelopes
#assert_std3 dualFitK_ub
#assert_std3 lam0_sum_lo_step_K
#assert_std3 conj_sum_hi_step_K
#assert_std3 leaf_dual_exit_bound_K

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualMath
