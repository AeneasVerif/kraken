/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
public import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotNormComp
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.DualGap.Iv64DotCompBase`: Dot/Norm Pure Completeness Helpers (`<= std3`)

Compact `Rat`/`Nat` micro-lemmas, pure overflow-free 4-way accumulation lemmas, and Rump
post-loop enclosure helpers shared by `Iv64DotComp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp

open LeanQbe.T FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 0. Compact Rat/Nat Micro-Lemmas -/

public theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)
public theorem rat_add_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h
public theorem rat_add_le_l {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h
public theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_r c h1) (rat_add_le_l b h2)
public theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_add h1 (Rat.neg_le_neg h2)
public theorem rat_sub_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a - c ≤ b - c :=
  rat_sub_le_sub h Rat.le_refl
public theorem rat_sub_le_l {a b : Rat} (c : Rat) (h : b ≤ a) : c - a ≤ c - b :=
  rat_sub_le_sub Rat.le_refl h
public theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
public theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem rat_add_right_comm (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]
public theorem rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
public theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
public theorem rat_nadd (a b c : Nat) (h : a + b = c) :
    (OfNat.ofNat a : Rat) + (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  change ((a : Nat) : Rat) + ((b : Nat) : Rat) = ((c : Nat) : Rat); rw [← Rat.natCast_add, h]
public theorem rat_nmul (a b c : Nat) (h : a * b = c) :
    (OfNat.ofNat a : Rat) * (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  change ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat); rw [← Rat.natCast_mul, h]
public theorem rat_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun he => Rat.not_le.mpr h (he ▸ Rat.le_refl)

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at h1; exact ha h1

private theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab := rat_mul_ne_zero ha hb
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc a b, ← Rat.mul_assoc b b⁻¹, Rat.mul_inv_cancel b hb, Rat.one_mul,
      Rat.mul_inv_cancel a ha]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_div_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  rw [Rat.div_def, Rat.div_def]
  have h1 := congrArg (· * b⁻¹ * d⁻¹) h
  rw [rat_mul_right_comm a d b⁻¹, Rat.mul_assoc (a * b⁻¹), Rat.mul_inv_cancel d hd, Rat.mul_one,
    Rat.mul_assoc c b b⁻¹, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
  exact h1

private theorem rat_div_add {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd := rat_mul_ne_zero hb hd
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have h1 : (a * b⁻¹ + c * d⁻¹) * (b * d) = a * d + c * b := by
    rw [Rat.add_mul, Rat.mul_assoc a b⁻¹, ← Rat.mul_assoc b⁻¹ b d, Rat.inv_mul_cancel b hb,
      Rat.one_mul, Rat.mul_comm b d, Rat.mul_assoc c d⁻¹, ← Rat.mul_assoc d⁻¹ d b,
      Rat.inv_mul_cancel d hd, Rat.one_mul]
  rw [← h1, Rat.mul_assoc, Rat.mul_inv_cancel (b * d) hbd, Rat.mul_one]

private theorem rat_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv hb hd, Rat.mul_assoc,
    rat_mul_left_comm b⁻¹ c d⁻¹, ← Rat.mul_assoc, Rat.mul_comm d⁻¹ b⁻¹]
public theorem rat_div_one_eq (a : Rat) : a / 1 = a := by
  rw [Rat.div_def,
    show (1 : Rat)⁻¹ = 1 by rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 (by decide)],
    Rat.mul_one]
public theorem rat_natCast_zero : ((0 : Nat) : Rat) = 0 := rfl
private theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 := rfl
private theorem rat_nat_ne_zero {n : Nat} (h : n ≠ 0) : (OfNat.ofNat n : Rat) ≠ 0 :=
  fun he => h (Rat.natCast_inj.mp (he.trans rat_natCast_zero.symm))
private theorem rat_nat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (OfNat.ofNat n : Rat) := by
  have := Rat.natCast_lt_natCast.mpr h; exact this

public theorem rat_fadd (a b c d p q : Nat)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (h : (a * d + c * b) * q = p * (b * d)) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
    (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hb' := rat_nat_ne_zero hb; have hd' := rat_nat_ne_zero hd; have hq' := rat_nat_ne_zero hq
  rw [rat_div_add hb' hd']
  refine rat_div_eq (rat_mul_ne_zero hb' hd') hq' ?_
  change (((a : Nat) : Rat) * ((d : Nat) : Rat) + ((c : Nat) : Rat) * ((b : Nat) : Rat)) *
      ((q : Nat) : Rat) = ((p : Nat) : Rat) * (((b : Nat) : Rat) * ((d : Nat) : Rat))
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_mul,
    ← Rat.natCast_mul, ← Rat.natCast_mul, h]

public theorem rat_fsub (a b c d p q : Nat)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (h : a * d * q = p * (b * d) + c * b * q) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) -
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
    (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 : (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) := by
    refine rat_fadd p q c d a b hq hd hb ?_
    have : (p * d + c * q) * b = p * (b * d) + c * b * q := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d b, Nat.mul_right_comm c q b]
    rw [this, ← h, Nat.mul_right_comm, Nat.mul_assoc]
  rw [← h1, Rat.add_sub_cancel]

public theorem rat_fmul (a b c d p q : Nat)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (h : (a * c) * q = p * (b * d)) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) *
      ((OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat)) =
    (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hb' := rat_nat_ne_zero hb; have hd' := rat_nat_ne_zero hd; have hq' := rat_nat_ne_zero hq
  rw [rat_div_mul_div hb' hd']
  refine rat_div_eq (rat_mul_ne_zero hb' hd') hq' ?_
  change (((a : Nat) : Rat) * ((c : Nat) : Rat)) * ((q : Nat) : Rat) =
    ((p : Nat) : Rat) * (((b : Nat) : Rat) * ((d : Nat) : Rat))
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, h]

public theorem rat_fle (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) := by
  have hb' := rat_nat_pos hb; have hd' := rat_nat_pos hd
  have h' : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul] at h'
  have hbd : (0 : Rat) < (OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat) := rat_mul_pos hb' hd'
  have h1 := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt (Rat.inv_pos.mpr hbd))
  have hl : (OfNat.ofNat a : Rat) * (OfNat.ofNat d : Rat) *
      ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ =
      (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      rat_mul_left_comm (OfNat.ofNat d : Rat) (OfNat.ofNat d : Rat)⁻¹ (OfNat.ofNat b : Rat)⁻¹,
      ← Rat.mul_assoc (OfNat.ofNat d : Rat)⁻¹,
      Rat.inv_mul_cancel (OfNat.ofNat d : Rat) (rat_ne_of_gt hd'), Rat.one_mul]
  have hr : (OfNat.ofNat c : Rat) * (OfNat.ofNat b : Rat) *
      ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ =
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      Rat.mul_comm (OfNat.ofNat d : Rat)⁻¹ (OfNat.ofNat b : Rat)⁻¹,
      ← Rat.mul_assoc (OfNat.ofNat b : Rat),
      Rat.mul_inv_cancel (OfNat.ofNat b : Rat) (rat_ne_of_gt hb'), Rat.one_mul]
  exact hl ▸ hr ▸ h1

public theorem rat_i_add_f (a c d p q : Nat)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : (a * d + c) * q = p * d) :
    (OfNat.ofNat a : Rat) + (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 := rat_fadd a 1 c d p q (by decide) hd hq (by rw [Nat.mul_one, Nat.one_mul]; exact h)
  rwa [rat_div_one_eq] at h1

public theorem rat_i_sub_f (a c d p q : Nat)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : a * d * q = p * d + c * q) :
    (OfNat.ofNat a : Rat) - (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 := rat_fsub a 1 c d p q (by decide) hd hq (by rw [Nat.one_mul, Nat.mul_one]; exact h)
  rwa [rat_div_one_eq] at h1

private theorem rat_f_add_f_i (a b c d p : Nat)
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d + c * b = p * (b * d)) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) = (OfNat.ofNat p : Rat) := by
  have h1 := rat_fadd a b c d p 1 hb hd (by decide) (by rw [Nat.mul_one]; exact h)
  rwa [rat_div_one_eq] at h1

public theorem rat_f_mul_i (a b c p q : Nat)
    (hb : b ≠ 0) (hq : q ≠ 0) (h : a * c * q = p * b) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) * (OfNat.ofNat c : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 := rat_fmul a b c 1 p q hb (by decide) hq (by rw [Nat.mul_one]; exact h)
  rwa [rat_div_one_eq] at h1

public theorem rat_f_mul_i_i (a b c p : Nat)
    (hb : b ≠ 0) (h : a * c = p * b) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) * (OfNat.ofNat c : Rat) =
      (OfNat.ofNat p : Rat) := by
  have h1 := rat_f_mul_i a b c p 1 hb (by decide) (by rw [Nat.mul_one]; exact h)
  rwa [rat_div_one_eq] at h1

public theorem rat_i_mul_f (a c d p q : Nat)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : a * c * q = p * d) :
    (OfNat.ofNat a : Rat) * ((OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat)) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i c d a p q hd hq (by rw [Nat.mul_comm c a]; exact h)

public theorem rat_i_mul_f_i (a c d p : Nat)
    (hd : d ≠ 0) (h : a * c = p * d) :
    (OfNat.ofNat a : Rat) * ((OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat)) =
      (OfNat.ofNat p : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i_i c d a p hd (by rw [Nat.mul_comm c a]; exact h)

public theorem rat_f_le_i (a b c : Nat) (hb : 0 < b) (h : a ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤ (OfNat.ofNat c : Rat) := by
  have h1 := rat_fle a b c 1 hb (by decide) (by rwa [Nat.mul_one])
  rwa [rat_div_one_eq] at h1

public theorem rat_f_nn (a b : Nat) (hb : 0 < b) :
    (0 : Rat) ≤ (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) :=
  rat_div_nonneg (Rat.natCast_nonneg (a := a)) (rat_nat_pos hb)

public theorem rat_f_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) := by
  rw [Rat.div_def]; exact rat_mul_pos (rat_nat_pos ha) (Rat.inv_pos.mpr (rat_nat_pos hb))

private theorem rat_pow2Z_mul_pow (k : Nat) (e : Int) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z ((k : Int) + e) := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add]

public theorem pow2Z_cmul_le {c x : Rat} {k : Nat} {a b : Int}
    (hc : 0 ≤ c) (hck : c ≤ ((2 ^ k : Nat) : Rat)) (hx : x ≤ pow2Z a)
    (hab : (k : Int) + a ≤ b) : c * x ≤ pow2Z b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx hc
  have h2 := Rat.mul_le_mul_of_nonneg_right hck (Rat.le_of_lt (pow2Z_pos a))
  rw [rat_pow2Z_mul_pow] at h2
  exact Rat.le_trans h1 (Rat.le_trans h2 (pow2Z_le_of_le hab))

public theorem rat_abs_sub_add_le (x y : Rat) : x.abs ≤ (x - y).abs + y.abs := by
  have h := rat_abs_add_le (x - y) y; rwa [Rat.sub_add_cancel] at h
private theorem rat_abs_add_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h := rat_abs_add_le (x - y) (y - z)
  have he : (x - y) + (y - z) = x - z := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
      ← Rat.add_assoc (-y), Rat.neg_add_cancel, Rat.zero_add]
  rwa [he] at h
private theorem rat_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := rat_add_le_r b h; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem rat_le_of_neg_le_sub {a b c : Rat} (h : -c ≤ a - b) : b - c ≤ a := by
  have h1 := rat_add_le_r b h
  rwa [Rat.sub_add_cancel, Rat.add_comm (-c) b, ← Rat.sub_eq_add_neg] at h1
public theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b :=
  (Rat.le_iff_sub_nonneg b a).mp h
public theorem rat_le_add_nn {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := rat_add_le_l a h; rwa [Rat.add_zero] at h1
public theorem rat_sub_le_self {a b : Rat} (h : 0 ≤ b) : a - b ≤ a := by
  have h1 := rat_sub_le_l a h; rwa [rat_sub_zero] at h1
public theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide
public theorem rat_self_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
public theorem rat_sub_mul_self (c x : Rat) : x - c * x = (1 - c) * x := by
  rw [rat_sub_mul, Rat.one_mul]
private theorem u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
private theorem one_add_u64_nn : 0 ≤ 1 + u64 :=
  Rat.add_nonneg (by decide) (Rat.le_of_lt u64_pos)
private theorem one_add_u64_le_2 : 1 + u64 ≤ 2 := by
  have h11 : (1 : Rat) + 1 = 2 := rat_nadd 1 1 2 rfl
  exact h11 ▸ rat_add_le_l 1 u64_le_one
public theorem one_sub_u64_nn : 0 ≤ 1 - u64 := rat_sub_nonneg u64_le_one
public theorem pow2Z_neg_3_eq : pow2Z (-3) = 1 / 8 := by
  rw [show (-3 : Int) = -(3 : Nat) by decide, pow2Z_neg, pow2Z_ofNat_eq 3]; rfl
public theorem pow2Z_neg_4_eq : pow2Z (-4) = 1 / 16 := by
  rw [show (-4 : Int) = -(4 : Nat) by decide, pow2Z_neg, pow2Z_ofNat_eq 4]; rfl
public theorem pow2Z_33_le_8 : pow2Z (-33) ≤ 1 / 8 :=
  pow2Z_neg_3_eq ▸ pow2Z_le_of_le (by decide)

public theorem n_mul_u64_le_33 {n : Nat} (hnM : n ≤ bwenMaxDim) :
    (n : Rat) * u64 ≤ pow2Z (-33) := by
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
  have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
  rwa [hpow] at hm

private theorem n_mul_eta64_le_870 {n : Nat} (hnM : n ≤ bwenMaxDim) :
    (n : Rat) * eta64 ≤ pow2Z 870 := by
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
  have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
    unfold eta64; rw [← pow2Z_add]; rfl
  rw [hpow] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by decide))

public theorem four_u64_le_16 : 4 * u64 ≤ (1 : Rat) / 16 := by
  have h1 : 4 * u64 ≤ pow2Z (-4) :=
    pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide)
      (Rat.le_refl : u64 ≤ pow2Z (-53)) (by decide)
  rwa [pow2Z_neg_4_eq] at h1

public theorem four_u64_le_8 : 4 * u64 ≤ (1 : Rat) / 8 :=
  Rat.le_trans four_u64_le_16 (rat_fle 1 16 1 8 (by decide) (by decide) (by decide))

public theorem nat_sub_step_lt {a b s : Nat} (hs : 0 < s) (h : a < b) : b - (a + s) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right hs)

public theorem nat_lt_mod4_step {i n n4 : Nat} (hiMod : i % 4 = 0) (hiLt : i < n4)
    (hn4 : n4 = n - n % 4) :
    i + 4 ≤ n4 ∧ i + 3 < n ∧ (i + 4) % 4 = 0 ∧ (i + 4) / 4 = i / 4 + 1 := by
  have h4q : 4 * (i / 4) = i := by
    have h := Nat.div_add_mod i 4; rw [hiMod, Nat.add_zero] at h; exact h
  have hn4Mod : n4 % 4 = 0 := by
    rw [hn4]
    have hsub : n - n % 4 = 4 * (n / 4) := by
      have h := congrArg (· - n % 4) (Nat.div_add_mod n 4)
      rw [Nat.add_sub_cancel] at h; exact h.symm
    rw [hsub, Nat.mul_mod_right]
  have h4qN : 4 * (n4 / 4) = n4 := by
    have h := Nat.div_add_mod n4 4; rw [hn4Mod, Nat.add_zero] at h; exact h
  have hqLt : i / 4 < n4 / 4 := by
    by_cases h : i / 4 < n4 / 4
    · exact h
    · exfalso
      have hge := Nat.mul_le_mul_left 4 (Nat.le_of_not_lt h)
      rw [h4qN, h4q] at hge; exact Nat.not_lt.mpr hge hiLt
  have h4le : i + 4 ≤ n4 := by
    have h := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hqLt)
    rw [Nat.mul_succ, h4q, h4qN] at h; exact h
  have hn4LeN : n4 ≤ n := hn4 ▸ Nat.sub_le n (n % 4)
  have hi3 : i + 3 < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) i)
    (Nat.le_trans h4le hn4LeN)
  have hmod : (i + 4) % 4 = 0 := by rw [Nat.add_mod_right, hiMod]
  have hdiv : (i + 4) / 4 = i / 4 + 1 := by rw [Nat.add_div_right _ (by decide)]
  exact ⟨h4le, hi3, hmod, hdiv⟩

public theorem nat_bwen_add4_lt {i n : Nat} (hi : i < n) (hn : n ≤ bwenMaxDim) :
    i + 4 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hi hn) 4) (by decide)

/-! ## 1. Pure Overflow-Free 4-Way Accumulation & Rump Finish Lemmas -/

private theorem prod_bound_of_entry {aBit bBit : BitVec 64} {A B : Rat}
    (haF : f64IsFinite aBit = true) (hbF : f64IsFinite bBit = true)
    (haA : (f64ValRat aBit).abs ≤ A) (hbB : (f64ValRat bBit).abs ≤ B)
    (hAB : A * B ≤ pow2Z 870) :
    (UnpackedFloat.mul .binary64 (unpackFloat .d aBit) (unpackFloat .d bBit)).isNaN = false ∧
    f64IsFinite (f64Mul aBit bBit) = true ∧
    MixedRnErr u64 eta64 (f64ValRat aBit * f64ValRat bBit) (f64ValRat (f64Mul aBit bBit)) ∧
    (f64ValRat (f64Mul aBit bBit)).abs ≤ (1 + u64) * (A * B) + eta64 := by
  have hprodAbs : (f64ValRat aBit * f64ValRat bBit).abs ≤ A * B := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) haA hbB
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow haF hbF
  have hpF : f64IsFinite (f64Mul aBit bBit) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_1000 (Rat.le_trans hprodAbs hAB) (by decide))
  have hmix := fmul_mixedRnErr haF hbF hpF
  have hpAbs : (f64ValRat (f64Mul aBit bBit)).abs ≤ (1 + u64) * (A * B) + eta64 := by
    have htri := rat_abs_sub_add_le (f64ValRat (f64Mul aBit bBit))
      (f64ValRat aBit * f64ValRat bBit)
    unfold MixedRnErr at hmix
    have hm := Rat.mul_le_mul_of_nonneg_left hprodAbs (Rat.le_of_lt u64_pos)
    have h1 := rat_add_le_add (Rat.le_trans hmix (rat_add_le_r eta64 hm)) hprodAbs
    have he : u64 * (A * B) + eta64 + A * B = (1 + u64) * (A * B) + eta64 := by
      rw [rat_add_right_comm, Rat.add_comm (u64 * (A * B)), rat_self_add_mul]
    exact Rat.le_trans htri (he ▸ h1)
  exact ⟨hnan, hpF, hmix, hpAbs⟩

public theorem ratPow_one_add_u64_le_5_4 {k : Nat} (hk : k ≤ bwenMaxDim) :
    ratPow (1 + u64) k ≤ (5 : Rat) / 4 := by
  have hnu : (k : Rat) * u64 ≤ pow2Z (-33) := n_mul_u64_le_33 hk
  have hnu8 : (k : Rat) * u64 ≤ 1 / 8 := Rat.le_trans hnu pow2Z_33_le_8
  have hnuLt1 : (k : Rat) * u64 < 1 :=
    rat_lt_of_le_of_lt hnu8 (rat_lt_of_lt_of_le (rat_f_pos 1 8 (by decide) (by decide))
      (rat_f_le_i 1 8 1 (by decide) (by decide)) |> fun _ => by
        have h : (1 / 8 : Rat) < 1 := by
          have := rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl
          exact (Rat.lt_iff_sub_pos _ _).mpr (this ▸ rat_f_pos 7 8 (by decide) (by decide))
        exact h)
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k hnuLt1
  have hdenGe : (7 / 8 : Rat) ≤ 1 - (k : Rat) * u64 := by
    have h := rat_sub_le_l (1 : Rat) hnu8
    rwa [rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl] at h
  have hdenPos : 0 < 1 - (k : Rat) * u64 :=
    rat_lt_of_lt_of_le (rat_f_pos 7 8 (by decide) (by decide)) hdenGe
  have hdiv : (k : Rat) * u64 / (1 - (k : Rat) * u64) ≤ (1 : Rat) / 4 := by
    rw [rat_div_le_iff hdenPos]
    have h1 := Rat.mul_le_mul_of_nonneg_left hdenGe (rat_f_nn 1 4 (by decide))
    rw [rat_fmul 1 4 7 8 7 32 (by decide) (by decide) (by decide) rfl] at h1
    exact Rat.le_trans hnu8
      (Rat.le_trans (rat_fle 1 8 7 32 (by decide) (by decide) (by decide)) h1)
  have hle := Rat.le_trans hgam hdiv
  have h15 : (1 : Rat) + 1 / 4 = 5 / 4 := rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl
  exact h15 ▸ rat_le_add_of_sub_le hle

private theorem iv_dot_comp_add_finite {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxB : (f64ValRat x).abs ≤ bx) (hyB : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.add .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Add x y) = true := by
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have habs : (f64ValRat x + f64ValRat y).abs ≤ pow2Z 890 :=
    Rat.le_trans (rat_abs_add_le (f64ValRat x) (f64ValRat y))
      (Rat.le_trans (rat_add_le_add hxB hyB) hsum)
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))⟩

public theorem foldl_range_four_lanes_c (f : Nat → Rat) :
    ∀ q : Nat,
      (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 =
      ((List.range q).foldl (fun acc k => acc + f (4 * k)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 1)) 0) +
      ((List.range q).foldl (fun acc k => acc + f (4 * k + 2)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 3)) 0)
  | 0 => by simp only [Nat.mul_zero, List.range_zero, List.foldl_nil, Rat.add_zero]
  | q + 1 => by
    rw [Nat.mul_succ]
    have step : ∀ m : Nat,
        (List.range (m + 1)).foldl (fun acc i => acc + f i) 0 =
          (List.range m).foldl (fun acc i => acc + f i) 0 + f m := fun m => by
      rw [List.range_succ, List.foldl_append]; simp
    have hstep4 :
        (List.range (4 * q + 4)).foldl (fun acc i => acc + f i) 0 =
          (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 +
          f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3) := by
      rw [show 4 * q + 4 = (4 * q + 3) + 1 from rfl, step,
          show 4 * q + 3 = (4 * q + 2) + 1 from rfl, step,
          show 4 * q + 2 = (4 * q + 1) + 1 from rfl, step, step]
    rw [hstep4, foldl_range_four_lanes_c f q,
      List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have p2 : ∀ x y z w : Rat, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
      rw [Rat.add_assoc, Rat.add_left_comm y z w, ← Rat.add_assoc]
    rw [Rat.add_assoc _ (f (4 * q)) (f (4 * q + 1)),
      Rat.add_assoc _ (f (4 * q + 2)) (f (4 * q + 3)),
      Rat.add_assoc _ (f (4 * q) + f (4 * q + 1)) (f (4 * q + 2) + f (4 * q + 3))]
    exact (p2 _ _ _ _).trans (by rw [p2 _ _ (f (4 * q)) (f (4 * q + 1)),
      p2 _ _ (f (4 * q + 2)) (f (4 * q + 3))])

public theorem foldl_range_sum_abs_le_c (f : Nat → Rat) :
    ∀ q : Nat,
      0 ≤ (List.range q).foldl (fun acc k => acc + (f k).abs) 0 ∧
      ((List.range q).foldl (fun acc k => acc + f k) 0).abs ≤
        (List.range q).foldl (fun acc k => acc + (f k).abs) 0
  | 0 => by simp
  | q + 1 => by
    obtain ⟨hnn, habs⟩ := foldl_range_sum_abs_le_c f q
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact ⟨Rat.add_nonneg hnn (rat_abs_nonneg (f q)),
      Rat.le_trans (rat_abs_add_le _ (f q)) (rat_add_le_r _ habs)⟩

public theorem fadd_valRat_of_zero_left {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hx0 : f64ValRat x = 0)
    (hyF : f64IsFinite y = true) (haddF : f64IsFinite (f64Add x y) = true) :
    f64ValRat (f64Add x y) = f64ValRat y := by
  have hnear := fadd_isNearestF64 hxF hyF haddF
  have h0 := hnear.2 y hyF
  rw [hx0, Rat.zero_add, Rat.sub_self, rat_abs_zero, rat_abs_le_iff, Rat.neg_zero] at h0
  have hle := rat_le_add_of_sub_le h0.2; rw [Rat.add_zero] at hle
  have hge := (Rat.le_iff_sub_nonneg _ _).mpr h0.1
  exact Rat.le_antisymm hle hge

public theorem rat_le_zero_of_abs_le_zero {x : Rat} (h : x.abs ≤ 0) : x = 0 := by
  rw [rat_abs_le_iff, Rat.neg_zero] at h; exact Rat.le_antisymm h.2 h.1

private theorem rat_sum_890_helper {n : Nat} {A B : Rat}
    (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hSbd : (n : Rat) * A * B ≤ pow2Z 870) :
    (n : Rat) * ((1 + u64) * (A * B) + eta64) ≤ 3 * pow2Z 870 := by
  have h1 : (n : Rat) * ((1 + u64) * (A * B)) ≤ 2 * pow2Z 870 := by
    have ha : (n : Rat) * ((1 + u64) * (A * B)) = (1 + u64) * ((n : Rat) * A * B) := by
      rw [Rat.mul_assoc (n : Rat), rat_mul_left_comm (n : Rat) (1 + u64), ← Rat.mul_assoc (n : Rat)]
    rw [ha]
    exact rat_mul_le_mul one_add_u64_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0)
      one_add_u64_le_2 hSbd
  have hsum := rat_add_le_add h1 (n_mul_eta64_le_870 hnM)
  rw [Rat.mul_add]
  have hr : 2 * pow2Z 870 + pow2Z 870 = 3 * pow2Z 870 := by
    rw [show 2 * pow2Z 870 + pow2Z 870 = (2 + 1) * pow2Z 870 by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 2 1 3 rfl]
  rwa [hr] at hsum

public theorem dotComp_step_lane {sOld pNew sNew aOld aNew aBit bBit : BitVec 64}
    {q n : Nat} {Eold Aold A B : Rat}
    (hqLt : q + 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (haF : f64IsFinite aBit = true) (hbF : f64IsFinite bBit = true)
    (haA : (f64ValRat aBit).abs ≤ A) (hbB : (f64ValRat bBit).abs ≤ B)
    (hsOldF : f64IsFinite sOld = true) (haOldF : f64IsFinite aOld = true)
    (hAnn : 0 ≤ Aold) (hEabs : Eold.abs ≤ Aold)
    (hAoldBd : Aold ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64))
    (hsErr : (f64ValRat sOld - Eold).abs ≤
      (ratPow (1 + u64) (if q = 0 then 0 else q - 1) - 1) * Aold)
    (haLo : ratPow (1 - u64) (if q = 0 then 0 else q - 1) * Aold ≤ f64ValRat aOld)
    (haHi : f64ValRat aOld ≤ ratPow (1 + u64) (if q = 0 then 0 else q - 1) * Aold)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit)) pNew)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sOld) (unpackFloat .d pNew)) sNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    f64IsFinite sNew = true ∧ f64IsFinite aNew = true ∧
    (f64ValRat sNew - (Eold + f64ValRat (f64Mul aBit bBit))).abs ≤
      (ratPow (1 + u64) q - 1) * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ∧
    ratPow (1 - u64) q * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ≤ f64ValRat aNew ∧
    f64ValRat aNew ≤ ratPow (1 + u64) q * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) ∧
    Aold + (f64ValRat (f64Mul aBit bBit)).abs ≤
      ((q + 1 : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
  have hn1 : (1 : Rat) ≤ (n : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le q)) hqLt)
  have hAB : A * B ≤ pow2Z 870 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg hA0 hB0)
    rw [Rat.one_mul, ← Rat.mul_assoc] at hm; exact Rat.le_trans hm hSbd
  have ⟨hpNan, hpF, _, hpAbs⟩ := prod_bound_of_entry haF hbF haA hbB hAB
  have hpEq : pNew = f64Mul aBit bBit := floatResultRel_eq_pack_of_res_not_nan hpRel hpNan
  have hpNewF : f64IsFinite pNew = true := hpEq ▸ hpF
  have hpAbsF : f64IsFinite (pNew &&& ivAbsMask) = true := by
    rw [ivAbsMask, f64IsFinite_fabs]; exact hpNewF
  let d := if q = 0 then 0 else q - 1
  have hqLeN : q ≤ n := Nat.le_of_lt hqLt
  have hdLeM : d ≤ bwenMaxDim := by
    dsimp only [d]; split
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.sub_le q 1) (Nat.le_trans hqLeN hnM)
  have hpow2 : ratPow (1 + u64) d ≤ 2 :=
    Rat.le_trans (ratPow_one_add_u64_le_5_4 hdLeM) (rat_f_le_i 5 4 2 (by decide) (by decide))
  have hTermNN : 0 ≤ (1 + u64) * (A * B) + eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg one_add_u64_nn (Rat.mul_nonneg hA0 hB0))
      (Rat.le_of_lt eta64_pos)
  have hAoldLe : Aold ≤ 3 * pow2Z 870 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hqLeN) hTermNN
    exact Rat.le_trans hAoldBd (Rat.le_trans hm1 (rat_sum_890_helper hnM hA0 hB0 hSbd))
  have hsOldAbs : (f64ValRat sOld).abs ≤ 2 * Aold := by
    have htri := rat_abs_sub_add_le (f64ValRat sOld) Eold
    have h1 := rat_add_le_add hsErr hEabs
    have h2 : (ratPow (1 + u64) d - 1) * Aold + Aold = ratPow (1 + u64) d * Aold := by
      rw [rat_sub_mul, Rat.one_mul, Rat.sub_add_cancel]
    have h3 := Rat.mul_le_mul_of_nonneg_right hpow2 hAnn
    exact Rat.le_trans htri (Rat.le_trans h1 (h2 ▸ h3))
  have haOldNN : 0 ≤ f64ValRat aOld :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg one_sub_u64_nn d) hAnn) haLo
  have haOldAbs : (f64ValRat aOld).abs ≤ 2 * Aold := by
    rw [rat_abs_eq, ite_eq_left haOldNN]
    exact Rat.le_trans haHi (Rat.mul_le_mul_of_nonneg_right hpow2 hAnn)
  have hSum890 : 2 * Aold + ((1 + u64) * (A * B) + eta64) ≤ pow2Z 890 := by
    have h1 : 2 * Aold ≤ 6 * pow2Z 870 := by
      have h := Rat.mul_le_mul_of_nonneg_left hAoldLe (by decide : (0 : Rat) ≤ 2)
      rwa [← Rat.mul_assoc, rat_nmul 2 3 6 rfl] at h
    have h2 : (1 + u64) * (A * B) ≤ 2 * pow2Z 870 :=
      rat_mul_le_mul one_add_u64_nn (Rat.mul_nonneg hA0 hB0) one_add_u64_le_2 hAB
    have he1 : eta64 ≤ pow2Z 870 := pow2Z_le_of_le (by decide)
    have hsum : 2 * Aold + ((1 + u64) * (A * B) + eta64) ≤ 9 * pow2Z 870 := by
      have ha := rat_add_le_add h1 (rat_add_le_add h2 he1)
      have hr : 6 * pow2Z 870 + (2 * pow2Z 870 + pow2Z 870) = 9 * pow2Z 870 := by
        rw [← Rat.add_assoc, ← Rat.add_mul, rat_nadd 6 2 8 rfl,
          show 8 * pow2Z 870 + pow2Z 870 = (8 + 1) * pow2Z 870 by rw [Rat.add_mul, Rat.one_mul],
          rat_nadd 8 1 9 rfl]
      rwa [hr] at ha
    exact Rat.le_trans hsum
      (pow2Z_cmul_le (c := 9) (k := 4) (by decide) (by decide) Rat.le_refl (by decide))
  have ⟨hsNan, hsF⟩ := iv_dot_comp_add_finite hsOldF hpNewF hsOldAbs (hpEq ▸ hpAbs) hSum890
  have ⟨haNan, haF'⟩ := iv_dot_comp_add_finite haOldF hpAbsF haOldAbs
    (by rw [ivAbsMask, f64ValRat_fabs, rat_abs_eq, ite_eq_left (rat_abs_nonneg _), hpEq]
        exact hpAbs)
    hSum890
  have hsEq : sNew = f64Add sOld pNew := floatResultRel_eq_pack_of_res_not_nan hsRel hsNan
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    floatResultRel_eq_pack_of_res_not_nan haRel haNan
  have hsNewF : f64IsFinite sNew = true := hsEq ▸ hsF
  have haNewF : f64IsFinite aNew = true := haEq ▸ haF'
  have haddS := fadd_exact_subnormal_relErr hsOldF hpNewF hsF
  have haddA := fadd_exact_subnormal_relErr haOldF hpAbsF haF'
  rw [← hsEq, hpEq] at haddS
  rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at haddA
  have hAnewBd : Aold + (f64ValRat (f64Mul aBit bBit)).abs ≤
      ((q + 1 : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
    rw [Rat.natCast_add, rat_natCast_one, Rat.add_mul, Rat.one_mul]
    exact rat_add_le_add hAoldBd hpAbs
  by_cases hq0 : q = 0
  · subst hq0
    have hA0z : Aold = 0 := by
      have h0 : Aold ≤ 0 := by rwa [rat_natCast_zero, Rat.zero_mul] at hAoldBd
      exact Rat.le_antisymm h0 hAnn
    have hE0z : Eold = 0 := rat_le_zero_of_abs_le_zero (hA0z ▸ hEabs)
    have hs0z : f64ValRat sOld = 0 := by
      simp only [↓reduceIte, ratPow_zero, hA0z, hE0z, Rat.sub_self, Rat.mul_zero, rat_sub_zero]
        at hsErr
      exact rat_le_zero_of_abs_le_zero hsErr
    have ha0z : f64ValRat aOld = 0 := by
      simp only [↓reduceIte, ratPow_zero, hA0z, Rat.mul_zero] at haLo haHi
      exact Rat.le_antisymm haHi haLo
    have hvalS : f64ValRat sNew = f64ValRat (f64Mul aBit bBit) := by
      rw [hsEq, fadd_valRat_of_zero_left hsOldF hs0z hpNewF hsF, hpEq]
    have hvalA : f64ValRat aNew = (f64ValRat (f64Mul aBit bBit)).abs := by
      rw [haEq, fadd_valRat_of_zero_left haOldF ha0z hpAbsF haF', ivAbsMask, f64ValRat_fabs, hpEq]
    refine ⟨hsNewF, haNewF, ?_, ?_, ?_, hAnewBd⟩
    · rw [hvalS, hE0z, hA0z, ratPow_zero, Rat.zero_add, Rat.sub_self, rat_abs_zero,
        Rat.sub_self, Rat.zero_mul]
      exact Rat.le_refl
    · rw [hvalA, hA0z, ratPow_zero, Rat.one_mul, Rat.zero_add]; exact Rat.le_refl
    · rw [hvalA, hA0z, ratPow_zero, Rat.one_mul, Rat.zero_add]; exact Rat.le_refl
  · have hqPos : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hqSub : q - 1 + 1 = q := Nat.sub_add_cancel hqPos
    have hdEq : d = q - 1 := by dsimp only [d]; simp [hq0]
    have hcombS := pureRelAdd_combine (dL := q - 1) (dR := 0) (Rat.le_of_lt u64_pos)
      hAnn (rat_abs_nonneg _) hEabs Rat.le_refl
      (by dsimp only [d] at hdEq; rw [← hdEq]; exact hsErr)
      (by
        rw [ratPow_zero, Rat.sub_self, rat_abs_zero, Rat.sub_self, Rat.zero_mul]
        exact Rat.le_refl)
      haddS
    rw [Nat.max_eq_left (Nat.zero_le _), hqSub] at hcombS
    have hcombALo := pureRelAbsAdd_combine (dL := q - 1) (dR := 0)
      (aL := f64ValRat aOld) (aR := (f64ValRat (f64Mul aBit bBit)).abs)
      (A_L := Aold) (A_R := (f64ValRat (f64Mul aBit bBit)).abs) (a := f64ValRat aNew)
      (Rat.le_of_lt u64_pos) u64_le_one hAnn (rat_abs_nonneg _)
      (by dsimp only [d] at hdEq; rw [← hdEq]; exact haLo)
      (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) haddA
    rw [Nat.max_eq_left (Nat.zero_le _), hqSub] at hcombALo
    have hcombAHi : f64ValRat aNew ≤
        ratPow (1 + u64) q * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) := by
      have haOldLe : f64ValRat aOld ≤ ratPow (1 + u64) (q - 1) * Aold := by
        dsimp only [d] at hdEq; rw [← hdEq]; exact haHi
      have hpowGe : 1 ≤ ratPow (1 + u64) (q - 1) := by
        have := ratPow_mono_of_ge_one (rat_le_add_nn (Rat.le_of_lt u64_pos)) (Nat.zero_le (q - 1))
        rwa [ratPow_zero] at this
      have hsumLe : f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs ≤
          ratPow (1 + u64) (q - 1) * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hpowGe
          (rat_abs_nonneg (f64ValRat (f64Mul aBit bBit)))
        rw [Rat.one_mul] at hm; rw [Rat.mul_add]; exact rat_add_le_add haOldLe hm
      have hsumNN : 0 ≤ f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs :=
        Rat.add_nonneg haOldNN (rat_abs_nonneg _)
      rw [rat_abs_eq (f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs),
        ite_eq_left hsumNN] at haddA
      have haNewLe : f64ValRat aNew ≤
          (1 + u64) * (f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs) := by
        have h := rat_le_add_of_sub_le (rat_abs_le_iff.mp haddA).2
        rwa [rat_self_add_mul] at h
      have hm := Rat.mul_le_mul_of_nonneg_left hsumLe one_add_u64_nn
      rw [← Rat.mul_assoc, ← ratPow_succ, hqSub] at hm
      exact Rat.le_trans haNewLe hm
    exact ⟨hsNewF, haNewF, hcombS, hcombALo, hcombAHi, hAnewBd⟩

private theorem dotComp_mkPair {x y z : BitVec 64} {Ex Ey Ax Ay : Rat} {d : Nat}
    (hdM : d + 1 ≤ bwenMaxDim) (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay)
    (hEx : Ex.abs ≤ Ax) (hEy : Ey.abs ≤ Ay) (h4bd : 4 * (Ax + Ay) ≤ pow2Z 890)
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxe : (f64ValRat x - Ex).abs ≤ (ratPow (1 + u64) d - 1) * Ax)
    (hye : (f64ValRat y - Ey).abs ≤ (ratPow (1 + u64) d - 1) * Ay)
    (hzRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x) (unpackFloat .d y)) z) :
    f64IsFinite z = true ∧
    (f64ValRat z - (Ex + Ey)).abs ≤ (ratPow (1 + u64) (d + 1) - 1) * (Ax + Ay) := by
  have hp2 : ratPow (1 + u64) d ≤ 2 :=
    Rat.le_trans (ratPow_one_add_u64_le_5_4 (Nat.le_of_succ_le hdM))
      (rat_f_le_i 5 4 2 (by decide) (by decide))
  have hxA : (f64ValRat x).abs ≤ 2 * Ax := by
    have h1 := rat_add_le_add hxe hEx
    rw [rat_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
    exact Rat.le_trans (rat_abs_sub_add_le (f64ValRat x) Ex)
      (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hp2 hAx))
  have hyA : (f64ValRat y).abs ≤ 2 * Ay := by
    have h1 := rat_add_le_add hye hEy
    rw [rat_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
    exact Rat.le_trans (rat_abs_sub_add_le (f64ValRat y) Ey)
      (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hp2 hAy))
  have h2bd : 2 * Ax + 2 * Ay ≤ pow2Z 890 := by
    rw [← Rat.mul_add]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) (Rat.add_nonneg hAx hAy)) h4bd
  have ⟨hnan, hzF⟩ := iv_dot_comp_add_finite hxF hyF hxA hyA h2bd
  have hzEq : z = f64Add x y := floatResultRel_eq_pack_of_res_not_nan hzRel hnan
  have hadd := fadd_exact_subnormal_relErr hxF hyF hzF
  rw [← hzEq] at hadd
  have hc := pureRelAdd_combine (Rat.le_of_lt u64_pos) hAx hAy hEx hEy hxe hye hadd
  rw [Nat.max_self] at hc
  exact ⟨hzEq ▸ hzF, hc⟩

private theorem dotComp_mkAbsPair {x y z : BitVec 64} {Ax Ay : Rat} {d : Nat}
    (hdM : d + 1 ≤ bwenMaxDim) (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay)
    (h4bd : 4 * (Ax + Ay) ≤ pow2Z 890)
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxl : ratPow (1 - u64) d * Ax ≤ f64ValRat x)
    (hxu : f64ValRat x ≤ ratPow (1 + u64) d * Ax)
    (hyl : ratPow (1 - u64) d * Ay ≤ f64ValRat y)
    (hyu : f64ValRat y ≤ ratPow (1 + u64) d * Ay)
    (hzRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x) (unpackFloat .d y)) z) :
    f64IsFinite z = true ∧
    ratPow (1 - u64) (d + 1) * (Ax + Ay) ≤ f64ValRat z ∧
    f64ValRat z ≤ ratPow (1 + u64) (d + 1) * (Ax + Ay) := by
  have hp2 : ratPow (1 + u64) d ≤ 2 :=
    Rat.le_trans (ratPow_one_add_u64_le_5_4 (Nat.le_of_succ_le hdM))
      (rat_f_le_i 5 4 2 (by decide) (by decide))
  have hxNN : 0 ≤ f64ValRat x :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg one_sub_u64_nn d) hAx) hxl
  have hyNN : 0 ≤ f64ValRat y :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg one_sub_u64_nn d) hAy) hyl
  have hxA : (f64ValRat x).abs ≤ 2 * Ax := by
    rw [rat_abs_eq, ite_eq_left hxNN]
    exact Rat.le_trans hxu (Rat.mul_le_mul_of_nonneg_right hp2 hAx)
  have hyA : (f64ValRat y).abs ≤ 2 * Ay := by
    rw [rat_abs_eq, ite_eq_left hyNN]
    exact Rat.le_trans hyu (Rat.mul_le_mul_of_nonneg_right hp2 hAy)
  have h2bd : 2 * Ax + 2 * Ay ≤ pow2Z 890 := by
    rw [← Rat.mul_add]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) (Rat.add_nonneg hAx hAy)) h4bd
  have ⟨hnan, hzF⟩ := iv_dot_comp_add_finite hxF hyF hxA hyA h2bd
  have hzEq : z = f64Add x y := floatResultRel_eq_pack_of_res_not_nan hzRel hnan
  have hadd := fadd_exact_subnormal_relErr hxF hyF hzF
  rw [← hzEq] at hadd
  have hcLo := pureRelAbsAdd_combine (Rat.le_of_lt u64_pos) u64_le_one hAx hAy hxl hyl hadd
  rw [Nat.max_self] at hcLo
  rw [rat_abs_eq (f64ValRat x + f64ValRat y), ite_eq_left (Rat.add_nonneg hxNN hyNN)] at hadd
  have hzLe : f64ValRat z ≤ (1 + u64) * (f64ValRat x + f64ValRat y) := by
    have h := rat_le_add_of_sub_le (rat_abs_le_iff.mp hadd).2
    rwa [rat_self_add_mul] at h
  have hxyLe : f64ValRat x + f64ValRat y ≤ ratPow (1 + u64) d * (Ax + Ay) := by
    rw [Rat.mul_add]; exact rat_add_le_add hxu hyu
  have hm := Rat.mul_le_mul_of_nonneg_left hxyLe one_add_u64_nn
  rw [← Rat.mul_assoc, ← ratPow_succ] at hm
  exact ⟨hzEq ▸ hzF, hcLo, Rat.le_trans hzLe hm⟩

public theorem dotComp_combine_4lanes {s0 s1 s2 s3 s01 s23 s a0 a1 a2 a3 a01 a23 abs_s : BitVec 64}
    {q n : Nat} {E0 E1 E2 E3 A0 A1 A2 A3 A B : Rat}
    (hq1 : 1 ≤ q) (h4q : 4 * q ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (hA0nn : 0 ≤ A0) (hA1nn : 0 ≤ A1) (hA2nn : 0 ≤ A2) (hA3nn : 0 ≤ A3)
    (hE0 : E0.abs ≤ A0) (hE1 : E1.abs ≤ A1) (hE2 : E2.abs ≤ A2) (hE3 : E3.abs ≤ A3)
    (hA0b : A0 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64))
    (hA1b : A1 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64))
    (hA2b : A2 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64))
    (hA3b : A3 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64))
    (hs0F : f64IsFinite s0 = true) (hs1F : f64IsFinite s1 = true)
    (hs2F : f64IsFinite s2 = true) (hs3F : f64IsFinite s3 = true)
    (ha0F : f64IsFinite a0 = true) (ha1F : f64IsFinite a1 = true)
    (ha2F : f64IsFinite a2 = true) (ha3F : f64IsFinite a3 = true)
    (hs0e : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A0)
    (hs1e : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A1)
    (hs2e : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A2)
    (hs3e : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) (q - 1) - 1) * A3)
    (ha0l : ratPow (1 - u64) (q - 1) * A0 ≤ f64ValRat a0)
    (ha0u : f64ValRat a0 ≤ ratPow (1 + u64) (q - 1) * A0)
    (ha1l : ratPow (1 - u64) (q - 1) * A1 ≤ f64ValRat a1)
    (ha1u : f64ValRat a1 ≤ ratPow (1 + u64) (q - 1) * A1)
    (ha2l : ratPow (1 - u64) (q - 1) * A2 ≤ f64ValRat a2)
    (ha2u : f64ValRat a2 ≤ ratPow (1 + u64) (q - 1) * A2)
    (ha3l : ratPow (1 - u64) (q - 1) * A3 ≤ f64ValRat a3)
    (ha3u : f64ValRat a3 ≤ ratPow (1 + u64) (q - 1) * A3)
    (hs01r : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d s0) (unpackFloat .d s1))
      s01)
    (hs23r : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d s2) (unpackFloat .d s3))
      s23)
    (hsr : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d s01) (unpackFloat .d s23))
      s)
    (ha01r : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a0) (unpackFloat .d a1))
      a01)
    (ha23r : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a2) (unpackFloat .d a3))
      a23)
    (har : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a01) (unpackFloat .d a23))
      abs_s) :
    let Atot := (A0 + A1) + (A2 + A3)
    let Etot := (E0 + E1) + (E2 + E3)
    f64IsFinite s = true ∧ f64IsFinite abs_s = true ∧
    (f64ValRat s - Etot).abs ≤ (ratPow (1 + u64) (4 * q - 1) - 1) * Atot ∧
    ratPow (1 - u64) (4 * q - 1) * Atot ≤ f64ValRat abs_s ∧
    f64ValRat abs_s ≤ ratPow (1 + u64) (4 * q - 1) * Atot ∧
    Atot ≤ ((4 * q : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
  intro Atot Etot
  have hAtotBd : Atot ≤ ((4 * q : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
    have hsum := rat_add_le_add (rat_add_le_add hA0b hA1b) (rat_add_le_add hA2b hA3b)
    have h4 : (q : Rat) * ((1 + u64) * (A * B) + eta64) +
        (q : Rat) * ((1 + u64) * (A * B) + eta64) +
        ((q : Rat) * ((1 + u64) * (A * B) + eta64) +
         (q : Rat) * ((1 + u64) * (A * B) + eta64)) =
        ((4 * q : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
      have hc : (q : Rat) + (q : Rat) + ((q : Rat) + (q : Rat)) = ((4 * q : Nat) : Rat) := by
        rw [← Rat.natCast_add q q, ← Rat.natCast_add (q + q) (q + q)]
        congr 1; rw [Nat.mul_comm 4 q, show q * 4 = q + q + (q + q) from by
          rw [show (4 : Nat) = 2 + 2 from rfl, Nat.mul_add, show (2 : Nat) = 1 + 1 from rfl,
            Nat.mul_add, Nat.mul_one]]
      rw [← Rat.add_mul (q : Rat) (q : Rat), ← Rat.add_mul ((q : Rat) + (q : Rat)), hc]
    exact h4 ▸ hsum
  have hTermNN : 0 ≤ (1 + u64) * (A * B) + eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg one_add_u64_nn (Rat.mul_nonneg hA0 hB0))
      (Rat.le_of_lt eta64_pos)
  have hAtot875 : 4 * Atot ≤ pow2Z 890 := by
    have h1 := Rat.le_trans hAtotBd
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h4q) hTermNN)
        (rat_sum_890_helper hnM hA0 hB0 hSbd))
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 4)
    rw [← Rat.mul_assoc, rat_nmul 4 3 12 rfl] at h2
    exact Rat.le_trans h2
      (pow2Z_cmul_le (c := 12) (k := 4) (by decide) (by decide) Rat.le_refl (by decide))
  have h01nn : 0 ≤ A0 + A1 := Rat.add_nonneg hA0nn hA1nn
  have h23nn : 0 ≤ A2 + A3 := Rat.add_nonneg hA2nn hA3nn
  have h01bd : 4 * (A0 + A1) ≤ pow2Z 890 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (rat_le_add_nn h23nn) (by decide)) hAtot875
  have h23bd : 4 * (A2 + A3) ≤ pow2Z 890 := by
    have h := rat_add_le_r (A2 + A3) h01nn; rw [Rat.zero_add] at h
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (by decide)) hAtot875
  have hE01 : (E0 + E1).abs ≤ A0 + A1 :=
    Rat.le_trans (rat_abs_add_le E0 E1) (rat_add_le_add hE0 hE1)
  have hE23 : (E2 + E3).abs ≤ A2 + A3 :=
    Rat.le_trans (rat_abs_add_le E2 E3) (rat_add_le_add hE2 hE3)
  have hqSub : q - 1 + 1 = q := Nat.sub_add_cancel hq1
  have hqM : q ≤ bwenMaxDim :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left q (by decide)) h4q) hnM
  have hq1M : q + 1 ≤ bwenMaxDim := by
    have h2q : q + 1 ≤ 4 * q := by
      have h := Nat.add_le_add_left hq1 q
      have h24 : q + q ≤ 4 * q := by
        rw [← Nat.two_mul]; exact Nat.mul_le_mul_right q (by decide)
      exact Nat.le_trans h h24
    exact Nat.le_trans h2q (Nat.le_trans h4q hnM)
  obtain ⟨hs01F, hs01e⟩ :=
    dotComp_mkPair (hqSub.symm ▸ hqM) hA0nn hA1nn hE0 hE1 h01bd hs0F hs1F hs0e hs1e hs01r
  obtain ⟨hs23F, hs23e⟩ :=
    dotComp_mkPair (hqSub.symm ▸ hqM) hA2nn hA3nn hE2 hE3 h23bd hs2F hs3F hs2e hs3e hs23r
  obtain ⟨hsF, hse⟩ :=
    dotComp_mkPair (by rw [hqSub]; exact hq1M) h01nn h23nn hE01 hE23 hAtot875 hs01F hs23F
      hs01e hs23e hsr
  obtain ⟨ha01F, ha01l, ha01u⟩ := dotComp_mkAbsPair (hqSub.symm ▸ hqM) hA0nn hA1nn h01bd
    ha0F ha1F ha0l ha0u ha1l ha1u ha01r
  obtain ⟨ha23F, ha23l, ha23u⟩ := dotComp_mkAbsPair (hqSub.symm ▸ hqM) hA2nn hA3nn h23bd
    ha2F ha3F ha2l ha2u ha3l ha3u ha23r
  obtain ⟨haF, hal, hau⟩ := dotComp_mkAbsPair (by rw [hqSub]; exact hq1M) h01nn h23nn hAtot875
    ha01F ha23F ha01l ha01u ha23l ha23u har
  have hdep : q - 1 + 1 + 1 ≤ 4 * q - 1 := by
    rw [hqSub]
    have h4ge : q + 2 ≤ 4 * q := by
      have h3 : 2 ≤ 3 * q := Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_mul_of_pos_right 3 hq1)
      have h := Nat.add_le_add_left h3 q
      have h13 : q + 3 * q = 4 * q := by
        have := Nat.add_mul 1 3 q; rw [Nat.one_mul] at this; exact this.symm
      rwa [h13] at h
    exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.le_refl _) h4ge)
  have hMono := ratPow_mono_of_ge_one (q := 1 + u64) (rat_le_add_nn (Rat.le_of_lt u64_pos)) hdep
  have hAnti := ratPow_antitone_le (q := 1 - u64) one_sub_u64_nn
    (rat_sub_le_self (Rat.le_of_lt u64_pos)) hdep
  have hAtotNN : 0 ≤ Atot := Rat.add_nonneg h01nn h23nn
  have h1 := Rat.mul_le_mul_of_nonneg_right (rat_sub_le_r 1 hMono) hAtotNN
  have h2 := Rat.mul_le_mul_of_nonneg_right hAnti hAtotNN
  have h3 := Rat.mul_le_mul_of_nonneg_right hMono hAtotNN
  dsimp only [Atot, Etot] at h1 h2 h3 ⊢
  exact ⟨hsF, haF, Rat.le_trans hse h1, Rat.le_trans h2 hal, Rat.le_trans hau h3, hAtotBd⟩

/-- Pure post-loop Rump enclosure + tight accuracy lemma for `iv_dot_f64_comp_wp`. -/
public theorem dotComp_rump_finish {n : Nat} {as bs : List (BitVec 64)}
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi c_abs_hi n_eta_hi err_hi lo hi : BitVec 64}
    {A B : Rat}
    (hasL : as.length = n) (hbsL : bs.length = n)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (_hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (hEnt : ∀ i : Fin n,
      f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A ∧
      f64IsFinite (bs.getD i.val 0#64) = true ∧ (f64ValRat (bs.getD i.val 0#64)).abs ≤ B)
    (hsErr : (f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0).abs ≤
      (ratPow (1 + u64) (n - 1) - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0)
    (haLo : ratPow (1 - u64) (n - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤ f64ValRat abs_s)
    (hPbd : (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      (n : Rat) * ((1 + u64) * (A * B) + eta64))
    (habsNN : 0 ≤ f64ValRat abs_s)
    (hnuGe : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (h2nuGe : 2 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi)
    (hdenLe : f64ValRat denom_lo ≤ 1 - f64ValRat two_nu_hi) (hdenPos : 0 < f64ValRat denom_lo)
    (hcoeffGe : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcabsGe : f64ValRat coeff_hi * f64ValRat abs_s ≤ f64ValRat c_abs_hi)
    (hnetaGe : (n : Rat) * (2 * eta64) ≤ f64ValRat n_eta_hi)
    (herrGe : f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤ f64ValRat err_hi)
    (herrUb : f64ValRat err_hi ≤ 7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64)
    (hsAbsBd : (f64ValRat s).abs ≤ (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64)
    (hloGe : f64ValRat s - f64ValRat err_hi - 4 * u64 * (f64ValRat s - f64ValRat err_hi).abs -
      4 * eta64 ≤ f64ValRat lo)
    (hloLe : f64ValRat lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhiGe : f64ValRat s + f64ValRat err_hi ≤ f64ValRat hi)
    (hhiLe : f64ValRat hi ≤ f64ValRat s + f64ValRat err_hi +
      4 * u64 * (f64ValRat s + f64ValRat err_hi).abs + 4 * eta64) :
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    let δ := 32 * (n : Rat) * u64 * ((n : Rat) * A * B) + 32 * (n : Rat) * eta64
    dot aVec bVec - δ ≤ f64ValRat lo ∧ f64ValRat lo ≤ dot aVec bVec ∧
    dot aVec bVec ≤ f64ValRat hi ∧ f64ValRat hi ≤ dot aVec bVec + δ := by
  intro aVec bVec δ
  have hnMax : n < 2 ^ 51 := Nat.lt_of_le_of_lt hnM (by decide)
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hAB1 : A * B ≤ pow2Z 870 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.mul_nonneg hA0 hB0)
    rw [Rat.one_mul, ← Rat.mul_assoc] at hm; exact Rat.le_trans hm _hSbd
  have huLt1 : u64 < 1 := by
    have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by decide)
    rw [pow2Z_neg_one] at h1
    have h2 : (1 / 2 : Rat) < 1 := by
      have hsub := rat_i_sub_f 1 1 2 1 2 (by decide) (by decide) rfl
      have hpos : (0 : Rat) < 1 / 2 := rat_f_pos 1 2 (by decide) (by decide)
      exact (Rat.lt_iff_sub_pos _ _).mpr (hsub.symm ▸ hpos)
    exact rat_lt_of_le_of_lt h1 h2
  have hPnn := (foldl_range_sum_abs_le_c
    (fun idx => f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))) n).1
  have hProdInv := sum_mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) huLt1
    (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64))
    (fun k => f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64)))
    (fun k => if hk : k < n then
      let he := hEnt ⟨k, hk⟩
      (prod_bound_of_entry he.1 he.2.2.1 he.2.1 he.2.2.2 hAB1).2.2.1
    else by
      have haBit : as.getD k 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (hasL ▸ Nat.le_of_not_lt hk), Option.getD_none]
      have hbBit : bs.getD k 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (hbsL ▸ Nat.le_of_not_lt hk), Option.getD_none]
      rw [haBit, hbBit, show f64Mul 0#64 0#64 = 0#64 by decide, f64ValRat_zero]
      unfold MixedRnErr
      rw [Rat.mul_zero, Rat.sub_self, rat_abs_zero, Rat.mul_zero, Rat.zero_add]
      exact Rat.le_of_lt eta64_pos) n
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) u64_le_one (n - 1)
  have habsLin := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) haLo
  have hdotEq : dot aVec bVec = (List.range n).foldl (fun acc k =>
      acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have herrLower : f64ValRat coeff_hi * f64ValRat abs_s + (n : Rat) * (2 * eta64) ≤
      f64ValRat err_hi := Rat.le_trans (rat_add_le_add hcabsGe hnetaGe) herrGe
  have hEnc := iv_dot_rump_enclosure hn1 hnMax hPnn habsNN hsErr habsLin hProdInv
    hnuGe h2nuGe hdenLe hdenPos hcoeffGe herrLower hloLe hhiGe
  have hSpDiff : ((List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
      (List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0).abs ≤
      u64 * ((n : Rat) * A * B) + (n : Rat) * eta64 := by
    have aux : ∀ m : Nat, m ≤ n →
        ((List.range m).foldl (fun acc k =>
          acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
         (List.range m).foldl (fun acc k =>
          acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0).abs ≤
        (m : Rat) * (u64 * (A * B) + eta64) := by
      intro m hm
      induction m with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, rat_natCast_zero, Rat.sub_self,
          rat_abs_zero, Rat.zero_mul, Rat.le_refl]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have h1 := ih (Nat.le_of_succ_le hm)
        have he := hEnt ⟨m, hm⟩
        have hmix := (prod_bound_of_entry he.1 he.2.2.1 he.2.1 he.2.2.2 hAB1).2.2.1
        unfold MixedRnErr at hmix
        have hpa : (f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)).abs ≤ A * B := by
          rw [rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
        have hmu := Rat.mul_le_mul_of_nonneg_left hpa (Rat.le_of_lt u64_pos)
        have hdiffEq : ∀ a b c d : Rat, (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d => by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            Rat.add_assoc, Rat.add_left_comm b (-c), ← Rat.add_assoc]
        rw [hdiffEq]
        have htri := rat_abs_add_le
          ((List.range m).foldl (fun acc k =>
            acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
           (List.range m).foldl (fun acc k =>
            acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0)
          (f64ValRat (f64Mul (as.getD m 0#64) (bs.getD m 0#64)) -
           f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64))
        rw [Rat.natCast_add, rat_natCast_one, Rat.add_mul, Rat.one_mul]
        exact Rat.le_trans htri (rat_add_le_add h1 (Rat.le_trans hmix (rat_add_le_r eta64 hmu)))
    have h := aux n (Nat.le_refl _)
    rw [Rat.mul_add, rat_mul_left_comm (n : Rat) u64, ← Rat.mul_assoc (n : Rat)] at h
    exact h
  have hnuLe : (n : Rat) * u64 ≤ pow2Z (-33) := n_mul_u64_le_33 hnM
  have hnu8 : (n : Rat) * u64 ≤ 1 / 8 := Rat.le_trans hnuLe pow2Z_33_le_8
  have hSabNN : 0 ≤ (n : Rat) * u64 * ((n : Rat) * A * B) :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0)
  have hneNN : 0 ≤ (n : Rat) * eta64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  have hsDotDiff : (f64ValRat s - dot aVec bVec).abs ≤
      5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
    have hnm1 : ((n - 1 : Nat) : Rat) * u64 ≤ (n : Rat) * u64 :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.sub_le n 1))
        (Rat.le_of_lt u64_pos)
    have hnm18 : ((n - 1 : Nat) : Rat) * u64 ≤ 1 / 8 := Rat.le_trans hnm1 hnu8
    have hlt1 : ((n - 1 : Nat) : Rat) * u64 < 1 := by
      have h18lt : (1 / 8 : Rat) < 1 := by
        have hsub := rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl
        exact (Rat.lt_iff_sub_pos _ _).mpr (hsub ▸ rat_f_pos 7 8 (by decide) (by decide))
      exact rat_lt_of_le_of_lt hnm18 h18lt
    have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) (n - 1) hlt1
    have hgamLe : ratPow (1 + u64) (n - 1) - 1 ≤ 2 * (n : Rat) * u64 := by
      have hden : (1 : Rat) / 2 ≤ 1 - ((n - 1 : Nat) : Rat) * u64 := by
        have h := rat_sub_le_l (1 : Rat) hnm18
        rw [rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl] at h
        exact Rat.le_trans (rat_fle 1 2 7 8 (by decide) (by decide) (by decide)) h
      have hdenPos' : 0 < 1 - ((n - 1 : Nat) : Rat) * u64 :=
        rat_lt_of_lt_of_le (rat_f_pos 1 2 (by decide) (by decide)) hden
      have hdiv : ((n - 1 : Nat) : Rat) * u64 / (1 - ((n - 1 : Nat) : Rat) * u64) ≤
          2 * (n : Rat) * u64 := by
        rw [rat_div_le_iff hdenPos']
        have hnuNN : 0 ≤ 2 * (n : Rat) * u64 :=
          Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
        have hm := Rat.mul_le_mul_of_nonneg_left hden hnuNN
        have he : 2 * (n : Rat) * u64 * (1 / 2) = (n : Rat) * u64 := by
          rw [Rat.mul_comm (2 * (n : Rat) * u64), ← Rat.mul_assoc, ← Rat.mul_assoc,
            rat_f_mul_i_i 1 2 2 1 (by decide) rfl, Rat.one_mul]
        rw [he] at hm; exact Rat.le_trans hnm1 hm
      exact Rat.le_trans hgam hdiv
    have h2nuNN : 0 ≤ 2 * (n : Rat) * u64 :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
    have h1 := Rat.le_trans hsErr
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hgamLe hPnn)
        (Rat.mul_le_mul_of_nonneg_left hPbd h2nuNN))
    rw [Rat.mul_add, Rat.mul_add] at h1
    have h2nu1 : 2 * (n : Rat) * u64 ≤ 1 := by
      have h := Rat.mul_le_mul_of_nonneg_left hnu8 (by decide : (0 : Rat) ≤ 2)
      rw [← Rat.mul_assoc, rat_i_mul_f 2 1 8 1 4 (by decide) (by decide) rfl] at h
      exact Rat.le_trans h (rat_f_le_i 1 4 1 (by decide) (by decide))
    have htA : 2 * (n : Rat) * u64 * ((n : Rat) * ((1 + u64) * (A * B))) ≤
        4 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have he : 2 * (n : Rat) * u64 * ((n : Rat) * ((1 + u64) * (A * B))) =
          (1 + u64) * (2 * ((n : Rat) * u64 * ((n : Rat) * A * B))) := by
        rw [Rat.mul_assoc (n : Rat), rat_mul_left_comm (n : Rat) (1 + u64),
          ← Rat.mul_assoc (n : Rat) A B, rat_mul_left_comm (2 * (n : Rat) * u64) (1 + u64),
          Rat.mul_assoc 2, Rat.mul_assoc 2, Rat.mul_assoc (n : Rat) u64]
      rw [he]
      have h := Rat.mul_le_mul_of_nonneg_right one_add_u64_le_2
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hSabNN)
      have h22 : 2 * (2 * ((n : Rat) * u64 * ((n : Rat) * A * B))) =
          4 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
        rw [← Rat.mul_assoc 2 2, rat_nmul 2 2 4 rfl, ← Rat.mul_assoc 4, ← Rat.mul_assoc 4]
      exact h22 ▸ h
    have htB : 2 * (n : Rat) * u64 * ((n : Rat) * eta64) ≤ (n : Rat) * eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right h2nu1 hneNN; rwa [Rat.one_mul] at h
    have huN : u64 * ((n : Rat) * A * B) ≤ (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have h := Rat.mul_le_mul_of_nonneg_right hn1R
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hA0) hB0))
      rwa [Rat.one_mul, ← Rat.mul_assoc (n : Rat)] at h
    have htri := rat_abs_add_sub_le (f64ValRat s)
      ((List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0)
      ((List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0)
    have hcomb := rat_add_le_add (Rat.le_trans h1 (rat_add_le_add htA htB))
      (Rat.le_trans hSpDiff (rat_add_le_r _ huN))
    have hsumEq : (4 * (n : Rat) * u64 * ((n : Rat) * A * B) + (n : Rat) * eta64) +
        ((n : Rat) * u64 * ((n : Rat) * A * B) + (n : Rat) * eta64) =
        5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
      have h41 : 4 * (n : Rat) * u64 * ((n : Rat) * A * B) +
          (n : Rat) * u64 * ((n : Rat) * A * B) = 5 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
        rw [Rat.mul_assoc 4, Rat.mul_assoc 4,
          show 4 * ((n : Rat) * u64 * ((n : Rat) * A * B)) + (n : Rat) * u64 * ((n : Rat) * A * B) =
            (4 + 1) * ((n : Rat) * u64 * ((n : Rat) * A * B)) by rw [Rat.add_mul, Rat.one_mul],
          rat_nadd 4 1 5 rfl, ← Rat.mul_assoc 5, ← Rat.mul_assoc 5]
      have h11 : (n : Rat) * eta64 + (n : Rat) * eta64 = 2 * (n : Rat) * eta64 := by
        rw [← Rat.one_mul ((n : Rat) * eta64), ← Rat.add_mul, rat_nadd 1 1 2 rfl, ← Rat.mul_assoc]
      rw [Rat.add_assoc, Rat.add_left_comm ((n : Rat) * eta64), ← Rat.add_assoc, h41, h11]
    rw [hdotEq]; exact Rat.le_trans htri (hsumEq ▸ hcomb)
  have herrNN : 0 ≤ f64ValRat err_hi := by
    have hcNN : 0 ≤ f64ValRat coeff_hi :=
      Rat.le_trans
        (rat_div_nonneg
          (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuGe) hdenPos)
        hcoeffGe
    have h2 : 0 ≤ (n : Rat) * (2 * eta64) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
    exact Rat.le_trans (Rat.add_nonneg (Rat.mul_nonneg hcNN habsNN) h2) herrLower
  have h4uTerm : 4 * u64 * ((f64ValRat s).abs + f64ValRat err_hi) + 4 * eta64 ≤
      10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64 := by
    have h7nu : 7 * (n : Rat) * u64 ≤ 1 / 2 := by
      have h1 : 7 * ((n : Rat) * u64) ≤ pow2Z (-1) :=
        pow2Z_cmul_le (c := 7) (k := 3) (by decide) (by decide) hnuLe (by decide)
      rwa [← Rat.mul_assoc, pow2Z_neg_one] at h1
    have h7ab := Rat.mul_le_mul_of_nonneg_right h7nu
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hA0) hB0)
    have hseSum : (f64ValRat s).abs + f64ValRat err_hi ≤
        2 * ((n : Rat) * A * B) + 23 * (n : Rat) * eta64 := by
      have h1 := rat_add_le_add hsAbsBd (Rat.le_trans herrUb (rat_add_le_r _ h7ab))
      have he : ((3 / 2 : Rat) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
          ((1 / 2 : Rat) * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) =
          2 * ((n : Rat) * A * B) + 23 * (n : Rat) * eta64 := by
        rw [Rat.add_assoc, Rat.add_left_comm (2 * (n : Rat) * eta64), ← Rat.add_assoc,
          ← Rat.add_mul, rat_f_add_f_i 3 2 1 2 2 (by decide) (by decide) rfl,
          Rat.mul_assoc 2, Rat.mul_assoc 21, ← Rat.add_mul,
          rat_nadd 2 21 23 rfl, ← Rat.mul_assoc 23]
      exact he ▸ h1
    have h4uNN : 0 ≤ 4 * u64 := Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)
    have hm2 := Rat.mul_le_mul_of_nonneg_left hseSum h4uNN
    rw [Rat.mul_add (4 * u64) (2 * ((n : Rat) * A * B))] at hm2
    have ht1 : 4 * u64 * (2 * ((n : Rat) * A * B)) ≤
        10 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have h1 : 4 * u64 * (2 * ((n : Rat) * A * B)) = 8 * (u64 * ((n : Rat) * A * B)) := by
        rw [Rat.mul_assoc 4 u64, rat_mul_left_comm u64 2, ← Rat.mul_assoc 4 2, rat_nmul 4 2 8 rfl]
      rw [h1]
      have h2 := Rat.mul_le_mul_of_nonneg_right hn1R
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hA0) hB0))
      rw [Rat.one_mul, ← Rat.mul_assoc (n : Rat)] at h2
      have h3 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 8)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hA0) hB0))
        (by decide : (8 : Rat) ≤ 10) h2
      rwa [← Rat.mul_assoc 10, ← Rat.mul_assoc 10] at h3
    have hu92 : 92 * u64 ≤ 1 := by
      have h := pow2Z_cmul_le (c := 92) (k := 7) (by decide) (by decide)
        (Rat.le_refl : u64 ≤ pow2Z (-53)) (by decide : ((7 : Nat) : Int) + (-53) ≤ 0)
      rwa [pow2Z_zero] at h
    have ht2 : 4 * u64 * (23 * (n : Rat) * eta64) + 4 * eta64 ≤ 9 * (n : Rat) * eta64 := by
      have h1 : 4 * u64 * (23 * (n : Rat) * eta64) = (92 * u64) * ((n : Rat) * eta64) := by
        rw [Rat.mul_assoc 23, Rat.mul_assoc 4 u64, rat_mul_left_comm u64 23,
          ← Rat.mul_assoc 4 23, rat_nmul 4 23 92 rfl, ← Rat.mul_assoc 92 u64]
      rw [h1]
      have ha := Rat.mul_le_mul_of_nonneg_right hu92 hneNN; rw [Rat.one_mul] at ha
      have hb : 4 * eta64 ≤ 8 * ((n : Rat) * eta64) := by
        have h := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
        rw [Rat.one_mul] at h
        exact rat_mul_le_mul (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt eta64_pos)
          (by decide : (4 : Rat) ≤ 8) h
      have hs := rat_add_le_add ha hb
      have hr : (n : Rat) * eta64 + 8 * ((n : Rat) * eta64) = 9 * (n : Rat) * eta64 := by
        rw [Rat.add_comm, show 8 * ((n : Rat) * eta64) + (n : Rat) * eta64 =
          (8 + 1) * ((n : Rat) * eta64) by rw [Rat.add_mul, Rat.one_mul],
          rat_nadd 8 1 9 rfl, ← Rat.mul_assoc]
      rwa [hr] at hs
    have hcomb := rat_add_le_r (4 * eta64) hm2
    rw [Rat.add_assoc] at hcomb
    exact Rat.le_trans hcomb (rat_add_le_add ht1 ht2)
  have hloTri : (f64ValRat s - f64ValRat err_hi).abs ≤ (f64ValRat s).abs + f64ValRat err_hi := by
    have htri := rat_abs_add_le (f64ValRat s) (-f64ValRat err_hi)
    rwa [rat_abs_neg, rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN,
      ← Rat.sub_eq_add_neg] at htri
  have hhiTri : (f64ValRat s + f64ValRat err_hi).abs ≤ (f64ValRat s).abs + f64ValRat err_hi := by
    have htri := rat_abs_add_le (f64ValRat s) (f64ValRat err_hi)
    rwa [rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN] at htri
  have h4uNN : 0 ≤ 4 * u64 := Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)
  have hsumDelta : (5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
      (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) +
      (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64) ≤ δ := by
    dsimp only [δ]
    have hL : (5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
        (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) +
        (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64) =
        22 * ((n : Rat) * u64 * ((n : Rat) * A * B)) + 32 * (n : Rat) * eta64 := by
      have ha : 5 * (n : Rat) * u64 * ((n : Rat) * A * B) +
          7 * (n : Rat) * u64 * ((n : Rat) * A * B) +
          10 * (n : Rat) * u64 * ((n : Rat) * A * B) =
          22 * ((n : Rat) * u64 * ((n : Rat) * A * B)) := by
        rw [Rat.mul_assoc 5, Rat.mul_assoc 5, Rat.mul_assoc 7, Rat.mul_assoc 7,
          Rat.mul_assoc 10, Rat.mul_assoc 10, ← Rat.add_mul, rat_nadd 5 7 12 rfl,
          ← Rat.add_mul, rat_nadd 12 10 22 rfl]
      have hb : 2 * (n : Rat) * eta64 + 21 * (n : Rat) * eta64 + 9 * (n : Rat) * eta64 =
          32 * (n : Rat) * eta64 := by
        rw [Rat.mul_assoc 2, Rat.mul_assoc 21, Rat.mul_assoc 9, ← Rat.add_mul,
          rat_nadd 2 21 23 rfl, ← Rat.add_mul, rat_nadd 23 9 32 rfl, ← Rat.mul_assoc]
      rw [← ha, ← hb]
      have p2 : ∀ x y z w : Rat, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
        rw [Rat.add_assoc, Rat.add_left_comm y z w, ← Rat.add_assoc]
      have p3 : ∀ a1 b1 a2 b2 a3 b3 : Rat,
          (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) :=
        fun a1 b1 a2 b2 a3 b3 => by rw [p2 a1 b1 a2 b2, p2 (a1 + a2) (b1 + b2) a3 b3]
      exact p3 _ _ _ _ _ _
    rw [hL]
    have h22 : 22 * ((n : Rat) * u64 * ((n : Rat) * A * B)) ≤
        32 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (22 : Rat) ≤ 32) hSabNN
      rwa [← Rat.mul_assoc 32, ← Rat.mul_assoc 32] at h
    exact rat_add_le_r _ h22
  have hsLo := rat_le_of_neg_le_sub (rat_abs_le_iff.mp hsDotDiff).1
  have hsHi := rat_le_add_of_sub_le (rat_abs_le_iff.mp hsDotDiff).2
  have h4lo := Rat.le_trans (rat_add_le_r (4 * eta64) (Rat.mul_le_mul_of_nonneg_left hloTri h4uNN))
    h4uTerm
  have h4hi := Rat.le_trans (rat_add_le_r (4 * eta64) (Rat.mul_le_mul_of_nonneg_left hhiTri h4uNN))
    h4uTerm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := rat_sub_le_sub hsLo herrUb
    have h2 := rat_sub_le_sub h1 h4lo
    have hre : dot aVec bVec - (5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) -
        (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) -
        (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64) =
        dot aVec bVec - ((5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
          (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) +
          (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64)) := by
      have aux : ∀ a b c d : Rat, a - b - c - d = a - (b + c + d) := fun a b c d => by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_add, Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
      exact aux _ _ _ _
    have hlo' : f64ValRat s - f64ValRat err_hi -
        (4 * u64 * (f64ValRat s - f64ValRat err_hi).abs + 4 * eta64) ≤ f64ValRat lo := by
      rwa [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg]
    exact Rat.le_trans (rat_sub_le_l (dot aVec bVec) hsumDelta) (Rat.le_trans (hre ▸ h2) hlo')
  · rw [hdotEq]; exact hEnc.1
  · rw [hdotEq]; exact hEnc.2
  · have h1 := rat_add_le_add hsHi herrUb
    have h2 := rat_add_le_add h1 h4hi
    have hhi' : f64ValRat hi ≤ f64ValRat s + f64ValRat err_hi +
        (4 * u64 * (f64ValRat s + f64ValRat err_hi).abs + 4 * eta64) := by
      rwa [← Rat.add_assoc]
    have hre : dot aVec bVec + (5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
        (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) +
        (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64) =
        dot aVec bVec + ((5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
          (7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64) +
          (10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64)) := by
      have aux : ∀ a b c d : Rat, a + b + c + d = a + (b + c + d) := fun a b c d => by
        rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
      exact aux _ _ _ _
    exact Rat.le_trans hhi' (Rat.le_trans h2 (hre ▸ rat_add_le_l (dot aVec bVec) hsumDelta))


end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
