/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Iv64ScalarComp`: Scalar & Norm-Err Completeness for `iv64.h` (`<= std3`)

Verifies completeness contracts (`*CompSpec`) for the 9 scalar outward-rounding functions
(`f64_{add,sub,mul,div}_{lo,hi}`, `f64_sqrt_hi`) and the 2 norm-enclosure helpers
(`iv_norm_dot_err_hi`, `iv_norm_enclose_pair`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat`, `pow2Z`, & Direct WP Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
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
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
private theorem r_u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_zero_div (a : Rat) : 0 / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (r_nat_pos hb)
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos hb),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq_n (a * c) b d h
private theorem r_qmul_n_le (a b c d : Nat) (h : (Nat.ble 1 b && Nat.ble (a * c) (d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle_n (a * c) b d h
private theorem r_nmul_q_le_q (c a b e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && Nat.ble (c * a * f) (e * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) ≤ OfNat.ofNat e / OfNat.ofNat f := by
  change (c : Rat) * ((a : Rat) / (b : Rat)) ≤ (e : Rat) / (f : Rat)
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, ← Rat.natCast_mul]
  exact r_qle (c * a) b e f h
private theorem r_nmul_q_le_n (c a b d : Nat)
    (h : (Nat.ble 1 b && Nat.ble (c * a) (d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) ≤ OfNat.ofNat d := by
  change (c : Rat) * ((a : Rat) / (b : Rat)) ≤ (d : Rat)
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, ← Rat.natCast_mul]
  exact r_qle_n (c * a) b d h
private theorem r_qmul_q_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * c == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat)
  have hbd : (b : Rat) * (d : Rat) ≠ 0 := fun hz => by
    have h2 := congrArg (· * (d : Rat)⁻¹) hz
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one, Rat.zero_mul] at h2
    exact r_nat_ne hb h2
  have hinv : (b : Rat)⁻¹ * (d : Rat)⁻¹ = ((b : Rat) * (d : Rat))⁻¹ := by
    have hm : ((b : Rat) * (d : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = 1 := by
      rw [show (b : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
          ((b : Rat) * (b : Rat)⁻¹) * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one]
    have h2 := congrArg (((b : Rat) * (d : Rat))⁻¹ * ·) hm
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbd, Rat.one_mul, Rat.mul_one] at h2
  rw [Rat.div_def, Rat.div_def,
    show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) =
      ((a : Rat) * (c : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) by ac_rfl,
    hinv, ← Rat.div_def, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq_n (a * c) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), heq⟩)
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]

private theorem ld_cell64_f64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem st_cell64_f64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v0 ⋆ R) m) :
    storeOk m f64 a ∧ (cell64 a v ⋆ R) (storeMem m f64 a v) :=
  store_cell (t := f64) v (by decide) h

private theorem pow2Z_mul_pow2_nat (k : Nat) (e target : Int)
    (h : ((k : Int) + e == target) = true) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z target := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add, beq_iff_eq.mp h]

private theorem pow2Z_4eta_le (e : Int) (h : ((-1073 : Int) ≤ e)) : 4 * eta64 ≤ pow2Z e := by
  have h1 : (4 : Rat) * eta64 = pow2Z (-1073) := by
    unfold eta64; exact pow2Z_mul_pow2_nat 2 (-1075) (-1073) rfl
  rw [h1]; exact pow2Z_le_of_le h

private theorem pow2Z_8eta_le (e : Int) (h : ((-1072 : Int) ≤ e)) : 8 * eta64 ≤ pow2Z e := by
  have h1 : (8 : Rat) * eta64 = pow2Z (-1072) := by
    unfold eta64; exact pow2Z_mul_pow2_nat 3 (-1075) (-1072) rfl
  rw [h1]; exact pow2Z_le_of_le h

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem expMask_ne_true {a : BitVec 64} (ha : f64IsFinite a = true) :
    decide ((a &&& 9218868437227405312#64) ≠ 9218868437227405312#64) = true :=
  decide_eq_true ((f64IsFinite_iff_expMask a).mp ha)

private theorem expMask_bne_true {a : BitVec 64} (ha : f64IsFinite a = true) :
    ((a &&& 9218868437227405312#64) != 9218868437227405312#64) = true := by
  simp only [bne, beq_false_of_ne ((f64IsFinite_iff_expMask a).mp ha), Bool.not_false]

private theorem f64IsFinite_of_expMask_bne_true {a : BitVec 64}
    (h : ((a &&& 9218868437227405312#64) != 9218868437227405312#64) = true) :
    f64IsFinite a = true := by
  refine (f64IsFinite_iff_expMask a).mpr fun heq => ?_
  simp only [bne, beq_iff_eq.mpr heq, Bool.not_true] at h; cases h

private theorem lo_self_of_eq {x y : Rat} (h : x = y) :
    x - 4 * u64 * x.abs - 4 * eta64 ≤ y ∧ y ≤ x := by
  subst h
  refine ⟨?_, Rat.le_refl⟩
  rw [r_sub_sub]
  exact r_sub_le_self (r_an (r_mn (r_mn (by decide) r_u64_nn) (rat_abs_nonneg x))
    (r_mn (by decide) r_eta_nn))

private theorem hi_self_of_eq {x y : Rat} (h : x = y) :
    x ≤ y ∧ y ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  subst h
  refine ⟨Rat.le_refl, ?_⟩
  rw [Rat.add_assoc]
  exact r_le_add_r (r_an (r_mn (r_mn (by decide) r_u64_nn) (rat_abs_nonneg x))
    (r_mn (by decide) r_eta_nn))

/-! ## 1. Shared Arithmetic Helpers -/

public theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hac hb
  have h2 := Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_trans ha hac)
  exact Rat.le_trans h1 h2

public theorem pow2Z_le_lt_maxFinP_1000 {x : Rat} {e : Int}
    (hx : x ≤ pow2Z e) (he : e ≤ 1000) : x < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have h52 : pow2Z ((52 : Nat) : Int) < ((2 ^ 53 - 1 : Nat) : Rat) := by
    rw [pow2Z_ofNat_eq 52]; exact Rat.natCast_lt_natCast.mpr (by decide)
  have hsub : 0 < ((2 ^ 53 - 1 : Nat) : Rat) - pow2Z ((52 : Nat) : Int) := by
    have h1 := Rat.add_lt_add_right (c := -pow2Z ((52 : Nat) : Int)).mpr h52
    rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  have hm := rat_mul_pos hsub (pow2Z_pos 971)
  have h1023 : pow2Z ((52 : Nat) : Int) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
  have hlt : pow2Z 1023 < ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971 := by
    rw [r_sub_mul, h1023] at hm
    have h1 := Rat.add_lt_add_right (c := pow2Z 1023).mpr hm
    rwa [Rat.zero_add, r_sub_add_cancel] at h1
  have hle := pow2Z_le_of_le (Int.le_trans he (by decide : (1000 : Int) ≤ 1023))
  exact r_le_lt (r_tr hx hle) hlt

public theorem not_iv_is_finite_false {a : BitVec 64} (ha : f64IsFinite a = true)
    (hbad : (a &&& 9218868437227405312#64) = 9218868437227405312#64) : False :=
  (f64IsFinite_iff_expMask a).mp ha hbad

public theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

public theorem zero_err_nonneg (x : Rat) : 0 ≤ 4 * u64 * x.abs + 4 * eta64 :=
  r_an (r_mn (r_mn (by decide) r_u64_nn) (rat_abs_nonneg x)) (r_mn (by decide) r_eta_nn)

/-! ## 2. Scalar Outward-Rounding Completeness WP Proofs (`9` Functions) -/

public theorem f64_add_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64AddLoCompSpec xs m Q X → Func.wp Γ f64_add_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_add_lo_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a + f64ValRat b = f64ValRat a by
      rw [hb0, Rat.add_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a + f64ValRat b = f64ValRat b by
        rw [ha0, Rat.zero_add])
      exact hQ b hb hlo hhi
    · fsteps_straight; rename_i hsRel
      refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
      have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hsRel hnan
      have hsFin : f64IsFinite (f64Add a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hseq]
      have ⟨h1, h2, h3⟩ := ivNextDn_of_nearest_bound (fadd_isNearestF64 ha hb hsFin)
        (fadd_mixedRnErr ha hb hsFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_add_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiCompSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_add_hi_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a + f64ValRat b = f64ValRat a by
      rw [hb0, Rat.add_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a + f64ValRat b = f64ValRat b by
        rw [ha0, Rat.zero_add])
      exact hQ b hb hlo hhi
    · fsteps_straight; rename_i hsRel
      refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
      have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hsRel hnan
      have hsFin : f64IsFinite (f64Add a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hseq]
      have ⟨h1, h2, h3⟩ := ivNextUp_of_nearest_bound (fadd_isNearestF64 ha hb hsFin)
        (fadd_mixedRnErr ha hb hsFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_sub_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoCompSpec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_sub_lo_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a - f64ValRat b = f64ValRat a by
      rw [hb0, r_sub_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := lo_self_of_eq
        (show f64ValRat a - f64ValRat b = f64ValRat (b ^^^ 9223372036854775808#64) by
          rw [f64ValRat_neg, ha0, r_zero_sub])
      exact hQ _ (by rw [f64IsFinite_fneg]; exact hb) hlo hhi
    · fsteps_straight; rename_i hsRel
      refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
      have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hsRel hnan
      have hsFin : f64IsFinite (f64Sub a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hseq]
      have ⟨h1, h2, h3⟩ := ivNextDn_of_nearest_bound (fsub_isNearestF64 ha hb hsFin)
        (fsub_mixedRnErr ha hb hsFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_sub_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SubHiCompSpec xs m Q X → Func.wp Γ f64_sub_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_sub_hi_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a - f64ValRat b = f64ValRat a by
      rw [hb0, r_sub_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := hi_self_of_eq
        (show f64ValRat a - f64ValRat b = f64ValRat (b ^^^ 9223372036854775808#64) by
          rw [f64ValRat_neg, ha0, r_zero_sub])
      exact hQ _ (by rw [f64IsFinite_fneg]; exact hb) hlo hhi
    · fsteps_straight; rename_i hsRel
      refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
      have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hsRel hnan
      have hsFin : f64IsFinite (f64Sub a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hseq]
      have ⟨h1, h2, h3⟩ := ivNextUp_of_nearest_bound (fsub_isNearestF64 ha hb hsFin)
        (fsub_mixedRnErr ha hb hsFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_mul_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoCompSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_mul_lo_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
    have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a * f64ValRat b = f64ValRat 0#64 by
      rw [ha0, Rat.zero_mul, f64ValRat_zero])
    exact hQ 0#64 f64IsFinite_zero hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
      have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a * f64ValRat b = f64ValRat 0#64 by
        rw [hb0, Rat.mul_zero, f64ValRat_zero])
      exact hQ 0#64 f64IsFinite_zero hlo hhi
    · fsteps_straight; rename_i hpRel
      refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
      have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hpRel hnan
      have hpFin : f64IsFinite (f64Mul a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hpeq]
      have ⟨h1, h2, h3⟩ := ivNextDn_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
        (fmul_mixedRnErr ha hb hpFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_mul_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiCompSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_mul_hi_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
    have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a * f64ValRat b = f64ValRat 0#64 by
      rw [ha0, Rat.zero_mul, f64ValRat_zero])
    exact hQ 0#64 f64IsFinite_zero hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
      have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a * f64ValRat b = f64ValRat 0#64 by
        rw [hb0, Rat.mul_zero, f64ValRat_zero])
      exact hQ 0#64 f64IsFinite_zero hlo hhi
    · fsteps_straight; rename_i hpRel
      refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
      obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
      have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hpRel hnan
      have hpFin : f64IsFinite (f64Mul a b) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
      rw [hpeq]
      have ⟨h1, h2, h3⟩ := ivNextUp_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
        (fmul_mixedRnErr ha hb hpFin) habs
      exact hQ _ h1 h2 h3

public theorem f64_div_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64DivLoCompSpec xs m Q X → Func.wp Γ f64_div_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, hbNe0, habs, hQ⟩
  unfold Func.wp f64_div_lo_body
  have hbEq0F : fcmpLeaf .eq .d b 0#64 = false :=
    Bool.eq_false_iff.mpr fun h => hbNe0 ((fcmpLeaf_eq_zero_iff hb).mp h)
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_f hbEq0F ?_; fsteps_straight
  refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
    have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a / f64ValRat b = f64ValRat 0#64 by
      rw [ha0, r_zero_div, f64ValRat_zero])
    exact hQ 0#64 f64IsFinite_zero hlo hhi
  · fsteps_straight; rename_i hqRel
    refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
    obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hbNe0
    have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hqRel hnan
    have hqFin : f64IsFinite (f64Div a b) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
    rw [hqeq]
    have ⟨h1, h2, h3⟩ := ivNextDn_of_nearest_bound (fdiv_isNearestF64 ha hb hbNe0 hqFin)
      (fdiv_mixedRnErr ha hb hbNe0 hqFin) habs
    exact hQ _ h1 h2 h3

public theorem f64_div_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiCompSpec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, hbNe0, habs, hQ⟩
  unfold Func.wp f64_div_hi_body
  have hbEq0F : fcmpLeaf .eq .d b 0#64 = false :=
    Bool.eq_false_iff.mpr fun h => hbNe0 ((fcmpLeaf_eq_zero_iff hb).mp h)
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_f hbEq0F ?_; fsteps_straight
  refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
    have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a / f64ValRat b = f64ValRat 0#64 by
      rw [ha0, r_zero_div, f64ValRat_zero])
    exact hQ 0#64 f64IsFinite_zero hlo hhi
  · fsteps_straight; rename_i hqRel
    refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
    obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hbNe0
    have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hqRel hnan
    have hqFin : f64IsFinite (f64Div a b) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
    rw [hqeq]
    have ⟨h1, h2, h3⟩ := ivNextUp_of_nearest_bound (fdiv_isNearestF64 ha hb hbNe0 hqFin)
      (fdiv_mixedRnErr ha hb hbNe0 hqFin) habs
    exact hQ _ h1 h2 h3

public theorem f64_sqrt_hi_comp_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiCompSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  unfold Func.wp f64_sqrt_hi_body
  have hxLt0F : fcmpLeaf .lt .d x 0#64 = false :=
    Bool.eq_false_iff.mpr fun h => Rat.not_le.mpr ((fcmpLeaf_lt_zero_iff hx).mp h) hxNN
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true hx) ?_; fsteps_straight
  refine wp_jnz_f hxLt0F ?_; fsteps_straight
  refine wp_jnz_split (fun hx0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hx0B
    refine hQ 0#64 f64IsFinite_zero (by rw [f64ValRat_zero]; exact Rat.le_refl)
      (by rw [f64ValRat_zero, hx0]; unfold ratSq; rw [Rat.zero_mul]; exact Rat.le_refl)
      fun B hB _ => ?_
    rw [f64ValRat_zero]
    exact r_an (r_mn (r_an (by decide) (r_mn (by decide) r_u64_nn)) hB) (r_mn (by decide) r_eta_nn)
  · fsteps_straight; rename_i hsRel
    refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
    obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
    have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hsRel hnan
    rw [hreq]
    have ⟨h1, h2, h3, h4⟩ := ivNextUp_sqrt_bound hx hxNN hxBd hsFin
    exact hQ _ h1 h2 h3 h4

/-! ## 3. Cauchy–Schwarz Norm Enclosure Completeness (`iv_norm_dot_err_hi`,
  `iv_norm_enclose_pair`) -/

private theorem u64_le_1_256 : u64 ≤ (1 : Rat) / 256 := by
  have h1 : (1 : Rat) / 256 = pow2Z (-8) := by
    rw [show (-8 : Int) = -((8 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 8,
      show ((2 ^ 8 : Nat) : Rat) = (256 : Rat) from rfl]
  unfold u64; rw [h1]; exact pow2Z_le_of_le (by decide)

private theorem rat_c_u64_le (c : Rat) (hc : 0 ≤ c) (b : Rat) (h : c * ((1 : Rat) / 256) ≤ b) :
    c * u64 ≤ b :=
  r_tr (r_ml u64_le_1_256 hc) h

private theorem one_add_4u_le_3_2 : 1 + 4 * u64 ≤ (3 : Rat) / 2 := by
  have h1 := r_al (c := 1)
    (rat_c_u64_le 4 (by decide) ((1 : Rat) / 2) (r_nmul_q_le_q 4 1 256 1 2 rfl))
  rwa [r_nadd_q 1 1 2 3 rfl] at h1

private theorem one_add_8u_le_3_2 : 1 + 8 * u64 ≤ (3 : Rat) / 2 := by
  have h1 := r_al (c := 1)
    (rat_c_u64_le 8 (by decide) ((1 : Rat) / 2) (r_nmul_q_le_q 8 1 256 1 2 rfl))
  rwa [r_nadd_q 1 1 2 3 rfl] at h1

private theorem one_add_4u_le_2 : 1 + 4 * u64 ≤ 2 :=
  r_tr one_add_4u_le_3_2 (r_qle_n 3 2 2 rfl)

private theorem one_add_8u_le_2 : 1 + 8 * u64 ≤ 2 :=
  r_tr one_add_8u_le_3_2 (r_qle_n 3 2 2 rfl)

private theorem one_add_4u_nn : 0 ≤ 1 + 4 * u64 :=
  r_an (by decide) (r_mn (by decide) r_u64_nn)

private theorem one_add_8u_nn : 0 ≤ 1 + 8 * u64 :=
  r_an (by decide) (r_mn (by decide) r_u64_nn)

private theorem one_add_4u_sq_le_16u : (1 + 4 * u64) * (1 + 4 * u64) ≤ 1 + 16 * u64 := by
  have hu2 : 16 * u64 * u64 ≤ 8 * u64 :=
    r_mr (rat_c_u64_le 16 (by decide) 8 (r_nmul_q_le_n 16 1 256 8 rfl)) r_u64_nn
  have hexp : (1 + 4 * u64) * (1 + 4 * u64) = 1 + 8 * u64 + 16 * u64 * u64 := by
    rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one,
      show 4 * u64 * (4 * u64) = (4 * 4) * u64 * u64 by ac_rfl,
      r_nmul 4 4 16 rfl, ← Rat.add_assoc, Rat.add_assoc 1 (4 * u64) (4 * u64),
      ← Rat.add_mul, r_nadd 4 4 8 rfl]
  rw [hexp, show 1 + 16 * u64 = 1 + 8 * u64 + 8 * u64 by
    rw [Rat.add_assoc, ← Rat.add_mul, r_nadd 8 8 16 rfl]]
  exact r_al hu2

private theorem one_add_4u_sq_le_4_3 : (1 + 4 * u64) * (1 + 4 * u64) ≤ (4 : Rat) / 3 := by
  have h1 := r_al (c := 1)
    (rat_c_u64_le 16 (by decide) ((1 : Rat) / 3) (r_nmul_q_le_q 16 1 256 1 3 rfl))
  rw [r_nadd_q 1 1 3 4 rfl] at h1
  exact r_tr one_add_4u_sq_le_16u h1

private theorem one_add_8u_sq_le_3_2 : (1 + 8 * u64) * (1 + 8 * u64) ≤ (3 : Rat) / 2 := by
  have hu2 : 64 * u64 * u64 ≤ 4 * u64 :=
    r_mr (rat_c_u64_le 64 (by decide) 4 (r_nmul_q_le_n 64 1 256 4 rfl)) r_u64_nn
  have hexp : (1 + 8 * u64) * (1 + 8 * u64) = 1 + 16 * u64 + 64 * u64 * u64 := by
    rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one,
      show 8 * u64 * (8 * u64) = (8 * 8) * u64 * u64 by ac_rfl,
      r_nmul 8 8 64 rfl, ← Rat.add_assoc, Rat.add_assoc 1 (8 * u64) (8 * u64),
      ← Rat.add_mul, r_nadd 8 8 16 rfl]
  have h1 : 1 + 16 * u64 + 64 * u64 * u64 ≤ 1 + 20 * u64 := by
    rw [show 1 + 20 * u64 = 1 + 16 * u64 + 4 * u64 by
      rw [Rat.add_assoc, ← Rat.add_mul, r_nadd 16 4 20 rfl]]
    exact r_al hu2
  have h2 := r_al (c := 1)
    (rat_c_u64_le 20 (by decide) ((1 : Rat) / 2) (r_nmul_q_le_q 20 1 256 1 2 rfl))
  rw [r_nadd_q 1 1 2 3 rfl] at h2
  rw [hexp]; exact r_tr h1 h2

private theorem norm_dot_err_hi_ub {a2 inv1mcHi ctHi etaN sum1 a2Hi caHi ctCa errHi : BitVec 64}
    {Ca : Rat}
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (hinvLe2 : f64ValRat inv1mcHi ≤ 2)
    (hctNN : 0 ≤ f64ValRat ctHi) (hetaNN : 0 ≤ f64ValRat etaN)
    (hCaNN : 0 ≤ Ca) (hCaSq : f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq Ca)
    (hsum1Le : f64ValRat sum1 ≤ (1 + 4 * u64) * (f64ValRat a2 + f64ValRat etaN) + 4 * eta64)
    (ha2HiLe : f64ValRat a2Hi ≤ (1 + 4 * u64) * (f64ValRat inv1mcHi * f64ValRat sum1) + 4 * eta64)
    (hcaHiBd : ∀ B : Rat, 0 ≤ B → f64ValRat a2Hi ≤ ratSq B →
      f64ValRat caHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hctCaLe : f64ValRat ctCa ≤ (1 + 4 * u64) * (f64ValRat ctHi * f64ValRat caHi) + 4 * eta64)
    (herrHiLe : f64ValRat errHi ≤ (1 + 4 * u64) * (f64ValRat ctCa + f64ValRat etaN) + 4 * eta64) :
    f64ValRat errHi ≤ 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
      16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64 := by
  have hp537NN : 0 ≤ pow2Z (-537) := Rat.le_of_lt (pow2Z_pos (-537))
  have hinvSum : f64ValRat inv1mcHi * f64ValRat sum1 ≤ (1 + 4 * u64) * ratSq Ca + 8 * eta64 := by
    have hm1 := r_ml hsum1Le hinvNN
    rw [Rat.mul_add,
      show f64ValRat inv1mcHi * ((1 + 4 * u64) * (f64ValRat a2 + f64ValRat etaN)) =
        (1 + 4 * u64) * (f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN)) by ac_rfl] at hm1
    have hm2 := r_ml hCaSq one_add_4u_nn
    have hm3 := r_mr hinvLe2 (r_mn (by decide : (0 : Rat) ≤ 4) r_eta_nn)
    rw [show (2 : Rat) * (4 * eta64) = 8 * eta64 by
      rw [← Rat.mul_assoc, r_nmul 2 4 8 rfl]] at hm3
    exact r_tr hm1 (r_add_le hm2 hm3)
  have ha2Ca : f64ValRat a2Hi ≤ ratSq ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) := by
    have hm1 := r_ml hinvSum one_add_4u_nn
    rw [Rat.mul_add (1 + 4 * u64) ((1 + 4 * u64) * ratSq Ca),
      ← Rat.mul_assoc (1 + 4 * u64) (1 + 4 * u64)] at hm1
    have hm2 := r_mr one_add_4u_sq_le_16u (ratSq_nonneg Ca)
    have he1 : (1 + 4 * u64) * (8 * eta64) + 4 * eta64 ≤ 16 * eta64 := by
      have hm := r_mr one_add_4u_le_3_2 (r_mn (by decide : (0 : Rat) ≤ 8) r_eta_nn)
      rw [show (3 : Rat) / 2 * (8 * eta64) = 12 * eta64 by
        rw [← Rat.mul_assoc, r_qmul_n 3 2 8 12 rfl]] at hm
      have h1 := r_ar (c := 4 * eta64) hm
      rwa [← Rat.add_mul, r_nadd 12 4 16 rfl] at h1
    have h537 : 16 * eta64 ≤ ratSq (4 * pow2Z (-537)) := by
      unfold ratSq eta64
      have hpow : pow2Z (-537) * pow2Z (-537) = pow2Z (-1074) := by rw [← pow2Z_add]; rfl
      have h1074 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
      rw [show 4 * pow2Z (-537) * (4 * pow2Z (-537)) =
        (4 * 4) * (pow2Z (-537) * pow2Z (-537)) by ac_rfl,
        r_nmul 4 4 16 rfl, hpow, h1074, ← Rat.mul_assoc, r_nmul 16 2 32 rfl]
      exact r_mr (r_nle 16 32 rfl) (Rat.le_of_lt (pow2Z_pos (-1075)))
    have hsqExp : (1 + 16 * u64) * ratSq Ca + ratSq (4 * pow2Z (-537)) ≤
        ratSq ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) := by
      unfold ratSq
      have hcross : 0 ≤ 2 * ((1 + 8 * u64) * Ca) * (4 * pow2Z (-537)) :=
        r_mn (r_mn (by decide) (r_mn one_add_8u_nn hCaNN)) (r_mn (by decide) hp537NN)
      have hsqU : 0 ≤ 64 * u64 * u64 * (Ca * Ca) :=
        r_mn (r_mn (r_mn (by decide) r_u64_nn) r_u64_nn) (r_mn hCaNN hCaNN)
      have hexp : ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) *
            ((1 + 8 * u64) * Ca + 4 * pow2Z (-537)) =
          ((1 + 16 * u64) * (Ca * Ca) + 4 * pow2Z (-537) * (4 * pow2Z (-537))) +
            (64 * u64 * u64 * (Ca * Ca) + 2 * ((1 + 8 * u64) * Ca) * (4 * pow2Z (-537))) := by
        have h1 : ((1 + 8 * u64) * Ca) * ((1 + 8 * u64) * Ca) =
            (1 + 16 * u64) * (Ca * Ca) + 64 * u64 * u64 * (Ca * Ca) := by
          rw [show (1 + 8 * u64) * Ca * ((1 + 8 * u64) * Ca) =
              ((1 + 8 * u64) * (1 + 8 * u64)) * (Ca * Ca) by ac_rfl,
            show (1 + 8 * u64) * (1 + 8 * u64) = (1 + 16 * u64) + 64 * u64 * u64 by
              rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one,
                show 8 * u64 * (8 * u64) = (8 * 8) * u64 * u64 by ac_rfl,
                r_nmul 8 8 64 rfl, ← Rat.add_assoc, Rat.add_assoc 1 (8 * u64) (8 * u64),
                ← Rat.add_mul, r_nadd 8 8 16 rfl],
            Rat.add_mul]
        have h2 : (1 + 8 * u64) * Ca * (4 * pow2Z (-537)) +
              4 * pow2Z (-537) * ((1 + 8 * u64) * Ca) =
            2 * ((1 + 8 * u64) * Ca) * (4 * pow2Z (-537)) := by
          have htwo : ∀ x : Rat, x + x = 2 * x := fun x => by
            rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
          rw [Rat.mul_comm (4 * pow2Z (-537)), htwo]; ac_rfl
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, h1,
          show (1 + 16 * u64) * (Ca * Ca) + 64 * u64 * u64 * (Ca * Ca) +
              (1 + 8 * u64) * Ca * (4 * pow2Z (-537)) +
              (4 * pow2Z (-537) * ((1 + 8 * u64) * Ca) +
                4 * pow2Z (-537) * (4 * pow2Z (-537))) =
            ((1 + 16 * u64) * (Ca * Ca) + 4 * pow2Z (-537) * (4 * pow2Z (-537))) +
              (64 * u64 * u64 * (Ca * Ca) +
                ((1 + 8 * u64) * Ca * (4 * pow2Z (-537)) +
                  4 * pow2Z (-537) * ((1 + 8 * u64) * Ca))) by ac_rfl, h2]
      rw [hexp]; exact r_le_add_r (r_an hsqU hcross)
    have hstep := r_tr ha2HiLe (r_ar (c := 4 * eta64) hm1)
    rw [Rat.add_assoc] at hstep
    exact r_tr hstep (r_tr (r_add_le hm2 (r_tr he1 h537)) hsqExp)
  have hcaLe := hcaHiBd ((1 + 8 * u64) * Ca + 4 * pow2Z (-537))
    (r_an (r_mn one_add_8u_nn hCaNN) (r_mn (by decide) hp537NN)) ha2Ca
  have hcaSimp : f64ValRat caHi ≤ (3 / 2) * Ca + 8 * pow2Z (-537) := by
    rw [Rat.mul_add] at hcaLe
    have h1 : (1 + 8 * u64) * ((1 + 8 * u64) * Ca) ≤ (3 / 2) * Ca := by
      rw [← Rat.mul_assoc]; exact r_mr one_add_8u_sq_le_3_2 hCaNN
    have h2 : (1 + 8 * u64) * (4 * pow2Z (-537)) ≤ 6 * pow2Z (-537) := by
      have hm := r_mr one_add_8u_le_3_2 (r_mn (by decide : (0 : Rat) ≤ 4) hp537NN)
      rwa [show (3 : Rat) / 2 * (4 * pow2Z (-537)) = 6 * pow2Z (-537) by
        rw [← Rat.mul_assoc, r_qmul_n 3 2 4 6 rfl]] at hm
    have h3 : 8 * eta64 ≤ 2 * pow2Z (-537) := by
      have hle := pow2Z_8eta_le (-537) (by decide)
      exact r_tr hle (by
        have h := r_mr (r_nle 1 2 rfl) hp537NN; rwa [Rat.one_mul] at h)
    have hsum := r_add_le (r_add_le h1 h2) h3
    rw [Rat.add_assoc ((3 : Rat) / 2 * Ca), ← Rat.add_mul, r_nadd 6 2 8 rfl] at hsum
    exact r_tr hcaLe hsum
  have hctCaBd : f64ValRat ctCa ≤
      (1 + 4 * u64) * (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) + 4 * eta64 :=
    r_tr hctCaLe (r_ar (r_ml (r_ml hcaSimp hctNN) one_add_4u_nn))
  have hfin1 : (1 + 4 * u64) * ((1 + 4 * u64) *
      (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537)))) ≤
      2 * f64ValRat ctHi * Ca + 16 * f64ValRat ctHi * pow2Z (-537) := by
    have hargNN : 0 ≤ f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537)) :=
      r_mn hctNN (r_an (r_mn (r_qnn 3 2 rfl) hCaNN) (r_mn (by decide) hp537NN))
    rw [← Rat.mul_assoc]
    have hm := r_mr one_add_4u_sq_le_4_3 hargNN
    have hrhs : (4 : Rat) / 3 * (f64ValRat ctHi * ((3 / 2) * Ca + 8 * pow2Z (-537))) =
        2 * f64ValRat ctHi * Ca + ((4 : Rat) / 3 * 8) * (f64ValRat ctHi * pow2Z (-537)) := by
      rw [Rat.mul_add (f64ValRat ctHi), Rat.mul_add ((4 : Rat) / 3),
        show (4 : Rat) / 3 * (f64ValRat ctHi * ((3 / 2) * Ca)) =
          ((4 : Rat) / 3 * (3 / 2)) * f64ValRat ctHi * Ca by ac_rfl,
        r_qmul_q_n 4 3 3 2 2 rfl,
        show (4 : Rat) / 3 * (f64ValRat ctHi * (8 * pow2Z (-537))) =
          ((4 : Rat) / 3 * 8) * (f64ValRat ctHi * pow2Z (-537)) by ac_rfl]
    rw [hrhs] at hm
    have h16 : ((4 : Rat) / 3 * 8) * (f64ValRat ctHi * pow2Z (-537)) ≤
        16 * f64ValRat ctHi * pow2Z (-537) := by
      rw [Rat.mul_assoc 16]; exact r_mr (r_qmul_n_le 4 3 8 16 rfl) (r_mn hctNN hp537NN)
    exact r_tr hm (r_al h16)
  have hfin2 : (1 + 4 * u64) * (4 * eta64 + f64ValRat etaN) + 4 * eta64 ≤
      2 * f64ValRat etaN + 16 * eta64 := by
    have hm := r_mr one_add_4u_le_2 (r_an (r_mn (by decide : (0 : Rat) ≤ 4) r_eta_nn) hetaNN)
    rw [Rat.mul_add 2, show (2 : Rat) * (4 * eta64) = 8 * eta64 by
      rw [← Rat.mul_assoc, r_nmul 2 4 8 rfl]] at hm
    have h1 := r_ar (c := 4 * eta64) hm
    rw [show 8 * eta64 + 2 * f64ValRat etaN + 4 * eta64 =
      2 * f64ValRat etaN + 12 * eta64 by
      rw [show 8 * eta64 + 2 * f64ValRat etaN + 4 * eta64 =
        2 * f64ValRat etaN + (8 * eta64 + 4 * eta64) by ac_rfl,
        ← Rat.add_mul, r_nadd 8 4 12 rfl]] at h1
    exact r_tr h1 (r_al (r_mr (r_nle 12 16 rfl) r_eta_nn))
  have hsum := r_ar (c := f64ValRat etaN) hctCaBd
  rw [Rat.add_assoc] at hsum
  have hmul := r_ml hsum one_add_4u_nn
  rw [Rat.mul_add (1 + 4 * u64) ((1 + 4 * u64) * _)] at hmul
  have htot := r_tr herrHiLe (r_ar (c := 4 * eta64) hmul)
  rw [Rat.add_assoc] at htot
  have hcomb := r_add_le hfin1 hfin2
  rw [show 2 * f64ValRat ctHi * Ca + 16 * f64ValRat ctHi * pow2Z (-537) +
      (2 * f64ValRat etaN + 16 * eta64) =
      2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
        16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64 by ac_rfl] at hcomb
  exact r_tr htot hcomb

private theorem add_hi_scaled_le {x y : Rat} (hx : 0 ≤ x)
    (h : y ≤ x + 4 * u64 * x.abs + 4 * eta64) :
    y ≤ (1 + 4 * u64) * x + 4 * eta64 := by
  rwa [r_abs_nn hx, show x + 4 * u64 * x = (1 + 4 * u64) * x by
    rw [Rat.add_mul, Rat.one_mul]] at h

private theorem pow2Z_2_add_1_le_4 (e e' : Int) (h : ((2 : Int) + e == e') = true) :
    2 * pow2Z e + pow2Z e ≤ pow2Z e' := by
  have h1 : 2 * pow2Z e + pow2Z e = 3 * pow2Z e := by
    rw [show 2 * pow2Z e + pow2Z e = (2 + 1) * pow2Z e by rw [Rat.add_mul, Rat.one_mul],
      r_nadd 2 1 3 rfl]
  rw [h1, ← pow2Z_mul_pow2_nat 2 e e' h]
  exact r_mr (r_nle 3 4 rfl) (Rat.le_of_lt (pow2Z_pos e))

public theorem iv_norm_dot_err_hi_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec) :
    ∀ xs m Q X, ivNormDotErrHiCompSpec xs m Q X →
      Func.wp Γ iv_norm_dot_err_hi_body xs m Q X := by
  rintro ⟨a2, inv1mcHi, ctHi, etaN, ⟨⟩⟩ mem Q X
    ⟨ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, hsumBd, hQ⟩
  unfold Func.wp iv_norm_dot_err_hi_body
  have hsumNN : 0 ≤ f64ValRat a2 + f64ValRat etaN := r_an ha2NN hetaNN
  have hsumAbs : (f64ValRat a2 + f64ValRat etaN).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hsumNN]; exact r_tr hsumBd (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine head_wp_call (vs := (a2, etaN, ())) rfl
    (hAddHi (a2, etaN, ()) mem _ X ⟨ha2F, hetaF, hsumAbs, fun sum1 hsum1F hsum1Ge hsum1Le => ?_⟩)
  have hsum1S := add_hi_scaled_le hsumNN hsum1Le
  have hsum1NN : 0 ≤ f64ValRat sum1 := r_tr hsumNN hsum1Ge
  have hsum1Bd : f64ValRat sum1 ≤ pow2Z 882 := by
    have hm := r_tr (r_ml hsumBd one_add_4u_nn)
      (r_mr one_add_4u_le_2 (Rat.le_of_lt (pow2Z_pos 880)))
    exact r_tr hsum1S (r_tr (r_add_le hm (pow2Z_4eta_le 880 (by decide)))
      (pow2Z_2_add_1_le_4 880 882 rfl))
  have hprodNN : 0 ≤ f64ValRat inv1mcHi * f64ValRat sum1 := r_mn hinvNN hsum1NN
  have hprodBd : f64ValRat inv1mcHi * f64ValRat sum1 ≤ pow2Z 883 := by
    have hm := r_tr (r_mr hinvLe2 hsum1NN) (r_ml hsum1Bd (by decide : (0 : Rat) ≤ 2))
    rwa [← pow2Z_add_one 882] at hm
  have hprodAbs : (f64ValRat inv1mcHi * f64ValRat sum1).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hprodNN]; exact r_tr hprodBd (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine head_wp_call (vs := (inv1mcHi, sum1, ())) rfl
    (hMulHi (inv1mcHi, sum1, ()) mem _ X
      ⟨hinvF, hsum1F, hprodAbs, fun a2Hi ha2HiF ha2HiGe ha2HiLe => ?_⟩)
  have ha2HiS := add_hi_scaled_le hprodNN ha2HiLe
  have ha2HiNN : 0 ≤ f64ValRat a2Hi := r_tr hprodNN ha2HiGe
  have ha2Hi900 : f64ValRat a2Hi ≤ pow2Z 900 := by
    have hm := r_tr (r_ml hprodBd one_add_4u_nn)
      (r_mr one_add_4u_le_2 (Rat.le_of_lt (pow2Z_pos 883)))
    exact r_tr ha2HiS (r_tr (r_add_le hm (pow2Z_4eta_le 883 (by decide)))
      (r_tr (pow2Z_2_add_1_le_4 883 885 rfl) (pow2Z_le_of_le (by decide))))
  fsteps_straight
  refine head_wp_call (vs := (a2Hi, ())) rfl
    (hSqrtHi (a2Hi, ()) mem _ X
      ⟨ha2HiF, ha2HiNN, ha2Hi900, fun caHi hcaHiF hcaHiNN hcaHiSq hcaHiBd => ?_⟩)
  have hcaHi452 : f64ValRat caHi ≤ pow2Z 452 := by
    have hB := hcaHiBd (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450))
      (by unfold ratSq; rw [← pow2Z_add]; exact ha2Hi900)
    have h1 := r_mr one_add_8u_le_2 (Rat.le_of_lt (pow2Z_pos 450))
    exact r_tr hB (r_tr (r_add_le h1 (pow2Z_8eta_le 450 (by decide)))
      (pow2Z_2_add_1_le_4 450 452 rfl))
  have hctCaNN : 0 ≤ f64ValRat ctHi * f64ValRat caHi := r_mn hctNN hcaHiNN
  have hctCa902 : f64ValRat ctHi * f64ValRat caHi ≤ pow2Z 902 := by
    have hm := rat_mul_le_mul hctNN hcaHiNN hctBd hcaHi452
    rwa [← pow2Z_add] at hm
  have hctCaAbs : (f64ValRat ctHi * f64ValRat caHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hctCaNN]; exact r_tr hctCa902 (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine head_wp_call (vs := (ctHi, caHi, ())) rfl
    (hMulHi (ctHi, caHi, ()) mem _ X
      ⟨hctF, hcaHiF, hctCaAbs, fun ctCa hctCaF hctCaGe hctCaLe => ?_⟩)
  have hctCaS := add_hi_scaled_le hctCaNN hctCaLe
  have hctCaNN' : 0 ≤ f64ValRat ctCa := r_tr hctCaNN hctCaGe
  have herrArgNN : 0 ≤ f64ValRat ctCa + f64ValRat etaN := r_an hctCaNN' hetaNN
  have herrArgAbs : (f64ValRat ctCa + f64ValRat etaN).abs ≤ pow2Z 950 := by
    rw [r_abs_nn herrArgNN]
    have hm := r_tr (r_ml hctCa902 one_add_4u_nn)
      (r_mr one_add_4u_le_2 (Rat.le_of_lt (pow2Z_pos 902)))
    have h4 : f64ValRat etaN ≤ pow2Z 902 := r_tr hetaBd (pow2Z_le_of_le (by decide))
    have hsum := r_add_le (r_tr hctCaS (r_add_le hm (pow2Z_4eta_le 902 (by decide)))) h4
    rw [show 2 * pow2Z 902 + pow2Z 902 + pow2Z 902 = 4 * pow2Z 902 by
      rw [Rat.add_assoc, show pow2Z 902 + pow2Z 902 = 2 * pow2Z 902 by
        rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul],
        ← Rat.add_mul, r_nadd 2 2 4 rfl],
      show (4 : Rat) * pow2Z 902 = pow2Z 904 from pow2Z_mul_pow2_nat 2 902 904 rfl] at hsum
    exact r_tr hsum (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine head_wp_call (vs := (ctCa, etaN, ())) rfl
    (hAddHi (ctCa, etaN, ()) mem _ X
      ⟨hctCaF, hetaF, herrArgAbs, fun errHi herrHiF herrHiGe herrHiLe => ?_⟩)
  have herrHiS := add_hi_scaled_le herrArgNN herrHiLe
  fsteps_straight
  exact hQ errHi herrHiF
    ⟨caHi, hcaHiF, hcaHiNN,
      r_tr (r_ml hsum1Ge hinvNN) (r_tr ha2HiGe hcaHiSq),
      r_tr (r_ar hctCaGe) herrHiGe⟩
    fun Ca hCaNN hCaSq => norm_dot_err_hi_ub hinvNN hinvLe2 hctNN hetaNN hCaNN hCaSq
      hsum1S ha2HiS hcaHiBd hctCaS herrHiS

public theorem iv_norm_enclose_pair_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hAddHiOld : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLoOld : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiCompSpec) :
    ∀ xs m Q X, ivNormEnclosePairCompSpec xs m Q X →
      Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨s0, a20, R, hm, hs0F, hs0Bd, ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd,
     hetaF, hetaNN, hetaBd, hsumBd, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body; dsimp only
  fsteps_straight
  refine wp_ld (ld_cell64_f64 (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (ld_cell64_f64 (fperm% hm)) ?_; fsteps_straight
  refine head_wp_call (vs := (a20, inv1mcHi, ctHi, etaN, ())) rfl
    (hNormErr (a20, inv1mcHi, ctHi, etaN, ()) mem _ X
      ⟨ha2F, ha2NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, hsumBd,
        fun errHi herrF hErrSound hErrUb => ?_⟩)
  by_cases herrBd : (f64ValRat errHi).abs ≤ pow2Z 900
  · have h900Sum : (f64ValRat s0).abs + (f64ValRat errHi).abs ≤ pow2Z 950 := by
      have h1 := r_add_le (r_tr hs0Bd (pow2Z_le_of_le (by decide : (880 : Int) ≤ 900))) herrBd
      rw [show pow2Z 900 + pow2Z 900 = pow2Z 901 by
        rw [show pow2Z 900 + pow2Z 900 = 2 * pow2Z 900 by
          rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul],
          ← pow2Z_add_one 900]; rfl] at h1
      exact r_tr h1 (pow2Z_le_of_le (by decide))
    have hsubAbs : (f64ValRat s0 - f64ValRat errHi).abs ≤ pow2Z 950 :=
      r_tr (r_abs_sub_le _ _) h900Sum
    have haddAbs : (f64ValRat s0 + f64ValRat errHi).abs ≤ pow2Z 950 :=
      r_tr (rat_abs_add_le _ _) h900Sum
    fsteps_straight
    refine head_wp_call (vs := (s0, errHi, ())) rfl
      (hSubLo (s0, errHi, ()) mem _ X ⟨hs0F, herrF, hsubAbs, fun vLo hvLoF hvLoGe hvLoLe => ?_⟩)
    fsteps_straight
    refine head_wp_call (vs := (s0, errHi, ())) rfl
      (hAddHi (s0, errHi, ()) mem _ X ⟨hs0F, herrF, haddAbs, fun vHi hvHiF hvHiGe hvHiLe => ?_⟩)
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true hvLoF) ?_; fsteps_straight
    refine wp_jnz_t (expMask_bne_true hvHiF) ?_; fsteps_straight
    obtain ⟨hSt1, hm1⟩ := st_cell64_f64 (a := loPtr) (v0 := s0) vLo (fperm% hm)
    refine ⟨hSt1, ?_⟩; fsteps_straight
    obtain ⟨hSt2, hm2⟩ := st_cell64_f64 (a := hiPtr) (v0 := a20) vHi (fperm% hm1)
    refine ⟨hSt2, ?_⟩; fsteps_straight
    obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
    have herrNN : 0 ≤ f64ValRat errHi := r_tr (r_an (r_mn hctNN hcaNN) hetaNN) herrGe
    dsimp only [Arg.val]
    refine hQ true vLo vHi _ (fperm% hm2) fun _ =>
      ⟨hvLoF, hvHiF, errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hvLoLe, hvHiGe,
        fun Ca hCaNN hCaSq _ => ?_⟩
    have hUb := hErrUb Ca hCaNN hCaSq
    have hsubAbsLe : (f64ValRat s0 - f64ValRat errHi).abs ≤
        (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
          16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) :=
      r_tr (r_abs_sub_le _ _) (r_al ((r_abs_nn herrNN).symm ▸ hUb))
    have haddAbsLe : (f64ValRat s0 + f64ValRat errHi).abs ≤
        (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
          16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) :=
      r_tr (rat_abs_add_le _ _) (r_al ((r_abs_nn herrNN).symm ▸ hUb))
    have h4uNN : 0 ≤ 4 * u64 := r_mn (by decide) r_u64_nn
    have hm1 := r_ml hsubAbsLe h4uNN
    have hm2 := r_ml haddAbsLe h4uNN
    exact ⟨r_tr (r_sub_le (r_sub_le (r_sub_le Rat.le_refl hUb) hm1) Rat.le_refl) hvLoGe,
      r_tr hvHiLe (r_ar (r_add_le (r_al hUb) hm2))⟩
  · fsteps_straight
    refine head_wp_call (vs := (s0, errHi, ())) rfl
      (hSubLoOld (s0, errHi, ()) mem _ X fun vLo hvLo => ?_)
    fsteps_straight
    refine head_wp_call (vs := (s0, errHi, ())) rfl
      (hAddHiOld (s0, errHi, ()) mem _ X fun vHi hvHi => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hLoF => ?_) (fun _ => ?_)
    · fsteps_straight
      refine wp_jnz_split (fun hHiF => ?_) (fun _ => ?_)
      · fsteps_straight
        obtain ⟨hSt1, hm1⟩ := st_cell64_f64 (a := loPtr) (v0 := s0) vLo (fperm% hm)
        refine ⟨hSt1, ?_⟩; fsteps_straight
        obtain ⟨hSt2, hm2⟩ := st_cell64_f64 (a := hiPtr) (v0 := a20) vHi (fperm% hm1)
        refine ⟨hSt2, ?_⟩; fsteps_straight
        have hvLoF : f64IsFinite vLo = true := f64IsFinite_of_expMask_bne_true hLoF
        have hvHiF : f64IsFinite vHi = true := f64IsFinite_of_expMask_bne_true hHiF
        obtain ⟨_, _, hloLe⟩ := hvLo hvLoF
        obtain ⟨_, _, hhiGe⟩ := hvHi hvHiF
        obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
        have herrNN : 0 ≤ f64ValRat errHi := r_tr (r_an (r_mn hctNN hcaNN) hetaNN) herrGe
        dsimp only [Arg.val]
        refine hQ true vLo vHi _ (fperm% hm2) fun _ =>
          ⟨hvLoF, hvHiF, errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hloLe, hhiGe,
            fun Ca hCaNN hCaSq hBd => ?_⟩
        exfalso
        have hUb := hErrUb Ca hCaNN hCaSq
        have h1 : (f64ValRat errHi).abs ≤ pow2Z 880 := by
          rw [r_abs_nn herrNN]; exact r_tr hUb hBd
        exact herrBd (r_tr h1 (pow2Z_le_of_le (by decide)))
      · fsteps_straight
        exact hQ false s0 a20 mem hm fun h => nomatch h
    · fsteps_straight
      exact hQ false s0 a20 mem hm fun h => nomatch h

#assert_std3 f64_add_lo_comp_wp
#assert_std3 f64_add_hi_comp_wp
#assert_std3 f64_sub_lo_comp_wp
#assert_std3 f64_sub_hi_comp_wp
#assert_std3 f64_mul_lo_comp_wp
#assert_std3 f64_mul_hi_comp_wp
#assert_std3 f64_div_lo_comp_wp
#assert_std3 f64_div_hi_comp_wp
#assert_std3 f64_sqrt_hi_comp_wp
#assert_std3 iv_norm_dot_err_hi_comp_wp
#assert_std3 iv_norm_enclose_pair_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
