/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Iv64DotNormComp`: Completeness of `iv_dot_and_norm_f64` (`<= std3`)

Proves `iv_dot_and_norm_f64_comp_wp` (3-tier `v8f64`/`v4f64`/scalar fused dot + self-norm-squared)
against `ivDotAndNormF64CompSpec`, establishing unconditional `return true` with finite `s'`,
`a2' ≥ 0`, and FMA tree error bounds whenever `1 ≤ n ≤ bwenMaxDim` and `n * A * B ≤ 2^870`,
`n * A * A ≤ 2^870`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat`, `Int`, & `Nat` Micro-Kit -/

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
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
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
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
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
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq_n (a * c) b d h
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_nsub_q (c a b e : Nat) (h : (Nat.ble 1 b && (e + a == c * b)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) c =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b := by
    change (c : Rat) = (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
    exact (r_qeq_n (e + a) b c (Bool.and_eq_true_iff.mpr ⟨hb, heq⟩)).symm
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hbd : (b : Rat) * (d : Rat) ≠ 0 := fun hz => by
    have h3 := congrArg (· * (d : Rat)⁻¹) hz
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one, Rat.zero_mul] at h3
    exact r_nat_ne hb h3
  have hinv : (b : Rat)⁻¹ * (d : Rat)⁻¹ = ((b : Rat) * (d : Rat))⁻¹ := by
    have hm : ((b : Rat) * (d : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = 1 := by
      rw [show (b : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
          ((b : Rat) * (b : Rat)⁻¹) * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one]
    have h3 := congrArg (((b : Rat) * (d : Rat))⁻¹ * ·) hm
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbd, Rat.one_mul, Rat.mul_one] at h3
  have hdivmul : ∀ x y u v : Rat, y ≠ 0 → v ≠ 0 → (x / y) * (u / v) = (x * u) / (y * v) := by
    intro x y u v hy hv
    have hyv : y * v ≠ 0 := fun hz => by
      have h3 := congrArg (· * v⁻¹) hz
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hv, Rat.mul_one, Rat.zero_mul] at h3; exact hy h3
    have hi : y⁻¹ * v⁻¹ = (y * v)⁻¹ := by
      have hm : (y * v) * (y⁻¹ * v⁻¹) = 1 := by
        rw [show y * v * (y⁻¹ * v⁻¹) = (y * y⁻¹) * (v * v⁻¹) by ac_rfl,
          Rat.mul_inv_cancel _ hy, Rat.mul_inv_cancel _ hv, Rat.mul_one]
      have h3 := congrArg ((y * v)⁻¹ * ·) hm
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hyv, Rat.one_mul, Rat.mul_one] at h3
    rw [Rat.div_def, Rat.div_def, Rat.div_def, ← hi]; ac_rfl
  have hadd : (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)) / ((b : Rat) * (d : Rat)) := by
    rw [Rat.div_def ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)), Rat.add_mul,
      ← Rat.div_def, ← Rat.div_def, ← hdivmul _ _ _ _ (r_nat_ne hb) (r_nat_ne hd),
      Rat.div_def (d : Rat), Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
      Rat.mul_comm (b : Rat) (d : Rat), ← hdivmul _ _ _ _ (r_nat_ne hd) (r_nat_ne hb),
      Rat.div_def (b : Rat), Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one]
  rw [hadd, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_mul]
  have h12 := beq_iff_eq.mp heq
  have hbdP : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  exact Rat.le_antisymm
    (r_qle (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hbdP, hf⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle e f (a * d + c * b) (b * d) (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hf, hbdP⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
private theorem r_qsub_n (a b c e : Nat) (h : (Nat.ble 1 b && (e + c * b == a)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b - OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) a / OfNat.ofNat b =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat c := by
    rw [Rat.add_comm, r_nadd_q c e b a (Bool.and_eq_true_iff.mpr ⟨hb, by
      rw [Nat.add_comm]; exact heq⟩)]
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_qpos (a b : Nat) (h : (Nat.ble 1 a && Nat.ble 1 b) = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; exact rat_div_pos (r_nat_pos ha) (r_nat_pos hb)
private theorem pow2Z_mul_pow2_nat (k : Nat) (e target : Int)
    (h : ((k : Int) + e == target) = true) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z target := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add, beq_iff_eq.mp h]
private theorem pow2Z_sub_toNat_add (a b : Int) (h : b ≤ a) :
    pow2Z ((a - b).toNat : Int) * pow2Z b = pow2Z a := by
  rw [← pow2Z_add, Int.toNat_of_nonneg (Int.sub_nonneg.mpr h), Int.sub_add_cancel]
private theorem int_le_add_sub52 {e : Int} {k : Nat} (hk : 52 ≤ k) :
    e ≤ (k : Int) + e - 52 := by
  have h52 : (0 : Int) ≤ (k : Int) - 52 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hk)
  have h1 := Int.add_le_add_left h52 e
  rw [Int.add_zero, Int.sub_eq_add_neg,
    show e + ((k : Int) + -52) = (k : Int) + e + -52 by
      rw [← Int.add_assoc, Int.add_comm e (k : Int)]] at h1
  rwa [Int.sub_eq_add_neg]
private theorem int_shift_target_le (se : Int) {m : Nat} (hm : 0 < m) :
    let te := min se (Format.binary64.targetExponent (totalExponent m se))
    let sh := (se - te).toNat
    te ≤ Format.binary64.targetExponent (totalExponent (m <<< sh) te) := by
  intro te sh
  have hle : te ≤ se := Int.min_le_left _ _
  have hsh : (sh : Int) = se - te := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hle)
  have hlog : (m <<< sh).log2 = m.log2 + sh := by
    rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hm sh
  rw [targetExponent_b64, hlog, Int.natCast_add, hsh,
    show (m.log2 : Int) + (se - te) + te = (m.log2 : Int) + se by
      rw [Int.add_assoc, Int.sub_add_cancel]]
  have hr : te ≤ Format.binary64.targetExponent (totalExponent m se) := Int.min_le_right _ _
  rwa [targetExponent_b64] at hr
private theorem fin_lt_absurd {n a : Nat} (h : a + n < n) : False :=
  Nat.not_lt.mpr (Nat.le_add_left n a) h
private theorem nat_align_le (n m : Nat) : n - n % m ≤ n := Nat.sub_le n (n % m)
private theorem nat_align_mod (n m : Nat) : (n - n % m) % m = 0 := by
  have h : n - n % m = m * (n / m) := by
    have hd := Nat.div_add_mod n m
    exact Nat.sub_eq_of_eq_add hd.symm
  rw [h, Nat.mul_mod_right]
private theorem nat_step_le_of_lt_mod {i nL s : Nat} (hiLt : i < nL)
    (hiMod : i % s = 0) (hnMod : nL % s = 0) : i + s ≤ nL := by
  have h1 : i / s * s = i := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hiMod)
  have h2 : nL / s * s = nL := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnMod)
  have hq : i / s + 1 ≤ nL / s := by
    by_cases hlt : i / s < nL / s
    · exact hlt
    · exfalso
      have hge := Nat.mul_le_mul_right s (Nat.le_of_not_lt hlt)
      rw [h1, h2] at hge; exact Nat.not_le.mpr hiLt hge
  have hm := Nat.mul_le_mul_right s hq
  rwa [Nat.add_mul, Nat.one_mul, h1, h2] at hm
private theorem nat_align_mono {n a b : Nat} (h : b ∣ a) : n - n % a ≤ n - n % b :=
  Nat.sub_le_sub_left (by rw [← Nat.mod_mod_of_dvd n h]; exact Nat.mod_le _ _) n
private theorem nat_div_half_ge {i : Nat} (k : Nat) (hk : 0 < k) (hmod : i % (2 * k) = 0)
    (hge : 2 * k ≤ i) : i / (2 * k) + 1 ≤ i / k := by
  have hm : 2 * k * (i / (2 * k)) = i := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have h2 : k * (2 * (i / (2 * k))) = i := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 2, hm]
  have h1 : i / k = 2 * (i / (2 * k)) := by
    conv => lhs; rw [← h2]
    exact Nat.mul_div_cancel_left _ hk
  have hpos : 1 ≤ i / (2 * k) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hk)).mpr (by rwa [Nat.one_mul])
  rw [h1, Nat.two_mul (i / (2 * k))]; exact Nat.add_le_add_left hpos _
private theorem nat_lt_2p64 {a n k : Nat} (ha : a ≤ n) (hn : n ≤ bwenMaxDim) (hk : k ≤ 16) :
    a + k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans ha hn) hk) (by decide)
private theorem nat_sub_step_lt {a b s : Nat} (h : a + s ≤ b) (hs : 0 < s) : b - (a + s) < b - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) h)
    (Nat.lt_add_of_pos_right hs)
private theorem nat_lt_of_add_le {a b c : Nat} (h : a + b ≤ c) (hb : 0 < b) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem nat_add_k_lt {a k b c : Nat} (h : a + b ≤ c) (hk : k < b) : a + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h

/-! ## 1. Pure FMA & Vector-Add Overflow-Free Finiteness Lemmas -/

private theorem ratPow_one_add_u64_le_5_4_dn {k : Nat} (hk : k ≤ bwenMaxDim) :
    ratPow (1 + u64) k ≤ (5 : Rat) / 4 := by
  have hkR : (k : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hk
  have hnu : (k : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := r_mr hkR (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
      unfold u64; rw [← pow2Z_add]; rfl
    rwa [hpow] at hm
  have h33 : pow2Z (-33) ≤ (1 : Rat) / 8 := by
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -((3 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 3]
      rfl
    rw [h8]; exact pow2Z_le_of_le (by decide)
  have hnu8 : (k : Rat) * u64 ≤ (1 : Rat) / 8 := r_tr hnu h33
  have hlt1 : (k : Rat) * u64 < 1 :=
    Rat.not_le.mp fun h => by
      have h18 : (1 : Rat) ≤ 1 / 8 := r_tr h hnu8
      have h8 := (rat_le_div_iff (r_nat_pos (n := 8) rfl)).mp h18
      rw [Rat.one_mul] at h8
      exact absurd (Rat.natCast_le_natCast.mp h8) (by decide)
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k hlt1
  have hden : (7 : Rat) / 8 ≤ 1 - (k : Rat) * u64 := by
    have h1 := Rat.neg_le_neg hnu8
    have h2 := r_al (c := 1) h1
    rwa [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, r_nsub_q 1 1 8 7 rfl] at h2
  have hdenP : 0 < 1 - (k : Rat) * u64 :=
    Rat.not_le.mp fun h => Rat.not_le.mpr (r_qpos 7 8 rfl) (r_tr hden h)
  have hdiv : (k : Rat) * u64 / (1 - (k : Rat) * u64) ≤ (1 : Rat) / 4 := by
    rw [rat_div_le_iff hdenP]
    have h1 : (1 : Rat) / 4 * ((7 : Rat) / 8) ≤ (1 : Rat) / 4 * (1 - (k : Rat) * u64) :=
      r_ml hden (Rat.le_of_lt (r_qpos 1 4 rfl))
    have h2 : (1 : Rat) / 8 ≤ (1 : Rat) / 4 * ((7 : Rat) / 8) := by
      have h74 : (1 : Rat) ≤ (7 : Rat) / 4 := by
        change (1 : Rat) ≤ ((7 : Nat) : Rat) / ((4 : Nat) : Rat)
        rw [rat_le_div_iff (r_nat_pos (n := 4) rfl), Rat.one_mul]; exact r_nle 4 7 rfl
      have hm := r_mr h74 (Rat.le_of_lt (r_qpos 1 8 rfl))
      rw [Rat.one_mul, Rat.div_def 7 4, Rat.div_def 1 8] at hm
      rw [Rat.div_def 1 4, Rat.div_def 7 8, Rat.div_def 1 8,
        show (1 : Rat) * 4⁻¹ * (7 * 8⁻¹) = 7 * 4⁻¹ * (1 * 8⁻¹) by ac_rfl]
      exact hm
    exact r_tr hnu8 (r_tr h2 h1)
  have hstep := r_ar (c := 1) (r_tr hgam hdiv)
  rwa [r_sub_add_cancel, Rat.add_comm ((1 : Rat) / 4) 1, r_nadd_q 1 1 4 5 rfl] at hstep

private theorem roundWithAccuracy_isNaN_false_loc (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) :
    (UnpackedFloat.roundWithAccuracy .binary64 s m e acc).isNaN = false := by
  unfold UnpackedFloat.roundWithAccuracy; dsimp only
  split <;> rfl

private theorem round_eq_roundWithAccuracy_loc (s : UnpackedFloat.Sign) (m : Nat) (e : Int) :
    UnpackedFloat.round .binary64 s m e =
      UnpackedFloat.roundWithAccuracy .binary64 s
        (m <<< (e - min e (Format.binary64.targetExponent (totalExponent m e))).toNat)
        (min e (Format.binary64.targetExponent (totalExponent m e))) .exact := by
  dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]
  generalize Format.binary64.targetExponent (totalExponent m e) = t
  by_cases h : e ≤ t
  · have hsub : e - t ≤ 0 := by
      have h1 := Int.add_le_add_right h (-t)
      rwa [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    have h0 : (e - t).toNat = 0 := Int.toNat_of_nonpos hsub
    rw [Int.min_eq_left h, h0, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.sub_zero]
  · have hle : t ≤ e := Int.le_of_lt (Int.not_le.mp h)
    rw [Int.min_eq_right hle, Int.toNat_of_nonneg (Int.sub_nonneg.mpr hle), Int.sub_sub_self]

private theorem f64Fma_finite_of_abs_le {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hbd : (f64ValRat a * f64ValRat b + f64ValRat c).abs ≤ pow2Z 950) :
    (UnpackedFloat.fma .binary64 (unpackFloat .d a) (unpackFloat .d b)
      (unpackFloat .d c)).isNaN = false ∧
    f64IsFinite (f64Fma a b c) = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfc : (unpackFloat .d c).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  have hvc := unpacked_finite_val_eq c (unpackFloat .d c) rfl hfc
  have hltMax := pow2Z_le_lt_maxFinP_1000 hbd (by decide)
  have hnotNan :
      (UnpackedFloat.fma .binary64 (unpackFloat .d a) (unpackFloat .d b)
        (unpackFloat .d c)).isNaN = false := by
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      cases huc : unpackFloat .d c <;>
      simp [hua, hub, huc, UnpackedFloat.isFinite] at hfa hfb hfc
    all_goals
      try (unfold UnpackedFloat.fma; dsimp only; first | rfl | (split <;> rfl))
    · unfold UnpackedFloat.fma; dsimp only; exact roundWithAccuracy_isNaN_false_loc _ _ _ _
    · unfold UnpackedFloat.fma UnpackedFloat.decreaseExponent UnpackedFloat.normalize
      dsimp only
      split
      · rw [round_eq_roundWithAccuracy_loc]; exact roundWithAccuracy_isNaN_false_loc _ _ _ _
      · rfl
      · rw [round_eq_roundWithAccuracy_loc]; exact roundWithAccuracy_isNaN_false_loc _ _ _ _
  refine ⟨hnotNan, ?_⟩
  by_cases hfin : f64IsFinite (f64Fma a b c) = true
  · exact hfin
  · exfalso
    have hfinF := Bool.eq_false_iff.mpr hfin
    unfold f64Fma at hfinF
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      cases huc : unpackFloat .d c <;>
      simp [hua, hub, huc, UnpackedFloat.isFinite] at hfa hfb hfc hfinF
    · rename_i sa sb sc
      cases sa <;> cases sb <;> cases sc <;>
        (change f64IsFinite (packFloat .d (.zero _)) = false at hfinF
         rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · rename_i sa sb sc mc ec hmc
      have h1 : packFloat .d (UnpackedFloat.fma .binary64 (.zero sa) (.zero sb)
          (.finite sc mc ec hmc)) = packFloat .d (unpackFloat .d c) := by rw [huc]; rfl
      rw [h1, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · rename_i sa sb mb eb hmb sc
      cases sa <;> cases sb <;> cases sc <;>
        (change f64IsFinite (packFloat .d (.zero _)) = false at hfinF
         rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · rename_i sa sb mb eb hmb sc mc ec hmc
      have h1 : packFloat .d (UnpackedFloat.fma .binary64 (.zero sa) (.finite sb mb eb hmb)
          (.finite sc mc ec hmc)) = packFloat .d (unpackFloat .d c) := by rw [huc]; rfl
      rw [h1, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · rename_i sa ma ea hma sb sc
      cases sa <;> cases sb <;> cases sc <;>
        (change f64IsFinite (packFloat .d (.zero _)) = false at hfinF
         rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · rename_i sa ma ea hma sb sc mc ec hmc
      have h1 : packFloat .d (UnpackedFloat.fma .binary64 (.finite sa ma ea hma) (.zero sb)
          (.finite sc mc ec hmc)) = packFloat .d (unpackFloat .d c) := by rw [huc]; rfl
      rw [h1, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · rename_i sa ma ea hma sb mb eb hmb sc
      rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
      have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
      have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
      have hle : ea + eb ≤
          Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
        rw [targetExponent_b64]
        rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
        · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
          · exact Int.le_trans (by decide : (-1074 : Int) + -1074 ≤ -1074) (Int.le_max_right _ _)
          · have hge := Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)
            have hlog := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge
            exact Int.le_trans (int_le_add_sub52 hlog) (Int.le_max_left _ _)
        · have hge := Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)
          have hlog := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge
          exact Int.le_trans (int_le_add_sub52 hlog) (Int.le_max_left _ _)
      have hprodEq : f64ValRat a * f64ValRat b + f64ValRat c =
          signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) := by
        rw [← hva, ← hvb, ← hvc, Rat.add_zero, signRat_mul, Rat.natCast_mul, pow2Z_add]; ac_rfl
      have hx_eq : ((ma * mb : Nat) : Rat) * pow2Z (ea + eb) =
          (f64ValRat a * f64ValRat b + f64ValRat c).abs := by
        rw [hprodEq, rat_abs_mul]
        have hsr : (signRat (sa * sb)).abs = 1 := by cases sa <;> cases sb <;> decide
        have hnn : 0 ≤ ((ma * mb : Nat) : Rat) * pow2Z (ea + eb) :=
          r_mn Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _))
        rw [hsr, r_abs_nn hnn, Rat.one_mul]
      unfold UnpackedFloat.fma at hfinF
      obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := sa * sb) (acc := .exact)
        hle (x := (f64ValRat a * f64ValRat b + f64ValRat c).abs)
        (by unfold AccBracket; exact hx_eq.symm) hfinF
      exact Rat.not_le.mpr hltMax hge
    · rename_i sa ma ea hma sb mb eb hmb sc mc ec hmc
      rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
      unfold UnpackedFloat.fma UnpackedFloat.decreaseExponent at hfinF; dsimp only at hfinF
      let se := min (ea + eb) ec
      let mant : Int :=
        (sa * sb).apply ((ma * mb) <<< (ea + eb - se).toNat) +
        sc.apply (mc <<< (ec - se).toNat)
      have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a * f64ValRat b + f64ValRat c := by
        dsimp only [mant]
        rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb, ← hvc]
        have h1 : (((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) * pow2Z se =
            ((ma * mb : Nat) : Rat) * pow2Z (ea + eb) := by
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq, Rat.mul_assoc,
            pow2Z_sub_toNat_add (ea + eb) se (Int.min_le_left _ _)]
        have h2 : ((mc <<< (ec - se).toNat : Nat) : Rat) * pow2Z se =
            (mc : Rat) * pow2Z ec := by
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq, Rat.mul_assoc,
            pow2Z_sub_toNat_add ec se (Int.min_le_right _ _)]
        rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, h1, h2, signRat_mul, Rat.natCast_mul,
          pow2Z_add]
        congr 1 <;> ac_rfl
      unfold UnpackedFloat.normalize at hfinF
      generalize hcmp : compare mant 0 = ord at hfinF
      cases ord with
      | eq => rw [(pack_zero_props _).1] at hfinF; cases hfinF
      | lt =>
        have hmlt : mant < 0 := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp
          split at hcmp
          · assumption
          · split at hcmp <;> cases hcmp
        have hmpos : 0 < (-mant).toNat := by
          have hpos : (0 : Int) < -mant := Int.neg_pos.mpr hmlt
          exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.le_of_lt hpos)]; exact hpos)
        let te := min se (Format.binary64.targetExponent (totalExponent (-mant).toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .negative
              ((-mant).toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy_loc .negative (-mant).toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent ((-mant).toNat <<< sh) te) :=
          int_shift_target_le se hmpos
        have hx_eq : (((-mant).toNat <<< sh : Nat) : Rat) * pow2Z te =
            -(f64ValRat a * f64ValRat b + f64ValRat c) := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq, Rat.mul_assoc,
            pow2Z_sub_toNat_add se te (Int.min_le_left _ _), ← Rat.intCast_natCast,
            Int.toNat_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr hmlt)), Rat.intCast_neg,
            Rat.neg_mul]
        obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := .negative) (acc := .exact)
          hte_le (x := -(f64ValRat a * f64ValRat b + f64ValRat c))
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hleAbs : -(f64ValRat a * f64ValRat b + f64ValRat c) ≤
            (f64ValRat a * f64ValRat b + f64ValRat c).abs := by
          rw [← rat_abs_neg]; exact (rat_abs_le_iff.mp Rat.le_refl).2
        exact Rat.not_le.mpr hltMax (r_tr hge hleAbs)
      | gt =>
        have hmgt : 0 < mant := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp
          split at hcmp
          · cases hcmp
          · split at hcmp
            · cases hcmp
            · rename_i h1 h2
              exact (Int.le_iff_lt_or_eq.mp (Int.not_lt.mp h1)).resolve_right (Ne.symm h2)
        have hmpos : 0 < mant.toNat :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.le_of_lt hmgt)]; exact hmgt)
        let te := min se (Format.binary64.targetExponent (totalExponent mant.toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .positive
              (mant.toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy_loc .positive mant.toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent (mant.toNat <<< sh) te) :=
          int_shift_target_le se hmpos
        have hx_eq : ((mant.toNat <<< sh : Nat) : Rat) * pow2Z te =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq, Rat.mul_assoc,
            pow2Z_sub_toNat_add se te (Int.min_le_left _ _), ← Rat.intCast_natCast,
            Int.toNat_of_nonneg (Int.le_of_lt hmgt)]
        obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := .positive) (acc := .exact)
          hte_le (x := f64ValRat a * f64ValRat b + f64ValRat c)
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hleAbs : f64ValRat a * f64ValRat b + f64ValRat c ≤
            (f64ValRat a * f64ValRat b + f64ValRat c).abs :=
          (rat_abs_le_iff.mp Rat.le_refl).2
        exact Rat.not_le.mpr hltMax (r_tr hge hleAbs)

private def EntBounds (as bs : List (BitVec 64)) (n : Nat) (A B : Rat) : Prop :=
  1 ≤ n ∧ n ≤ bwenMaxDim ∧ 0 ≤ A ∧ 0 ≤ B ∧ (n : Rat) * A * B ≤ pow2Z 870 ∧
  ∀ i : Fin n,
    f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A ∧
    f64IsFinite (bs.getD i.val 0#64) = true ∧ (f64ValRat (bs.getD i.val 0#64)).abs ≤ B

private theorem rangeFold_le_const (f : Nat → Rat) (C : Rat) :
    ∀ m : Nat, (∀ k < m, f k ≤ C) → rangeFold f m ≤ (m : Rat) * C
  | 0, _ => by
    rw [rangeFold_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact Rat.le_refl
  | m + 1, h => by
    rw [rangeFold_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.add_mul, Rat.one_mul]
    exact r_add_le (rangeFold_le_const f C m fun k hk => h k (Nat.lt_succ_of_lt hk))
      (h m (Nat.lt_succ_self m))

private theorem entBounds_n_eta_le {n : Nat} (hnM : n ≤ bwenMaxDim) :
    (n : Rat) * eta64 ≤ pow2Z 870 := by
  have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hm := r_mr h20 (Rat.le_of_lt eta64_pos)
  have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
    unfold eta64; rw [← pow2Z_add]; rfl
  rw [hpow] at hm
  exact r_tr hm (pow2Z_le_of_le (by decide))

private theorem entBounds_AB_le {as bs : List (BitVec 64)} {n : Nat} {A B : Rat}
    (hEnt : EntBounds as bs n A B) : A * B ≤ pow2Z 870 := by
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hEnt.1
  have hm := r_mr hn1 (r_mn hEnt.2.2.1 hEnt.2.2.2.1)
  rw [Rat.one_mul, ← Rat.mul_assoc] at hm
  exact r_tr hm hEnt.2.2.2.2.1

private theorem vecFmaTree_lane_abs_le {L depth n nL : Nat}
    {as bs : List (BitVec 64)} {A B : Rat} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hnL : nL ≤ n) (hdepth : depth ≤ n)
    (hInv : VecFmaTreeInv L depth as bs nL laneVal i)
    (hFin : ∀ l : Fin L, f64IsFinite (laneVal l) = true) :
    ∀ l : Fin L, (f64ValRat (laneVal l)).abs ≤ 4 * pow2Z 870 := by
  intro l
  rcases hEnt with ⟨_, hnM, hA0, hB0, hSbd, hE⟩
  rcases hInv with ⟨hLpos, hiLe, hiMod, _, hfinFn⟩
  obtain ⟨_, hlanes⟩ := hfinFn hFin
  obtain ⟨c, hcLe, herr⟩ := hlanes l
  let q := i.toNat / L
  have hqLe : q ≤ n :=
    Nat.le_trans (Nat.div_le_self i.toNat L) (Nat.le_trans hiLe hnL)
  have hpow : ratPow (1 + u64) depth ≤ (5 : Rat) / 4 :=
    ratPow_one_add_u64_le_5_4_dn (Nat.le_trans hdepth hnM)
  let fa (k : Nat) : Rat := f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hfaBd : ∀ k < q, (fa (L * k + l.val)).abs ≤ A * B := fun k hk => by
    have hidx : L * k + l.val < n := by
      have h1 : L * (k + 1) ≤ L * q := Nat.mul_le_mul_left L hk
      have h2 : L * q = i.toNat := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hiMod)
      rw [Nat.mul_add, Nat.mul_one, h2] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt (L * k))
        (Nat.le_trans h1 (Nat.le_trans hiLe hnL))
    have he := hE ⟨L * k + l.val, hidx⟩
    dsimp only [fa]; rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
  have hSumA : rangeFold (fun k => (fa (L * k + l.val)).abs) q ≤ (q : Rat) * (A * B) :=
    rangeFold_le_const _ (A * B) q hfaBd
  have hSumE := rangeFold_abs_le_sum (fun k => fa (L * k + l.val)) q
  have hqR : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hqLe
  have hqAB : (q : Rat) * (A * B) ≤ pow2Z 870 := by
    have hm := r_mr hqR (r_mn hA0 hB0)
    rw [Rat.mul_assoc] at hSbd; exact r_tr hm hSbd
  have hqEta : (q : Rat) * eta64 ≤ pow2Z 870 :=
    r_tr (r_mr hqR (Rat.le_of_lt eta64_pos)) (entBounds_n_eta_le hnM)
  have hcEta : c * eta64 ≤ (5 / 4) * pow2Z 870 := by
    have hm1 := r_ml hpow (Rat.natCast_nonneg (a := q))
    have hm2 := r_mr (r_tr hcLe hm1) (Rat.le_of_lt eta64_pos)
    rw [show (q : Rat) * ((5 : Rat) / 4) * eta64 = ((5 : Rat) / 4) * ((q : Rat) * eta64) by ac_rfl]
      at hm2
    exact r_tr hm2 (r_ml hqEta (Rat.le_of_lt (r_qpos 5 4 rfl)))
  have htri := rat_abs_add_le
    (f64ValRat (laneVal l) - rangeFold (fun k => fa (L * k + l.val)) q)
    (rangeFold (fun k => fa (L * k + l.val)) q)
  rw [r_sub_add_cancel] at htri
  have hSum870 : rangeFold (fun k => (fa (L * k + l.val)).abs) q ≤ pow2Z 870 := r_tr hSumA hqAB
  have hErr1 : (ratPow (1 + u64) depth - 1) * rangeFold (fun k => (fa (L * k + l.val)).abs) q ≤
      (1 / 4) * pow2Z 870 := by
    have hsub : ratPow (1 + u64) depth - 1 ≤ (1 : Rat) / 4 := by
      have h1 := r_ar (c := (-1 : Rat)) hpow
      rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, r_qsub_n 5 4 1 1 rfl] at h1
      exact h1
    have hsub1 : (ratPow (1 + u64) depth - 1) *
          rangeFold (fun k => (fa (L * k + l.val)).abs) q ≤
        ((1 : Rat) / 4) * rangeFold (fun k => (fa (L * k + l.val)).abs) q :=
      r_mr hsub hSumE.1
    exact r_tr hsub1 (r_ml hSum870 (Rat.le_of_lt (r_qpos 1 4 rfl)))
  have htot := r_tr htri (r_add_le (r_tr herr (r_add_le hErr1 hcEta)) (r_tr hSumE.2 hSum870))
  rw [show (1 : Rat) / 4 * pow2Z 870 + (5 : Rat) / 4 * pow2Z 870 + pow2Z 870 =
      ((1 : Rat) / 4 + (5 : Rat) / 4 + 1) * pow2Z 870 by
    rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
    r_qadd_q 1 4 5 4 3 2 rfl, Rat.add_comm ((3 : Rat) / 2) 1, r_nadd_q 1 3 2 5 rfl] at htot
  exact r_tr htot (r_mr (r_qle_n 5 2 4 rfl) (Rat.le_of_lt (pow2Z_pos 870)))

private theorem fma_rel_finite_of_bound {a b c r : BitVec 64} {A B : Rat}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true) (hcF : f64IsFinite c = true)
    (_hA0 : 0 ≤ A) (_hB0 : 0 ≤ B) (hAB : A * B ≤ pow2Z 870)
    (haA : (f64ValRat a).abs ≤ A) (hbB : (f64ValRat b).abs ≤ B)
    (hcBd : (f64ValRat c).abs ≤ 4 * pow2Z 870)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c)) r) :
    f64IsFinite r = true := by
  have habs : (f64ValRat a * f64ValRat b + f64ValRat c).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat a * f64ValRat b) (f64ValRat c)
    have hmul : (f64ValRat a * f64ValRat b).abs ≤ A * B := by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) haA hbB
    have h5 : pow2Z 870 + 4 * pow2Z 870 ≤ pow2Z 873 := by
      rw [show pow2Z 870 + 4 * pow2Z 870 = (1 + 4) * pow2Z 870 by
        rw [Rat.add_mul, Rat.one_mul], r_nadd 1 4 5 rfl,
        ← pow2Z_mul_pow2_nat 3 870 873 rfl]
      exact r_mr (r_nle 5 8 rfl) (Rat.le_of_lt (pow2Z_pos 870))
    exact r_tr htri (r_tr (r_add_le (r_tr hmul hAB) hcBd)
      (r_tr h5 (pow2Z_le_of_le (by decide))))
  have ⟨hnan, hf⟩ := f64Fma_finite_of_abs_le haF hbF hcF habs
  have heq : r = f64Fma a b c := floatResultRel_eq_pack_of_res_not_nan hRel hnan
  exact heq ▸ hf

private theorem add_rel_finite_of_bound {x y r : BitVec 64}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxBd : (f64ValRat x).abs ≤ 4 * pow2Z 870) (hyBd : (f64ValRat y).abs ≤ 4 * pow2Z 870)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x) (unpackFloat .d y)) r) :
    f64IsFinite r = true := by
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have habs : (f64ValRat x + f64ValRat y).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat x) (f64ValRat y)
    have h8 : 4 * pow2Z 870 + 4 * pow2Z 870 = pow2Z 873 := by
      rw [← Rat.add_mul, r_nadd 4 4 8 rfl]
      exact pow2Z_mul_pow2_nat 3 870 873 rfl
    exact r_tr htri (r_tr (r_add_le hxBd hyBd) (h8.symm ▸ pow2Z_le_of_le (by decide)))
  have hf := f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
  exact (floatResultRel_eq_pack_of_res_not_nan hRel hnan) ▸ hf

private theorem vecFma_step2_fin {d n nL : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {va0 vb0 va1 vb1 acc0 acc1 acc0' acc1' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hnL : nL ≤ n) (hnLMod : nL % 2 ^ (d + 1) = 0)
    (hiLt : i.toNat < nL)
    (hInv : VecFmaDotInv (2 ^ (d + 1)) as bs nL (pairLane d acc0 acc1) i)
    (hFin : ∀ l : Fin (2 ^ (d + 1)), f64IsFinite (pairLane d acc0 acc1 l) = true)
    (hRel0 : vecFloatRel3 UnpackedFloat.fma d va0 vb0 acc0 acc0')
    (hRel1 : vecFloatRel3 UnpackedFloat.fma d va1 vb1 acc1 acc1')
    (ha0 : ∀ l : Fin (2 ^ d), lane d va0 l.val = as.getD (i.toNat + l.val) 0#64)
    (hb0 : ∀ l : Fin (2 ^ d), lane d vb0 l.val = bs.getD (i.toNat + l.val) 0#64)
    (ha1 : ∀ l : Fin (2 ^ d), lane d va1 l.val = as.getD (i.toNat + 2 ^ d + l.val) 0#64)
    (hb1 : ∀ l : Fin (2 ^ d), lane d vb1 l.val = bs.getD (i.toNat + 2 ^ d + l.val) 0#64) :
    ∀ l : Fin (2 ^ (d + 1)), f64IsFinite (pairLane d acc0' acc1' l) = true := by
  have hdepth : i.toNat / 2 ^ (d + 1) ≤ n :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hInv.2.1 hnL)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hAB : A * B ≤ pow2Z 870 := entBounds_AB_le hEnt
  have hstepLe : i.toNat + 2 ^ (d + 1) ≤ nL :=
    nat_step_le_of_lt_mod hiLt hInv.2.2.1 hnLMod
  have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  intro l
  dsimp only [pairLane]
  split
  · rename_i hl
    have hidx : i.toNat + l.val < n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt i.toNat) (Nat.le_trans hstepLe hnL)
    have he := hEnt.2.2.2.2.2 ⟨i.toNat + l.val, hidx⟩
    have hrel := vecFloatRel3_lane UnpackedFloat.fma d va0 vb0 acc0 acc0' hRel0 l.val
    rw [ha0 ⟨l.val, hl⟩, hb0 ⟨l.val, hl⟩] at hrel
    have hcf : f64IsFinite (lane d acc0 l.val) = true := by
      have := hFin l; dsimp only [pairLane] at this; simp only [hl, ↓reduceIte] at this; exact this
    have hcb : (f64ValRat (lane d acc0 l.val)).abs ≤ 4 * pow2Z 870 := by
      have := hAbs l; dsimp only [pairLane] at this; simp only [hl, ↓reduceIte] at this; exact this
    exact fma_rel_finite_of_bound he.1 he.2.2.1 hcf hEnt.2.2.1 hEnt.2.2.2.1 hAB
      he.2.1 he.2.2.2 hcb hrel
  · rename_i hl
    have hlGe : 2 ^ d ≤ l.val := Nat.le_of_not_lt hl
    have hl2 : l.val - 2 ^ d < 2 ^ d :=
      Nat.sub_lt_left_of_lt_add hlGe (hpow2 ▸ l.isLt)
    have hidx : i.toNat + 2 ^ d + (l.val - 2 ^ d) < n := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hlGe]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt i.toNat) (Nat.le_trans hstepLe hnL)
    have he := hEnt.2.2.2.2.2 ⟨i.toNat + 2 ^ d + (l.val - 2 ^ d), hidx⟩
    have hrel := vecFloatRel3_lane UnpackedFloat.fma d va1 vb1 acc1 acc1' hRel1 (l.val - 2 ^ d)
    rw [ha1 ⟨l.val - 2 ^ d, hl2⟩, hb1 ⟨l.val - 2 ^ d, hl2⟩] at hrel
    have hcf : f64IsFinite (lane d acc1 (l.val - 2 ^ d)) = true := by
      have := hFin l; dsimp only [pairLane] at this; simp only [hl, ↓reduceIte] at this; exact this
    have hcb : (f64ValRat (lane d acc1 (l.val - 2 ^ d))).abs ≤ 4 * pow2Z 870 := by
      have := hAbs l; dsimp only [pairLane] at this; simp only [hl, ↓reduceIte] at this; exact this
    exact fma_rel_finite_of_bound he.1 he.2.2.1 hcf hEnt.2.2.1 hEnt.2.2.2.1 hAB
      he.2.1 he.2.2.2 hcb hrel

private theorem vecFma_step1_fin {d n nL : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {va vb acc acc' : Val (Ty.vec d f64)} {i : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hnL : nL ≤ n) (hnLMod : nL % 2 ^ d = 0)
    (hiLt : i.toNat < nL)
    (hInv : VecFmaDotInv (2 ^ d) as bs nL (fun l => lane d acc l.val) i)
    (hFin : ∀ l : Fin (2 ^ d), f64IsFinite (lane d acc l.val) = true)
    (hRel : vecFloatRel3 UnpackedFloat.fma d va vb acc acc')
    (ha : ∀ l : Fin (2 ^ d), lane d va l.val = as.getD (i.toNat + l.val) 0#64)
    (hb : ∀ l : Fin (2 ^ d), lane d vb l.val = bs.getD (i.toNat + l.val) 0#64) :
    ∀ l : Fin (2 ^ d), f64IsFinite (lane d acc' l.val) = true := by
  have hdepth : i.toNat / 2 ^ d ≤ n :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hInv.2.1 hnL)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hAB : A * B ≤ pow2Z 870 := entBounds_AB_le hEnt
  have hstepLe : i.toNat + 2 ^ d ≤ nL :=
    nat_step_le_of_lt_mod hiLt hInv.2.2.1 hnLMod
  intro l
  have hidx : i.toNat + l.val < n :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt i.toNat) (Nat.le_trans hstepLe hnL)
  have he := hEnt.2.2.2.2.2 ⟨i.toNat + l.val, hidx⟩
  have hrel := vecFloatRel3_lane UnpackedFloat.fma d va vb acc acc' hRel l.val
  rw [ha l, hb l] at hrel
  exact fma_rel_finite_of_bound he.1 he.2.2.1 (hFin l) hEnt.2.2.1 hEnt.2.2.2.1 hAB
    he.2.1 he.2.2.2 (hAbs l) hrel

private theorem vecFma_halve_fin {k n nL : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {v0 v1 vSum : Val (Ty.vec k f64)} {i : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hnL : nL ≤ n)
    (hInv : VecFmaDotInv (2 ^ (k + 1)) as bs nL (pairLane k v0 v1) i)
    (hFin : ∀ l : Fin (2 ^ (k + 1)), f64IsFinite (pairLane k v0 v1 l) = true)
    (hAdd : vecFloatRel2 UnpackedFloat.add k v0 v1 vSum) :
    ∀ l : Fin (2 ^ k), f64IsFinite (lane k vSum l.val) = true := by
  have hdepth : i.toNat / 2 ^ (k + 1) ≤ n :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hInv.2.1 hnL)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  intro l
  let l0 : Fin (2 ^ (k + 1)) := ⟨l.val, hpow2 ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)⟩
  let l1 : Fin (2 ^ (k + 1)) := ⟨l.val + 2 ^ k, hpow2 ▸ Nat.add_lt_add_right l.isLt (2 ^ k)⟩
  have hnot : ¬(l.val + 2 ^ k < 2 ^ k) := Nat.not_lt.mpr (Nat.le_add_left _ _)
  have hf0 : f64IsFinite (lane k v0 l.val) = true := by
    have := hFin l0; dsimp only [pairLane, l0] at this; simp only [l.isLt, ↓reduceIte] at this
    exact this
  have hf1 : f64IsFinite (lane k v1 l.val) = true := by
    have := hFin l1; dsimp only [pairLane, l1] at this
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at this; exact this
  have hb0 : (f64ValRat (lane k v0 l.val)).abs ≤ 4 * pow2Z 870 := by
    have := hAbs l0; dsimp only [pairLane, l0] at this; simp only [l.isLt, ↓reduceIte] at this
    exact this
  have hb1 : (f64ValRat (lane k v1 l.val)).abs ≤ 4 * pow2Z 870 := by
    have := hAbs l1; dsimp only [pairLane, l1] at this
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at this; exact this
  exact add_rel_finite_of_bound hf0 hf1 hb0 hb1
    (vecFloatRel2_lane UnpackedFloat.add k v0 v1 vSum hAdd l.val)

private theorem vecFma_hsum4_fin {depth n nL : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {v : Val (Ty.vec 2 f64)} {s01 s23 s : BitVec 64} {i : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hnL : nL ≤ n) (hd1 : depth + 1 ≤ n)
    (hInv : VecFmaTreeInv 4 depth as bs nL (fun l => lane 2 v l.val) i)
    (hFin : ∀ l : Fin 4, f64IsFinite (lane 2 v l.val) = true)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) s01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) s23)
    (hRes : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s) :
    f64IsFinite s = true := by
  have hAbs4 := vecFmaTree_lane_abs_le hEnt hnL (Nat.le_of_succ_le hd1) hInv hFin
  have h01F := add_rel_finite_of_bound (hFin ⟨0, by decide⟩) (hFin ⟨1, by decide⟩)
    (hAbs4 ⟨0, by decide⟩) (hAbs4 ⟨1, by decide⟩) h01
  have h23F := add_rel_finite_of_bound (hFin ⟨2, by decide⟩) (hFin ⟨3, by decide⟩)
    (hAbs4 ⟨2, by decide⟩) (hAbs4 ⟨3, by decide⟩) h23
  have h01Eq : s01 = f64Add (lane 2 v 0) (lane 2 v 1) :=
    (floatResultRel_eq_pack_of_finite h01 h01F).2
  have h23Eq : s23 = f64Add (lane 2 v 2) (lane 2 v 3) :=
    (floatResultRel_eq_pack_of_finite h23 h23F).2
  have hAbsAdd : ∀ (x y z : BitVec 64),
      f64IsFinite x = true → f64IsFinite y = true → f64IsFinite z = true →
      z = f64Add x y →
      (f64ValRat x).abs ≤ 4 * pow2Z 870 → (f64ValRat y).abs ≤ 4 * pow2Z 870 →
      (f64ValRat z).abs ≤ 10 * pow2Z 870 := fun x y z hx hy hz hzEq hxb hyb => by
    have herr := fadd_exact_subnormal_relErr hx hy (hzEq ▸ hz)
    rw [← hzEq] at herr
    have htri1 := rat_abs_add_le (f64ValRat z - (f64ValRat x + f64ValRat y))
      (f64ValRat x + f64ValRat y)
    rw [r_sub_add_cancel] at htri1
    have hsum8 : (f64ValRat x + f64ValRat y).abs ≤ 8 * pow2Z 870 := by
      have h1 := r_tr (rat_abs_add_le (f64ValRat x) (f64ValRat y)) (r_add_le hxb hyb)
      rwa [← Rat.add_mul, r_nadd 4 4 8 rfl] at h1
    have hu : u64 ≤ (1 : Rat) / 4 := by
      unfold u64; have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
        rw [show (-2 : Int) = -((2 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 2]; rfl
      rw [h4]; exact pow2Z_le_of_le (by decide)
    have hmul : u64 * (f64ValRat x + f64ValRat y).abs ≤ 2 * pow2Z 870 := by
      have h1 := r_tr (r_mr hu (rat_abs_nonneg _)) (r_ml hsum8 (Rat.le_of_lt (r_qpos 1 4 rfl)))
      rwa [← Rat.mul_assoc, r_qmul_n 1 4 8 2 rfl] at h1
    have htot := r_tr htri1 (r_add_le (r_tr herr hmul) hsum8)
    rwa [← Rat.add_mul, r_nadd 2 8 10 rfl] at htot
  have h01Bd := hAbsAdd _ _ _ (hFin ⟨0, by decide⟩) (hFin ⟨1, by decide⟩) h01F h01Eq
    (hAbs4 ⟨0, by decide⟩) (hAbs4 ⟨1, by decide⟩)
  have h23Bd := hAbsAdd _ _ _ (hFin ⟨2, by decide⟩) (hFin ⟨3, by decide⟩) h23F h23Eq
    (hAbs4 ⟨2, by decide⟩) (hAbs4 ⟨3, by decide⟩)
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow h01F h23F
  have habs : (f64ValRat s01 + f64ValRat s23).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s01) (f64ValRat s23)
    have h20 := r_tr htri (r_add_le h01Bd h23Bd)
    rw [← Rat.add_mul, r_nadd 10 10 20 rfl] at h20
    have h32 : 20 * pow2Z 870 ≤ pow2Z 875 := by
      rw [← pow2Z_mul_pow2_nat 5 870 875 rfl]
      exact r_mr (r_nle 20 32 rfl) (Rat.le_of_lt (pow2Z_pos 870))
    exact r_tr h20 (r_tr h32 (pow2Z_le_of_le (by decide)))
  have hf := f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
  exact (floatResultRel_eq_pack_of_res_not_nan hRes hnan) ▸ hf

private theorem fmaTail_step_fin {n : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {s s' k : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hkLt : k.toNat < n)
    (hInv : FmaTailInv as bs n s k) (hsF : f64IsFinite s = true)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD k.toNat 0#64)) (unpackFloat .d (bs.getD k.toNat 0#64))
      (unpackFloat .d s)) s') :
    f64IsFinite s' = true := by
  have hAB : A * B ≤ pow2Z 870 := entBounds_AB_le hEnt
  rcases hEnt with ⟨_, hnM, hA0, hB0, hSbd, hE⟩
  obtain ⟨_, d, c, hdLe, hcLe, herr⟩ := hInv.2 hsF
  have hkLe := hInv.1
  have hpow : ratPow (1 + u64) d ≤ (5 : Rat) / 4 :=
    ratPow_one_add_u64_le_5_4_dn (Nat.le_trans (Nat.le_trans hdLe hkLe) hnM)
  let fa (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  have hfaBd : ∀ j < k.toNat, (fa j).abs ≤ A * B := fun j hj => by
    have he := hE ⟨j, Nat.lt_of_lt_of_le hj hkLe⟩
    dsimp only [fa]; rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
  have hSumA : rangeFold (fun j => (fa j).abs) k.toNat ≤ (k.toNat : Rat) * (A * B) :=
    rangeFold_le_const _ (A * B) k.toNat hfaBd
  have hSumE := rangeFold_abs_le_sum fa k.toNat
  have hkR : (k.toNat : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hkLe
  have hkAB : (k.toNat : Rat) * (A * B) ≤ pow2Z 870 := by
    have hm := r_mr hkR (r_mn hA0 hB0)
    rw [Rat.mul_assoc] at hSbd; exact r_tr hm hSbd
  have hkEta : (k.toNat : Rat) * eta64 ≤ pow2Z 870 :=
    r_tr (r_mr hkR (Rat.le_of_lt eta64_pos)) (entBounds_n_eta_le hnM)
  have hcEta : c * eta64 ≤ (5 / 4) * pow2Z 870 := by
    have hm1 := r_ml hpow (Rat.natCast_nonneg (a := k.toNat))
    have hm2 := r_mr (r_tr hcLe hm1) (Rat.le_of_lt eta64_pos)
    rw [show (k.toNat : Rat) * ((5 : Rat) / 4) * eta64 =
      ((5 : Rat) / 4) * ((k.toNat : Rat) * eta64) by ac_rfl] at hm2
    exact r_tr hm2 (r_ml hkEta (Rat.le_of_lt (r_qpos 5 4 rfl)))
  have htri := rat_abs_add_le (f64ValRat s - rangeFold fa k.toNat) (rangeFold fa k.toNat)
  rw [r_sub_add_cancel] at htri
  have hSum870 : rangeFold (fun j => (fa j).abs) k.toNat ≤ pow2Z 870 := r_tr hSumA hkAB
  have hErr1 : (ratPow (1 + u64) d - 1) * rangeFold (fun j => (fa j).abs) k.toNat ≤
      (1 / 4) * pow2Z 870 := by
    have hsub : ratPow (1 + u64) d - 1 ≤ (1 : Rat) / 4 := by
      have h1 := r_ar (c := (-1 : Rat)) hpow
      rwa [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, r_qsub_n 5 4 1 1 rfl] at h1
    exact r_tr (r_mr hsub hSumE.1) (r_ml hSum870 (Rat.le_of_lt (r_qpos 1 4 rfl)))
  have hsBd : (f64ValRat s).abs ≤ 4 * pow2Z 870 := by
    have htot := r_tr htri (r_add_le (r_tr herr (r_add_le hErr1 hcEta)) (r_tr hSumE.2 hSum870))
    rw [show (1 : Rat) / 4 * pow2Z 870 + (5 : Rat) / 4 * pow2Z 870 + pow2Z 870 =
        ((1 : Rat) / 4 + (5 : Rat) / 4 + 1) * pow2Z 870 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
      r_qadd_q 1 4 5 4 3 2 rfl, Rat.add_comm ((3 : Rat) / 2) 1, r_nadd_q 1 3 2 5 rfl] at htot
    exact r_tr htot (r_mr (r_qle_n 5 2 4 rfl) (Rat.le_of_lt (pow2Z_pos 870)))
  have he := hE ⟨k.toNat, hkLt⟩
  exact fma_rel_finite_of_bound he.1 he.2.2.1 hsF hA0 hB0 hAB he.2.1 he.2.2.2 hsBd hsRel

private theorem fmaTailInv_step_comp {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hInv : FmaTailInv as bs n s i)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1) := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt) (Nat.lt_trans hn58 (by decide)))
  refine ⟨hi1 ▸ Nat.succ_le_of_lt hiLt, fun hs'F => ?_⟩
  rw [hi1]
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hsRel hs'F).2
  obtain ⟨haF, hbF, hsF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hs'F)
  obtain ⟨hfinPrev, d0, c0, hd0, hc0, herr0⟩ := hInv.2 hsF
  refine ⟨fun k hk => if h : k < i.toNat then hfinPrev k h else by
      have hkEq : k = i.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt h)
      rw [hkEq]; exact ⟨haF, hbF⟩, d0 + 1, (1 + u64) * c0 + 1, Nat.add_le_add_right hd0 1, ?_, ?_⟩
  · have h1ge : (1 : Rat) ≤ 1 + u64 := by
      have h := r_al (c := 1) (Rat.le_of_lt u64_pos); rwa [Rat.add_zero] at h
    have h1 : 1 ≤ ratPow (1 + u64) (d0 + 1) := by
      have h := ratPow_mono_of_ge_one h1ge (Nat.zero_le (d0 + 1))
      rwa [ratPow_zero] at h
    have h2 := r_ml hc0 (r_an (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt u64_pos))
    rw [show (1 + u64) * ((i.toNat : Rat) * ratPow (1 + u64) d0) =
        (i.toNat : Rat) * ratPow (1 + u64) (d0 + 1) by rw [ratPow_succ]; ac_rfl] at h2
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.add_mul (i.toNat : Rat) 1, Rat.one_mul]
    exact r_add_le h2 h1
  · have hba := rangeFold_abs_le_sum
      (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) i.toNat
    have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hba.1 hba.2 herr0
      (hsEq ▸ ffma_mixedRnErr haF hbF hsF (hsEq ▸ hs'F))
    rw [rangeFold_succ, rangeFold_succ]
    exact hstep

/-! ## 2. 3-Tier `iv_dot_and_norm_f64` Completeness WP Proofs -/

private theorem nat_div4_add2_le {m : Nat} (hpos : 0 < m) (hmod : m % 4 = 0) : m / 4 + 2 ≤ m := by
  have hm : 4 * (m / 4) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hq : 1 ≤ m / 4 := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hm; exact Nat.ne_of_gt hpos hm.symm
  have h1 : m / 4 + 2 ≤ m / 4 + 3 * (m / 4) :=
    Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hq)) _
  have h2 : m / 4 + 3 * (m / 4) = m := by
    calc m / 4 + 3 * (m / 4) = 1 * (m / 4) + 3 * (m / 4) := by rw [Nat.one_mul]
      _ = (1 + 3) * (m / 4) := (Nat.add_mul 1 3 (m / 4)).symm
      _ = m := hm
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

private theorem nat_div8_add3_le {m : Nat} (hpos : 0 < m) (hmod : m % 8 = 0) :
    m / 8 + 1 + 2 ≤ m := by
  have hm : 8 * (m / 8) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hq : 1 ≤ m / 8 := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hm; exact Nat.ne_of_gt hpos hm.symm
  have h1 : m / 8 + 1 + 2 ≤ m / 8 + 7 * (m / 8) :=
    Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 7 * 1) (Nat.mul_le_mul_left 7 hq)) _
  have h2 : m / 8 + 7 * (m / 8) = m := by
    calc m / 8 + 7 * (m / 8) = 1 * (m / 8) + 7 * (m / 8) := by rw [Nat.one_mul]
      _ = (1 + 7) * (m / 8) := (Nat.add_mul 1 7 (m / 8)).symm
      _ = m := hm
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

private theorem nat_div4_add1_le_n {i n : Nat} (hiLe : i ≤ n) (hiMod : i % 4 = 0) (hn1 : 1 ≤ n) :
    i / 4 + 1 ≤ n := by
  cases i with
  | zero => exact hn1
  | succ k =>
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
      (nat_div4_add2_le (Nat.succ_pos k) hiMod)) hiLe

private theorem nat_div8_add2_le_n {i n : Nat} (hiLe : i ≤ n) (hiMod : i % 8 = 0) (hn2 : 2 ≤ n) :
    i / 8 + 1 + 1 ≤ n := by
  cases i with
  | zero => exact hn2
  | succ k =>
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _)
      (nat_div8_add3_le (Nat.succ_pos k) hiMod)) hiLe

private theorem pairLane_zeroV8_comp :
    pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0) (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hl => exact False.elim (fin_lt_absurd hl)

private theorem pairLane_zeroV4_comp :
    pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => exact False.elim (fin_lt_absurd hl)

private theorem vecFmaNonneg_zeroV8_comp : VecFmaNonneg 3 (((0, 0), 0, 0), (0, 0), 0, 0) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact f64IsNonnegOrPosInfOrNaN_zero
    | _ + 8, hl => exact False.elim (fin_lt_absurd hl)

private theorem vecFmaNonneg_zeroV4_comp : VecFmaNonneg 2 ((0, 0), 0, 0) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsNonnegOrPosInfOrNaN_zero
    | _ + 4, hl => exact False.elim (fin_lt_absurd hl)

private theorem vecFmaNonneg_unpair_comp {k : Nat} {v : Val (Ty.vec (k + 1) f64)}
    (hv : VecFmaNonneg (k + 1) v) : VecFmaNonneg k v.1 ∧ VecFmaNonneg k v.2 := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  exact ⟨fun l => by
    simpa [lane, l.isLt] using hv ⟨l.val, hpow ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)⟩,
   fun l => by
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simpa [lane, hnot, Nat.add_sub_cancel_left] using
      hv ⟨2 ^ k + l.val, hpow ▸ Nat.add_lt_add_left l.isLt _⟩⟩

private theorem vecFmaTreeInv_to_dotInv_nL_comp {L depth nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hiLe2 : i.toNat ≤ nL2) (hd : depth ≤ i.toNat / L)
    (hInv : VecFmaTreeInv L depth as bs nL laneVal i) :
    VecFmaDotInv L as bs nL2 laneVal i :=
  let h := vecFmaTreeInv_mono hd hInv
  ⟨h.1, hiLe2, h.2.2⟩

private theorem f64Fma_self_nonneg_rel_comp {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right; unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := Bool.eq_false_iff.mpr hnan
    rw [(floatResultRel_eq_pack_of_not_nan hRel hnot).2]
    exact f64Fma_self_nonneg_closed a hsOld

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_vecF64_slice {d : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hi : i.toNat + 2 ^ d ≤ xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m (Ty.vec d f64) (a + i * 8#64) =
      some (vecF64OfList d ((xs.drop i.toNat).take (2 ^ d))) := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_slice_out a xs i.toNat (2 ^ d) hi] at h
  exact loadVal_vecF64_of_array64 (fperm% h)
    (by rw [List.length_take, List.length_drop]
        exact Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm (2 ^ d) i.toNat ▸ hi))) hw

private theorem loadVal_vecF64_slice_off {d k : Nat} {a i : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hi : i.toNat + k + 2 ^ d ≤ xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m (Ty.vec d f64) (a + i * 8#64 + BitVec.ofNat 64 (8 * k)) =
      some (vecF64OfList d ((xs.drop (i.toNat + k)).take (2 ^ d))) := by
  have haddr : a + i * 8#64 + BitVec.ofNat 64 (8 * k) =
      a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
    rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [haddr]
  rw [array64_slice_out a xs (i.toNat + k) (2 ^ d) hi] at h
  exact loadVal_vecF64_of_array64 (fperm% h)
    (by rw [List.length_take, List.length_drop]
        exact Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm (2 ^ d) (i.toNat + k) ▸ hi))) hw

private theorem loadVal_f64_arr64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_arr64_add {k : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hk64 : i.toNat + k < 2 ^ 64)
    (hi : i.toNat + k < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + (i + BitVec.ofNat 64 k) * 8#64) = some xs[i.toNat + k] := by
  have hik : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) hk64),
      Nat.mod_eq_of_lt hk64]
  rw [show a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) from
    addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) hik]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem store_f64_cell64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v0 ⋆ R) m) :
    storeOk m f64 a ∧ (cell64 a v ⋆ R) (storeMem m f64 a v) :=
  store_cell (t := f64) v (by decide) h

private c0_subexpr! ivDotAndNormCompTier1Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormCompTier2Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormCompTier3Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem iv_dot_and_norm_comp_tier1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)} {A B : Rat}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64} {Jouter : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat)
    (hEntS : EntBounds as bs n.toNat A B) (hEntX : EntBounds as as n.toNat A A)
    (hn256 : 256 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
      f64IsFinite sInit = true → f64IsFinite a2Init = true →
      f64IsNonnegOrPosInfOrNaN a2Init → Jouter (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormCompTier1Sub aPtr bPtr n (Jouter, ())) mem := by
  unfold ivDotAndNormCompTier1Sub
  have hnM := hEntS.2.1
  have hn16Eq : (n.toNat &&& 18446744073709551600) = n.toNat - n.toNat % 16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  have hn16Le : n16 ≤ n.toNat := nat_align_le n.toNat 16
  have hn16Mod : n16 % 16 = 0 := nat_align_mod n.toNat 16
  have hn16_58 : n16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hn16Le hnM) (by decide)
  have hn8Le : n8 ≤ n.toNat := nat_align_le n.toNat 8
  have hn8Mod : n8 % 8 = 0 := nat_align_mod n.toNat 8
  have hn8_58 : n8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hn8Le hnM) (by decide)
  have hn16Le8 : n16 ≤ n8 := nat_align_mono (by decide : 8 ∣ 16)
  have hn16Ge16 : 16 ≤ n16 := Nat.le_sub_of_add_le (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt n.toNat (by decide))) 16)
    (Nat.le_trans (by decide : 16 + 16 ≤ 256) hn256))
  fsteps_straight
  refine wp_loop_inv_same
    (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
    (fun (i, vs0, vs1, vx0, vx1, ()) =>
      VecFmaDotInv 16 as bs n16 (pairLane 3 vs0 vs1) i ∧
      VecFmaDotInv 16 as as n16 (pairLane 3 vx0 vx1) i ∧
      (∀ l : Fin 16, f64IsFinite (pairLane 3 vs0 vs1 l) = true) ∧
      (∀ l : Fin 16, f64IsFinite (pairLane 3 vx0 vx1 l) = true) ∧
      VecFmaNonneg 3 vx0 ∧ VecFmaNonneg 3 vx1)
    (fun (i, _, _, _, _, ()) => n16 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1; dsimp only
      rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
          (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8_comp]
      exact ⟨vecFmaDotInv_init (by decide) as bs n16,
        vecFmaDotInv_init (by decide) as as n16,
        fun _ => f64IsFinite_zero, fun _ => f64IsFinite_zero,
        vecFmaNonneg_zeroV8_comp, vecFmaNonneg_zeroV8_comp⟩)
    (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn0, hnn1⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  have hn16 : (n &&& ~~~15#64).toNat = n16 := hn16Eq
  have hn8 : (n &&& ~~~7#64).toNat = n8 := hn8Eq
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n16 := hn16 ▸ hiLt0
    have hstep16 : i.toNat + 16 ≤ n16 := nat_step_le_of_lt_mod hiLt hiMod hn16Mod
    have hstepN : i.toNat + 16 ≤ n.toNat := Nat.le_trans hstep16 hn16Le
    have hstep8 : i.toNat + 8 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) i.toNat) hstepN
    have hstep88 : i.toNat + 8 + 8 ≤ n.toNat := by rwa [Nat.add_assoc]
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hstep8) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hstep8) hRb) ?_
    fsteps_straight
    refine wp_ld
      (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide) (hasL.symm ▸ hstep88) hRa) ?_
    fsteps_straight
    refine wp_ld
      (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide) (hbsL.symm ▸ hstep88) hRb) ?_
    fsteps_straight
    rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
    have hi16 : (i + 16#64).toNat = i.toNat + 16 :=
      bv64_add_toNat i 16 (nat_lt_2p64 (Nat.le_trans hiLe hn16Le) hnM (by decide))
    have ha0 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat) (xs := as) (hasL.symm ▸ hstep8) l.isLt
    have hb0 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat) (xs := bs) (hbsL.symm ▸ hstep8) l.isLt
    have ha1 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := as) (hasL.symm ▸ hstep88) l.isLt
    have hb1 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := bs) (hbsL.symm ▸ hstep88) l.isLt
    exact ih1 (i + 16#64, vs0', vs1', vx0', r, ())
      (by dsimp only; rw [hi16]; exact nat_sub_step_lt hstep16 (by decide))
      ⟨vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod hn16_58
          hSinv hS0 hS1 ha0 hb0 ha1 hb1,
        vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod hn16_58
          hXinv hX0 hX1 ha0 ha0 ha1 ha1,
        vecFma_step2_fin (d := 3) hEntS hn16Le hn16Mod hiLt hSinv hSfin
          hS0 hS1 ha0 hb0 ha1 hb1,
        vecFma_step2_fin (d := 3) hEntX hn16Le hn16Mod hiLt hXinv hXfin
          hX0 hX1 ha0 ha0 ha1 ha1,
        vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
  · fsteps_straight
    rename_i vs hAddS hAddX
    have hiEq : i.toNat = n16 := Nat.le_antisymm hiLe (hn16 ▸ hiGe0)
    have hdep : i.toNat / 16 + 1 ≤ i.toNat / 8 :=
      nat_div_half_ge 8 (by decide) hiMod (hiEq ▸ hn16Ge16)
    have hS8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) i :=
      vecFmaTreeInv_to_dotInv_nL_comp (hiEq ▸ hn16Le8) hdep
        (vecFmaDotInv_halve (k := 3) hSinv hAddS)
    have hX8 : VecFmaDotInv 8 as as n8 (fun l => lane 3 r l.val) i :=
      vecFmaTreeInv_to_dotInv_nL_comp (hiEq ▸ hn16Le8) hdep
        (vecFmaDotInv_halve (k := 3) hXinv hAddX)
    have hS8f := vecFma_halve_fin (k := 3) hEntS hn16Le hSinv hSfin hAddS
    have hX8f := vecFma_halve_fin (k := 3) hEntX hn16Le hXinv hXfin hAddX
    have hnn8 : VecFmaNonneg 3 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
    refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
      (fun (k, vs, vx, ()) =>
        VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) k ∧
        VecFmaDotInv 8 as as n8 (fun l => lane 3 vx l.val) k ∧
        (∀ l : Fin 8, f64IsFinite (lane 3 vs l.val) = true) ∧
        (∀ l : Fin 8, f64IsFinite (lane 3 vx l.val) = true) ∧
        VecFmaNonneg 3 vx)
      (fun (k, _, _, ()) => n8 - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hS8, hX8, hS8f, hX8f, hnn8⟩)
      (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hS2, hX2, hS2f, hX2f, hnn2⟩
    have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
    fguard => hkLt0 hkGe0
    · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
      have hkStep8 : k.toNat + 8 ≤ n8 := nat_step_le_of_lt_mod hkLt hkMod hn8Mod
      have hkStepN : k.toNat + 8 ≤ n.toNat := Nat.le_trans hkStep8 hn8Le
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hkStepN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hkStepN) hRb) ?_
      fsteps_straight
      rename_i vs' hSrel hXrel
      have hk8 : (k + 8#64).toNat = k.toNat + 8 :=
        bv64_add_toNat k 8 (nat_lt_2p64 (Nat.le_trans hkLe hn8Le) hnM (by decide))
      have ha := fun l : Fin 8 =>
        lane_vecF64OfList_slice (d := 3) (i := k.toNat) (xs := as) (hasL.symm ▸ hkStepN) l.isLt
      have hb := fun l : Fin 8 =>
        lane_vecF64OfList_slice (d := 3) (i := k.toNat) (xs := bs) (hbsL.symm ▸ hkStepN) l.isLt
      exact ih2 (k + 8#64, vs', r, ())
        (by dsimp only; rw [hk8]; exact nat_sub_step_lt hkStep8 (by decide))
        ⟨vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod hn8_58 hS2 hSrel ha hb,
          vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod hn8_58 hX2 hXrel ha ha,
          vecFma_step1_fin (d := 3) hEntS hn8Le hn8Mod hkLt hS2 hS2f hSrel ha hb,
          vecFma_step1_fin (d := 3) hEntX hn8Le hn8Mod hkLt hX2 hX2f hXrel ha ha,
          vecFmaNonneg_step hnn2 hXrel⟩
    · fsteps_straight
      rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
      have hS2p : VecFmaDotInv 8 as bs n8 (pairLane 2 vs.1 vs.2) k := by
        rwa [pairLane_eq_lane_succ 2 vs]
      have hX2p : VecFmaDotInv 8 as as n8 (pairLane 2 vx.1 vx.2) k := by
        rwa [pairLane_eq_lane_succ 2 vx]
      have hS2fp : ∀ l : Fin 8, f64IsFinite (pairLane 2 vs.1 vs.2 l) = true := by
        rw [pairLane_eq_lane_succ 2 vs]; exact hS2f
      have hX2fp : ∀ l : Fin 8, f64IsFinite (pairLane 2 vx.1 vx.2 l) = true := by
        rw [pairLane_eq_lane_succ 2 vx]; exact hX2f
      have hS4 := vecFmaDotInv_halve (k := 2) hS2p hs4
      have hX4 := vecFmaDotInv_halve (k := 2) hX2p hx4
      have hS4f := vecFma_halve_fin (k := 2) hEntS hn8Le hS2p hS2fp hs4
      have hX4f := vecFma_halve_fin (k := 2) hEntX hn8Le hX2p hX2fp hx4
      have ⟨hlo, hhi⟩ := vecFmaNonneg_unpair_comp hnn2
      have hhd : k.toNat / 8 + 1 + 1 ≤ n.toNat :=
        nat_div8_add2_le_n (Nat.le_trans hkLe hn8Le) hkMod
          (Nat.le_trans (by decide : 2 ≤ 256) hn256)
      exact hJtail sRes r k
        (vecFmaTreeInv_to_fmaTailInv hn8Le
          (vecFmaTreeInv4_hsum hS4 hsa01 hsa23 hsRes) (fun hp => nat_div8_add3_le hp hkMod))
        (vecFmaTreeInv_to_fmaTailInv hn8Le
          (vecFmaTreeInv4_hsum hX4 hxa01 hxa23 hxRes) (fun hp => nat_div8_add3_le hp hkMod))
        (vecFma_hsum4_fin hEntS hn8Le hhd hS4 hS4f hsa01 hsa23 hsRes)
        (vecFma_hsum4_fin hEntX hn8Le hhd hX4 hX4f hxa01 hxa23 hxRes)
        (vecFmaNonneg_hsum4 (vecFmaNonneg_halve hlo hhi hx4) hxa01 hxa23 hxRes)

private theorem iv_dot_and_norm_comp_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)} {A B : Rat}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64} {Jinner : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat)
    (hEntS : EntBounds as bs n.toNat A B) (hEntX : EntBounds as as n.toNat A A)
    (hn128 : 128 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
      f64IsFinite sInit = true → f64IsFinite a2Init = true →
      f64IsNonnegOrPosInfOrNaN a2Init → Jinner (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormCompTier2Sub aPtr bPtr n (Jinner, ())) mem := by
  unfold ivDotAndNormCompTier2Sub
  have hnM := hEntS.2.1
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  have hn8Le : n8 ≤ n.toNat := nat_align_le n.toNat 8
  have hn8Mod : n8 % 8 = 0 := nat_align_mod n.toNat 8
  have hn8_58 : n8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hn8Le hnM) (by decide)
  have hn4Le : n4 ≤ n.toNat := nat_align_le n.toNat 4
  have hn4Mod : n4 % 4 = 0 := nat_align_mod n.toNat 4
  have hn4_58 : n4 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hn4Le hnM) (by decide)
  have hn8Le4 : n8 ≤ n4 := nat_align_mono (by decide : 4 ∣ 8)
  have hn8Ge8 : 8 ≤ n8 := Nat.le_sub_of_add_le (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt n.toNat (by decide))) 8)
    (Nat.le_trans (by decide : 8 + 8 ≤ 128) hn128))
  fsteps_straight
  refine wp_loop_inv_same
    (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
    (fun (i, vs0, vs1, vx0, vx1, ()) =>
      VecFmaDotInv 8 as bs n8 (pairLane 2 vs0 vs1) i ∧
      VecFmaDotInv 8 as as n8 (pairLane 2 vx0 vx1) i ∧
      (∀ l : Fin 8, f64IsFinite (pairLane 2 vs0 vs1 l) = true) ∧
      (∀ l : Fin 8, f64IsFinite (pairLane 2 vx0 vx1 l) = true) ∧
      VecFmaNonneg 2 vx0 ∧ VecFmaNonneg 2 vx1)
    (fun (i, _, _, _, _, ()) => n8 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1; dsimp only
      rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64
        from pairLane_zeroV4_comp]
      exact ⟨vecFmaDotInv_init (by decide) as bs n8,
        vecFmaDotInv_init (by decide) as as n8,
        fun _ => f64IsFinite_zero, fun _ => f64IsFinite_zero,
        vecFmaNonneg_zeroV4_comp, vecFmaNonneg_zeroV4_comp⟩)
    (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn0, hnn1⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  have hn8 : (n &&& ~~~7#64).toNat = n8 := hn8Eq
  have hn4 : (n &&& ~~~3#64).toNat = n4 := hn4Eq
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n8 := hn8 ▸ hiLt0
    have hstep8 : i.toNat + 8 ≤ n8 := nat_step_le_of_lt_mod hiLt hiMod hn8Mod
    have hstepN : i.toNat + 8 ≤ n.toNat := Nat.le_trans hstep8 hn8Le
    have hstep4 : i.toNat + 4 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) i.toNat) hstepN
    have hstep44 : i.toNat + 4 + 4 ≤ n.toNat := by rwa [Nat.add_assoc]
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hstep4) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hstep4) hRb) ?_
    fsteps_straight
    refine wp_ld
      (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide) (hasL.symm ▸ hstep44) hRa) ?_
    fsteps_straight
    refine wp_ld
      (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide) (hbsL.symm ▸ hstep44) hRb) ?_
    fsteps_straight
    rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
    have hi8 : (i + 8#64).toNat = i.toNat + 8 :=
      bv64_add_toNat i 8 (nat_lt_2p64 (Nat.le_trans hiLe hn8Le) hnM (by decide))
    have ha0 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := as) (hasL.symm ▸ hstep4) l.isLt
    have hb0 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := bs) (hbsL.symm ▸ hstep4) l.isLt
    have ha1 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := as) (hasL.symm ▸ hstep44) l.isLt
    have hb1 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := bs) (hbsL.symm ▸ hstep44) l.isLt
    exact ih1 (i + 8#64, vs0', vs1', vx0', r, ())
      (by dsimp only; rw [hi8]; exact nat_sub_step_lt hstep8 (by decide))
      ⟨vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod hn8_58
          hSinv hS0 hS1 ha0 hb0 ha1 hb1,
        vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod hn8_58
          hXinv hX0 hX1 ha0 ha0 ha1 ha1,
        vecFma_step2_fin (d := 2) hEntS hn8Le hn8Mod hiLt hSinv hSfin
          hS0 hS1 ha0 hb0 ha1 hb1,
        vecFma_step2_fin (d := 2) hEntX hn8Le hn8Mod hiLt hXinv hXfin
          hX0 hX1 ha0 ha0 ha1 ha1,
        vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
  · fsteps_straight
    rename_i vs hAddS hAddX
    have hiEq : i.toNat = n8 := Nat.le_antisymm hiLe (hn8 ▸ hiGe0)
    have hdep : i.toNat / 8 + 1 ≤ i.toNat / 4 :=
      nat_div_half_ge 4 (by decide) hiMod (hiEq ▸ hn8Ge8)
    have hS4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) i :=
      vecFmaTreeInv_to_dotInv_nL_comp (hiEq ▸ hn8Le4) hdep
        (vecFmaDotInv_halve (k := 2) hSinv hAddS)
    have hX4 : VecFmaDotInv 4 as as n4 (fun l => lane 2 r l.val) i :=
      vecFmaTreeInv_to_dotInv_nL_comp (hiEq ▸ hn8Le4) hdep
        (vecFmaDotInv_halve (k := 2) hXinv hAddX)
    have hS4f := vecFma_halve_fin (k := 2) hEntS hn8Le hSinv hSfin hAddS
    have hX4f := vecFma_halve_fin (k := 2) hEntX hn8Le hXinv hXfin hAddX
    have hnn4 : VecFmaNonneg 2 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
    refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
      (fun (k, vs, vx, ()) =>
        VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) k ∧
        VecFmaDotInv 4 as as n4 (fun l => lane 2 vx l.val) k ∧
        (∀ l : Fin 4, f64IsFinite (lane 2 vs l.val) = true) ∧
        (∀ l : Fin 4, f64IsFinite (lane 2 vx l.val) = true) ∧
        VecFmaNonneg 2 vx)
      (fun (k, _, _, ()) => n4 - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hS4, hX4, hS4f, hX4f, hnn4⟩)
      (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hS2, hX2, hS2f, hX2f, hnn2⟩
    have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
    fguard => hkLt0 hkGe0
    · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
      have hkStep4 : k.toNat + 4 ≤ n4 := nat_step_le_of_lt_mod hkLt hkMod hn4Mod
      have hkStepN : k.toNat + 4 ≤ n.toNat := Nat.le_trans hkStep4 hn4Le
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hkStepN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hkStepN) hRb) ?_
      fsteps_straight
      rename_i vs' hSrel hXrel
      have hk4 : (k + 4#64).toNat = k.toNat + 4 :=
        bv64_add_toNat k 4 (nat_lt_2p64 (Nat.le_trans hkLe hn4Le) hnM (by decide))
      have ha := fun l : Fin 4 =>
        lane_vecF64OfList_slice (d := 2) (i := k.toNat) (xs := as) (hasL.symm ▸ hkStepN) l.isLt
      have hb := fun l : Fin 4 =>
        lane_vecF64OfList_slice (d := 2) (i := k.toNat) (xs := bs) (hbsL.symm ▸ hkStepN) l.isLt
      exact ih2 (k + 4#64, vs', r, ())
        (by dsimp only; rw [hk4]; exact nat_sub_step_lt hkStep4 (by decide))
        ⟨vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod hn4_58 hS2 hSrel ha hb,
          vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod hn4_58 hX2 hXrel ha ha,
          vecFma_step1_fin (d := 2) hEntS hn4Le hn4Mod hkLt hS2 hS2f hSrel ha hb,
          vecFma_step1_fin (d := 2) hEntX hn4Le hn4Mod hkLt hX2 hX2f hXrel ha ha,
          vecFmaNonneg_step hnn2 hXrel⟩
    · fsteps_straight
      rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
      have hhd : k.toNat / 4 + 1 ≤ n.toNat :=
        nat_div4_add1_le_n (Nat.le_trans hkLe hn4Le) hkMod hEntS.1
      exact hJtail2 sRes r k
        (vecFmaTreeInv_to_fmaTailInv hn4Le
          (vecFmaTreeInv4_hsum hS2 hsa01 hsa23 hsRes) (fun hp => nat_div4_add2_le hp hkMod))
        (vecFmaTreeInv_to_fmaTailInv hn4Le
          (vecFmaTreeInv4_hsum hX2 hxa01 hxa23 hxRes) (fun hp => nat_div4_add2_le hp hkMod))
        (vecFma_hsum4_fin hEntS hn4Le hhd hS2 hS2f hsa01 hsa23 hsRes)
        (vecFma_hsum4_fin hEntX hn4Le hhd hX2 hX2f hxa01 hxa23 hxRes)
        (vecFmaNonneg_hsum4 hnn2 hxa01 hxa23 hxRes)

private theorem iv_dot_and_norm_comp_tier3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)} {A B : Rat}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64} {Jinner : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat)
    (hEntS : EntBounds as bs n.toNat A B) (hEntX : EntBounds as as n.toNat A A)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
      f64IsFinite sInit = true → f64IsFinite a2Init = true →
      f64IsNonnegOrPosInfOrNaN a2Init → Jinner (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormCompTier3Sub aPtr bPtr n (Jinner, ())) mem := by
  unfold ivDotAndNormCompTier3Sub
  have hn1 := hEntS.1; have hnM := hEntS.2.1
  have hn4_eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := n.toNat - n.toNat % 4
  have hn4Le : n4 ≤ n.toNat := nat_align_le n.toNat 4
  have hn4Mod : n4 % 4 = 0 := nat_align_mod n.toNat 4
  have hn4_58 : n4 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hn4Le hnM) (by decide)
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64, f64, f64, f64, f64])
    (fun (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) =>
      VecFmaDotInv 4 as bs n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i ∧
      VecFmaDotInv 4 as as n4 (fun l => lane 2 ((x0, x1), (x2, x3)) l.val) i ∧
      (∀ l : Fin 4, f64IsFinite (lane 2 ((s0, s1), (s2, s3)) l.val) = true) ∧
      (∀ l : Fin 4, f64IsFinite (lane 2 ((x0, x1), (x2, x3)) l.val) = true) ∧
      VecFmaNonneg 2 ((x0, x1), (x2, x3)))
    (fun (i, _, _, _, _, _, _, _, _, ()) => n4 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1
      have h0 : (fun l : Fin 4 =>
          lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) =
          fun _ => 0#64 := by
        funext ⟨l, hl⟩
        match l, hl with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        | _ + 4, hl => exact False.elim (fin_lt_absurd hl)
      have hf0 : ∀ l : Fin 4,
          f64IsFinite (lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) =
            true := fun ⟨l, hl⟩ => by
        match l, hl with
        | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsFinite_zero
        | _ + 4, hl => exact False.elim (fin_lt_absurd hl)
      exact ⟨h0.symm ▸ vecFmaDotInv_init (by decide) as bs n4,
        h0.symm ▸ vecFmaDotInv_init (by decide) as as n4,
        hf0, hf0, vecFmaNonneg_zeroV4_comp⟩)
    (fun J1 (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  have hn4 : (n &&& ~~~3#64).toNat = n4 := hn4_eq
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n4 := hn4 ▸ hiLt0
    have hstep4 : i.toNat + 4 ≤ n4 := nat_step_le_of_lt_mod hiLt hiMod hn4Mod
    have hstepN : i.toNat + 4 ≤ n.toNat := Nat.le_trans hstep4 hn4Le
    have hi0n : i.toNat < n.toNat := nat_lt_of_add_le hstepN (by decide)
    have hi1n : i.toNat + 1 < n.toNat := nat_add_k_lt hstepN (by decide)
    have hi2n : i.toNat + 2 < n.toNat := nat_add_k_lt hstepN (by decide)
    have hi3n : i.toNat + 3 < n.toNat := nat_add_k_lt hstepN (by decide)
    have hiN : i.toNat ≤ n.toNat := Nat.le_trans hiLe hn4Le
    have h1_64 : i.toNat + 1 < 2 ^ 64 := nat_lt_2p64 hiN hnM (by decide)
    have h2_64 : i.toNat + 2 < 2 ^ 64 := nat_lt_2p64 hiN hnM (by decide)
    have h3_64 : i.toNat + 3 < 2 ^ 64 := nat_lt_2p64 hiN hnM (by decide)
    fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hi0n) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) h1_64 (hasL.symm ▸ hi1n) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) h2_64 (hasL.symm ▸ hi2n) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) h3_64 (hasL.symm ▸ hi3n) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hi0n) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) h1_64 (hbsL.symm ▸ hi1n) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) h2_64 (hbsL.symm ▸ hi2n) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) h3_64 (hbsL.symm ▸ hi3n) hRb) ?_; fsteps_straight
    rename_i s0' hs0' s1' hs1' s2' hs2' s3' hs3' x0' hx0' x1' hx1' x2' hx2' hx3'
    have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
      bv64_add_toNat i 4 (nat_lt_2p64 hiN hnM (by decide))
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi0n) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi0n) rfl] at hs0'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi1n) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi1n) rfl] at hs1'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi2n) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi2n) rfl] at hs2'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi3n) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi3n) rfl] at hs3'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi0n) rfl] at hx0'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi1n) rfl] at hx1'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi2n) rfl] at hx2'
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi3n) rfl] at hx3'
    let va : Val (Ty.vec 2 f64) :=
      ((as.getD i.toNat 0#64, as.getD (i.toNat + 1) 0#64),
       (as.getD (i.toNat + 2) 0#64, as.getD (i.toNat + 3) 0#64))
    let vb : Val (Ty.vec 2 f64) :=
      ((bs.getD i.toNat 0#64, bs.getD (i.toNat + 1) 0#64),
       (bs.getD (i.toNat + 2) 0#64, bs.getD (i.toNat + 3) 0#64))
    have ha : ∀ l : Fin 4, lane 2 va l.val = as.getD (i.toNat + l.val) 0#64 := by
      rintro ⟨l, hl⟩
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, hl => exact False.elim (fin_lt_absurd hl)
    have hb : ∀ l : Fin 4, lane 2 vb l.val = bs.getD (i.toNat + l.val) 0#64 := by
      rintro ⟨l, hl⟩
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, hl => exact False.elim (fin_lt_absurd hl)
    have hSrel : vecFloatRel3 UnpackedFloat.fma 2 va vb ((s0, s1), (s2, s3))
        ((s0', s1'), (s2', s3')) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
    have hXrel : vecFloatRel3 UnpackedFloat.fma 2 va va ((x0, x1), (x2, x3))
        ((x0', x1'), (x2', r)) := ⟨⟨hx0', hx1'⟩, ⟨hx2', hx3'⟩⟩
    exact ih1 (i + 4#64, s0', s1', s2', s3', x0', x1', x2', r, ())
      (by dsimp only; rw [hi4]; exact nat_sub_step_lt hstep4 (by decide))
      ⟨vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4_58 hSinv hSrel ha hb,
        vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod hn4_58 hXinv hXrel ha ha,
        vecFma_step1_fin (d := 2) hEntS hn4Le hn4Mod hiLt hSinv hSfin hSrel ha hb,
        vecFma_step1_fin (d := 2) hEntX hn4Le hn4Mod hiLt hXinv hXfin hXrel ha ha,
        vecFmaNonneg_step hnn hXrel⟩
  · fsteps_straight
    rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
    have hhd : i.toNat / 4 + 1 ≤ n.toNat :=
      nat_div4_add1_le_n (Nat.le_trans hiLe hn4Le) hiMod hn1
    exact hJtail2 sInit r i
      (vecFmaTreeInv_to_fmaTailInv hn4Le
        (vecFmaTreeInv4_hsum hSinv hs01 hs23 hsInit) (fun hp => nat_div4_add2_le hp hiMod))
      (vecFmaTreeInv_to_fmaTailInv hn4Le
        (vecFmaTreeInv4_hsum hXinv hx01 hx23 ha2Init) (fun hp => nat_div4_add2_le hp hiMod))
      (vecFma_hsum4_fin hEntS hn4Le hhd hSinv hSfin hs01 hs23 hsInit)
      (vecFma_hsum4_fin hEntX hn4Le hhd hXinv hXfin hx01 hx23 ha2Init)
      (vecFmaNonneg_hsum4 hnn hx01 hx23 ha2Init)

private theorem finSum_eq_rangeFold_prod_c {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold dot rangeFold
  exact (finSum_eq_foldl_range (fun i : Fin n =>
    f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64))
    (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod_c {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) := by
  unfold rangeFold
  exact (finSum_eq_foldl_range (fun i : Fin n =>
    (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs)
    (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod_c {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a :=
  finSum_congr fun i => by
    have hnn : 0 ≤ a i * a i := ratSq_nonneg (a i)
    rw [r_abs_nn hnn]; rfl

/-- `iv_dot_and_norm_f64` satisfies `ivDotAndNormF64CompSpec` (`<= std3`). -/
public theorem iv_dot_and_norm_f64_comp_wp (Γ : Env) :
    ∀ xs m Q X, ivDotAndNormF64CompSpec xs m Q X →
      Func.wp Γ iv_dot_and_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, sPtr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨as, bs, s0, a20, R, A, B, hm, hAB, hasL, hbsL, hn1, hnM, hA0, hB0, hSAB, hSAA, hEnt, hQ⟩
  unfold Func.wp iv_dot_and_norm_f64_body
  have hn58 : n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  have hEntS : EntBounds as bs n.toNat A B := ⟨hn1, hnM, hA0, hB0, hSAB, hEnt⟩
  have hEntX : EntBounds as as n.toNat A A :=
    ⟨hn1, hnM, hA0, hA0, hSAA, fun i => ⟨(hEnt i).1, (hEnt i).2.1, (hEnt i).1, (hEnt i).2.1⟩⟩
  have hnNe0 : n ≠ 0#64 := fun h => by rw [h] at hn1; cases hn1
  have hnLt2p51 : n.toNat < 2251799813685248 := Nat.lt_of_le_of_lt hnM (by decide)
  have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
    rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
    exact ⟨⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Ra,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩)⟩,
      ⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Rb,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩)⟩⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
  fguard; fguard
  fsteps_straight
  apply wp_unroll_group; intro J hJ
  have hJtail : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
      f64IsFinite sInit = true → f64IsFinite a2Init = true →
      f64IsNonnegOrPosInfOrNaN a2Init → J (sInit, a2Init, iInit, ()) mem := by
    intro sInit a2Init iInit hTailS0 hTailX0 hs0F ha20F hnnInit
    apply hJ (sInit, a2Init, iInit, ()) mem
    fsteps_straight
    refine wp_loop_inv_same (ts := [f64, f64, i64])
      (fun (s, a2, k, ()) =>
        FmaTailInv as bs n.toNat s k ∧ FmaTailInv as as n.toNat a2 k ∧
        f64IsFinite s = true ∧ f64IsFinite a2 = true ∧ f64IsNonnegOrPosInfOrNaN a2)
      (fun (_, _, k, ()) => n.toNat - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hTailS0, hTailX0, hs0F, ha20F, hnnInit⟩)
      (fun J2 (s, a2, k, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hST, hXT, hsF, ha2F, hnnA2⟩
    have hkLe := hST.1
    fguard => hkLt hkGe
    · fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hkLt) hRa) ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hkLt) hRb) ?_; fsteps_straight
      rename_i s' hs' ha2'
      have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
        bv64_add1_toNat k
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hkLt) hnM) (by decide))
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl,
        getElem_eq_getD bs 0#64 (hbsL.symm ▸ hkLt) rfl] at hs'
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl] at ha2'
      exact ih2 (s', r, k + 1#64, ())
        (by dsimp only; rw [hk1]; exact nat_sub_step_lt (Nat.succ_le_of_lt hkLt) (by decide))
        ⟨fmaTailInv_step_comp hkLt hn58 hST hs', fmaTailInv_step_comp hkLt hn58 hXT ha2',
          fmaTail_step_fin hEntS hkLt hST hsF hs', fmaTail_step_fin hEntX hkLt hXT ha2F ha2',
          f64Fma_self_nonneg_rel_comp hnnA2 ha2'⟩
    · fsteps_straight
      apply wp_unroll_group; intro _ _
      fguard => _ hsNF
      · fguard => _ ha2NF
        · fsteps_straight
          obtain ⟨hSt1, hm1⟩ := store_f64_cell64 (a := sPtr) (v0 := s0) s (fperm% hm)
          refine ⟨hSt1, ?_⟩; fsteps_straight
          obtain ⟨hSt2, hm2⟩ := store_f64_cell64 (a := a2Ptr) (v0 := a20) a2 (fperm% hm1)
          refine ⟨hSt2, ?_⟩; fsteps_straight
          have hkEq : k.toNat = n.toNat := Nat.le_antisymm hkLe hkGe
          have ha2NN : 0 ≤ f64ValRat a2 := by
            rcases hnnA2 with h0 | hpinf | hnan
            · exact h0.2
            · rw [f64IsFinite_iff_isFinite, hpinf] at ha2F; cases ha2F
            · rw [f64IsFinite_iff_isFinite, hnan] at ha2F; cases ha2F
          obtain ⟨_, dS, cS, hdS, hcS, hbdS⟩ := hST.2 hsF
          obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hXT.2 ha2F
          rw [hkEq] at hdS hcS hbdS hdX hcX hbdX
          rw [finSum_eq_rangeFold_prod_c, finSum_eq_rangeFold_abs_prod_c] at hbdS hbdX
          rw [dot_self, normSq_eq_abs_prod_c] at hbdX
          dsimp only [Arg.val]
          exact hQ s a2 _ (fperm% hm2) hsF ha2F ha2NN
            ⟨dS, cS, hdS, hcS, hbdS⟩ ⟨dX, cX, hdX, hcX, hbdX⟩
        · exact False.elim (not_iv_is_finite_false ha2F ha2NF)
      · exact False.elim (not_iv_is_finite_false hsF hsNF)
  clear hJ
  fguard => hn256 _
  · fsplit_wp (iv_dot_and_norm_comp_tier1_wp hasL hbsL hEntS hEntX hn256 hRa hRb hJtail)
  · fsteps_straight; apply wp_unroll_group; intro J2 hJ2
    have hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
        FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
        f64IsFinite sInit = true → f64IsFinite a2Init = true →
        f64IsNonnegOrPosInfOrNaN a2Init → J2 (sInit, a2Init, iInit, ()) mem :=
      fun sInit a2Init iInit hS hX hsF ha2F hnn =>
        hJ2 (sInit, a2Init, iInit, ()) mem <| by
          fsteps_straight; exact hJtail sInit a2Init iInit hS hX hsF ha2F hnn
    clear hJ2
    fguard => hn128 _
    · fsplit_wp (iv_dot_and_norm_comp_tier2_wp hasL hbsL hEntS hEntX hn128 hRa hRb hJtail2)
    · fsplit_wp (iv_dot_and_norm_comp_tier3_wp hasL hbsL hEntS hEntX hRa hRb hJtail2)

#assert_std3 iv_dot_and_norm_f64_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp
