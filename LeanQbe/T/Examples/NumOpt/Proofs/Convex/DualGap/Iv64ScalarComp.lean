/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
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

namespace Kit

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

public theorem bv64_add1_max {j : BitVec 64} {n : Nat} (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) :
    (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))
public theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])
public theorem bv64_addr_idx8 (a i : BitVec 64) : a + i * 8#64 = a + BitVec.ofNat 64 (8
    * i.toNat) :=
  addr_mul8 a i i.toNat rfl
public theorem bv64_step_le {j n : BitVec 64} {m : Nat}
    (hjLt : j.toNat < n.toNat) (hnm : n.toNat ≤ m) (hmM : m ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧ n.toNat - (j + 1).toNat < n.toNat - j.toNat ∧
      (j + 1).toNat ≤ n.toNat := by
  have hj1Lt : j.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hjLt) (Nat.le_trans hnm hmM)) (by decide)
  have h1 : (j + 1).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hj1Lt]
  refine ⟨h1, ?_, h1 ▸ Nat.succ_le_of_lt hjLt⟩
  rw [h1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j.toNat)
public theorem decodeHiBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h; by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h
public theorem decodeLoBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h; by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h
public theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
        (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]
public theorem eq_of_le_of_not_ult {j n : BitVec 64}
    (hjLe : j.toNat ≤ n.toNat) (hF : decide (j.toNat < n.toNat) = false) :
    j.toNat = n.toNat :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))
public theorem eta64_le_pow2Z_z : eta64 ≤ pow2Z (-1075) := Rat.le_refl
public theorem expMask_bne_true {a : BitVec 64} (ha : f64IsFinite a = true) :
    ((a &&& 9218868437227405312#64) != 9218868437227405312#64) = true := by
  simp only [bne, beq_false_of_ne ((f64IsFinite_iff_expMask a).mp ha), Bool.not_false]
public theorem ldF64_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h
public theorem ldF64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h
public theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi
public theorem loadVal_f64_arr64_add {k : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hk64 : i.toNat + k < 2 ^ 64)
    (hi : i.toNat + k < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + (i + BitVec.ofNat 64 k) * 8#64) = some xs[i.toNat + k] := by
  have hkLt : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) hk64
  have hik : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hk64]
  rw [show a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) from
    addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) hik]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h
public theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h
public theorem n_mul_eta64_le_870 {n : Nat} (hnM : n ≤ bwenMaxDim) :
    (n : Rat) * eta64 ≤ pow2Z 870 := by
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
  have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
    unfold eta64; rw [← pow2Z_add]; rfl
  rw [hpow] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
public theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
public theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl
public theorem p2_le {a b : Int} (h : decide (a ≤ b) = true) : pow2Z a ≤ pow2Z b :=
  pow2Z_le_of_le (of_decide_eq_true h)
public theorem pow2Z_inv_pow2_nat (k m : Nat) (e : Int) (hk : 0 < k) (hm : m = 2 ^ k)
    (he : -(k : Int) = e) :
    (1 : Rat) / (OfNat.ofNat m : Rat) = pow2Z e := by
  let _ := hk
  change (1 : Rat) / (m : Rat) = pow2Z e
  rw [hm, ← he, ← pow2Z_ofNat_eq k]
  have hne : pow2Z (k : Int) ≠ 0 := Rat.ne_of_gt (pow2Z_pos (k : Int))
  have hmul : pow2Z (k : Int) * pow2Z (-(k : Int)) = 1 := by
    rw [← pow2Z_add, Int.add_right_neg]; rfl
  have h1 := congrArg (· * (pow2Z (k : Int))⁻¹) hmul
  rw [Rat.one_mul] at h1
  rw [Rat.div_def, Rat.one_mul, ← h1, Rat.mul_comm (pow2Z (k : Int)), Rat.mul_assoc,
    Rat.mul_inv_cancel _ hne, Rat.mul_one]
public theorem pow2Z_mul_pow2 (k : Nat) (e e' : Int) (he : (k : Int) + e = e') :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z e' := by
  rw [← he, pow2Z_add, pow2Z_ofNat_eq k]
public theorem pow2Z_mul_pow2_nat (k : Nat) (e target : Int)
    (h : ((k : Int) + e == target) = true) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z target := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add, beq_iff_eq.mp h]
public theorem pow2Z_mul_pow2_nat_eq (k m : Nat) (e c : Int) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) :
    (OfNat.ofNat m : Rat) * pow2Z e = pow2Z c := by
  change (m : Rat) * pow2Z e = pow2Z c
  rw [hm, ← pow2Z_ofNat_eq k, ← pow2Z_add, hc]
public theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
public theorem r_abs_sub_le {a b : Rat} : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
public theorem r_abs_sub_le_exp (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
public theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
public theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
public theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
public theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
public theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
public theorem r_dim20 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) ≤ pow2Z 20 := by
  change (d : Rat) ≤ pow2Z ((20 : Nat) : Int)
  rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hd
public theorem r_div_le {x y d : Rat} (h : x ≤ y) (hd : 0 < d) : x / d ≤ y / d :=
  rat_div_le_div_of_nonneg_right h hd
public theorem r_div_nn {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ x / d :=
  rat_div_nonneg hx hd
public theorem r_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel _ ha]
public theorem r_eq_of_le_le {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2
public theorem r_eta_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
public theorem r_half_mul_eq (a : Rat) : (1 / 2) * a = a / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
public theorem r_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
public theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
public theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
public theorem r_le_of_not_lt {a b : Rat} (h : ¬a < b) : b ≤ a := Rat.not_lt.mp h
public theorem r_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a := Rat.not_le.mp h
public theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
public theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
public theorem r_mp {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := rat_mul_pos ha hb
public theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
public theorem r_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.zero_mul] at h1; exact ha h1
public theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
public theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
public theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
public theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
public theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
public theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
public theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
public theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
public theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
public theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  (Rat.lt_iff_sub_pos b a).mp h
public theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
public theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
public theorem r_u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
public theorem rat_add_le_l (c : Rat) {a b : Rat} (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h
public theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h
public theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h
public theorem rat_add_right_comm (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]
public theorem rat_div_mul_assoc (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def]; ac_rfl
public theorem rat_div_one (a : Rat) : a / 1 = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
  rw [Rat.div_def, h1, Rat.mul_one]
public theorem rat_f_nn (a b : Nat) (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) :
    (0 : Rat) ≤ (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) :=
  rat_div_nonneg (Rat.natCast_nonneg (a := a)) hb
public theorem rat_fle_i (a b c : Nat)
    (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) (h : a ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤ (OfNat.ofNat c : Rat) := by
  rw [rat_div_le_iff hb]
  have hn : ((a : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul] at hn; exact hn
public theorem rat_half_le_one : (1 / 2 : Rat) ≤ 1 := by
  have h := rat_div_le_div_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (by decide : (0 : Rat) < 2)
  rw [Rat.div_def (2 : Rat) 2, Rat.mul_inv_cancel 2 (by decide)] at h
  exact h
public theorem rat_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := r_ar (c := b) h; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
public theorem rat_le_of_neg_le_sub {a b c : Rat} (h : -c ≤ a - b) : b - c ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.sub_add_cancel, Rat.add_comm (-c) b, ← Rat.sub_eq_add_neg] at h1
public theorem rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b :=
  match @Rat.le_total a b with
  | Or.inl hle => hle
  | Or.inr hge =>
    if heq : a = b then heq ▸ Rat.le_refl
    else False.elim (h (Rat.lt_iff_le_and_ne.mpr ⟨hge, fun hba => heq hba.symm⟩))
public theorem rat_lt_of_not_le {a b : Rat} (h : ¬ b ≤ a) : a < b :=
  Rat.lt_iff_le_and_ne.mpr
    ⟨match @Rat.le_total a b with | Or.inl hle => hle | Or.inr hge => False.elim (h hge),
     fun hab => h (hab ▸ Rat.le_refl)⟩
public theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl
public theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
public theorem rat_mul_div_cancel_right {a : Rat} (ha : a ≠ 0) (b : Rat) : (b * a) / a = b := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]
public theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
public theorem rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
public theorem rat_nadd (a b c : Nat) (h : a + b = c) :
    (OfNat.ofNat a : Rat) + (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  have h1 : ((a : Nat) : Rat) + ((b : Nat) : Rat) = ((c : Nat) : Rat) := by
    rw [← Rat.natCast_add, h]
  exact h1
public theorem rat_nadd_cast (a b c : Nat) (h : a + b = c) : (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]
public theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a :=
  Rat.neg_le_neg_iff.mpr h
public theorem rat_neg_nonpos {a : Rat} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.neg_le_neg ha; rwa [Rat.neg_zero] at h
public theorem rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
public theorem rat_nmul (a b c : Nat) (h : a * b = c) :
    (OfNat.ofNat a : Rat) * (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  have h1 : ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat) := by
    rw [← Rat.natCast_mul, h]
  exact h1
public theorem rat_nmul_cast (a b c : Nat) (h : a * b = c) : (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]
public theorem rat_pow2Z_mul_pow (k : Nat) (e : Int) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z ((k : Int) + e) := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add]
public theorem rat_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
public theorem rat_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
public theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
public theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
public theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h
public theorem store_f64_cell64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v0 ⋆ R) m) :
    storeOk m f64 a ∧ (cell64 a v ⋆ R) (storeMem m f64 a v) :=
  store_cell (t := f64) v (by decide) h
public theorem u64_le_pow2Z_z : u64 ≤ pow2Z (-53) := Rat.le_refl
public theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')
public theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
public theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩
public theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩
public theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩
public theorem wp_st_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val f64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩
public theorem wp_st_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩
public theorem loadVal_f64_arr64_mul8 {a j : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : j.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + j * 8#64) = some xs[j.toNat] :=
  ldF64_mul8 (a := a) (i := j) (xs := xs) hi h
public theorem p2_le_one {a : Int} (h : decide (a ≤ 0) = true) : pow2Z a ≤ 1 :=
  pow2Z_zero ▸ p2_le h
public theorem p2_one_le {b : Int} (h : decide (0 ≤ b) = true) : (1 : Rat) ≤ pow2Z b :=
  pow2Z_zero ▸ p2_le h
public theorem pow2Z_sum2 (e e' : Int) (he : (1 : Int) + e = e') :
    pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 1 e e' he]
  have h2 : ((2 ^ 1 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]
public theorem pow2Z_sum4 (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 2 e e' he]
  have h4 : ((2 ^ 2 : Nat) : Rat) = (1 : Rat) + 1 + 1 + 1 := by
    have h2 : ((2 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
    have h3 : ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + 1 := Rat.natCast_add 2 1
    have h4' : ((4 : Nat) : Rat) = ((3 : Nat) : Rat) + 1 := Rat.natCast_add 3 1
    change ((4 : Nat) : Rat) = _; rw [h4', h3, h2]
  rw [h4, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]
public theorem pow2Z_mul_const_le {x : Rat} {e c : Int} (k m : Nat) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) (hx : x ≤ pow2Z e) :
    (OfNat.ofNat m : Rat) * x ≤ pow2Z c := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (Rat.natCast_nonneg (a := m))
  change (OfNat.ofNat m : Rat) * x ≤ (OfNat.ofNat m : Rat) * pow2Z e at h
  rwa [pow2Z_mul_pow2_nat_eq k m e c hm hc] at h
public theorem r_add_sub_left (a b : Rat) : a + b - a = b := by
  rw [Rat.add_comm a b, r_add_sub_cancel]
public theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
public theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h; have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · intro h; have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
public theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h; have h1 := r_ar (c := b) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · intro h; have h1 := r_ar (c := -b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
public theorem rat_eq_zero_of_sq_eq_zero {a : Rat} (h : ratSq a = 0) : a = 0 := by
  by_cases hne : a = 0
  · exact hne
  · exfalso
    have habsPos : 0 < a.abs := by
      rw [rat_abs_eq]
      by_cases hle : 0 ≤ a
      · simp only [hle, ↓reduceIte]
        exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun h0 => hne h0.symm⟩
      · simp only [hle, ↓reduceIte]
        have hlt : a < 0 := r_lt_of_not_le hle
        have hneg := Rat.neg_lt_neg hlt; rwa [Rat.neg_zero] at hneg
    have hsqPos : 0 < ratSq a.abs := rat_mul_pos habsPos habsPos
    rw [rat_abs_sq, h] at hsqPos
    exact Rat.lt_irrefl hsqPos
public theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
public theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
public theorem r_inv_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (r_mul_ne_zero ha hb), Rat.one_mul, Rat.mul_one] at h2
public theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab := r_mul_ne_zero ha hb
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc a b, ← Rat.mul_assoc b b⁻¹, Rat.mul_inv_cancel b hb, Rat.one_mul,
      Rat.mul_inv_cancel a ha]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
public theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
public theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
public theorem r_nle_q (c a b : Nat) (h : (Nat.ble 1 b && Nat.ble (c * b) a) = true) :
    OfNat.ofNat (α := Rat) c ≤ OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (c : Rat) ≤ (a : Rat) / (b : Rat)
  rw [rat_le_div_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos hb),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
public theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (r_nat_pos hb)
public theorem r_qpos (a b : Nat) (h : (Nat.ble 1 a && Nat.ble 1 b) = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; exact rat_div_pos (r_nat_pos ha) (r_nat_pos hb)
public theorem r_div2_le {a b : Rat} (h : a ≤ b) : a / 2 ≤ b / 2 :=
  r_div_le h (r_nlt 0 2 rfl)
public theorem r_div2_nn {a : Rat} (h : 0 ≤ a) : 0 ≤ a / 2 := rat_div_nonneg h (r_nlt 0 2 rfl)
public theorem r_n0 (n : Nat) : (0 : Rat) ≤ OfNat.ofNat n := @r_nn n
public theorem r_abs_tri_sub (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  rw [← r_sub_add a b c]; exact rat_abs_add_le _ _
public theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.mul_comm a, r_sub_mul, Rat.mul_comm b, Rat.mul_comm c]
public theorem r_one_sub_mul (c x : Rat) : x - c * x = (1 - c) * x := by
  rw [r_sub_mul, Rat.one_mul]
public theorem p2_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  r_tr (r_tr (r_mr hx hy0) (r_ml hy (r_tr hx0 hx))) (pow2Z_add a b ▸ p2_le hc)
public theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
public theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
public theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
public theorem one_add_4u_nn : 0 ≤ 1 + 4 * u64 :=
  r_an (by decide) (r_mn (by decide) r_u64_nn)
public theorem rat_fle (a b c d : Nat)
    (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) (hd : (0 : Rat) < (OfNat.ofNat d : Rat))
    (h : a * d ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) := by
  rw [rat_div_le_iff hb, rat_div_mul_assoc, rat_le_div_iff hd]
  have hn : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul] at hn; exact hn
public theorem rat_mul_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : (a * b) / a = b := by
  rw [Rat.mul_comm a b, rat_mul_div_cancel_right ha]
public theorem rat_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : a * (b / a) = b := by
  rw [Rat.div_def, rat_mul_left_comm, Rat.mul_inv_cancel a ha, Rat.mul_one]
public theorem rat_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  have hinv : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by
    by_cases hb : b = 0
    · subst hb; rw [Rat.zero_mul, Rat.inv_zero, Rat.zero_mul]
    · by_cases hd : d = 0
      · subst hd; rw [Rat.mul_zero, Rat.inv_zero, Rat.mul_zero]
      · have hbd : b * d ≠ 0 := fun h => hb (by
          have := congrArg (· * d⁻¹) h
          rwa [Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one, Rat.zero_mul] at this)
        have h1 : (b * d) * (b⁻¹ * d⁻¹) = 1 := by
          rw [Rat.mul_assoc b d, rat_mul_left_comm d b⁻¹, ← Rat.mul_assoc b b⁻¹,
            Rat.mul_inv_cancel b hb, Rat.one_mul, Rat.mul_inv_cancel d hd]
        have h2 := congrArg ((b * d)⁻¹ * ·) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbd, Rat.one_mul, Rat.mul_one] at h2
        exact h2.symm
  rw [Rat.div_def, Rat.div_def, Rat.div_def, hinv, Rat.mul_assoc a b⁻¹,
    rat_mul_left_comm b⁻¹ c d⁻¹, ← Rat.mul_assoc a c]
public theorem rat_div_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  rw [Rat.div_def, Rat.div_def]
  have h1 := congrArg (· * b⁻¹ * d⁻¹) h
  rw [rat_mul_right_comm a d b⁻¹, Rat.mul_assoc (a * b⁻¹), Rat.mul_inv_cancel d hd, Rat.mul_one,
    Rat.mul_assoc c b b⁻¹, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
  exact h1
public theorem rat_f_mul_i (a b c p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) * (OfNat.ofNat c : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hn : (((a * c * q : Nat) : Rat)) = ((p * b : Nat) : Rat) :=
    congrArg (fun k : Nat => (k : Rat)) h
  simp only [Rat.natCast_mul] at hn
  change (OfNat.ofNat a : Rat) * (OfNat.ofNat c : Rat) * (OfNat.ofNat q : Rat) =
    (OfNat.ofNat p : Rat) * (OfNat.ofNat b : Rat) at hn
  have h1 := congrArg (· * (OfNat.ofNat b : Rat)⁻¹ * (OfNat.ofNat q : Rat)⁻¹) hn
  rw [rat_mul_right_comm _ (OfNat.ofNat q : Rat) (OfNat.ofNat b : Rat)⁻¹,
    Rat.mul_assoc _ (OfNat.ofNat q : Rat) (OfNat.ofNat q : Rat)⁻¹,
    Rat.mul_inv_cancel _ hq, Rat.mul_one,
    Rat.mul_assoc (OfNat.ofNat p : Rat), Rat.mul_inv_cancel _ hb, Rat.mul_one] at h1
  rw [rat_div_mul_assoc, Rat.div_def, Rat.div_def]; exact h1
public theorem rat_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, ← Rat.add_assoc,
    Rat.add_assoc (a * a), ← Rat.mul_one (a * b), ← Rat.mul_add, Rat.mul_comm (a * b),
    rat_nadd 1 1 2 rfl, ← Rat.mul_assoc 2 a b]
public theorem p2_le_inv_p2 (a : Int) (k : Nat) (h : decide (a + (k : Int) ≤ 0) = true) :
    pow2Z a ≤ 1 / ((2 ^ k : Nat) : Rat) := by
  have hk : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)
  rw [rat_le_div_iff hk, ← pow2Z_ofNat_eq k, ← pow2Z_add]; exact p2_le_one h
public theorem pow2Z_sum3_le_eq (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e ≤ pow2Z e' := by
  have h := rat_add_le_left (pow2Z e + pow2Z e + pow2Z e) (Rat.le_of_lt (pow2Z_pos e))
  rw [Rat.add_zero, pow2Z_sum4 e e' he] at h; exact h
public theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
public theorem r_div_le_mul_of_ge {x d c : Rat} (hx : 0 ≤ x) (hd : 0 < d)
    (h1 : 1 ≤ c * d) : x / d ≤ c * x := by
  rw [rat_div_le_iff hd, show c * x * d = (c * d) * x by ac_rfl]; exact r_le_scale h1 hx
public theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_inv_mul_inv hb hd]; ac_rfl
public theorem r_one_sub_q (a b c : Nat) (h : (Nat.ble 1 b && (a + c == b)) = true) :
    (1 : Rat) - OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (1 : Rat) - (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat)
  have hsum : (c : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = 1 := by
    rw [← r_add_div, ← Rat.natCast_add, Nat.add_comm, beq_iff_eq.mp heq,
      Rat.div_def, Rat.mul_inv_cancel _ (r_nat_ne hb)]
  rw [← hsum, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
public theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
public theorem r_qeq (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  have h12 := beq_iff_eq.mp heq
  exact r_eq_of_le_le
    (r_qle a b c d (Bool.and_eq_true_iff.mpr ⟨h1, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩,
      Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
public theorem r_qmul_n_le_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && Nat.ble (a * c * f) (e * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle (a * c) b e f h
public theorem r_qmul_n_le (a b c d : Nat) (h : (Nat.ble 1 b && Nat.ble (a * c) (d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle_n (a * c) b d h
public theorem r_le_of_mul_pos_left {s x y : Rat} (hs : 0 < s) (h : s * x ≤ s * y) : x ≤ y := by
  have h1 := r_ml h (rat_div_nonneg (r_n0 1) hs)
  have hne := r_ne_of_pos hs
  rwa [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, ← Rat.mul_assoc,
    Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.one_mul] at h1
public theorem r_sq_add_le (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have h0 := ratSq_nonneg (a - b)
  have h2m : ∀ x : Rat, 2 * x = x + x := fun x => by
    rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
  have heq : 2 * ratSq a + 2 * ratSq b = ratSq (a + b) + ratSq (a - b) := by
    unfold ratSq
    rw [Rat.add_mul a b, Rat.mul_add a, Rat.mul_add b, r_sub_mul a b, r_mul_sub a, r_mul_sub b,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      show a * a + a * b + (b * a + b * b) + (a * a + -(a * b) + (-(b * a) + b * b)) =
        (a * a + a * a) + (b * b + b * b) + ((a * b + -(a * b)) + (b * a + -(b * a))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, h2m, h2m]
  rw [heq]; exact r_le_add_r h0
public theorem p2_nat_mul_le (c k : Nat) (a b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + a ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * pow2Z a ≤ pow2Z b := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact p2_mul_le r_nn (Rat.le_of_lt (pow2Z_pos a)) hc Rat.le_refl hab
public theorem r_dim_eta {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * eta64 ≤ pow2Z (-1055) :=
  p2_mul_le r_nn r_eta_nn (r_dim20 hd) Rat.le_refl rfl
public theorem r_dim_u64 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * u64 ≤ pow2Z (-33) :=
  p2_mul_le r_nn r_u64_nn (r_dim20 hd) Rat.le_refl rfl
public theorem p2_sum_le {x y : Rat} {a b k c : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) (hc : decide (k + 1 ≤ c) = true) :
    x + y ≤ pow2Z c := by
  have h3 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one, r_two_mul]
  exact r_tr (h3 ▸ r_add_le (r_tr hx (p2_le ha)) (r_tr hy (p2_le hb))) (p2_le hc)
public theorem pow2Z_sum2_le {a b : Rat} {e c : Int} (hc : e + 1 = c)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) :
    a + b ≤ pow2Z c := by
  rw [← hc, pow2Z_add_one, ← rat_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
  exact r_add_le ha hb
public theorem r_add3_le {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add_le (r_add_le h1 h2) h3
public theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
public theorem r_round_hi_le {x y B : Rat} (hxB : x ≤ B)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ (1 + 4 * u64) * B + 4 * eta64 := by
  rw [r_one_add_mul] at hy; exact r_tr hy (r_ar (r_ml hxB one_add_4u_nn))
public theorem rat_f_add (a b c d p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hd : (OfNat.ofNat d : Rat) ≠ 0)
    (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : (a * d + c * b) * q = p * (b * d)) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hbd : (OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat) ≠ 0 := fun hz =>
    hb (by have := congrArg (· * (OfNat.ofNat d : Rat)⁻¹) hz
           rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hd, Rat.mul_one, Rat.zero_mul] at this)
  have hrat : ((OfNat.ofNat a : Rat) * (OfNat.ofNat d : Rat) +
      (OfNat.ofNat c : Rat) * (OfNat.ofNat b : Rat)) * (OfNat.ofNat q : Rat) =
      (OfNat.ofNat p : Rat) * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat)) := by
    have hn : (((a * d + c * b) * q : Nat) : Rat) = ((p * (b * d) : Nat) : Rat) :=
      congrArg (fun k : Nat => (k : Rat)) h
    simp only [Rat.natCast_mul, Rat.natCast_add] at hn; exact hn
  have hsum : (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      ((OfNat.ofNat a : Rat) * (OfNat.ofNat d : Rat) +
        (OfNat.ofNat c : Rat) * (OfNat.ofNat b : Rat)) /
        ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat)) := by
    have hinv : ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ =
        (OfNat.ofNat b : Rat)⁻¹ * (OfNat.ofNat d : Rat)⁻¹ := by
      have h1 := rat_div_mul_div 1 (OfNat.ofNat b : Rat) 1 (OfNat.ofNat d : Rat)
      rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
        Rat.one_mul] at h1
      exact h1.symm
    rw [Rat.div_def, Rat.div_def, Rat.div_def, hinv, Rat.add_mul,
      Rat.mul_assoc (OfNat.ofNat a : Rat),
      rat_mul_left_comm (OfNat.ofNat d : Rat) (OfNat.ofNat b : Rat)⁻¹,
      Rat.mul_inv_cancel _ hd, Rat.mul_one, Rat.mul_assoc (OfNat.ofNat c : Rat),
      ← Rat.mul_assoc (OfNat.ofNat b : Rat), Rat.mul_inv_cancel _ hb, Rat.one_mul]
  rw [hsum]
  have hmul := congrArg (· * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ *
    (OfNat.ofNat q : Rat)⁻¹) hrat
  rw [rat_mul_right_comm _ (OfNat.ofNat q : Rat) ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹,
    Rat.mul_assoc _ (OfNat.ofNat q : Rat) (OfNat.ofNat q : Rat)⁻¹,
    Rat.mul_inv_cancel _ hq, Rat.mul_one,
    Rat.mul_assoc (OfNat.ofNat p : Rat), Rat.mul_inv_cancel _ hbd, Rat.mul_one] at hmul
  rwa [Rat.div_def, Rat.div_def]
public theorem rat_i_mul_f (c a b p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    (OfNat.ofNat c : Rat) * ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i a b c p q hb hq h
public theorem p2_le_frac (a : Int) (k num den : Nat)
    (h1 : decide (a + (k : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ k)) = true) :
    pow2Z a ≤ OfNat.ofNat (α := Rat) num / OfNat.ofNat den := by
  have ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp h2
  refine r_tr (p2_le_inv_p2 a k h1) ?_
  change (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ (num : Rat) / (den : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)),
    show (num : Rat) / (den : Rat) * ((2 ^ k : Nat) : Rat) =
      ((num : Rat) * ((2 ^ k : Nat) : Rat)) / (den : Rat) by
        rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), Rat.one_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_div_add_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [Rat.div_def (a * d + c * b), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
    ← r_div_mul_div hb hd, r_div_self hd, Rat.mul_one, Rat.mul_comm b d,
    ← r_div_mul_div hd hb, r_div_self hb, Rat.mul_one]
public theorem r_qmul_q_le (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && Nat.ble (a * c * f) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) ≤
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) ≤ (e : Rat) / (f : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qle (a * c) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, hle⟩)
public theorem r_qmul_q_le_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * c) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) ≤ OfNat.ofNat e := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) ≤ (e : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qle_n (a * c) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), hle⟩)
public theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
public theorem r_nsub_q (c a b e : Nat) (h : (Nat.ble 1 b && (e + a == c * b)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) c =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b := by
    change (c : Rat) = (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
    exact (r_qeq_n (e + a) b c (Bool.and_eq_true_iff.mpr ⟨hb, heq⟩)).symm
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
public theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq_n (a * c) b d h
public theorem r_qmul_q_n (a b c d e : Nat)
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
public theorem r_qmul_n_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && (a * c * f == e * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq (a * c) b e f h
public theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq (a * c) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, heq⟩)
public theorem r_eta_mul_le_p2 (c k : Nat) (b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + (-1075) ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * eta64 ≤ pow2Z b := p2_nat_mul_le c k (-1075) b hck hab
public theorem p2_sum1 {x y : Rat} {a b : Int} (k : Int) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) : x + y ≤ pow2Z (k + 1) :=
  p2_sum_le (k := k) hx hy ha hb (decide_eq_true (Int.le_refl _))
public theorem regime_M_r_le_421 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 := by
  have hp20 := r_dim20 R.hDims.2.2.2
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
    p2_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 rfl
  have hpXB : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 420 := by
    rw [Rat.mul_assoc]; exact p2_mul_le r_nn (r_mn R.hMX R.hMβ) hp20 hXB rfl
  unfold BwenBoxRegime.M_r
  exact p2_sum_le (k := 420) R.hNoOverflow.2.1 hpXB rfl rfl rfl
public theorem pow2Z_sum4_le {a b c d : Rat} {e e2 : Int} (he2 : e + 2 = e2)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) (hc : c ≤ pow2Z e) (hd : d ≤ pow2Z e) :
    a + b + c + d ≤ pow2Z e2 := by
  have h1 := pow2Z_sum2_le rfl ha hb
  have h2 := pow2Z_sum2_le rfl hc hd
  have h3 := pow2Z_sum2_le (c := e2) (by rw [Int.add_assoc, show (1 : Int) + 1 = 2 from rfl, he2])
    h1 h2
  rwa [Rat.add_assoc (a + b) c d]
public theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at this
public theorem rat_sub_le_l (c : Rat) {a b : Rat} (h : b ≤ a) : c - a ≤ c - b :=
  r_sub_le Rat.le_refl h
public theorem rat_sub_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a - c ≤ b - c :=
  r_sub_le h Rat.le_refl
public theorem r_eta_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-1075) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * eta64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact r_tr (p2_mul_le (c := (k : Int) + (-1075)) r_nn r_eta_nn hc Rat.le_refl
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
public theorem r_u64_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-53) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact r_tr (p2_mul_le (c := (k : Int) + (-53)) r_nn r_u64_nn hc u64_le_pow2Z_z
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
public theorem rat_u64_le_quarter : u64 ≤ 1 / 4 :=
  r_tr u64_le_pow2Z_z (p2_le_frac (-53) 2 1 4 rfl rfl)
public theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qeq (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, heq⟩)
public theorem r_qadd_q_le (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      Nat.ble ((a * d + c * b) * f) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d ≤
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) ≤ (e : Rat) / (f : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qle (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, hle⟩)
public theorem r_qadd_q_le_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d + c * b) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d ≤ OfNat.ofNat e := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) ≤ (e : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qle_n (a * d + c * b) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), hle⟩)
public theorem r_qadd_n (a b c e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  rw [Rat.add_comm]; exact r_nadd_q c a b e h
public theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
public theorem r_dim1_21 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) + 1 ≤ pow2Z 21 :=
  p2_sum1 20 (r_dim20 hd) (p2_one_le (b := 20) rfl) rfl rfl
public theorem pow2Z_sum3_le {a b c : Rat} {e e2 : Int} (he2 : e + 2 = e2)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) (hc : c ≤ pow2Z e) :
    a + b + c ≤ pow2Z e2 := by
  have h := pow2Z_sum4_le (d := 0) he2 ha hb hc (Rat.le_of_lt (pow2Z_pos e))
  rwa [Rat.add_zero] at h
public theorem r_nearest_nn {x : Rat} {z : BitVec 64}
    (hx : 0 ≤ x) (hnear : IsNearestF64 x z) : 0 ≤ f64ValRat z := by
  by_cases hlt : f64ValRat z < 0
  · exfalso
    have h0 := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, rat_zero_sub, rat_abs_neg, r_abs_nn hx] at h0
    have hneg : f64ValRat z - x < 0 := by
      have h := rat_sub_le_l (f64ValRat z) hx; rw [rat_sub_zero] at h
      exact r_le_lt h hlt
    have hnotnn : ¬ 0 ≤ f64ValRat z - x := Rat.not_le.mpr hneg
    rw [rat_abs_eq, ite_eq_right hnotnn, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg] at h0
    have hle := rat_sub_le_r x h0
    rw [Rat.add_sub_cancel, Rat.sub_self] at hle
    have hpos : 0 < -f64ValRat z := by
      have h := r_sub_pos hlt; rwa [rat_zero_sub] at h
    exact Rat.not_le.mpr hpos hle
  · exact rat_le_of_not_lt hlt
public theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := rat_sub_le_r b h; rwa [Rat.add_comm b c, Rat.add_sub_cancel] at h1
public theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := rat_sub_le_r a h; rwa [Rat.sub_self] at h1
public theorem u64_4_le_16 : 4 * u64 ≤ (1 : Rat) / 16 := r_u64_le_frac 4 2 1 16 rfl rfl rfl
public theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 := r_u64_le_frac 4 2 1 8 rfl rfl rfl
public theorem r_qsub_n (a b c e : Nat) (h : (Nat.ble 1 b && (e + c * b == a)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b - OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) a / OfNat.ofNat b =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat c := by
    rw [r_qadd_n e b c a (Bool.and_eq_true_iff.mpr ⟨hb, by
      rw [Nat.add_comm]; exact heq⟩)]
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
public theorem r_dim1_u64 {d : Nat} (hd : d ≤ bwenMaxDim) :
    ((d : Rat) + 1) * u64 ≤ pow2Z (-32) :=
  p2_mul_le (r_an r_nn r_nn) r_u64_nn (r_dim1_21 hd) Rat.le_refl rfl
public theorem r_one_sub_round_ge_3_4 {x y : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8)
    (hy : 1 - x - 4 * u64 * (1 - x) - 4 * eta64 ≤ y) : (3 : Rat) / 4 ≤ y := by
  have hx1 : 0 ≤ 1 - x := r_sub_nn (r_tr hx (r_qle_n 1 8 1 rfl))
  have h1 : 4 * u64 * (1 - x) ≤ 1 / 16 := by
    have := r_tr (r_mr u64_4_le_16 hx1) (r_ml (r_sub_le_self hx0) (r_qnn 1 16 rfl))
    rwa [Rat.mul_one] at this
  have h2 : 4 * eta64 ≤ 1 / 16 := r_eta_le_frac 4 2 1 16 rfl rfl rfl
  have h3 : (3 : Rat) / 4 ≤ 1 - x - 4 * u64 * (1 - x) - 4 * eta64 := by
    have h4 := r_sub_le (r_sub_le (r_sub_le (Rat.le_refl (a := (1 : Rat))) hx) h1) h2
    have h5 : (1 : Rat) - 1 / 8 - 1 / 16 - 1 / 16 = 3 / 4 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        Rat.add_assoc, ← Rat.neg_add, ← Rat.neg_add, r_qadd_q 1 16 1 16 1 8 rfl,
        r_qadd_q 1 8 1 8 1 4 rfl, ← Rat.sub_eq_add_neg, r_nsub_q 1 1 4 3 rfl]
    rwa [h5] at h4
  exact r_tr h3 hy
public theorem one_add_4u_le_2 : 1 + 4 * u64 ≤ 2 := by
  have h := r_al (c := 1) u64_4_le_one_div_8
  rw [r_nadd_q 1 1 8 9 rfl] at h
  exact r_tr h (r_qle_n 9 8 2 rfl)

end Kit

open Kit

private theorem r_zero_div (a : Rat) : 0 / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]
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

private theorem pow2Z_4eta_le (e : Int) (h : ((-1073 : Int) ≤ e)) : 4 * eta64 ≤ pow2Z e := by
  have h1 : (4 : Rat) * eta64 = pow2Z (-1073) := by
    unfold eta64; exact pow2Z_mul_pow2_nat 2 (-1075) (-1073) rfl
  rw [h1]; exact pow2Z_le_of_le h

private theorem pow2Z_8eta_le (e : Int) (h : ((-1072 : Int) ≤ e)) : 8 * eta64 ≤ pow2Z e := by
  have h1 : (8 : Rat) * eta64 = pow2Z (-1072) := by
    unfold eta64; exact pow2Z_mul_pow2_nat 3 (-1075) (-1072) rfl
  rw [h1]; exact pow2Z_le_of_le h

private theorem expMask_ne_true {a : BitVec 64} (ha : f64IsFinite a = true) :
    decide ((a &&& 9218868437227405312#64) ≠ 9218868437227405312#64) = true :=
  decide_eq_true ((f64IsFinite_iff_expMask a).mp ha)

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

namespace Kit

public theorem regime_res_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j); unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p =>
      R.M_X * R.M_β) :=
      finSum_le fun j => by
        rw [rat_abs_mul]
        have hβ : (β j).abs ≤ R.M_β := by
          have ⟨hlB, hhB⟩ := R.hbox j
          rw [rat_abs_le_iff] at hlB hhB ⊢
          exact ⟨Rat.le_trans hlB.1 (hBox j).1, Rat.le_trans (hBox j).2 hhB.2⟩
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβ
    rw [finSum_const, ← Rat.mul_assoc] at hb
    exact Rat.le_trans ha hb
  exact Rat.le_trans h1 (r_add_le (R.hy i) h2)

public theorem fmul_one_exact {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hxAbs : (f64ValRat x).abs ≤ pow2Z 950)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d x)) y) :
    f64IsFinite y = true ∧ f64ValRat y = f64ValRat x := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow f64IsFinite_one hxF
  have heq : y = f64Mul 0x3FF0000000000000#64 x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
  have h1x : (f64ValRat 0x3FF0000000000000#64 * f64ValRat x).abs ≤ pow2Z 950 := by
    rw [f64ValRat_one, Rat.one_mul]; exact hxAbs
  have hyFin : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h1x (by decide))
  have h := (fmul_isNearestF64 f64IsFinite_one hxF hyFin).2 x hxF
  rw [f64ValRat_one, Rat.one_mul, Rat.sub_self, show (0 : Rat).abs = 0 by decide,
    rat_abs_le_iff] at h
  refine ⟨heq ▸ hyFin, ?_⟩
  rw [heq]
  have hle : f64ValRat (f64Mul 0x3FF0000000000000#64 x) ≤ f64ValRat x := by
    have h1 := rat_add_le_right (f64ValRat x) h.2
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h1
  have hge : f64ValRat x ≤ f64ValRat (f64Mul 0x3FF0000000000000#64 x) := by
    have h1 := rat_add_le_right (f64ValRat x) h.1
    rwa [Rat.sub_add_cancel, show (-0 : Rat) + f64ValRat x = f64ValRat x from Rat.zero_add _] at h1
  exact Rat.le_antisymm hle hge

end Kit

/-! ## 2. Scalar Outward-Rounding Completeness WP Proofs (`9` Functions) -/

public theorem f64_add_lo_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64AddLoCompSpec xs m Q X → Func.wp Γ f64_add_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  dsimp only [Func.wp, f64_add_lo_body]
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
  dsimp only [Func.wp, f64_add_hi_body]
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
  dsimp only [Func.wp, f64_sub_lo_body]
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := lo_self_of_eq (show f64ValRat a - f64ValRat b = f64ValRat a by
      rw [hb0, rat_sub_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := lo_self_of_eq
        (show f64ValRat a - f64ValRat b = f64ValRat (b ^^^ 9223372036854775808#64) by
          rw [f64ValRat_neg, ha0, rat_zero_sub])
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
  dsimp only [Func.wp, f64_sub_hi_body]
  fsteps_straight; apply wp_unroll_group; intro _ _
  refine wp_jnz_t (expMask_ne_true ha) ?_; fsteps_straight
  refine wp_jnz_t (expMask_ne_true hb) ?_; fsteps_straight
  refine wp_jnz_split (fun hb0B => ?_) (fun _ => ?_)
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hb0B
    have ⟨hlo, hhi⟩ := hi_self_of_eq (show f64ValRat a - f64ValRat b = f64ValRat a by
      rw [hb0, rat_sub_zero])
    exact hQ a ha hlo hhi
  · fsteps_straight
    refine wp_jnz_split (fun ha0B => ?_) (fun _ => ?_)
    · fsteps_straight
      have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp ha0B
      have ⟨hlo, hhi⟩ := hi_self_of_eq
        (show f64ValRat a - f64ValRat b = f64ValRat (b ^^^ 9223372036854775808#64) by
          rw [f64ValRat_neg, ha0, rat_zero_sub])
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
  dsimp only [Func.wp, f64_mul_lo_body]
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
  dsimp only [Func.wp, f64_mul_hi_body]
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
  dsimp only [Func.wp, f64_div_lo_body]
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
  dsimp only [Func.wp, f64_div_hi_body]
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
  dsimp only [Func.wp, f64_sqrt_hi_body]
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

private theorem one_add_8u_le_2 : 1 + 8 * u64 ≤ 2 :=
  r_tr one_add_8u_le_3_2 (r_qle_n 3 2 2 rfl)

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
  dsimp only [Func.wp, iv_norm_dot_err_hi_body]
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
  dsimp only [Func.wp, iv_norm_enclose_pair_body]
  fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (fperm% hm)) ?_; fsteps_straight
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
      r_tr (r_abs_sub_le_exp _ _) h900Sum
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
    obtain ⟨hSt1, hm1⟩ := store_f64_cell64 (a := loPtr) (v0 := s0) vLo (fperm% hm)
    refine ⟨hSt1, ?_⟩; fsteps_straight
    obtain ⟨hSt2, hm2⟩ := store_f64_cell64 (a := hiPtr) (v0 := a20) vHi (fperm% hm1)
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
      r_tr (r_abs_sub_le_exp _ _) (r_al ((r_abs_nn herrNN).symm ▸ hUb))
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
        obtain ⟨hSt1, hm1⟩ := store_f64_cell64 (a := loPtr) (v0 := s0) vLo (fperm% hm)
        refine ⟨hSt1, ?_⟩; fsteps_straight
        obtain ⟨hSt2, hm2⟩ := store_f64_cell64 (a := hiPtr) (v0 := a20) vHi (fperm% hm1)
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
