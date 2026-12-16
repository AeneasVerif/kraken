/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotNormComp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotCompBase
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Iv64DotComp`: Dot/Norm Completeness & `dualGapIv64Cert` (`<= std3`)

Verifies completeness contracts for `iv_dot_f64` and `iv_norm2_sq_f64` and assembles the full
18-function `dualGapIv64Cert : SegCert [] iv64Fns dualGapIv64Specs`, reusing `Proofs.Iv64.*_wp`
verbatim for every `Or.inl` branch.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model


/-! ## 2. `iv_dot_f64` & `iv_norm2_sq_f64` Completeness WP Proofs -/

private def dotComp4Inv (as bs : List (BitVec 64)) (n4 : Nat) (A B : Rat)
    (s0 s1 s2 s3 a0 a1 a2 a3 i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧ f64IsFinite s2 = true ∧ f64IsFinite s3 = true ∧
  f64IsFinite a0 = true ∧ f64IsFinite a1 = true ∧ f64IsFinite a2 = true ∧ f64IsFinite a3 = true ∧
  let q := i.toNat / 4
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let E0 := (List.range q).foldl (fun acc k => acc + prodR (4 * k)) 0
  let A0 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k)).abs) 0
  let E1 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 1)) 0
  let A1 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 1)).abs) 0
  let E2 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 2)) 0
  let A2 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 2)).abs) 0
  let E3 := (List.range q).foldl (fun acc k => acc + prodR (4 * k + 3)) 0
  let A3 := (List.range q).foldl (fun acc k => acc + (prodR (4 * k + 3)).abs) 0
  let d := if q = 0 then 0 else q - 1
  (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) d - 1) * A0 ∧
  (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) d - 1) * A1 ∧
  (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) d - 1) * A2 ∧
  (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) d - 1) * A3 ∧
  ratPow (1 - u64) d * A0 ≤ f64ValRat a0 ∧ f64ValRat a0 ≤ ratPow (1 + u64) d * A0 ∧
  ratPow (1 - u64) d * A1 ≤ f64ValRat a1 ∧ f64ValRat a1 ≤ ratPow (1 + u64) d * A1 ∧
  ratPow (1 - u64) d * A2 ≤ f64ValRat a2 ∧ f64ValRat a2 ≤ ratPow (1 + u64) d * A2 ∧
  ratPow (1 - u64) d * A3 ≤ f64ValRat a3 ∧ f64ValRat a3 ≤ ratPow (1 + u64) d * A3 ∧
  A0 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64) ∧
  A1 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64) ∧
  A2 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64) ∧
  A3 ≤ (q : Rat) * ((1 + u64) * (A * B) + eta64)

private def dotCompTailInv (as bs : List (BitVec 64)) (n : Nat) (A B : Rat)
    (s abs_s j : BitVec 64) : Prop :=
  j.toNat ≤ n ∧ f64IsFinite s = true ∧ f64IsFinite abs_s = true ∧
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  let Sp := (List.range j.toNat).foldl (fun acc k => acc + prodR k) 0
  let P := (List.range j.toNat).foldl (fun acc k => acc + (prodR k).abs) 0
  let d := if j.toNat = 0 then 0 else j.toNat - 1
  (f64ValRat s - Sp).abs ≤ (ratPow (1 + u64) d - 1) * P ∧
  ratPow (1 - u64) d * P ≤ f64ValRat abs_s ∧
  f64ValRat abs_s ≤ ratPow (1 + u64) d * P ∧
  P ≤ (j.toNat : Rat) * ((1 + u64) * (A * B) + eta64)


private theorem dotComp_rump_prebounds {n : Nat} {s abs_s : BitVec 64} {A B : Rat}
    {as bs : List (BitVec 64)}
    (_hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (_hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (hsErr : (f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0).abs ≤
      (ratPow (1 + u64) (n - 1) - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0)
    (haLo : ratPow (1 - u64) (n - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤ f64ValRat abs_s)
    (haHi : f64ValRat abs_s ≤ ratPow (1 + u64) (n - 1) * (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0)
    (hPbd : (List.range n).foldl (fun acc k =>
        acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      (n : Rat) * ((1 + u64) * (A * B) + eta64)) :
    0 ≤ f64ValRat abs_s ∧
    f64ValRat abs_s ≤ (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 ∧
    (f64ValRat s).abs ≤ (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
  have h1uSmall : 1 + u64 ≤ (6 : Rat) / 5 := by
    have hu8 : u64 ≤ 1 / 8 := pow2Z_neg_3_eq ▸ pow2Z_le_of_le (by decide)
    have h18 := rat_add_le_l (1 : Rat) hu8
    rw [rat_i_add_f 1 1 8 9 8 (by decide) (by decide) rfl] at h18
    exact Rat.le_trans h18 (rat_fle 9 8 6 5 (by decide) (by decide) (by decide))
  have hpSmall : ratPow (1 + u64) (n - 1) ≤ (5 : Rat) / 4 :=
    ratPow_one_add_u64_le_5_4 (Nat.le_trans (Nat.sub_le n 1) hnM)
  have hba := foldl_range_sum_abs_le_c
    (fun idx => f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))) n
  have hPnn := hba.1
  have habsNN : 0 ≤ f64ValRat abs_s :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg one_sub_u64_nn (n - 1)) hPnn) haLo
  have hPmul : (5 / 4 : Rat) * (List.range n).foldl (fun acc k =>
      acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
    have hm2 := Rat.mul_le_mul_of_nonneg_left hPbd (rat_f_nn 5 4 (by decide))
    rw [Rat.mul_add, Rat.mul_add] at hm2
    have h1 : (5 / 4 : Rat) * ((n : Rat) * ((1 + u64) * (A * B))) ≤
        (3 / 2) * ((n : Rat) * A * B) := by
      have ha : (5 / 4 : Rat) * ((n : Rat) * ((1 + u64) * (A * B))) =
          ((5 / 4 : Rat) * (1 + u64)) * ((n : Rat) * A * B) := by
        rw [Rat.mul_assoc (n : Rat), rat_mul_left_comm (n : Rat) (1 + u64),
          ← Rat.mul_assoc (n : Rat), ← Rat.mul_assoc (5 / 4 : Rat)]
      rw [ha]
      have hc : (5 / 4 : Rat) * (1 + u64) ≤ 3 / 2 := by
        have h := Rat.mul_le_mul_of_nonneg_left h1uSmall (rat_f_nn 5 4 (by decide))
        rwa [rat_fmul 5 4 6 5 3 2 (by decide) (by decide) (by decide) rfl] at h
      exact Rat.mul_le_mul_of_nonneg_right hc
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0)
    have h2 : (5 / 4 : Rat) * ((n : Rat) * eta64) ≤ 2 * (n : Rat) * eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 5 4 2 (by decide) (by decide))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos))
      rwa [← Rat.mul_assoc 2] at h
    exact Rat.le_trans hm2 (rat_add_le_add h1 h2)
  have hmA := Rat.mul_le_mul_of_nonneg_right hpSmall hPnn
  have htri := rat_abs_sub_add_le (f64ValRat s)
    ((List.range n).foldl (fun acc k =>
      acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0)
  have hsumS := rat_add_le_add hsErr hba.2
  rw [rat_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at hsumS
  exact ⟨habsNN, Rat.le_trans haHi (Rat.le_trans hmA hPmul),
    Rat.le_trans htri (Rat.le_trans hsumS (Rat.le_trans hmA hPmul))⟩

private theorem rat_le_17_16_of_4u {x y e : Rat} (hy : 0 ≤ y)
    (h : x ≤ y + 4 * u64 * y + e) : x ≤ (17 / 16 : Rat) * y + e := by
  have hm := Rat.mul_le_mul_of_nonneg_right four_u64_le_16 hy
  have h1 := rat_add_le_r e (rat_add_le_l y hm)
  rw [rat_self_add_mul (1 / 16 : Rat) y, rat_i_add_f 1 1 16 17 16 (by decide) (by decide) rfl] at h1
  exact Rat.le_trans h h1

private theorem rat_le_9_8_of_4u {x y e : Rat} (hy : 0 ≤ y)
    (h : x ≤ y + 4 * u64 * y + e) : x ≤ (9 / 8 : Rat) * y + e := by
  have hm := Rat.mul_le_mul_of_nonneg_right four_u64_le_8 hy
  have h1 := rat_add_le_r e (rat_add_le_l y hm)
  rw [rat_self_add_mul (1 / 8 : Rat) y, rat_i_add_f 1 1 8 9 8 (by decide) (by decide) rfl] at h1
  exact Rat.le_trans h h1

/-- Helper discharging the Rump scalar chain at the end of `iv_dot_f64_comp_wp`. -/
private theorem dotComp_rump_chain_bounds {n : Nat} {A B : Rat}
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi c_abs_hi n_eta_hi err_hi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (_hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (habsNN : 0 ≤ f64ValRat abs_s)
    (habsBd : f64ValRat abs_s ≤ (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64)
    (hsAbsBd : (f64ValRat s).abs ≤ (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64)
    (hnuGe : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (hnuLe : f64ValRat nu_hi ≤ (n : Rat) * u64 + 4 * u64 * ((n : Rat) * u64) + 4 * eta64)
    (h2nuLe : f64ValRat two_nu_hi ≤
      2 * f64ValRat nu_hi + 4 * u64 * (2 * f64ValRat nu_hi) + 4 * eta64)
    (hdenGe : 1 - f64ValRat two_nu_hi - 4 * u64 * (1 - f64ValRat two_nu_hi) - 4 * eta64 ≤
      f64ValRat denom_lo)
    (hcoeffGe : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcoeffLe : f64ValRat coeff_hi ≤ f64ValRat nu_hi / f64ValRat denom_lo +
      4 * u64 * (f64ValRat nu_hi / f64ValRat denom_lo) + 4 * eta64)
    (hcabsGe : f64ValRat coeff_hi * f64ValRat abs_s ≤ f64ValRat c_abs_hi)
    (hcabsLe : f64ValRat c_abs_hi ≤ f64ValRat coeff_hi * f64ValRat abs_s +
      4 * u64 * (f64ValRat coeff_hi * f64ValRat abs_s) + 4 * eta64)
    (hnetaGe : (n : Rat) * (2 * eta64) ≤ f64ValRat n_eta_hi)
    (hnetaLe : f64ValRat n_eta_hi ≤ (n : Rat) * (2 * eta64) +
      4 * u64 * ((n : Rat) * (2 * eta64)) + 4 * eta64)
    (herrGe : f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤ f64ValRat err_hi)
    (herrLe : f64ValRat err_hi ≤ f64ValRat c_abs_hi + f64ValRat n_eta_hi +
      4 * u64 * (f64ValRat c_abs_hi + f64ValRat n_eta_hi) + 4 * eta64) :
    (3 : Rat) / 4 ≤ f64ValRat denom_lo ∧
    f64ValRat err_hi ≤ 7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64 ∧
    (f64ValRat s - f64ValRat err_hi).abs ≤ pow2Z 950 ∧
    (f64ValRat s + f64ValRat err_hi).abs ≤ pow2Z 950 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hnuLe33 : (n : Rat) * u64 ≤ pow2Z (-33) := n_mul_u64_le_33 hnM
  have hnuArgNN : 0 ≤ (n : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have he4Le : 4 * eta64 ≤ (1 / 8 : Rat) * ((n : Rat) * u64) := by
    have h1 : 4 * eta64 ≤ pow2Z (-56) :=
      pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide)
        (Rat.le_refl : eta64 ≤ pow2Z (-1075)) (by decide)
    have h2 : (1 / 8 : Rat) * u64 = pow2Z (-56) := by
      unfold u64; rw [← pow2Z_neg_3_eq, ← pow2Z_add]; rfl
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt u64_pos)
    rw [Rat.one_mul] at hm
    exact Rat.le_trans h1
      (h2 ▸ Rat.mul_le_mul_of_nonneg_left hm (rat_f_nn 1 8 (by decide)))
  have he4Le33 : 4 * eta64 ≤ pow2Z (-33) :=
    pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide)
      (Rat.le_refl : eta64 ≤ pow2Z (-1075)) (by decide)
  have hnuNN : 0 ≤ f64ValRat nu_hi := Rat.le_trans hnuArgNN hnuGe
  have hnuUp : f64ValRat nu_hi ≤ (5 / 4 : Rat) * ((n : Rat) * u64) := by
    have h1 := Rat.le_trans (rat_le_17_16_of_4u hnuArgNN hnuLe) (rat_add_le_l _ he4Le)
    rw [← Rat.add_mul, rat_fadd 17 16 1 8 19 16 (by decide) (by decide) (by decide) rfl] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (rat_fle 19 16 5 4 (by decide) (by decide) (by decide)) hnuArgNN)
  have h2nuTiny : f64ValRat two_nu_hi ≤ (1 : Rat) / 8 := by
    have h1 := rat_le_17_16_of_4u (Rat.mul_nonneg (by decide) hnuNN) h2nuLe
    have h2 : (17 / 16 : Rat) * (2 * f64ValRat nu_hi) ≤ 3 * pow2Z (-33) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hnuUp
        (Rat.mul_le_mul_of_nonneg_left hnuLe33 (rat_f_nn 5 4 (by decide))))
        (by decide : (0 : Rat) ≤ 2)
      have hmR : (2 : Rat) * ((5 / 4 : Rat) * pow2Z (-33)) = (5 / 2 : Rat) * pow2Z (-33) := by
        rw [← Rat.mul_assoc, rat_i_mul_f 2 5 4 5 2 (by decide) (by decide) rfl]
      rw [hmR] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (rat_f_nn 17 16 (by decide))
      have hm2R : (17 / 16 : Rat) * ((5 / 2 : Rat) * pow2Z (-33)) =
          (85 / 32 : Rat) * pow2Z (-33) := by
        rw [← Rat.mul_assoc, rat_fmul 17 16 5 2 85 32 (by decide) (by decide) (by decide) rfl]
      rw [hm2R] at hm2
      exact Rat.le_trans hm2
        (Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 85 32 3 (by decide) (by decide))
          (Rat.le_of_lt (pow2Z_pos (-33))))
    have h3 := Rat.le_trans h1 (rat_add_le_add h2 he4Le33)
    rw [show 3 * pow2Z (-33) + pow2Z (-33) = (3 + 1) * pow2Z (-33) by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 3 1 4 rfl] at h3
    exact Rat.le_trans h3
      (pow2Z_neg_3_eq ▸ pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide) Rat.le_refl
        (by decide))
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denom_lo := by
    have h1m : (7 / 8 : Rat) ≤ 1 - f64ValRat two_nu_hi := by
      have h := rat_sub_le_l (1 : Rat) h2nuTiny
      rwa [rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl] at h
    have h1mNN : 0 ≤ 1 - f64ValRat two_nu_hi :=
      Rat.le_trans (rat_f_nn 7 8 (by decide)) h1m
    have h4u := Rat.mul_le_mul_of_nonneg_right four_u64_le_16 h1mNN
    have hlo : (15 / 16 : Rat) * (1 - f64ValRat two_nu_hi) - 4 * eta64 ≤ f64ValRat denom_lo := by
      have hs := rat_sub_le_r (4 * eta64) (rat_sub_le_l (1 - f64ValRat two_nu_hi) h4u)
      rw [rat_sub_mul_self, rat_i_sub_f 1 1 16 15 16 (by decide) (by decide) rfl] at hs
      exact Rat.le_trans hs hdenGe
    have h15 : (15 / 16 : Rat) * (7 / 8) ≤ (15 / 16 : Rat) * (1 - f64ValRat two_nu_hi) :=
      Rat.mul_le_mul_of_nonneg_left h1m (rat_f_nn 15 16 (by decide))
    rw [rat_fmul 15 16 7 8 105 128 (by decide) (by decide) (by decide) rfl] at h15
    have he8 : 4 * eta64 ≤ 1 / 16 :=
      pow2Z_neg_4_eq ▸ pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide)
        (Rat.le_refl : eta64 ≤ pow2Z (-1075)) (by decide)
    have hs2 := rat_sub_le_sub h15 he8
    rw [rat_fsub 105 128 1 16 97 128 (by decide) (by decide) (by decide) rfl] at hs2
    exact Rat.le_trans (rat_fle 3 4 97 128 (by decide) (by decide) (by decide))
      (Rat.le_trans hs2 hlo)
  have hdenPos : 0 < f64ValRat denom_lo :=
    rat_lt_of_lt_of_le (rat_f_pos 3 4 (by decide) (by decide)) hden34
  have hcoeffNN : 0 ≤ f64ValRat coeff_hi :=
    Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeffGe
  have hcoeffBd : f64ValRat coeff_hi ≤ (5 / 2 : Rat) * ((n : Rat) * u64) := by
    have hd1 : f64ValRat nu_hi / f64ValRat denom_lo ≤ (4 / 3 : Rat) * f64ValRat nu_hi := by
      rw [rat_div_le_iff hdenPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hden34
        (Rat.mul_nonneg (rat_f_nn 4 3 (by decide)) hnuNN)
      have hmL : (4 / 3 : Rat) * f64ValRat nu_hi * (3 / 4) = f64ValRat nu_hi := by
        rw [rat_mul_right_comm, rat_fmul 4 3 3 4 1 1 (by decide) (by decide) (by decide) rfl,
          rat_div_one_eq, Rat.one_mul]
      rwa [hmL] at hm
    have h1 := rat_le_17_16_of_4u (rat_div_nonneg hnuNN hdenPos) hcoeffLe
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (Rat.le_trans hd1 (Rat.mul_le_mul_of_nonneg_left hnuUp (rat_f_nn 4 3 (by decide))))
      (rat_f_nn 17 16 (by decide))
    have h2R : (17 / 16 : Rat) * ((4 / 3 : Rat) * ((5 / 4 : Rat) * ((n : Rat) * u64))) =
        (85 / 48 : Rat) * ((n : Rat) * u64) := by
      rw [← Rat.mul_assoc (4 / 3 : Rat),
        rat_fmul 4 3 5 4 5 3 (by decide) (by decide) (by decide) rfl,
        ← Rat.mul_assoc (17 / 16 : Rat),
        rat_fmul 17 16 5 3 85 48 (by decide) (by decide) (by decide) rfl]
    rw [h2R] at h2
    have h3 := Rat.le_trans h1 (rat_add_le_add h2 he4Le)
    rw [← Rat.add_mul, rat_fadd 85 48 1 8 91 48 (by decide) (by decide) (by decide) rfl] at h3
    exact Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_right
      (rat_fle 91 48 5 2 (by decide) (by decide) (by decide)) hnuArgNN)
  have hSabNN : 0 ≤ (n : Rat) * u64 * ((n : Rat) * A * B) :=
    Rat.mul_nonneg hnuArgNN (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0)
  have hneNN : 0 ≤ (n : Rat) * eta64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  have hcabsProd : f64ValRat coeff_hi * f64ValRat abs_s ≤
      4 * (n : Rat) * u64 * ((n : Rat) * A * B) + (n : Rat) * eta64 := by
    have hm1 := rat_mul_le_mul hcoeffNN habsNN hcoeffBd habsBd
    rw [Rat.mul_add] at hm1
    have ht1 : (5 / 2 : Rat) * ((n : Rat) * u64) * ((3 / 2 : Rat) * ((n : Rat) * A * B)) ≤
        4 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have ha : (5 / 2 : Rat) * ((n : Rat) * u64) * ((3 / 2 : Rat) * ((n : Rat) * A * B)) =
          (15 / 4 : Rat) * ((n : Rat) * u64 * ((n : Rat) * A * B)) := by
        rw [Rat.mul_assoc (5 / 2 : Rat), rat_mul_left_comm ((n : Rat) * u64) (3 / 2 : Rat),
          ← Rat.mul_assoc (5 / 2 : Rat),
          rat_fmul 5 2 3 2 15 4 (by decide) (by decide) (by decide) rfl]
      rw [ha]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 15 4 4 (by decide) (by decide)) hSabNN
      rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 4] at h
    have h5nu : 5 * ((n : Rat) * u64) ≤ 1 := by
      have h := pow2Z_cmul_le (c := 5) (k := 3) (by decide) (by decide) hnuLe33
        (by decide : ((3 : Nat) : Int) + (-33) ≤ 0)
      rwa [pow2Z_zero] at h
    have ht2 : (5 / 2 : Rat) * ((n : Rat) * u64) * (2 * (n : Rat) * eta64) ≤ (n : Rat) * eta64 := by
      have ha : (5 / 2 : Rat) * ((n : Rat) * u64) * (2 * (n : Rat) * eta64) =
          (5 * ((n : Rat) * u64)) * ((n : Rat) * eta64) := by
        rw [Rat.mul_assoc 2, Rat.mul_assoc (5 / 2 : Rat), rat_mul_left_comm ((n : Rat) * u64) 2,
          ← Rat.mul_assoc (5 / 2 : Rat) 2, rat_f_mul_i_i 5 2 2 5 (by decide) rfl,
          ← Rat.mul_assoc 5]
      rw [ha]; have h := Rat.mul_le_mul_of_nonneg_right h5nu hneNN; rwa [Rat.one_mul] at h
    exact Rat.le_trans hm1 (rat_add_le_add ht1 ht2)
  have h4eLe4ne : 4 * eta64 ≤ 4 * (n : Rat) * eta64 := by
    have h := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    rw [Rat.one_mul] at h
    have h2 := Rat.mul_le_mul_of_nonneg_left h (by decide : (0 : Rat) ≤ 4)
    rwa [← Rat.mul_assoc] at h2
  have hnetaUb : f64ValRat n_eta_hi ≤ 7 * (n : Rat) * eta64 := by
    have h2neNN : 0 ≤ (n : Rat) * (2 * eta64) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
    have h1 := Rat.le_trans (rat_le_17_16_of_4u h2neNN hnetaLe) (rat_add_le_l _ h4eLe4ne)
    have h2 : (17 / 16 : Rat) * ((n : Rat) * (2 * eta64)) ≤ 3 * (n : Rat) * eta64 := by
      have ha : (17 / 16 : Rat) * ((n : Rat) * (2 * eta64)) =
          (17 / 8 : Rat) * ((n : Rat) * eta64) := by
        rw [rat_mul_left_comm (n : Rat) 2, ← Rat.mul_assoc (17 / 16 : Rat) 2,
          rat_f_mul_i 17 16 2 17 8 (by decide) (by decide) rfl]
      rw [ha]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 17 8 3 (by decide) (by decide)) hneNN
      rwa [← Rat.mul_assoc 3] at h
    have h3 := Rat.le_trans h1 (rat_add_le_r _ h2)
    rw [Rat.mul_assoc 3, Rat.mul_assoc 4, ← Rat.add_mul, rat_nadd 3 4 7 rfl, ← Rat.mul_assoc] at h3
    exact h3
  have hcabsUb : f64ValRat c_abs_hi ≤
      5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 6 * (n : Rat) * eta64 := by
    have h1 := rat_le_17_16_of_4u (Rat.mul_nonneg hcoeffNN habsNN) hcabsLe
    have h2 := Rat.mul_le_mul_of_nonneg_left hcabsProd (rat_f_nn 17 16 (by decide))
    rw [Rat.mul_add] at h2
    have ht1 : (17 / 16 : Rat) * (4 * (n : Rat) * u64 * ((n : Rat) * A * B)) ≤
        5 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      rw [Rat.mul_assoc 4, Rat.mul_assoc 4, ← Rat.mul_assoc (17 / 16 : Rat) 4,
        rat_f_mul_i 17 16 4 17 4 (by decide) (by decide) rfl]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 17 4 5 (by decide) (by decide)) hSabNN
      rwa [← Rat.mul_assoc 5, ← Rat.mul_assoc 5] at h
    have ht2 : (17 / 16 : Rat) * ((n : Rat) * eta64) ≤ 2 * (n : Rat) * eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 17 16 2 (by decide) (by decide)) hneNN
      rwa [← Rat.mul_assoc 2] at h
    have h3 := Rat.le_trans h1
      (rat_add_le_add (Rat.le_trans h2 (rat_add_le_add ht1 ht2)) h4eLe4ne)
    rw [Rat.add_assoc, Rat.mul_assoc 2, Rat.mul_assoc 4, ← Rat.add_mul,
      rat_nadd 2 4 6 rfl, ← Rat.mul_assoc 6] at h3
    exact h3
  have herrNN : 0 ≤ f64ValRat err_hi :=
    Rat.le_trans (Rat.add_nonneg (Rat.le_trans (Rat.mul_nonneg hcoeffNN habsNN) hcabsGe)
      (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))) hnetaGe)) herrGe
  have herrUb : f64ValRat err_hi ≤
      7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64 := by
    have hcaNN : 0 ≤ f64ValRat c_abs_hi + f64ValRat n_eta_hi :=
      Rat.add_nonneg (Rat.le_trans (Rat.mul_nonneg hcoeffNN habsNN) hcabsGe)
        (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))) hnetaGe)
    have h1 := rat_le_17_16_of_4u hcaNN herrLe
    have hsum : f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤
        5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 13 * (n : Rat) * eta64 := by
      have h := rat_add_le_add hcabsUb hnetaUb
      rwa [Rat.add_assoc, Rat.mul_assoc 6, Rat.mul_assoc 7, ← Rat.add_mul,
        rat_nadd 6 7 13 rfl, ← Rat.mul_assoc 13] at h
    have h2 := Rat.mul_le_mul_of_nonneg_left hsum (rat_f_nn 17 16 (by decide))
    rw [Rat.mul_add (17 / 16 : Rat) (5 * (n : Rat) * u64 * ((n : Rat) * A * B))] at h2
    have ht1 : (17 / 16 : Rat) * (5 * (n : Rat) * u64 * ((n : Rat) * A * B)) ≤
        7 * (n : Rat) * u64 * ((n : Rat) * A * B) := by
      rw [Rat.mul_assoc 5, Rat.mul_assoc 5, ← Rat.mul_assoc (17 / 16 : Rat) 5,
        rat_f_mul_i 17 16 5 85 16 (by decide) (by decide) rfl]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 85 16 7 (by decide) (by decide)) hSabNN
      rwa [← Rat.mul_assoc 7, ← Rat.mul_assoc 7] at h
    have ht2 : (17 / 16 : Rat) * (13 * (n : Rat) * eta64) ≤ 17 * (n : Rat) * eta64 := by
      rw [Rat.mul_assoc 13, ← Rat.mul_assoc (17 / 16 : Rat) 13,
        rat_f_mul_i 17 16 13 221 16 (by decide) (by decide) rfl]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 221 16 17 (by decide) (by decide)) hneNN
      rwa [← Rat.mul_assoc 17] at h
    have h3 := Rat.le_trans h1
      (rat_add_le_add (Rat.le_trans h2 (rat_add_le_add ht1 ht2)) h4eLe4ne)
    rw [Rat.add_assoc, Rat.mul_assoc 17, Rat.mul_assoc 4, ← Rat.add_mul,
      rat_nadd 17 4 21 rfl, ← Rat.mul_assoc 21] at h3
    exact h3
  have hse950 : (f64ValRat s).abs + f64ValRat err_hi ≤ pow2Z 950 := by
    have h7nu : 7 * (n : Rat) * u64 ≤ 1 := by
      have h := pow2Z_cmul_le (c := 7) (k := 3) (by decide) (by decide) hnuLe33
        (by decide : ((3 : Nat) : Int) + (-33) ≤ 0)
      rwa [← Rat.mul_assoc, pow2Z_zero] at h
    have hm1 := Rat.mul_le_mul_of_nonneg_right h7nu
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hA0) hB0)
    rw [Rat.one_mul] at hm1
    have hne : 23 * (n : Rat) * eta64 ≤ pow2Z 870 := by
      have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
      have h1 := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      rw [hpow] at h1
      rw [Rat.mul_assoc 23]
      exact pow2Z_cmul_le (c := 23) (k := 5) (by decide) (by decide) h1 (by decide)
    have hsum := rat_add_le_add hsAbsBd (Rat.le_trans herrUb (rat_add_le_r _ hm1))
    have hre : ((3 / 2 : Rat) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64) +
        ((n : Rat) * A * B + 21 * (n : Rat) * eta64) =
        (5 / 2 : Rat) * ((n : Rat) * A * B) + 23 * (n : Rat) * eta64 := by
      rw [Rat.add_assoc, Rat.add_left_comm (2 * (n : Rat) * eta64), ← Rat.add_assoc,
        show (3 / 2 : Rat) * ((n : Rat) * A * B) + (n : Rat) * A * B =
          ((3 / 2 : Rat) + 1) * ((n : Rat) * A * B) by rw [Rat.add_mul, Rat.one_mul],
        show (3 / 2 : Rat) + 1 = 5 / 2 from by
          rw [Rat.add_comm]; exact rat_i_add_f 1 3 2 5 2 (by decide) (by decide) rfl,
        Rat.mul_assoc 2, Rat.mul_assoc 21, ← Rat.add_mul, rat_nadd 2 21 23 rfl, ← Rat.mul_assoc 23]
    rw [hre] at hsum
    have h52 : (5 / 2 : Rat) * ((n : Rat) * A * B) ≤ 3 * pow2Z 870 :=
      rat_mul_le_mul (rat_f_nn 5 2 (by decide))
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0)
        (rat_f_le_i 5 2 3 (by decide) (by decide)) _hSbd
    have h4 := Rat.le_trans hsum (rat_add_le_add h52 hne)
    rw [show 3 * pow2Z 870 + pow2Z 870 = (3 + 1) * pow2Z 870 by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 3 1 4 rfl] at h4
    exact Rat.le_trans h4
      (pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide) Rat.le_refl (by decide))
  have hsub950 : (f64ValRat s - f64ValRat err_hi).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s) (-f64ValRat err_hi)
    rw [rat_abs_neg, rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN, ← Rat.sub_eq_add_neg]
      at htri
    exact Rat.le_trans htri hse950
  have hadd950 : (f64ValRat s + f64ValRat err_hi).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s) (f64ValRat err_hi)
    rw [rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN] at htri
    exact Rat.le_trans htri hse950
  exact ⟨hden34, herrUb, hsub950, hadd950⟩

private theorem dotComp_zero_add {x y z : BitVec 64}
    (hxF : f64IsFinite x = true) (hx0 : f64ValRat x = 0)
    (hyF : f64IsFinite y = true) (hy0 : f64ValRat y = 0)
    (hzRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x) (unpackFloat .d y)) z) :
    f64IsFinite z = true ∧ f64ValRat z = 0 := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have hzEq : z = f64Add x y := floatResultRel_eq_pack_of_res_not_nan hzRel hnan
  have hzF : f64IsFinite (f64Add x y) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno
      (by rw [hx0, hy0, Rat.add_zero, rat_abs_zero]
          exact pow2Z_le_lt_maxFinP_1000 (Rat.le_of_lt (pow2Z_pos 0)) (by decide))
  exact ⟨hzEq ▸ hzF, by rw [hzEq, fadd_valRat_of_zero_left hxF hx0 hyF hzF, hy0]⟩

/-- Compact pre-call overflow bounds for the 6 Rump scalar operations in `iv_dot_f64_comp_wp`. -/
private theorem dotComp_rump_step_bounds {n : Nat} {A B : Rat}
    (hnM : n ≤ bwenMaxDim) (_hA0 : 0 ≤ A) (_hB0 : 0 ≤ B)
    (hSbd : (n : Rat) * A * B ≤ pow2Z 870) :
    (n : Rat) * u64 ≤ pow2Z (-33) ∧
    4 * u64 ≤ (1 : Rat) / 8 ∧
    4 * eta64 ≤ pow2Z (-33) ∧
    (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) ∧
    (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 ≤ pow2Z 872 := by
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := n_mul_u64_le_33 hnM
  have he4 : 4 * eta64 ≤ pow2Z (-33) :=
    pow2Z_cmul_le (c := 4) (k := 2) (by decide) (by decide)
      (Rat.le_refl : eta64 ≤ pow2Z (-1075)) (by decide)
  have hne : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos))
    have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
      unfold eta64; rw [← pow2Z_add_one (-1075), ← pow2Z_add]; rfl
    rwa [hpow] at hm
  have h872 : (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 ≤ pow2Z 872 := by
    have h1 : (3 / 2 : Rat) * ((n : Rat) * A * B) ≤ 2 * pow2Z 870 :=
      rat_mul_le_mul (rat_f_nn 3 2 (by decide))
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg _hA0) _hB0)
        (rat_f_le_i 3 2 2 (by decide) (by decide)) hSbd
    have h2 : 2 * (n : Rat) * eta64 ≤ pow2Z 870 := by
      rw [Rat.mul_comm 2 (n : Rat), Rat.mul_assoc]
      exact Rat.le_trans hne (pow2Z_le_of_le (by decide))
    have h3 := rat_add_le_add h1 h2
    rw [show 2 * pow2Z 870 + pow2Z 870 = (2 + 1) * pow2Z 870 by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 2 1 3 rfl] at h3
    exact Rat.le_trans h3
      (pow2Z_cmul_le (c := 3) (k := 2) (by decide) (by decide) Rat.le_refl (by decide))
  exact ⟨hnu33, four_u64_le_8, he4, hne, h872⟩

private theorem dotComp_rump_pre_nu {n : Nat} {nu_hi : BitVec 64}
    (hnu33 : (n : Rat) * u64 ≤ pow2Z (-33)) (_hu4 : 4 * u64 ≤ (1 : Rat) / 8)
    (he4 : 4 * eta64 ≤ pow2Z (-33))
    (hnuGe : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (hnuLe : f64ValRat nu_hi ≤ (n : Rat) * u64 + 4 * u64 * ((n : Rat) * u64) + 4 * eta64) :
    0 ≤ f64ValRat nu_hi ∧
    f64ValRat nu_hi ≤ 3 * pow2Z (-33) ∧
    (2 * f64ValRat nu_hi).abs ≤ pow2Z 950 ∧
    (∀ two_nu_hi : BitVec 64,
      2 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi →
      f64ValRat two_nu_hi ≤ 2 * f64ValRat nu_hi + 4 * u64 * (2 * f64ValRat nu_hi) + 4 * eta64 →
      f64ValRat two_nu_hi ≤ (1 : Rat) / 2 ∧
      (1 - f64ValRat two_nu_hi).abs ≤ pow2Z 950 ∧
      (∀ denom_lo : BitVec 64,
        1 - f64ValRat two_nu_hi - 4 * u64 * (1 - f64ValRat two_nu_hi) - 4 * eta64 ≤
          f64ValRat denom_lo →
        (1 : Rat) / 4 ≤ f64ValRat denom_lo ∧
        (f64ValRat nu_hi / f64ValRat denom_lo).abs ≤ pow2Z 950 ∧
        (∀ coeff_hi : BitVec 64,
          f64ValRat coeff_hi ≤ f64ValRat nu_hi / f64ValRat denom_lo +
            4 * u64 * (f64ValRat nu_hi / f64ValRat denom_lo) + 4 * eta64 →
          f64ValRat coeff_hi ≤ 1))) := by
  have hnuArgNN : 0 ≤ (n : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have hnuNN : 0 ≤ f64ValRat nu_hi := Rat.le_trans hnuArgNN hnuGe
  have hnu3 : f64ValRat nu_hi ≤ 3 * pow2Z (-33) := by
    have h1 := rat_le_9_8_of_4u hnuArgNN hnuLe
    have h2 : (9 / 8 : Rat) * ((n : Rat) * u64) ≤ 2 * pow2Z (-33) :=
      rat_mul_le_mul (rat_f_nn 9 8 (by decide)) hnuArgNN
        (rat_f_le_i 9 8 2 (by decide) (by decide)) hnu33
    have h3 := Rat.le_trans h1 (rat_add_le_add h2 he4)
    have h21 : 2 * pow2Z (-33) + pow2Z (-33) = 3 * pow2Z (-33) := by
      rw [show 2 * pow2Z (-33) + pow2Z (-33) = (2 + 1) * pow2Z (-33) from by
        rw [Rat.add_mul, Rat.one_mul], rat_nadd 2 1 3 rfl]
    rwa [h21] at h3
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
  have h33p := pow2Z_pos (-33)
  have h2nuLe1 : 2 * f64ValRat nu_hi ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_left hnu3 (by decide : (0 : Rat) ≤ 2)
    rw [← Rat.mul_assoc, rat_nmul 2 3 6 rfl] at h
    exact Rat.le_trans h (pow2Z_zero ▸
      pow2Z_cmul_le (c := 6) (k := 3) (by decide) (by decide) Rat.le_refl (by decide))
  refine ⟨hnuNN, hnu3, ?_, fun two_nu_hi h2nuGe h2nuLe => ?_⟩
  · rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (by decide) hnuNN)]
    exact Rat.le_trans h2nuLe1 h1le950
  · have h2nuNN : 0 ≤ 2 * f64ValRat nu_hi := Rat.mul_nonneg (by decide) hnuNN
    have h1 := rat_le_9_8_of_4u h2nuNN h2nuLe
    have h2 : (9 / 8 : Rat) * (2 * f64ValRat nu_hi) ≤ 7 * pow2Z (-33) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hnu3 (by decide : (0 : Rat) ≤ 2)
      rw [← Rat.mul_assoc, rat_nmul 2 3 6 rfl] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (rat_f_nn 9 8 (by decide))
      have hm2R : (9 / 8 : Rat) * (6 * pow2Z (-33)) = (27 / 4 : Rat) * pow2Z (-33) := by
        rw [← Rat.mul_assoc, rat_f_mul_i 9 8 6 27 4 (by decide) (by decide) rfl]
      rw [hm2R] at hm2
      exact Rat.le_trans hm2
        (Rat.mul_le_mul_of_nonneg_right (rat_f_le_i 27 4 7 (by decide) (by decide))
          (Rat.le_of_lt h33p))
    have h3 := Rat.le_trans h1 (rat_add_le_add h2 he4)
    rw [show 7 * pow2Z (-33) + pow2Z (-33) = (7 + 1) * pow2Z (-33) by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 7 1 8 rfl] at h3
    have h2nuHalf : f64ValRat two_nu_hi ≤ (1 : Rat) / 2 :=
      Rat.le_trans h3 (pow2Z_neg_one ▸
        pow2Z_cmul_le (c := 8) (k := 3) (by decide) (by decide) Rat.le_refl (by decide))
    have h1mGe : (1 / 2 : Rat) ≤ 1 - f64ValRat two_nu_hi := by
      have h := rat_sub_le_l (1 : Rat) h2nuHalf
      rwa [rat_i_sub_f 1 1 2 1 2 (by decide) (by decide) rfl] at h
    have h1mNN : 0 ≤ 1 - f64ValRat two_nu_hi :=
      Rat.le_trans (rat_f_nn 1 2 (by decide)) h1mGe
    have h1mLe1 : 1 - f64ValRat two_nu_hi ≤ 1 :=
      rat_sub_le_self (Rat.le_trans h2nuNN h2nuGe)
    refine ⟨h2nuHalf, by rw [rat_abs_eq, ite_eq_left h1mNN]; exact Rat.le_trans h1mLe1 h1le950,
      fun denom_lo hdenGe => ?_⟩
    have hdenQ : (1 : Rat) / 4 ≤ f64ValRat denom_lo := by
      have h4u := Rat.mul_le_mul_of_nonneg_right four_u64_le_8 h1mNN
      have hlo := rat_sub_le_r (4 * eta64) (rat_sub_le_l (1 - f64ValRat two_nu_hi) h4u)
      rw [rat_sub_mul_self, rat_i_sub_f 1 1 8 7 8 (by decide) (by decide) rfl] at hlo
      have h78 := Rat.mul_le_mul_of_nonneg_left h1mGe (rat_f_nn 7 8 (by decide))
      rw [rat_fmul 7 8 1 2 7 16 (by decide) (by decide) (by decide) rfl] at h78
      have he8 : 4 * eta64 ≤ 1 / 8 := Rat.le_trans he4 pow2Z_33_le_8
      have hs := rat_sub_le_sub h78 he8
      rw [rat_fsub 7 16 1 8 5 16 (by decide) (by decide) (by decide) rfl] at hs
      exact Rat.le_trans (rat_fle 1 4 5 16 (by decide) (by decide) (by decide))
        (Rat.le_trans hs (Rat.le_trans hlo hdenGe))
    have hdenPos : 0 < f64ValRat denom_lo :=
      rat_lt_of_lt_of_le (rat_f_pos 1 4 (by decide) (by decide)) hdenQ
    have hdivNN : 0 ≤ f64ValRat nu_hi / f64ValRat denom_lo := rat_div_nonneg hnuNN hdenPos
    have hdivLe : f64ValRat nu_hi / f64ValRat denom_lo ≤ 4 * f64ValRat nu_hi := by
      rw [rat_div_le_iff hdenPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hdenQ
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) hnuNN)
      have hmL : 4 * f64ValRat nu_hi * (1 / 4) = f64ValRat nu_hi := by
        rw [rat_mul_right_comm, rat_i_mul_f_i 4 1 4 1 (by decide) rfl, Rat.one_mul]
      rwa [hmL] at hm
    have hdivLeHalf : f64ValRat nu_hi / f64ValRat denom_lo ≤ 1 / 2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hnu3 (by decide : (0 : Rat) ≤ 4)
      rw [← Rat.mul_assoc, rat_nmul 4 3 12 rfl] at hm
      exact Rat.le_trans hdivLe (Rat.le_trans hm (pow2Z_neg_one ▸
        pow2Z_cmul_le (c := 12) (k := 4) (by decide) (by decide) Rat.le_refl (by decide)))
    refine ⟨hdenQ, by
      rw [rat_abs_eq, ite_eq_left hdivNN]
      exact Rat.le_trans hdivLeHalf
        (Rat.le_trans (rat_f_le_i 1 2 1 (by decide) (by decide)) h1le950),
      fun coeff_hi hcoeffLe => ?_⟩
    have hc1 := rat_le_9_8_of_4u hdivNN hcoeffLe
    have hc2 := Rat.mul_le_mul_of_nonneg_left hdivLeHalf (rat_f_nn 9 8 (by decide))
    rw [rat_fmul 9 8 1 2 9 16 (by decide) (by decide) (by decide) rfl] at hc2
    have he8 : 4 * eta64 ≤ 1 / 8 := Rat.le_trans he4 pow2Z_33_le_8
    have hc3 := Rat.le_trans hc1 (rat_add_le_add hc2 he8)
    rw [rat_fadd 9 16 1 8 11 16 (by decide) (by decide) (by decide) rfl] at hc3
    exact Rat.le_trans hc3 (rat_f_le_i 11 16 1 (by decide) (by decide))

private theorem dotComp_rump_err_abs {n : Nat} {coeff_hi abs_s c_abs_hi n_eta_hi : BitVec 64}
    (_hu4 : 4 * u64 ≤ (1 : Rat) / 8) (he4 : 4 * eta64 ≤ pow2Z (-33))
    (hne : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054))
    (hcoeffNN : 0 ≤ f64ValRat coeff_hi) (hcoeff1 : f64ValRat coeff_hi ≤ 1)
    (habsNN : 0 ≤ f64ValRat abs_s) (habs872 : f64ValRat abs_s ≤ pow2Z 872)
    (hcabsLe : f64ValRat c_abs_hi ≤ f64ValRat coeff_hi * f64ValRat abs_s +
      4 * u64 * (f64ValRat coeff_hi * f64ValRat abs_s) + 4 * eta64)
    (hnetaLe : f64ValRat n_eta_hi ≤ (n : Rat) * (2 * eta64) +
      4 * u64 * ((n : Rat) * (2 * eta64)) + 4 * eta64)
    (herrNN : 0 ≤ f64ValRat c_abs_hi + f64ValRat n_eta_hi) :
    (f64ValRat c_abs_hi + f64ValRat n_eta_hi).abs ≤ pow2Z 950 := by
  rw [rat_abs_eq, ite_eq_left herrNN]
  have h1 : f64ValRat coeff_hi * f64ValRat abs_s ≤ pow2Z 872 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hcoeff1 habsNN
    rw [Rat.one_mul] at hm; exact Rat.le_trans hm habs872
  have hneNN : 0 ≤ (n : Rat) * (2 * eta64) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hle1 : pow2Z (-1054) ≤ pow2Z 872 := pow2Z_le_of_le (by decide)
  have hle2 : pow2Z (-33) ≤ pow2Z 872 := pow2Z_le_of_le (by decide)
  have hca : f64ValRat c_abs_hi ≤ 3 * pow2Z 872 := by
    have ha := rat_le_9_8_of_4u (Rat.mul_nonneg hcoeffNN habsNN) hcabsLe
    have hb : (9 / 8 : Rat) * (f64ValRat coeff_hi * f64ValRat abs_s) ≤ 2 * pow2Z 872 :=
      rat_mul_le_mul (rat_f_nn 9 8 (by decide)) (Rat.mul_nonneg hcoeffNN habsNN)
        (rat_f_le_i 9 8 2 (by decide) (by decide)) h1
    have hc := Rat.le_trans ha (rat_add_le_add hb (Rat.le_trans he4 hle2))
    rwa [show 2 * pow2Z 872 + pow2Z 872 = (2 + 1) * pow2Z 872 by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 2 1 3 rfl] at hc
  have hne' : f64ValRat n_eta_hi ≤ 3 * pow2Z 872 := by
    have ha := rat_le_9_8_of_4u hneNN hnetaLe
    have hb : (9 / 8 : Rat) * ((n : Rat) * (2 * eta64)) ≤ 2 * pow2Z 872 :=
      rat_mul_le_mul (rat_f_nn 9 8 (by decide)) hneNN
        (rat_f_le_i 9 8 2 (by decide) (by decide)) (Rat.le_trans hne hle1)
    have hc := Rat.le_trans ha (rat_add_le_add hb (Rat.le_trans he4 hle2))
    rwa [show 2 * pow2Z 872 + pow2Z 872 = (2 + 1) * pow2Z 872 by rw [Rat.add_mul, Rat.one_mul],
      rat_nadd 2 1 3 rfl] at hc
  have hsum := rat_add_le_add hca hne'
  rw [← Rat.add_mul, rat_nadd 3 3 6 rfl] at hsum
  exact Rat.le_trans hsum
    (pow2Z_cmul_le (c := 6) (k := 3) (by decide) (by decide) Rat.le_refl (by decide))

private theorem dotComp_4lane_step {as bs : List (BitVec 64)} {n n4 : Nat} {A B : Rat}
    {s0 s1 s2 s3 a0 a1 a2 a3 i p0 p1 p2 p3 s0' s1' s2' s3' a0' a1' a2' a3' : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (hEnt : ∀ idx : Fin n,
      f64IsFinite (as.getD idx.val 0#64) = true ∧ (f64ValRat (as.getD idx.val 0#64)).abs ≤ A ∧
      f64IsFinite (bs.getD idx.val 0#64) = true ∧ (f64ValRat (bs.getD idx.val 0#64)).abs ≤ B)
    (hiLt : i.toNat < n4) (hn4_eq : n4 = n - n % 4)
    (hinv : dotComp4Inv as bs n4 A B s0 s1 s2 s3 a0 a1 a2 a3 i)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 1) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 1) 0#64))) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 2) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 2) 0#64))) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (as.getD (i.toNat + 3) 0#64))
      (unpackFloat .d (bs.getD (i.toNat + 3) 0#64))) p3)
    (hs0' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d p0)) s0')
    (hs1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s1) (unpackFloat .d p1)) s1')
    (hs2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d p2)) s2')
    (hs3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s3) (unpackFloat .d p3)) s3')
    (ha0' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a0) (unpackFloat .d (p0 &&& ivAbsMask))) a0')
    (ha1' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a1) (unpackFloat .d (p1 &&& ivAbsMask))) a1')
    (ha2' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a2) (unpackFloat .d (p2 &&& ivAbsMask))) a2')
    (ha3' : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a3) (unpackFloat .d (p3 &&& ivAbsMask))) a3') :
    dotComp4Inv as bs n4 A B s0' s1' s2' s3' a0' a1' a2' a3' (i + (4 : BitVec 64)) := by
  rcases hinv with ⟨hiLe, hiMod4, hs0F, hs1F, hs2F, hs3F, ha0F, ha1F, ha2F, ha3F, hlanes⟩
  obtain ⟨hi4Le, hi3, hi4Mod, hi4Div⟩ := nat_lt_mod4_step hiMod4 hiLt hn4_eq
  have hi0 : i.toNat < n := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hi3
  have hi1 : i.toNat + 1 < n := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hi3
  have hi2 : i.toNat + 2 < n := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hi3
  have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (nat_bwen_add4_lt hi0 hnM)
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by
    have h := Nat.div_add_mod i.toNat 4; rw [hiMod4, Nat.add_zero] at h; exact h
  have hqLt : q + 1 ≤ n := by
    have h1 : q + 1 ≤ 4 * (q + 1) := Nat.le_mul_of_pos_left (q + 1) (by decide)
    have h2 : 4 * (q + 1) ≤ n := by
      rw [Nat.mul_succ, h4q]; exact Nat.le_trans hi4Le (hn4_eq ▸ Nat.sub_le n (n % 4))
    exact Nat.le_trans h1 h2
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  have hb0 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k)) q
  have hb1 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 1)) q
  have hb2 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 2)) q
  have hb3 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 3)) q
  have he0 := hEnt ⟨i.toNat, hi0⟩; have he1 := hEnt ⟨i.toNat + 1, hi1⟩
  have he2 := hEnt ⟨i.toNat + 2, hi2⟩; have he3 := hEnt ⟨i.toNat + 3, hi3⟩
  have hL0 := dotComp_step_lane (n := n) hqLt hnM hA0 hB0 hSbd
    he0.1 he0.2.2.1 he0.2.1 he0.2.2.2 hs0F ha0F hb0.1 hb0.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.1 hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1 hp0 hs0' ha0'
  have hL1 := dotComp_step_lane (n := n) hqLt hnM hA0 hB0 hSbd
    he1.1 he1.2.2.1 he1.2.1 he1.2.2.2 hs1F ha1F hb1.1 hb1.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.1 hlanes.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.1 hp1 hs1' ha1'
  have hL2 := dotComp_step_lane (n := n) hqLt hnM hA0 hB0 hSbd
    he2.1 he2.2.2.1 he2.2.1 he2.2.2.2 hs2F ha2F hb2.1 hb2.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.1 hlanes.2.2.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.2.2.1 hp2 hs2' ha2'
  have hL3 := dotComp_step_lane (n := n) hqLt hnM hA0 hB0 hSbd
    he3.1 he3.2.2.1 he3.2.1 he3.2.2.2 hs3F ha3F hb3.1 hb3.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlanes.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.2.2.2.2.1 hp3 hs3' ha3'
  refine ⟨hi4.symm ▸ hi4Le, hi4.symm ▸ hi4Mod,
    hL0.1, hL1.1, hL2.1, hL3.1, hL0.2.1, hL1.2.1, hL2.2.1, hL3.2.1, ?_⟩
  have hq1 : (i + (4 : BitVec 64)).toNat / 4 = q + 1 := hi4.symm ▸ hi4Div
  dsimp only; rw [hq1]
  simp only [Nat.add_one_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, h4q]
  exact ⟨hL0.2.2.1, hL1.2.2.1, hL2.2.2.1, hL3.2.2.1,
    hL0.2.2.2.1, hL0.2.2.2.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1,
    hL2.2.2.2.1, hL2.2.2.2.2.1, hL3.2.2.2.1, hL3.2.2.2.2.1,
    hL0.2.2.2.2.2, hL1.2.2.2.2.2, hL2.2.2.2.2.2, hL3.2.2.2.2.2⟩

private theorem dotComp_4lane_combine {as bs : List (BitVec 64)} {n n4 : Nat} {A B : Rat}
    {s0 s1 s2 s3 a0 a1 a2 a3 i s01 s23 s a01 a23 abs_s : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hSbd : (n : Rat) * A * B ≤ pow2Z 870)
    (hiEq : i.toNat = n4) (hn4_eq : n4 = n - n % 4)
    (hinv : dotComp4Inv as bs n4 A B s0 s1 s2 s3 a0 a1 a2 a3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s)
    (ha01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a0) (unpackFloat .d a1)) a01)
    (ha23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a2) (unpackFloat .d a3)) a23)
    (ha : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) abs_s) :
    dotCompTailInv as bs n A B s abs_s i := by
  rcases hinv with ⟨hiLe, hiMod4, hs0F, hs1F, hs2F, hs3F, ha0F, ha1F, ha2F, ha3F, hlanes⟩
  have h4q : 4 * (i.toNat / 4) = i.toNat := by
    have h := Nat.div_add_mod i.toNat 4; rw [hiMod4, Nat.add_zero] at h; exact h
  have hiLeN : i.toNat ≤ n := Nat.le_trans (hiEq ▸ Nat.le_refl _) (hn4_eq ▸ Nat.sub_le n (n % 4))
  by_cases hq0 : i.toNat / 4 = 0
  · have hi0 : i.toNat = 0 := by rw [← h4q, hq0, Nat.mul_zero]
    simp only [hq0, ↓reduceIte, List.range_zero, List.foldl_nil, ratPow_zero,
      Rat.sub_self, Rat.mul_zero, rat_sub_zero] at hlanes
    have hz0 : f64ValRat s0 = 0 ∧ f64ValRat s1 = 0 ∧ f64ValRat s2 = 0 ∧
        f64ValRat s3 = 0 ∧ f64ValRat a0 = 0 ∧ f64ValRat a1 = 0 ∧
        f64ValRat a2 = 0 ∧ f64ValRat a3 = 0 :=
      ⟨rat_le_zero_of_abs_le_zero hlanes.1, rat_le_zero_of_abs_le_zero hlanes.2.1,
       rat_le_zero_of_abs_le_zero hlanes.2.2.1, rat_le_zero_of_abs_le_zero hlanes.2.2.2.1,
       Rat.le_antisymm hlanes.2.2.2.2.2.1 hlanes.2.2.2.2.1,
       Rat.le_antisymm hlanes.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.1,
       Rat.le_antisymm hlanes.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.1,
       Rat.le_antisymm hlanes.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.1⟩
    have ⟨hs01F, hs01z⟩ := dotComp_zero_add hs0F hz0.1 hs1F hz0.2.1 hs01
    have ⟨hs23F, hs23z⟩ := dotComp_zero_add hs2F hz0.2.2.1 hs3F hz0.2.2.2.1 hs23
    have ⟨hsF, hsz⟩ := dotComp_zero_add hs01F hs01z hs23F hs23z hs
    have ⟨ha01F, ha01z⟩ := dotComp_zero_add ha0F hz0.2.2.2.2.1 ha1F hz0.2.2.2.2.2.1 ha01
    have ⟨ha23F, ha23z⟩ := dotComp_zero_add ha2F hz0.2.2.2.2.2.2.1 ha3F hz0.2.2.2.2.2.2.2 ha23
    have ⟨haF, haz⟩ := dotComp_zero_add ha01F ha01z ha23F ha23z ha
    refine ⟨hiLeN, hsF, haF, ?_⟩
    dsimp only; rw [hi0]
    simp only [List.range_zero, List.foldl_nil, ↓reduceIte, hsz, haz, ratPow_zero,
      Rat.sub_self, rat_abs_zero, Rat.mul_zero, rat_natCast_zero, Rat.zero_mul, Rat.le_refl,
      and_self]
  · have hqp : 1 ≤ i.toNat / 4 := Nat.pos_of_ne_zero hq0
    let q := i.toNat / 4
    let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
    have hb0 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k)) q
    have hb1 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 1)) q
    have hb2 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 2)) q
    have hb3 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 3)) q
    simp only [hq0, ↓reduceIte] at hlanes
    have hComb := dotComp_combine_4lanes (n := n) hqp (h4q.symm ▸ hiLeN) hnM hA0 hB0
      hSbd hb0.1 hb1.1 hb2.1 hb3.1 hb0.2 hb1.2 hb2.2 hb3.2
      hlanes.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hs0F hs1F hs2F hs3F ha0F ha1F ha2F ha3F
      hlanes.1 hlanes.2.1 hlanes.2.2.1 hlanes.2.2.2.1
      hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.1
      hs01 hs23 hs ha01 ha23 ha
    refine ⟨hiLeN, hComb.1, hComb.2.1, ?_⟩
    dsimp only
    have hiNe : i.toNat ≠ 0 := fun h => hq0 (h.symm ▸ rfl)
    simp only [hiNe, ↓reduceIte]
    rw [← h4q, foldl_range_four_lanes_c prodR q,
      foldl_range_four_lanes_c (fun k => (prodR k).abs) q]
    exact hComb.2.2

private theorem dotComp_exactZero_finish {as bs : List (BitVec 64)} {n : Nat} {A B : Rat}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hEz : ∀ idx < n,
      f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0) :
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    let δ := 32 * (n : Rat) * u64 * ((n : Rat) * A * B) + 32 * (n : Rat) * eta64
    dot aVec bVec - δ ≤ f64ValRat 0#64 ∧ f64ValRat 0#64 ≤ dot aVec bVec ∧
    dot aVec bVec ≤ f64ValRat 0#64 ∧ f64ValRat 0#64 ≤ dot aVec bVec + δ := by
  have hd0 : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) = 0 := by
    unfold dot
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun idx => by
      dsimp only
      rcases hEz idx.val idx.isLt with h0 | h0
      · rw [h0, Rat.zero_mul]
      · rw [h0, Rat.mul_zero]), finSum_zero]
  have hδNN : 0 ≤ 32 * (n : Rat) * u64 * ((n : Rat) * A * B) + 32 * (n : Rat) * eta64 :=
    Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (Rat.le_of_lt u64_pos)) (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hA0) hB0))
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt eta64_pos))
  dsimp only; rw [hd0, f64ValRat_zero]
  exact ⟨rat_sub_le_self hδNN, Rat.le_refl, Rat.le_refl, rat_le_add_nn hδNN⟩

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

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
  have hkLt : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) hk64
  have hik : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hk64]
  rw [show a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) from
    addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) hik]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem store_f64_cell64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v0 ⋆ R) m) :
    storeOk m f64 a ∧ (cell64 a v ⋆ R) (storeMem m f64 a v) :=
  store_cell (t := f64) v (by decide) h

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem dotComp_ez_step {as bs : List (BitVec 64)} {n : Nat} {k : BitVec 64}
    (hkLt : k.toNat < n) (hk1 : (k + 1#64).toNat = k.toNat + 1)
    (hEz : ∀ idx < k.toNat,
      f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0)
    (hCur : f64ValRat (as.getD k.toNat 0#64) = 0 ∨ f64ValRat (bs.getD k.toNat 0#64) = 0) :
    (k + 1#64).toNat ≤ n ∧ ∀ idx < (k + 1#64).toNat,
      f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0 := by
  refine ⟨hk1.symm ▸ Nat.succ_le_of_lt hkLt, fun idx hidx => ?_⟩
  rw [hk1] at hidx
  by_cases heq : idx = k.toNat
  · exact heq ▸ hCur
  · exact hEz idx (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) heq)

/-- `iv_dot_f64` satisfies `ivDotF64CompSpec` (`<= std3`, `<= 430` LOC). -/
public theorem iv_dot_f64_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec) :
    ∀ xs m Q X, ivDotF64CompSpec xs m Q X → Func.wp Γ iv_dot_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, A, B, hm, hAB, hasL, hbsL, hn1, hnM, hA0, hB0, hSbd, hEnt, hQ⟩
  unfold Func.wp iv_dot_f64_body
  have hQp : ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
      ((cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' ∧
       f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
       let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
       let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
       let δ := 32 * (n.toNat : Rat) * u64 * ((n.toNat : Rat) * A * B) +
         32 * (n.toNat : Rat) * eta64
       dot aVec bVec - δ ≤ f64ValRat lo' ∧ f64ValRat lo' ≤ dot aVec bVec ∧
       dot aVec bVec ≤ f64ValRat hi' ∧ f64ValRat hi' ≤ dot aVec bVec + δ) →
      Q (true, ()) m' :=
        fun lo' hi' m' ⟨h1, h2, h3, h4, h5, h6, h7⟩ => hQ lo' hi' m' h1 h2 h3 h4 h5 h6 h7
  clear hQ
  have hnMax : n.toNat < 2 ^ 51 := Nat.lt_of_le_of_lt hnM (by decide)
  have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
    rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
    exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩)⟩,
      ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
      fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩)⟩⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
  have hnNe0 : n ≠ 0#64 := fun h => by rw [h] at hn1; simp at hn1
  have hnLtMax : n < 2251799813685248#64 := by
    rw [BitVec.lt_def]; exact hnMax
  fguard; fguard; fsteps_straight
  let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
  have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
  refine wp_loop_inv_same
    (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
    (fun (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) =>
      dotComp4Inv as bs n4 A B s0 s1 s2 s3 a0 a1 a2 a3 i)
    (fun (_, _, _, _, _, _, _, _, i, ()) => n4 - i.toNat)
    (fun J hJ => by
      fsteps_straight; apply hJ
      refine ⟨Nat.zero_le _, rfl, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero,
        f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero,
        f64IsFinite_zero, ?_⟩
      dsimp only
      have hz0 : (0 : BitVec 64).toNat = 0 := rfl
      simp only [hz0, Nat.zero_div, ↓reduceIte, List.range_zero, List.foldl_nil,
        ratPow_zero, Iv64ScalarComp.f64ValRat_zero', Rat.sub_self, rat_abs_zero, Rat.mul_zero,
        rat_natCast_zero, Rat.zero_mul, Rat.le_refl, and_self])
    (fun J (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) hinv ih => ?_)
  have hinv0 := hinv
  rcases hinv with ⟨hiLe, hiMod4, hs0F, hs1F, hs2F, hs3F, ha0F, ha1F, ha2F, ha3F, hlanes⟩
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n4 := hiLt0
    obtain ⟨_, hi3, _, _⟩ := nat_lt_mod4_step hiMod4 hiLt hn4_eq
    have hi0 : i.toNat < n.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hi3
    have hi1 : i.toNat + 1 < n.toNat :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hi3
    have hi2 : i.toNat + 2 < n.toNat :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hi3
    have hi4_64 := nat_bwen_add4_lt hi0 hnM
    have hi1_64 : i.toNat + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 4) _) hi4_64
    have hi2_64 : i.toNat + 2 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 4) _) hi4_64
    have hi3_64 : i.toNat + 3 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 4) _) hi4_64
    fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hi0) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hi0) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hasL.symm ▸ hi1) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hbsL.symm ▸ hi1) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hasL.symm ▸ hi2) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hbsL.symm ▸ hi2) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hasL.symm ▸ hi3) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hbsL.symm ▸ hi3) hRb) ?_; fsteps_straight
    rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3 s0' hs0' s1' hs1' s2' hs2' s3' hs3'
      a0' ha0' a1' ha1' a2' ha2' ha3'
    have hi4 : (i + 4#64).toNat = i.toNat + 4 := bv64_add_toNat i 4 hi4_64
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi0) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi0) rfl] at hp0
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi1) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi1) rfl] at hp1
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi2) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi2) rfl] at hp2
    rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hi3) rfl,
      getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi3) rfl] at hp3
    exact ih (s0', s1', s2', s3', a0', a1', a2', r, i + 4#64, ())
      (by dsimp only; rw [hi4]; exact nat_sub_step_lt (by decide) hiLt)
      (dotComp_4lane_step hnM hA0 hB0 hSbd hEnt hiLt hn4_eq hinv0
        hp0 hp1 hp2 hp3 hs0' hs1' hs2' hs3' ha0' ha1' ha2' ha3')
  · have hiEq : i.toNat = n4 := Nat.le_antisymm hiLe hiGe0
    fsteps_straight
    rename_i s01 hs01 s23 hs23 s0t hs0t a01 ha01 a23 ha23 ha0t
    refine wp_loop_inv_same (ts := [i64, f64, f64])
      (fun (j, s, abs_s, ()) => dotCompTailInv as bs n.toNat A B s abs_s j)
      (fun (j, _, _, ()) => n.toNat - j.toNat)
      (fun Jt hJt => by
        fsteps_straight; exact hJt _
          (dotComp_4lane_combine hnM hA0 hB0 hSbd hiEq hn4_eq hinv0 hs01 hs23 hs0t ha01 ha23 ha0t))
      (fun Jt (j, s, abs_s, ()) hinvT ihT => ?_)
    rcases hinvT with ⟨hjLe, hsF, haF, hsErr, haLo, haHi, hPbd⟩
    fguard => hjLt hjGe
    · fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hjLt) hRa) ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hjLt) hRb) ?_; fsteps_straight
      rename_i pNew hpNew sNew hsNew haNew
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hjLt hnM) 1)
          (by decide))
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hjLt) rfl,
        getElem_eq_getD bs 0#64 (hbsL.symm ▸ hjLt) rfl] at hpNew
      let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
      have hba := foldl_range_sum_abs_le_c prodR j.toNat
      have hej := hEnt ⟨j.toNat, hjLt⟩
      have hStep := dotComp_step_lane (n := n.toNat) (Nat.succ_le_of_lt hjLt) hnM hA0 hB0 hSbd
        hej.1 hej.2.2.1 hej.2.1 hej.2.2.2 hsF haF hba.1 hba.2 hPbd
        hsErr haLo haHi hpNew hsNew haNew
      refine ihT (j + 1#64, sNew, r, ())
        (by dsimp only; rw [hj1]; exact nat_sub_step_lt (by decide) hjLt)
        ⟨hj1.symm ▸ Nat.succ_le_of_lt hjLt, hStep.1, hStep.2.1, ?_⟩
      dsimp only; rw [hj1]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hStep.2.2
    · fsteps_straight
      apply wp_unroll_group; intro _ _
      fguard => _ hsNF
      rotate_left 1
      · exact False.elim (not_iv_is_finite_false hsF hsNF)
      fguard => _ haNF
      rotate_left 1
      · exact False.elim (not_iv_is_finite_false haF haNF)
      fsteps_straight; apply wp_unroll_group; intro J hJ
      have hjEq : j.toNat = n.toNat := Nat.le_antisymm hjLe hjGe
      rw [hjEq] at hsErr haLo haHi hPbd
      have hne0 : n.toNat ≠ 0 := Nat.ne_of_gt hn1
      simp only [hne0, ↓reduceIte] at hsErr haLo haHi
      obtain ⟨habsNN, habsBd, hsAbsBd⟩ :=
        dotComp_rump_prebounds hn1 hnM hA0 hB0 hSbd hsErr haLo haHi hPbd
      have hnf := uitofp64_exact_lt_2_53 n.toNat (Nat.lt_of_le_of_lt hnM (by decide))
      obtain ⟨hnu33, hu4, he4, hne, h872⟩ := dotComp_rump_step_bounds hnM hA0 hB0 hSbd
      have hRumpOk : J () mem := by
        apply hJ () mem
        fsteps_straight
        have hnuAbs : (f64ValRat (f64OfInt (n.toNat : Int)) * f64ValRat ivUBits).abs ≤
            pow2Z 950 := by
          rw [hnf.2, ivUBits, f64ValRat_u64, rat_abs_eq,
            ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))]
          exact Rat.le_trans hnu33 (pow2Z_le_of_le (by decide))
        refine head_wp_call (vs := (f64OfInt (n.toNat : Int), ivUBits, ())) rfl
          (hMulHi (f64OfInt (n.toNat : Int), ivUBits, ()) mem _ X
            ⟨hnf.1, f64IsFinite_u64, hnuAbs, fun nu_hi hnuF hnuGe hnuLe => ?_⟩)
        rw [hnf.2, ivUBits, f64ValRat_u64] at hnuGe hnuLe
        rw [rat_abs_eq, ite_eq_left
          (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))] at hnuLe
        obtain ⟨hnuNN, _, h2nuAbs, hPre1⟩ :=
          dotComp_rump_pre_nu (nu_hi := nu_hi) hnu33 hu4 he4 hnuGe hnuLe
        fsteps_straight
        refine head_wp_call (vs := (0x4000000000000000#64, nu_hi, ())) rfl
          (hMulHi (0x4000000000000000#64, nu_hi, ()) mem _ X
            ⟨f64IsFinite_two, hnuF, by rw [f64ValRat_two]; exact h2nuAbs,
              fun two_nu_hi h2nuF h2nuGe h2nuLe => ?_⟩)
        rw [f64ValRat_two] at h2nuGe h2nuLe
        rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (by decide) hnuNN)] at h2nuLe
        obtain ⟨h2nuHalf, hdenAbs, hPre2⟩ := hPre1 two_nu_hi h2nuGe h2nuLe
        fsteps_straight
        refine head_wp_call (vs := (0x3FF0000000000000#64, two_nu_hi, ())) rfl
          (hSubLo (0x3FF0000000000000#64, two_nu_hi, ()) mem _ X
            ⟨f64IsFinite_one, h2nuF, by rw [f64ValRat_one]; exact hdenAbs,
              fun denom_lo hdenF hdenGe hdenLe => ?_⟩)
        rw [f64ValRat_one] at hdenGe hdenLe
        have h1m2nuNN : 0 ≤ 1 - f64ValRat two_nu_hi :=
          rat_sub_nonneg (Rat.le_trans h2nuHalf (rat_f_le_i 1 2 1 (by decide) (by decide)))
        rw [rat_abs_eq, ite_eq_left h1m2nuNN] at hdenGe
        obtain ⟨hdenQ, hcoeffAbs, hPre3⟩ := hPre2 denom_lo hdenGe
        have hdenPos : 0 < f64ValRat denom_lo :=
          rat_lt_of_lt_of_le (rat_f_pos 1 4 (by decide) (by decide)) hdenQ
        fsteps_straight; apply wp_unroll_group; intro _ _
        fguard => _ hdenNF
        rotate_left 1
        · exact False.elim (not_iv_is_finite_false hdenF hdenNF)
        fguard => _ hdenLe0
        rotate_left 1
        · have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr hdenPos
          rw [hgt] at hdenLe0; cases hdenLe0
        fsteps_straight
        refine head_wp_call (vs := (nu_hi, denom_lo, ())) rfl
          (hDivHi (nu_hi, denom_lo, ()) mem _ X
            ⟨hnuF, hdenF, rat_ne_of_gt hdenPos, hcoeffAbs,
              fun coeff_hi hcoeffF hcoeffGe hcoeffLe => ?_⟩)
        rw [rat_abs_eq, ite_eq_left (rat_div_nonneg hnuNN hdenPos)] at hcoeffLe
        have hcoeffNN : 0 ≤ f64ValRat coeff_hi :=
          Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeffGe
        have hcoeffLe1 := hPre3 coeff_hi hcoeffLe
        have habs872 : f64ValRat abs_s ≤ pow2Z 872 := Rat.le_trans habsBd h872
        have hcabsAbs : (f64ValRat coeff_hi * f64ValRat abs_s).abs ≤ pow2Z 950 := by
          rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcoeffNN habsNN)]
          have hm := Rat.mul_le_mul_of_nonneg_right hcoeffLe1 habsNN
          rw [Rat.one_mul] at hm
          exact Rat.le_trans hm (Rat.le_trans habs872 (pow2Z_le_of_le (by decide)))
        fsteps_straight
        refine head_wp_call (vs := (coeff_hi, abs_s, ())) rfl
          (hMulHi (coeff_hi, abs_s, ()) mem _ X
            ⟨hcoeffF, haF, hcabsAbs, fun c_abs_hi hcabsF hcabsGe hcabsLe => ?_⟩)
        rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcoeffNN habsNN)] at hcabsLe
        have h2eNN : 0 ≤ 2 * eta64 := Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos)
        have hnetaAbs : (f64ValRat (f64OfInt (n.toNat : Int)) * f64ValRat ivEtaBits).abs ≤
            pow2Z 950 := by
          rw [hnf.2, ivEtaBits, f64ValRat_ivEta, rat_abs_eq,
            ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg h2eNN)]
          exact Rat.le_trans hne (pow2Z_le_of_le (by decide))
        fsteps_straight
        refine head_wp_call (vs := (f64OfInt (n.toNat : Int), ivEtaBits, ())) rfl
          (hMulHi (f64OfInt (n.toNat : Int), ivEtaBits, ()) mem _ X
            ⟨hnf.1, f64IsFinite_ivEta, hnetaAbs, fun n_eta_hi hnetaF hnetaGe hnetaLe => ?_⟩)
        rw [hnf.2, ivEtaBits, f64ValRat_ivEta] at hnetaGe hnetaLe
        rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg h2eNN)] at hnetaLe
        have herrArgNN : 0 ≤ f64ValRat c_abs_hi + f64ValRat n_eta_hi :=
          Rat.add_nonneg (Rat.le_trans (Rat.mul_nonneg hcoeffNN habsNN) hcabsGe)
            (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg h2eNN) hnetaGe)
        have herrArgAbs := dotComp_rump_err_abs hu4 he4 hne hcoeffNN hcoeffLe1 habsNN habs872
          hcabsLe hnetaLe herrArgNN
        fsteps_straight
        refine head_wp_call (vs := (c_abs_hi, n_eta_hi, ())) rfl
          (hAddHi (c_abs_hi, n_eta_hi, ()) mem _ X
            ⟨hcabsF, hnetaF, herrArgAbs, fun err_hi herrF herrGe herrLe => ?_⟩)
        rw [rat_abs_eq, ite_eq_left herrArgNN] at herrLe
        obtain ⟨_, herrUb, hloArgAbs, hhiArgAbs⟩ := dotComp_rump_chain_bounds hn1 hnM hA0 hB0
          hSbd habsNN habsBd hsAbsBd hnuGe hnuLe h2nuLe hdenGe hcoeffGe hcoeffLe hcabsGe hcabsLe
          hnetaGe hnetaLe herrGe herrLe
        fsteps_straight
        refine head_wp_call (vs := (s, err_hi, ())) rfl
          (hSubLo (s, err_hi, ()) mem _ X ⟨hsF, herrF, hloArgAbs, fun lo hloF hloGe hloLe => ?_⟩)
        fsteps_straight
        refine head_wp_call (vs := (s, err_hi, ())) rfl
          (hAddHi (s, err_hi, ()) mem _ X ⟨hsF, herrF, hhiArgAbs, fun hi hhiF hhiGe hhiLe => ?_⟩)
        fsteps_straight; apply wp_unroll_group; intro _ _
        fguard => _ hloNF
        rotate_left 1
        · exact False.elim (not_iv_is_finite_false hloF hloNF)
        fguard => _ hhiNF
        rotate_left 1
        · exact False.elim (not_iv_is_finite_false hhiF hhiNF)
        fsteps_straight
        obtain ⟨hSt1, hm1⟩ := store_f64_cell64 (a := loPtr) (v0 := lo0) lo (fperm% hm)
        refine ⟨hSt1, ?_⟩; fsteps_straight
        obtain ⟨hSt2, hm2⟩ := store_f64_cell64 (a := hiPtr) (v0 := hi0) hi (fperm% hm1)
        refine ⟨hSt2, ?_⟩; fsteps_straight
        have hFin := dotComp_rump_finish hasL hbsL hn1 hnM hA0 hB0 hSbd hEnt hsErr haLo hPbd
          habsNN hnuGe h2nuGe hdenLe hdenPos hcoeffGe hcabsGe hnetaGe herrGe herrUb hsAbsBd
          hloGe hloLe hhiGe hhiLe
        dsimp only [Arg.val]
        exact hQp lo hi _ ⟨fperm% hm2, hloF, hhiF, hFin.1, hFin.2.1, hFin.2.2.1, hFin.2.2.2⟩
      clear hJ
      fguard => _ _
      rotate_left 1
      · exact hRumpOk
      fsteps_straight; apply wp_unroll_group; intro J2 hJ2
      have hJezOk : ∀ (ez : Bool) (k : BitVec 64),
          (ez = true → ∀ idx < n.toNat,
            f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0) →
          J2 (ez, k, ()) mem := by
        intro ez k hEzAll
        apply hJ2 (ez, k, ()) mem
        fguard => hezT _
        · fsteps_straight
          obtain ⟨hSt1, hm1⟩ := store_f64_cell64 (a := loPtr) (v0 := lo0) 0#64 (fperm% hm)
          refine ⟨hSt1, ?_⟩; fsteps_straight
          obtain ⟨hSt2, hm2⟩ := store_f64_cell64 (a := hiPtr) (v0 := hi0) 0#64 (fperm% hm1)
          refine ⟨hSt2, ?_⟩; fsteps_straight
          have hF := dotComp_exactZero_finish hA0 hB0 (hEzAll hezT)
          dsimp only [Arg.val]
          exact hQp 0#64 0#64 _
            ⟨fperm% hm2, f64IsFinite_zero, f64IsFinite_zero, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
        · exact hRumpOk
      clear hJ2
      refine wp_loop_inv_same (ts := [i64])
        (fun (k, ()) => k.toNat ≤ n.toNat ∧
          ∀ idx < k.toNat,
            f64ValRat (as.getD idx 0#64) = 0 ∨ f64ValRat (bs.getD idx 0#64) = 0)
        (fun (k, ()) => n.toNat - k.toNat)
        (fun Jz hJz => by fsteps_straight; exact hJz _ ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
        (fun Jz (k, ()) hinvZ ihZ => ?_)
      rcases hinvZ with ⟨hkLe, hEz⟩
      fguard => hkLt hkGe
      · fsteps_straight; apply wp_unroll_group; intro _ _; fsteps_straight
        refine wp_ld (loadVal_f64_arr64_mul8 (i := k) (hasL.symm ▸ hkLt) hRa) ?_
        have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
          bv64_add1_toNat k (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hkLt hnM) 1)
            (by decide))
        fguard => _ haEq
        · fsteps_straight
          refine wp_ld (loadVal_f64_arr64_mul8 (i := k) (hbsL.symm ▸ hkLt) hRb) ?_
          fguard => _ hbEq
          · fsteps_straight; exact hJezOk false k (fun h => nomatch h)
          · fsteps_straight
            have hCur : f64ValRat (bs.getD k.toNat 0#64) = 0 := by
              by_cases hb0 : f64ValRat (bs.getD k.toNat 0#64) = 0
              · exact hb0
              · exfalso
                have h2 := (fcmpLeaf_ne_zero_iff (hEnt ⟨k.toNat, hkLt⟩).2.2.1).mpr hb0
                rw [getElem_eq_getD bs 0#64 (hbsL.symm ▸ hkLt) rfl] at hbEq
                exact Bool.false_ne_true (hbEq.symm.trans h2)
            exact ihZ (k + 1#64, ())
              (by dsimp only; rw [hk1]; exact nat_sub_step_lt (by decide) hkLt)
              (dotComp_ez_step hkLt hk1 hEz (Or.inr hCur))
        · fsteps_straight
          have hCur : f64ValRat (as.getD k.toNat 0#64) = 0 := by
            by_cases ha0 : f64ValRat (as.getD k.toNat 0#64) = 0
            · exact ha0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff (hEnt ⟨k.toNat, hkLt⟩).1).mpr ha0
              rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl] at haEq
              exact Bool.false_ne_true (haEq.symm.trans h1)
          exact ihZ (k + 1#64, ())
            (by dsimp only; rw [hk1]; exact nat_sub_step_lt (by decide) hkLt)
            (dotComp_ez_step hkLt hk1 hEz (Or.inl hCur))
      · fsteps_straight
        have hkEq : k.toNat = n.toNat := Nat.le_antisymm hkLe hkGe
        exact hJezOk true k (fun _ idx hidx => hEz idx (hkEq.symm ▸ hidx))

/-- `iv_norm2_sq_f64` satisfies `ivNorm2SqF64CompSpec`. -/
public theorem iv_norm2_sq_f64_comp_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec) :
    ∀ xs m Q X, ivNorm2SqF64CompSpec xs m Q X → Func.wp Γ iv_norm2_sq_f64_body xs m Q X := by
  rintro ⟨aPtr, n, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨as, lo0, hi0, R, A, hm, hasL, hn1, hnM, hA0, hSbd,
    hEnt, hQ⟩
  unfold Func.wp iv_norm2_sq_f64_body
  have hAlias : ∀ mR, (array64 aPtr as ⋆ R) mR →
      (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 aPtr as ⋆ Rb) mR) :=
    fun mR hmR => ⟨⟨R, hmR⟩, ⟨R, hmR⟩⟩
  have hmDot : (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ (array64 aPtr as ⋆ R)) mem := fperm% hm
  have hSbd' : (n.toNat : Rat) * A * A ≤ pow2Z 870 := by
    unfold ratSq at hSbd; rwa [Rat.mul_assoc]
  fsteps_straight
  refine head_wp_call (vs := (aPtr, aPtr, n, loPtr, hiPtr, ())) rfl
    (hDot (aPtr, aPtr, n, loPtr, hiPtr, ()) mem _ X
      ⟨as, as, lo0, hi0, array64 aPtr as ⋆ R, A, A, hmDot, hAlias, hasL, hasL, hn1, hnM,
        hA0, hA0, hSbd', fun i => ⟨(hEnt i).1, (hEnt i).2, (hEnt i).1, (hEnt i).2⟩,
        fun lo' hi' m1 hm1 hloF hhiF hloGe hloLe hhiGe hhiLe => ?_⟩)
  have hdotSelf : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) =
      normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) := dot_self _
  rw [hdotSelf] at hloGe hloLe hhiGe hhiLe
  have hsqEq : (n.toNat : Rat) * A * A = (n.toNat : Rat) * ratSq A := by
    unfold ratSq; rw [Rat.mul_assoc]
  rw [hsqEq] at hloGe hhiLe
  fguard; apply wp_unroll_group; intro _ hJs
  refine wp_ld (loadVal_f64_cell64 (a := loPtr) (v := lo') (fperm% hm1)) ?_
  fguard => _ hge0
  · fsteps_straight
    obtain ⟨hSt, hm2⟩ := store_f64_cell64 (a := loPtr) (v0 := lo') 0#64 (fperm% hm1)
    refine ⟨hSt, ?_⟩; fsteps_straight; dsimp only [Arg.val]
    exact hQ 0#64 hi' _ (fperm% hm2) f64IsFinite_zero hhiF
      (by rw [f64ValRat_zero]; decide)
      (by rw [f64ValRat_zero]; exact normSq_nonneg _) hhiGe hhiLe
  · fsteps_straight
    have hloNN : 0 ≤ f64ValRat lo' := by
      by_cases hnn : 0 ≤ f64ValRat lo'
      · exact hnn
      · exfalso
        have hlt := (fcmpLeaf_lt_zero_iff hloF).mpr (Rat.not_le.mp hnn)
        rw [hlt] at hge0; cases hge0
    exact hQ lo' hi' m1 (fperm% hm1) hloF hhiF hloNN hloLe hhiGe hhiLe

/-! ## 3. Combined `dualGapIv64Cert` (`18` Functions, Zero Duplication of Soundness Proofs) -/

public theorem dualGapIv64Cert : SegCert [] iv64Fns dualGapIv64Specs := by
  intro Γ _ hSat
  have hUp : Γ.Has "f64_next_up" f64NextUpSpec :=
    Env.Sat.has (e := ⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by xfree)
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by xfree)
  have hAddHiC : Γ.Has "f64_add_hi" (specOr f64AddHiSpec f64AddHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], specOr f64AddHiSpec f64AddHiCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hSubLoC : Γ.Has "f64_sub_lo" (specOr f64SubLoSpec f64SubLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], specOr f64SubLoSpec f64SubLoCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hMulHiC : Γ.Has "f64_mul_hi" (specOr f64MulHiSpec f64MulHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], specOr f64MulHiSpec f64MulHiCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hDivHiC : Γ.Has "f64_div_hi" (specOr f64DivHiSpec f64DivHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_div_hi", [f64, f64], [f64], specOr f64DivHiSpec f64DivHiCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hSqrtHiC : Γ.Has "f64_sqrt_hi" (specOr f64SqrtHiSpec f64SqrtHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], specOr f64SqrtHiSpec f64SqrtHiCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hDotC : Γ.Has "iv_dot_f64" (specOr ivDotF64Spec ivDotF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool],
      specOr ivDotF64Spec ivDotF64CompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hNormErrC : Γ.Has "iv_norm_dot_err_hi" (specOr ivNormDotErrHiSpec ivNormDotErrHiCompSpec) :=
    Env.Sat.has (e := ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64],
      specOr ivNormDotErrHiSpec ivNormDotErrHiCompSpec, true⟩)
      hSat (by simp [dualGapIv64Specs]) (by intro _ _ _ _ _ h; exact h)
  have hAddHi := has_of_specOr_left hAddHiC
  have hAddHiComp := has_of_specOr_right hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC
  have hSubLoComp := has_of_specOr_right hSubLoC
  have hMulHi := has_of_specOr_left hMulHiC
  have hMulHiComp := has_of_specOr_right hMulHiC
  have hDivHi := has_of_specOr_left hDivHiC
  have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi := has_of_specOr_left hSqrtHiC
  have hSqrtHiComp := has_of_specOr_right hSqrtHiC
  have hDot := has_of_specOr_left hDotC
  have hDotComp := has_of_specOr_right hDotC
  have hNormErr := has_of_specOr_left hNormErrC
  have hNormErrComp := has_of_specOr_right hNormErrC
  exact ⟨SpecEntry.Impl.of (f64_next_up_wp Γ),
    SpecEntry.Impl.of (f64_next_dn_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (f64_add_lo_wp Γ hDn) (f64_add_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_add_hi_wp Γ hUp) (f64_add_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (f64_sub_lo_wp Γ hDn) (f64_sub_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_sub_hi_wp Γ hUp) (f64_sub_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (f64_mul_lo_wp Γ hDn) (f64_mul_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_mul_hi_wp Γ hUp) (f64_mul_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (f64_div_lo_wp Γ hDn) (f64_div_lo_comp_wp Γ hDn)),
    SpecEntry.Impl.of (impl_of_specOr (f64_div_hi_wp Γ hUp) (f64_div_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (f64_sqrt_lo_wp Γ hDn),
    SpecEntry.Impl.of (impl_of_specOr (f64_sqrt_hi_wp Γ hUp) (f64_sqrt_hi_comp_wp Γ hUp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_dot_f64_wp Γ hAddHi hSubLo hMulHi hDivHi)
      (iv_dot_f64_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm2_sq_f64_wp Γ hDot)
      (iv_norm2_sq_f64_comp_wp Γ hDotComp)),
    SpecEntry.Impl.of (iv_dot_norm_f64_wp Γ hAddHi hSubLo),
    SpecEntry.Impl.of (impl_of_specOr (iv_dot_and_norm_f64_wp Γ)
      (iv_dot_and_norm_f64_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm_dot_err_hi_wp Γ hAddHi hMulHi hSqrtHi)
      (iv_norm_dot_err_hi_comp_wp Γ hAddHiComp hMulHiComp hSqrtHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (iv_norm_enclose_pair_wp Γ hAddHi hSubLo hNormErr)
      (iv_norm_enclose_pair_comp_wp Γ hAddHiComp hSubLoComp hAddHi hSubLo hNormErrComp)),
    trivial⟩

#assert_std3 dualGapIv64Cert

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
