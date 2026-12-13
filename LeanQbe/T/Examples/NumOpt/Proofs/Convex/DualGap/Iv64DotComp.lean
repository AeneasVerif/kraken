/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotNormComp
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Iv64DotComp`: Dot/Norm Completeness & `dualGapIv64Cert` (`<= std3`)

Verifies completeness contracts for `iv_dot_f64` and `iv_norm2_sq_f64` and assembles the full
18-function `dualGapIv64Cert : SegCert [] iv64Fns dualGapIv64Specs`, reusing `Proofs.Iv64.*_wp`
verbatim for every `Or.inl` branch.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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
      (pow2Z_le_lt_maxFinP_1000 (Rat.le_trans hprodAbs hAB) (by omega))
  have hmix := fmul_mixedRnErr haF hbF hpF
  have hpAbs : (f64ValRat (f64Mul aBit bBit)).abs ≤ (1 + u64) * (A * B) + eta64 := by
    have htri := rat_abs_add_le (f64ValRat (f64Mul aBit bBit) - f64ValRat aBit * f64ValRat bBit)
      (f64ValRat aBit * f64ValRat bBit)
    rw [show f64ValRat (f64Mul aBit bBit) - f64ValRat aBit * f64ValRat bBit +
        f64ValRat aBit * f64ValRat bBit = f64ValRat (f64Mul aBit bBit) by grind] at htri
    unfold MixedRnErr at hmix
    have hm := Rat.mul_le_mul_of_nonneg_left hprodAbs (Rat.le_of_lt u64_pos)
    grind
  exact ⟨hnan, hpF, hmix, hpAbs⟩

public theorem ratPow_one_add_u64_le_5_4 {k : Nat} (hk : k ≤ bwenMaxDim) :
    ratPow (1 + u64) k ≤ (5 : Rat) / 4 := by
  have hkR : (k : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hk
  have hnu : (k : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hkR (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
      unfold u64; rw [← pow2Z_add]; rfl
    grind
  have h33 : pow2Z (-33) ≤ (1 : Rat) / 8 := by
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h8]; exact pow2Z_le_of_le (by omega)
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k (by grind)
  have hdiv : (k : Rat) * u64 / (1 - (k : Rat) * u64) ≤ (1 : Rat) / 4 := by
    rw [rat_div_le_iff (by grind)]; grind
  have hle := Rat.le_trans hgam hdiv
  grind

private theorem iv_dot_comp_add_finite {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxB : (f64ValRat x).abs ≤ bx) (hyB : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.add .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Add x y) = true := by
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have habs : (f64ValRat x + f64ValRat y).abs ≤ pow2Z 890 := by
    have htri := rat_abs_add_le (f64ValRat x) (f64ValRat y); grind
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))⟩

private theorem foldl_range_four_lanes_c (f : Nat → Rat) :
    ∀ q : Nat,
      (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 =
      ((List.range q).foldl (fun acc k => acc + f (4 * k)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 1)) 0) +
      ((List.range q).foldl (fun acc k => acc + f (4 * k + 2)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 3)) 0)
  | 0 => by simp; grind
  | q + 1 => by
    have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
    rw [h4]
    have step : ∀ m : Nat,
        (List.range (m + 1)).foldl (fun acc i => acc + f i) 0 =
          (List.range m).foldl (fun acc i => acc + f i) 0 + f m := fun m => by
      rw [List.range_succ, List.foldl_append]; simp
    have hstep4 :
        (List.range (4 * q + 4)).foldl (fun acc i => acc + f i) 0 =
          (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 +
          f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3) := by
      rw [show 4 * q + 4 = (4 * q + 3) + 1 by omega, step,
          show 4 * q + 3 = (4 * q + 2) + 1 by omega, step,
          show 4 * q + 2 = (4 * q + 1) + 1 by omega, step, step]
    rw [hstep4, foldl_range_four_lanes_c f q,
      List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]; grind

private theorem foldl_range_sum_abs_le_c (f : Nat → Rat) :
    ∀ q : Nat,
      0 ≤ (List.range q).foldl (fun acc k => acc + (f k).abs) 0 ∧
      ((List.range q).foldl (fun acc k => acc + f k) 0).abs ≤
        (List.range q).foldl (fun acc k => acc + (f k).abs) 0
  | 0 => by simp
  | q + 1 => by
    obtain ⟨hnn, habs⟩ := foldl_range_sum_abs_le_c f q
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 := rat_abs_nonneg (f q)
    have h2 := rat_abs_add_le ((List.range q).foldl (fun acc k => acc + f k) 0) (f q)
    exact ⟨by grind, by grind⟩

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

private theorem fadd_valRat_of_zero_left {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hx0 : f64ValRat x = 0)
    (hyF : f64IsFinite y = true) (haddF : f64IsFinite (f64Add x y) = true) :
    f64ValRat (f64Add x y) = f64ValRat y := by
  have hnear := fadd_isNearestF64 hxF hyF haddF
  have h0 := hnear.2 y hyF
  rw [hx0, show (0 : Rat) + f64ValRat y = f64ValRat y by grind,
    show f64ValRat y - f64ValRat y = 0 by grind, show (0 : Rat).abs = 0 by decide] at h0
  rw [rat_abs_le_iff] at h0; grind

private theorem dotComp_step_lane {sOld pNew sNew aOld aNew aBit bBit : BitVec 64}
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
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ n by omega)
  have hAB : A * B ≤ pow2Z 870 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg hA0 hB0); grind
  have ⟨hpNan, hpF, _, hpAbs⟩ := prod_bound_of_entry haF hbF haA hbB hAB
  have hpEq : pNew = f64Mul aBit bBit := floatResultRel_eq_pack_of_res_not_nan hpRel hpNan
  have hpNewF : f64IsFinite pNew = true := hpEq ▸ hpF
  have hpAbsF : f64IsFinite (pNew &&& ivAbsMask) = true := by
    rw [ivAbsMask, f64IsFinite_fabs]; exact hpNewF
  let d := if q = 0 then 0 else q - 1
  have hdLeM : d ≤ bwenMaxDim := by dsimp only [d]; split <;> omega
  have hpow2 : ratPow (1 + u64) d ≤ 2 := by
    have := ratPow_one_add_u64_le_5_4 hdLeM; grind
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h1u : 1 + u64 ≤ 2 := by grind
  have hTermNN : 0 ≤ (1 + u64) * (A * B) + eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) (Rat.mul_nonneg hA0 hB0)
    have := eta64_pos; grind
  have hAoldLe : Aold ≤ 2 * pow2Z 870 + (n : Rat) * eta64 := by
    have hqLeN : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hm1 := Rat.mul_le_mul_of_nonneg_right hqLeN hTermNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right h1u (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.mul_nonneg hA0 hB0))
    grind
  have hsOldAbs : (f64ValRat sOld).abs ≤ 2 * Aold := by
    have htri := rat_abs_add_le (f64ValRat sOld - Eold) Eold
    rw [show f64ValRat sOld - Eold + Eold = f64ValRat sOld by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right hpow2 hAnn
    dsimp only [d] at hm hsErr; grind
  have haOldNN : 0 ≤ f64ValRat aOld := by
    have := Rat.mul_nonneg (ratPow_nonneg (q := 1 - u64) (by grind) d) hAnn
    dsimp only [d] at this haLo; grind
  have haOldAbs : (f64ValRat aOld).abs ≤ 2 * Aold := by
    rw [rat_abs_eq, ite_eq_left haOldNN]
    have hm := Rat.mul_le_mul_of_nonneg_right hpow2 hAnn
    dsimp only [d] at hm haHi; grind
  have hSum890 : 2 * Aold + ((1 + u64) * (A * B) + eta64) ≤ pow2Z 890 := by
    have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
    have hne : (n : Rat) * eta64 ≤ pow2Z 870 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have hle := pow2Z_le_of_le (show (-1055 : Int) ≤ 870 by omega)
      grind
    have he1 : eta64 ≤ pow2Z 870 := pow2Z_le_of_le (by omega)
    have h1uAB : (1 + u64) * (A * B) ≤ 2 * pow2Z 870 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hAB (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_right h1u (Rat.le_of_lt (pow2Z_pos 870))
      grind
    have h874 : pow2Z 874 = 16 * pow2Z 870 := by
      rw [show (874 : Int) = 873 + 1 by omega, pow2Z_add_one,
          show (873 : Int) = 872 + 1 by omega, pow2Z_add_one,
          show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (874 : Int) ≤ 890 by omega)
    have := pow2Z_pos 870; grind
  have ⟨hsNan, hsF⟩ := iv_dot_comp_add_finite hsOldF hpNewF hsOldAbs (hpEq ▸ hpAbs) hSum890
  have ⟨haNan, haF'⟩ := iv_dot_comp_add_finite haOldF hpAbsF haOldAbs
    (by rw [ivAbsMask, f64ValRat_fabs, rat_abs_eq, ite_eq_left (rat_abs_nonneg _),
      hpEq]; exact hpAbs)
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
    rw [Rat.natCast_add]; grind
  refine ⟨hsNewF, haNewF, ?_, ?_, ?_, hAnewBd⟩
  · by_cases hq0 : q = 0
    · subst hq0
      have hA0z : Aold = 0 := by
        have h0 : ((0 : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) = 0 := by grind
        grind
      have hE0z : Eold = 0 := by rw [hA0z] at hEabs; rw [rat_abs_le_iff] at hEabs; grind
      have hs0z : f64ValRat sOld = 0 := by
        simp only [↓reduceIte, ratPow_zero, hA0z, hE0z] at hsErr
        rw [rat_abs_le_iff] at hsErr; grind
      have hval : f64ValRat sNew = f64ValRat (f64Mul aBit bBit) := by
        rw [hsEq, fadd_valRat_of_zero_left hsOldF hs0z hpNewF hsF, hpEq]
      rw [hval, hE0z, hA0z, ratPow_zero,
        show f64ValRat (f64Mul aBit bBit) - (0 + f64ValRat (f64Mul aBit bBit)) = 0 by grind,
        show (0 : Rat).abs = 0 by decide]; grind
    · have hdEq : d = q - 1 := by dsimp only [d]; simp [hq0]
      have hcomb := pureRelAdd_combine (dL := q - 1) (dR := 0) (Rat.le_of_lt u64_pos)
        hAnn (rat_abs_nonneg _) hEabs Rat.le_refl
          (by dsimp only [d] at hdEq; rw [← hdEq]; exact hsErr)
        (by rw [ratPow_zero, show f64ValRat (f64Mul aBit bBit) - f64ValRat (f64Mul aBit bBit) = 0 by
            grind, show (0 : Rat).abs = 0 by decide]; grind) haddS
      rw [Nat.max_eq_left (Nat.zero_le _), show q - 1 + 1 = q by omega] at hcomb
      exact hcomb
  · by_cases hq0 : q = 0
    · subst hq0
      have hA0z : Aold = 0 := by
        have h0 : ((0 : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) = 0 := by grind
        grind
      have ha0z : f64ValRat aOld = 0 := by
        simp only [↓reduceIte, ratPow_zero, hA0z] at haLo haHi; grind
      have hval : f64ValRat aNew = (f64ValRat (f64Mul aBit bBit)).abs := by
        rw [haEq, fadd_valRat_of_zero_left haOldF ha0z hpAbsF haF', ivAbsMask, f64ValRat_fabs, hpEq]
      rw [hval, hA0z, ratPow_zero]; grind
    · have hdEq : d = q - 1 := by dsimp only [d]; simp [hq0]
      have hcomb := pureRelAbsAdd_combine (dL := q - 1) (dR := 0)
        (aL := f64ValRat aOld) (aR := (f64ValRat (f64Mul aBit bBit)).abs)
        (A_L := Aold) (A_R := (f64ValRat (f64Mul aBit bBit)).abs) (a := f64ValRat aNew)
        (Rat.le_of_lt u64_pos) hu1 hAnn (rat_abs_nonneg _)
        (by dsimp only [d] at hdEq; rw [← hdEq]; exact haLo)
        (by rw [ratPow_zero]; grind) haddA
      rw [Nat.max_eq_left (Nat.zero_le _), show q - 1 + 1 = q by omega] at hcomb
      exact hcomb
  · by_cases hq0 : q = 0
    · subst hq0
      have hA0z : Aold = 0 := by
        have h0 : ((0 : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) = 0 := by grind
        grind
      have ha0z : f64ValRat aOld = 0 := by
        simp only [↓reduceIte, ratPow_zero, hA0z] at haLo haHi; grind
      have hval : f64ValRat aNew = (f64ValRat (f64Mul aBit bBit)).abs := by
        rw [haEq, fadd_valRat_of_zero_left haOldF ha0z hpAbsF haF', ivAbsMask, f64ValRat_fabs, hpEq]
      rw [hval, hA0z, ratPow_zero]; grind
    · have hdEq : d = q - 1 := by dsimp only [d]; simp [hq0]
      have haOldLe : f64ValRat aOld ≤ ratPow (1 + u64) (q - 1) * Aold := by
        dsimp only [d] at hdEq; rw [← hdEq]; exact haHi
      have hpowGe : 1 ≤ ratPow (1 + u64) (q - 1) := by
        have :=
          ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (q - 1))
        rwa [ratPow_zero] at this
      have hsumLe : f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs ≤
          ratPow (1 + u64) (q - 1) * (Aold + (f64ValRat (f64Mul aBit bBit)).abs) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hpowGe
          (rat_abs_nonneg (f64ValRat (f64Mul aBit bBit)))
        grind
      have hsumNN : 0 ≤ f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs := by
        have := rat_abs_nonneg (f64ValRat (f64Mul aBit bBit)); grind
      rw [rat_abs_eq (f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs),
        ite_eq_left hsumNN] at haddA
      have haNewLe : f64ValRat aNew ≤
          (1 + u64) * (f64ValRat aOld + (f64ValRat (f64Mul aBit bBit)).abs) := by
        rw [rat_abs_le_iff] at haddA; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hsumLe (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have hpowSucc : (1 + u64) * ratPow (1 + u64) (q - 1) = ratPow (1 + u64) q := by
        rw [← ratPow_succ, show q - 1 + 1 = q by omega]
      have hassoc : (1 + u64) * (ratPow (1 + u64) (q - 1) *
          (Aold + (f64ValRat (f64Mul aBit bBit)).abs)) =
          ((1 + u64) * ratPow (1 + u64) (q - 1)) *
          (Aold + (f64ValRat (f64Mul aBit bBit)).abs) := by grind
      rw [hassoc, hpowSucc] at hm; grind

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
  have hp2 : ratPow (1 + u64) d ≤ 2 := by
    have := ratPow_one_add_u64_le_5_4 (k := d) (by omega); grind
  have hxA : (f64ValRat x).abs ≤ 2 * Ax := by
    have htri := rat_abs_add_le (f64ValRat x - Ex) Ex
    rw [show f64ValRat x - Ex + Ex = f64ValRat x by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right hp2 hAx; grind
  have hyA : (f64ValRat y).abs ≤ 2 * Ay := by
    have htri := rat_abs_add_le (f64ValRat y - Ey) Ey
    rw [show f64ValRat y - Ey + Ey = f64ValRat y by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right hp2 hAy; grind
  have ⟨hnan, hzF⟩ := iv_dot_comp_add_finite hxF hyF hxA hyA (by grind)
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
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hp2 : ratPow (1 + u64) d ≤ 2 := by
    have := ratPow_one_add_u64_le_5_4 (k := d) (by omega); grind
  have hxNN : 0 ≤ f64ValRat x :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg (by grind) d) hAx) hxl
  have hyNN : 0 ≤ f64ValRat y :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg (by grind) d) hAy) hyl
  have hxA : (f64ValRat x).abs ≤ 2 * Ax := by
    rw [rat_abs_eq, ite_eq_left hxNN]
    have hm := Rat.mul_le_mul_of_nonneg_right hp2 hAx; grind
  have hyA : (f64ValRat y).abs ≤ 2 * Ay := by
    rw [rat_abs_eq, ite_eq_left hyNN]
    have hm := Rat.mul_le_mul_of_nonneg_right hp2 hAy; grind
  have ⟨hnan, hzF⟩ := iv_dot_comp_add_finite hxF hyF hxA hyA (by grind)
  have hzEq : z = f64Add x y := floatResultRel_eq_pack_of_res_not_nan hzRel hnan
  have hadd := fadd_exact_subnormal_relErr hxF hyF hzF
  rw [← hzEq] at hadd
  have hcLo := pureRelAbsAdd_combine (Rat.le_of_lt u64_pos) hu1 hAx hAy hxl hyl hadd
  rw [Nat.max_self] at hcLo
  rw [rat_abs_eq (f64ValRat x + f64ValRat y), ite_eq_left (by grind)] at hadd
  have hzLe : f64ValRat z ≤ (1 + u64) * (f64ValRat x + f64ValRat y) := by
    rw [rat_abs_le_iff] at hadd; grind
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show f64ValRat x + f64ValRat y ≤ ratPow (1 + u64) d * (Ax + Ay) by grind)
    (by have := u64_pos; grind : 0 ≤ 1 + u64)
  have hassoc : (1 + u64) * (ratPow (1 + u64) d * (Ax + Ay)) =
      ratPow (1 + u64) (d + 1) * (Ax + Ay) := by rw [ratPow_succ]; grind
  rw [hassoc] at hm
  exact ⟨hzEq ▸ hzF, hcLo, by grind⟩

private theorem dotComp_combine_4lanes {s0 s1 s2 s3 s01 s23 s a0 a1 a2 a3 a01 a23 abs_s : BitVec 64}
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
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h1u : 1 + u64 ≤ 2 := by grind
  have hAtotBd : Atot ≤ ((4 * q : Nat) : Rat) * ((1 + u64) * (A * B) + eta64) := by
    have hc : ((4 * q : Nat) : Rat) = 4 * (q : Rat) := by simp [Rat.natCast_mul]
    rw [hc]; dsimp only [Atot]; grind
  have hTermNN : 0 ≤ (1 + u64) * (A * B) + eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) (Rat.mul_nonneg hA0 hB0)
    have := eta64_pos; grind
  have hAtot875 : 4 * Atot ≤ pow2Z 890 := by
    have h4qN : ((4 * q : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr h4q
    have hm1 := Rat.mul_le_mul_of_nonneg_right h4qN hTermNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right h1u (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.mul_nonneg hA0 hB0))
    have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
    have hne : (n : Rat) * eta64 ≤ pow2Z 870 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have hle := pow2Z_le_of_le (show (-1055 : Int) ≤ 870 by omega)
      grind
    have h874 : pow2Z 874 = 16 * pow2Z 870 := by
      rw [show (874 : Int) = 873 + 1 by omega, pow2Z_add_one,
          show (873 : Int) = 872 + 1 by omega, pow2Z_add_one,
          show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (874 : Int) ≤ 890 by omega)
    have := pow2Z_pos 870; grind
  have h01bd : 4 * (A0 + A1) ≤ pow2Z 890 := by dsimp only [Atot] at hAtot875; grind
  have h23bd : 4 * (A2 + A3) ≤ pow2Z 890 := by dsimp only [Atot] at hAtot875; grind
  have hallbd : 4 * ((A0 + A1) + (A2 + A3)) ≤ pow2Z 890 := hAtot875
  have h01nn : 0 ≤ A0 + A1 := by grind
  have h23nn : 0 ≤ A2 + A3 := by grind
  have hE01 : (E0 + E1).abs ≤ A0 + A1 := Rat.le_trans (rat_abs_add_le E0 E1) (by grind)
  have hE23 : (E2 + E3).abs ≤ A2 + A3 := Rat.le_trans (rat_abs_add_le E2 E3) (by grind)
  obtain ⟨hs01F, hs01e⟩ :=
    dotComp_mkPair (by omega) hA0nn hA1nn hE0 hE1 h01bd hs0F hs1F hs0e hs1e hs01r
  obtain ⟨hs23F, hs23e⟩ :=
    dotComp_mkPair (by omega) hA2nn hA3nn hE2 hE3 h23bd hs2F hs3F hs2e hs3e hs23r
  obtain ⟨hsF, hse⟩ :=
    dotComp_mkPair (by omega) h01nn h23nn hE01 hE23 hallbd hs01F hs23F hs01e hs23e hsr
  obtain ⟨ha01F, ha01l, ha01u⟩ := dotComp_mkAbsPair (by omega) hA0nn hA1nn h01bd ha0F ha1F
    ha0l ha0u ha1l ha1u ha01r
  obtain ⟨ha23F, ha23l, ha23u⟩ := dotComp_mkAbsPair (by omega) hA2nn hA3nn h23bd ha2F ha3F
    ha2l ha2u ha3l ha3u ha23r
  obtain ⟨haF, hal, hau⟩ := dotComp_mkAbsPair (by omega) h01nn h23nn hallbd ha01F ha23F
    ha01l ha01u ha23l ha23u har
  have hdep : q - 1 + 1 + 1 ≤ 4 * q - 1 := by omega
  have hMono := ratPow_mono_of_ge_one (q := 1 + u64) (by have := u64_pos; grind) hdep
  have hAnti := ratPow_antitone_le (q := 1 - u64) (by grind) (by have := u64_pos; grind) hdep
  have hAtotNN : 0 ≤ Atot := by dsimp only [Atot]; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right
    (show ratPow (1 + u64) (q - 1 + 1 + 1) - 1 ≤ ratPow (1 + u64) (4 * q - 1) - 1 by grind) hAtotNN
  have h2 := Rat.mul_le_mul_of_nonneg_right hAnti hAtotNN
  have h3 := Rat.mul_le_mul_of_nonneg_right hMono hAtotNN
  dsimp only [Atot, Etot] at h1 h2 h3 ⊢
  exact ⟨hsF, haF, Rat.le_trans hse h1, Rat.le_trans h2 hal, Rat.le_trans hau h3, hAtotBd⟩

/-- Pure post-loop Rump enclosure + tight accuracy lemma for `iv_dot_f64_comp_wp`. -/
private theorem dotComp_rump_finish {n : Nat} {as bs : List (BitVec 64)}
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
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnMax : n < 2 ^ 51 := by omega
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hAB1 : A * B ≤ pow2Z 870 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.mul_nonneg hA0 hB0); grind
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h1u : 1 + u64 ≤ 2 := by grind
  have huLt1 : u64 < 1 := by
    have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at h1; unfold u64; grind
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
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have hbBit : bs.getD k 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [haBit, hbBit, show f64Mul 0#64 0#64 = 0#64 by decide, f64ValRat_zero]
      unfold MixedRnErr; have := eta64_pos
      rw [show (0 : Rat) * 0 = 0 by grind, show (0 : Rat) - 0 = 0 by grind,
        show (0 : Rat).abs = 0 by decide]; grind) n
  have hBern := one_sub_mul_le_pow (Rat.le_of_lt u64_pos) hu1 (n - 1)
  have habsLin := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBern hPnn) haLo
  have hdotEq : dot aVec bVec = (List.range n).foldl (fun acc k =>
      acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hEnc := iv_dot_rump_enclosure hn1 hnMax hPnn habsNN hsErr habsLin hProdInv
    hnuGe h2nuGe hdenLe hdenPos hcoeffGe (by grind) hloLe hhiGe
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
        simp only [List.range_zero, List.foldl_nil,
          show ((0 : Nat) : Rat) = 0 from rfl,
          show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]
        grind
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have h1 := ih (by omega)
        have he := hEnt ⟨m, by omega⟩
        have hmix := (prod_bound_of_entry he.1 he.2.2.1 he.2.1 he.2.2.2 hAB1).2.2.1
        unfold MixedRnErr at hmix
        have hpa : (f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)).abs ≤ A * B := by
          rw [rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
        have hmu := Rat.mul_le_mul_of_nonneg_left hpa (Rat.le_of_lt u64_pos)
        have htri := rat_abs_add_le
          ((List.range m).foldl (fun acc k =>
            acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
           (List.range m).foldl (fun acc k =>
            acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0)
          (f64ValRat (f64Mul (as.getD m 0#64) (bs.getD m 0#64)) -
           f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64))
        rw [show (List.range m).foldl (fun acc k =>
            acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
          (List.range m).foldl (fun acc k =>
            acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 +
          (f64ValRat (f64Mul (as.getD m 0#64) (bs.getD m 0#64)) -
           f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)) =
          ((List.range m).foldl (fun acc k =>
            acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 +
            f64ValRat (f64Mul (as.getD m 0#64) (bs.getD m 0#64))) -
          ((List.range m).foldl (fun acc k =>
            acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 +
            f64ValRat (as.getD m 0#64) * f64ValRat (bs.getD m 0#64)) by grind] at htri
        rw [Rat.natCast_add]; grind
    have h := aux n (Nat.le_refl _); grind
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnuLe : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hsDotDiff : (f64ValRat s - dot aVec bVec).abs ≤
      5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
    have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) (n - 1) (by
      have h1 : ((n - 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
      have h33 : pow2Z (-33) < 1 := by
        have := pow2Z_le_of_le (show (-33 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at this; grind
      grind)
    have hgamLe : ratPow (1 + u64) (n - 1) - 1 ≤ 2 * (n : Rat) * u64 := by
      have h1 : ((n - 1 : Nat) : Rat) * u64 ≤ (n : Rat) * u64 :=
        Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
          (Rat.le_of_lt u64_pos)
      have h33 : pow2Z (-33) ≤ (1 : Rat) / 2 := by
        rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      have hden : (1 : Rat) / 2 ≤ 1 - ((n - 1 : Nat) : Rat) * u64 := by grind
      have hdiv : ((n - 1 : Nat) : Rat) * u64 / (1 - ((n - 1 : Nat) : Rat) * u64) ≤
          2 * (n : Rat) * u64 := by
        rw [rat_div_le_iff (by grind)]
        have hnuNN : 0 ≤ 2 * (n : Rat) * u64 :=
          Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
            (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)
        have hm := Rat.mul_le_mul_of_nonneg_left hden hnuNN
        grind
      exact Rat.le_trans hgam hdiv
    have hm1 := Rat.mul_le_mul_of_nonneg_right hgamLe hPnn
    have hm2 := Rat.mul_le_mul_of_nonneg_left hPbd
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos)))
    have h2nu : 2 * (n : Rat) * u64 ≤ 1 := by
      have h32 : 2 * pow2Z (-33) = pow2Z (-32) := (pow2Z_add_one (-33)).symm
      have hle := pow2Z_le_of_le (show (-32 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hne := Rat.mul_le_mul_of_nonneg_right h2nu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos))
    have hm1u := Rat.mul_le_mul_of_nonneg_right h1u
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0)))
    have htri := rat_abs_add_le
      (f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0)
      ((List.range n).foldl (fun acc k =>
        acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0 -
       (List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0)
    rw [show f64ValRat s - _ + (_ - _) = f64ValRat s - (List.range n).foldl (fun acc k =>
        acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 by grind] at htri
    have huN : u64 * ((n : Rat) * A * B) ≤ (n : Rat) * u64 * ((n : Rat) * A * B) := by
      have := Rat.mul_le_mul_of_nonneg_right hn1R
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0)))
      grind
    rw [hdotEq]; grind
  have herrNN : 0 ≤ f64ValRat err_hi := by
    have hcNN : 0 ≤ f64ValRat coeff_hi :=
      Rat.le_trans
        (rat_div_nonneg
        (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuGe) hdenPos)
        hcoeffGe
    have h1 := Rat.mul_nonneg hcNN habsNN
    have h2 :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    grind
  have h4uTerm : 4 * u64 * ((f64ValRat s).abs + f64ValRat err_hi) + 4 * eta64 ≤
      10 * (n : Rat) * u64 * ((n : Rat) * A * B) + 9 * (n : Rat) * eta64 := by
    have h7nu : 7 * ((n : Rat) * u64) ≤ 1 / 2 := by
      have h29 : 16 * pow2Z (-33) = pow2Z (-29) := by
        rw [show (-29 : Int) = (-30) + 1 by omega, pow2Z_add_one,
            show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
            show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one,
            show (-32 : Int) = (-33) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-29 : Int) ≤ -1 by omega)
      rw [pow2Z_neg_one] at hle; have := pow2Z_pos (-33); grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right h7nu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
    have hseSum : (f64ValRat s).abs + f64ValRat err_hi ≤
        2 * ((n : Rat) * A * B) + 23 * (n : Rat) * eta64 := by grind
    have hm2 := Rat.mul_le_mul_of_nonneg_left hseSum (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hu92 : 92 * u64 ≤ 1 := by
      have h46 : 128 * u64 = pow2Z (-46) := by
        unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hle := pow2Z_le_of_le (show (-46 : Int) ≤ 0 by omega)
      rw [pow2Z_zero] at hle; have := u64_pos; grind
    have hm3 := Rat.mul_le_mul_of_nonneg_right hu92
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos))
    have hm4 := Rat.mul_le_mul_of_nonneg_right hn1R
      (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0)))
    have hm5 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    have hSabNN :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
    have hneNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  have hloTri : (f64ValRat s - f64ValRat err_hi).abs ≤ (f64ValRat s).abs + f64ValRat err_hi := by
    have htri := rat_abs_add_le (f64ValRat s) (-f64ValRat err_hi)
    rw [rat_abs_neg, rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN,
      show f64ValRat s + -f64ValRat err_hi = f64ValRat s - f64ValRat err_hi by grind] at htri
    exact htri
  have hhiTri : (f64ValRat s + f64ValRat err_hi).abs ≤ (f64ValRat s).abs + f64ValRat err_hi := by
    have htri := rat_abs_add_le (f64ValRat s) (f64ValRat err_hi)
    rw [rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN] at htri; exact htri
  have hmLo := Rat.mul_le_mul_of_nonneg_left hloTri (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hmHi := Rat.mul_le_mul_of_nonneg_left hhiTri (by have := u64_pos; grind : 0 ≤ 4 * u64)
  rw [rat_abs_le_iff] at hsDotDiff
  have hSabNN :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
  dsimp only [δ]
  refine ⟨by grind, ?_, ?_, by grind⟩
  · rw [hdotEq]; exact hEnc.1
  · rw [hdotEq]; exact hEnc.2

/-! ## 2. `iv_dot_f64` & `iv_norm2_sq_f64` Completeness WP Proofs -/

private theorem dotComp_rump_prebounds {n : Nat} {s abs_s : BitVec 64} {A B : Rat}
    {as bs : List (BitVec 64)}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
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
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h1uSmall : 1 + u64 ≤ (6 : Rat) / 5 := by
    have : u64 ≤ (1 : Rat) / 8 := by
      unfold u64; have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8]; exact pow2Z_le_of_le (by omega)
    grind
  have hpSmall : ratPow (1 + u64) (n - 1) ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4 (by omega)
  have hba := foldl_range_sum_abs_le_c
    (fun idx => f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))) n
  have hPnn := hba.1
  have habsNN : 0 ≤ f64ValRat abs_s :=
    Rat.le_trans (Rat.mul_nonneg (ratPow_nonneg (by grind) (n - 1)) hPnn) haLo
  have hPmul : (5 / 4) * (List.range n).foldl (fun acc k =>
      acc + (f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))).abs) 0 ≤
      (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1uSmall
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
    have hm2 := Rat.mul_le_mul_of_nonneg_left hPbd (by grind : (0 : Rat) ≤ 5 / 4)
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  have hmA := Rat.mul_le_mul_of_nonneg_right hpSmall hPnn
  have htri := rat_abs_add_le
    (f64ValRat s - (List.range n).foldl (fun acc k =>
      acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0)
    ((List.range n).foldl (fun acc k =>
      acc + f64ValRat (f64Mul (as.getD k 0#64) (bs.getD k 0#64))) 0)
  rw [show f64ValRat s - _ + _ = f64ValRat s by grind] at htri
  exact ⟨habsNN, by grind, by grind⟩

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
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnuLe33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have huSmall : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h1 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h1, h16]; exact pow2Z_le_of_le (by omega)
  have he4Le : 4 * eta64 ≤ (1 / 8) * ((n : Rat) * u64) := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 / 8) * u64 = pow2Z (-56) := by
      unfold u64; have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8, ← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -56 by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt u64_pos)
    grind
  have hnuNN : 0 ≤ f64ValRat nu_hi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuGe
  have hnuUp : f64ValRat nu_hi ≤ (5 / 4) * ((n : Rat) * u64) := by
    have hm := Rat.mul_le_mul_of_nonneg_right huSmall
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
    grind
  have h2nuTiny : f64ValRat two_nu_hi ≤ (1 : Rat) / 8 := by
    have h30 : pow2Z (-30) ≤ (1 : Rat) / 8 := by
      have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8]; exact pow2Z_le_of_le (by omega)
    have h30eq : pow2Z (-30) = 8 * pow2Z (-33) := by
      rw [show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
          show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one,
          show (-32 : Int) = (-33) + 1 by omega, pow2Z_add_one]; grind
    have hm := Rat.mul_le_mul_of_nonneg_right huSmall (by grind : 0 ≤ 2 * f64ValRat nu_hi)
    have := pow2Z_pos (-33); grind
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denom_lo := by
    have h33 : pow2Z (-33) ≤ (1 : Rat) / 8 := by
      have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8]; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right huSmall (by grind : 0 ≤ 1 - f64ValRat two_nu_hi)
    grind
  have hdenPos : 0 < f64ValRat denom_lo := by grind
  have hcoeffNN : 0 ≤ f64ValRat coeff_hi :=
    Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeffGe
  have hcoeffBd : f64ValRat coeff_hi ≤ (5 / 2) * ((n : Rat) * u64) := by
    have hd1 : f64ValRat nu_hi / f64ValRat denom_lo ≤ (4 / 3) * f64ValRat nu_hi := by
      rw [rat_div_le_iff hdenPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat nu_hi)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_left hd1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right huSmall (by grind : 0 ≤ (4 / 3) * f64ValRat nu_hi)
    grind
  have hSabNN :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
  have hneNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  have hcabsProd : f64ValRat coeff_hi * f64ValRat abs_s ≤
      4 * (n : Rat) * u64 * ((n : Rat) * A * B) + (n : Rat) * eta64 := by
    have hm1 := rat_mul_le_mul hcoeffNN habsNN hcoeffBd habsBd
    have hnu5 : 5 * ((n : Rat) * u64) ≤ 1 := by
      have h30 : 8 * pow2Z (-33) = pow2Z (-30) := by
        rw [show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
            show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one,
            show (-32 : Int) = (-33) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-30 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-33); grind
    have hm2 := Rat.mul_le_mul_of_nonneg_right hnu5 hneNN
    grind
  have hnetaUb : f64ValRat n_eta_hi ≤ 7 * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right huSmall (by grind : 0 ≤ (n : Rat) * (2 * eta64))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have hcabsUb : f64ValRat c_abs_hi ≤
    5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 6 * (n : Rat) * eta64 := by
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_left hcabsProd (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right huSmall
      (by grind : 0 ≤ 4 * (n : Rat) * u64 * ((n : Rat) * A * B) + (n : Rat) * eta64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have herrUb : f64ValRat err_hi ≤
    7 * (n : Rat) * u64 * ((n : Rat) * A * B) + 21 * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left
      (show f64ValRat c_abs_hi + f64ValRat n_eta_hi ≤
        5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 13 * (n : Rat) * eta64 by grind)
      (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right huSmall
      (by grind : 0 ≤ 5 * (n : Rat) * u64 * ((n : Rat) * A * B) + 13 * (n : Rat) * eta64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have herrNN : 0 ≤ f64ValRat err_hi := by
    have := Rat.mul_nonneg hcoeffNN habsNN; grind
  have hse950 : (f64ValRat s).abs + f64ValRat err_hi ≤ pow2Z 950 := by
    have h7nu : 7 * ((n : Rat) * u64) ≤ 1 := by
      have h30 : 8 * pow2Z (-33) = pow2Z (-30) := by
        rw [show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
            show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one,
            show (-32 : Int) = (-33) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-30 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-33); grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right h7nu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
    have hne : 23 * (n : Rat) * eta64 ≤ pow2Z 870 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h32 : 32 * pow2Z (-1055) = pow2Z (-1050) := by
        rw [show (-1050 : Int) = (-1051) + 1 by omega, pow2Z_add_one,
            show (-1051 : Int) = (-1052) + 1 by omega, pow2Z_add_one,
            show (-1052 : Int) = (-1053) + 1 by omega, pow2Z_add_one,
            show (-1053 : Int) = (-1054) + 1 by omega, pow2Z_add_one,
            show (-1054 : Int) = (-1055) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-1050 : Int) ≤ 870 by omega)
      have := pow2Z_pos (-1055); grind
    have h872 : pow2Z 872 = 4 * pow2Z 870 := by
      rw [show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (872 : Int) ≤ 950 by omega)
    have := pow2Z_pos 870; grind
  have hsub950 : (f64ValRat s - f64ValRat err_hi).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s) (-f64ValRat err_hi)
    rw [rat_abs_neg, rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN,
      show f64ValRat s + -f64ValRat err_hi = f64ValRat s - f64ValRat err_hi by grind] at htri
    grind
  have hadd950 : (f64ValRat s + f64ValRat err_hi).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s) (f64ValRat err_hi)
    rw [rat_abs_eq (f64ValRat err_hi), ite_eq_left herrNN] at htri; grind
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
      (by rw [hx0, hy0, show (0 : Rat) + 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]
          exact pow2Z_le_lt_maxFinP_1000 (Rat.le_of_lt (pow2Z_pos 0)) (by omega))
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
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
      unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hu4 : 4 * u64 ≤ (1 : Rat) / 8 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h51, h8]; exact pow2Z_le_of_le (by omega)
  have he4 : 4 * eta64 ≤ pow2Z (-33) := by
    have h1073 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    rw [h1073]; exact pow2Z_le_of_le (by omega)
  have hne : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
      unfold eta64; rw [show (-1054 : Int) = ((20 : Nat) : Int) + (-1074) by omega,
        pow2Z_add, show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]
    grind
  have h872 : (3 / 2) * ((n : Rat) * A * B) + 2 * (n : Rat) * eta64 ≤ pow2Z 872 := by
    have hle1 : pow2Z (-1054) ≤ pow2Z 870 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 872 = 4 * pow2Z 870 := by
      rw [show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have := pow2Z_pos 870; grind
  exact ⟨hnu33, hu4, he4, hne, h872⟩

private theorem dotComp_rump_pre_nu {n : Nat} {nu_hi : BitVec 64}
    (hnu33 : (n : Rat) * u64 ≤ pow2Z (-33)) (hu4 : 4 * u64 ≤ (1 : Rat) / 8)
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
  have hnuNN : 0 ≤ f64ValRat nu_hi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuGe
  have hmNu := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
  have hnu3 : f64ValRat nu_hi ≤ 3 * pow2Z (-33) := by
    have := pow2Z_pos (-33); grind
  have h28 : pow2Z (-28) = 32 * pow2Z (-33) := by
    rw [show (-28 : Int) = (-29) + 1 by omega, pow2Z_add_one,
        show (-29 : Int) = (-30) + 1 by omega, pow2Z_add_one,
        show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
        show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one,
        show (-32 : Int) = (-33) + 1 by omega, pow2Z_add_one]; grind
  have h28le : pow2Z (-28) ≤ (1 : Rat) / 8 := by
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h8]; exact pow2Z_le_of_le (by omega)
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := by
    rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h33p := pow2Z_pos (-33)
  refine ⟨hnuNN, hnu3, ?_, fun two_nu_hi h2nuGe h2nuLe => ?_⟩
  · rw [rat_abs_eq, ite_eq_left (by grind)]; grind
  · have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 2 * f64ValRat nu_hi)
    have h2nuHalf : f64ValRat two_nu_hi ≤ (1 : Rat) / 2 := by grind
    refine ⟨h2nuHalf, by rw [rat_abs_eq, ite_eq_left (by grind)]; grind,
      fun denom_lo hdenGe => ?_⟩
    have hmD := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat two_nu_hi)
    have hdenQ : (1 : Rat) / 4 ≤ f64ValRat denom_lo := by grind
    have hdenPos : 0 < f64ValRat denom_lo := by grind
    have hdivNN : 0 ≤ f64ValRat nu_hi / f64ValRat denom_lo := rat_div_nonneg hnuNN hdenPos
    have hdivLe : f64ValRat nu_hi / f64ValRat denom_lo ≤ 4 * f64ValRat nu_hi := by
      rw [rat_div_le_iff hdenPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hdenQ (by grind : 0 ≤ 4 * f64ValRat nu_hi)
      grind
    refine ⟨hdenQ, by rw [rat_abs_eq, ite_eq_left hdivNN]; grind, fun coeff_hi hcoeffLe => ?_⟩
    have hmC := Rat.mul_le_mul_of_nonneg_right hu4 hdivNN
    grind

private theorem dotComp_rump_err_abs {n : Nat} {coeff_hi abs_s c_abs_hi n_eta_hi : BitVec 64}
    (hu4 : 4 * u64 ≤ (1 : Rat) / 8) (he4 : 4 * eta64 ≤ pow2Z (-33))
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
    have hm := Rat.mul_le_mul_of_nonneg_right hcoeff1 habsNN; grind
  have hneNN : 0 ≤ (n : Rat) * (2 * eta64) :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
  have hm1 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.mul_nonneg hcoeffNN habsNN)
  have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 hneNN
  have hle1 : pow2Z (-1054) ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have hle2 : pow2Z (-33) ≤ pow2Z 872 := pow2Z_le_of_le (by omega)
  have h875 : pow2Z 875 = 8 * pow2Z 872 := by
    rw [show (875 : Int) = 874 + 1 by omega, pow2Z_add_one,
        show (874 : Int) = 873 + 1 by omega, pow2Z_add_one,
        show (873 : Int) = 872 + 1 by omega, pow2Z_add_one]; grind
  have hle3 : pow2Z 875 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
  have hp872 := pow2Z_pos 872
  have hca : f64ValRat c_abs_hi ≤ (9 / 8) * pow2Z 872 + pow2Z 872 := by grind
  have hne' : f64ValRat n_eta_hi ≤ (9 / 8) * pow2Z 872 + pow2Z 872 := by
    have h872' : (n : Rat) * (2 * eta64) ≤ pow2Z 872 := Rat.le_trans hne hle1
    grind
  grind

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
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hi3 : i.toNat + 3 < n := by omega
  have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
  have hb0 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k)) q
  have hb1 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 1)) q
  have hb2 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 2)) q
  have hb3 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 3)) q
  have he0 := hEnt ⟨i.toNat, by omega⟩; have he1 := hEnt ⟨i.toNat + 1, by omega⟩
  have he2 := hEnt ⟨i.toNat + 2, by omega⟩; have he3 := hEnt ⟨i.toNat + 3, by omega⟩
  have hL0 := dotComp_step_lane (n := n) (by omega) hnM hA0 hB0 hSbd
    he0.1 he0.2.2.1 he0.2.1 he0.2.2.2 hs0F ha0F hb0.1 hb0.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.1 hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1 hp0 hs0' ha0'
  have hL1 := dotComp_step_lane (n := n) (by omega) hnM hA0 hB0 hSbd
    he1.1 he1.2.2.1 he1.2.1 he1.2.2.2 hs1F ha1F hb1.1 hb1.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.1 hlanes.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.1 hp1 hs1' ha1'
  have hL2 := dotComp_step_lane (n := n) (by omega) hnM hA0 hB0 hSbd
    he2.1 he2.2.2.1 he2.2.1 he2.2.2.2 hs2F ha2F hb2.1 hb2.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.1 hlanes.2.2.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.2.2.1 hp2 hs2' ha2'
  have hL3 := dotComp_step_lane (n := n) (by omega) hnM hA0 hB0 hSbd
    he3.1 he3.2.2.1 he3.2.1 he3.2.2.2 hs3F ha3F hb3.1 hb3.2
    hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlanes.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.1
    hlanes.2.2.2.2.2.2.2.2.2.2.2.1 hp3 hs3' ha3'
  refine ⟨by rw [hi4]; omega, by rw [hi4]; omega,
    hL0.1, hL1.1, hL2.1, hL3.1, hL0.2.1, hL1.2.1, hL2.2.1, hL3.2.1, ?_⟩
  have hq1 : (i + (4 : BitVec 64)).toNat / 4 = q + 1 := by rw [hi4]; omega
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
  by_cases hq0 : i.toNat / 4 = 0
  · have hi0 : i.toNat = 0 := by omega
    simp only [hq0, ↓reduceIte, List.range_zero, List.foldl_nil, ratPow_zero] at hlanes
    have hz0 : f64ValRat s0 = 0 ∧ f64ValRat s1 = 0 ∧ f64ValRat s2 = 0 ∧
        f64ValRat s3 = 0 ∧ f64ValRat a0 = 0 ∧ f64ValRat a1 = 0 ∧
        f64ValRat a2 = 0 ∧ f64ValRat a3 = 0 := by
      have h1 := rat_abs_le_iff.mp hlanes.1; have h2 := rat_abs_le_iff.mp hlanes.2.1
      have h3 := rat_abs_le_iff.mp hlanes.2.2.1; have h4 := rat_abs_le_iff.mp hlanes.2.2.2.1
      grind
    have ⟨hs01F, hs01z⟩ := dotComp_zero_add hs0F hz0.1 hs1F hz0.2.1 hs01
    have ⟨hs23F, hs23z⟩ := dotComp_zero_add hs2F hz0.2.2.1 hs3F hz0.2.2.2.1 hs23
    have ⟨hsF, hsz⟩ := dotComp_zero_add hs01F hs01z hs23F hs23z hs
    have ⟨ha01F, ha01z⟩ := dotComp_zero_add ha0F hz0.2.2.2.2.1 ha1F hz0.2.2.2.2.2.1 ha01
    have ⟨ha23F, ha23z⟩ := dotComp_zero_add ha2F hz0.2.2.2.2.2.2.1 ha3F hz0.2.2.2.2.2.2.2 ha23
    have ⟨haF, haz⟩ := dotComp_zero_add ha01F ha01z ha23F ha23z ha
    refine ⟨by omega, hsF, haF, ?_⟩
    dsimp only; rw [hi0]
    simp only [List.range_zero, List.foldl_nil, ↓reduceIte, hsz, haz, ratPow_zero]
    grind
  · have hqp : 1 ≤ i.toNat / 4 := by omega
    let q := i.toNat / 4
    have h4q : i.toNat = 4 * q := by omega
    let prodR (idx : Nat) : Rat := f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
    have hb0 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k)) q
    have hb1 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 1)) q
    have hb2 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 2)) q
    have hb3 := foldl_range_sum_abs_le_c (fun k => prodR (4 * k + 3)) q
    simp only [hq0, ↓reduceIte] at hlanes
    have hComb := dotComp_combine_4lanes (n := n) hqp (by omega) hnM hA0 hB0
      hSbd hb0.1 hb1.1 hb2.1 hb3.1 hb0.2 hb1.2 hb2.2 hb3.2
      hlanes.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hs0F hs1F hs2F hs3F ha0F ha1F ha2F ha3F
      hlanes.1 hlanes.2.1 hlanes.2.2.1 hlanes.2.2.2.1
      hlanes.2.2.2.2.1 hlanes.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.1
      hlanes.2.2.2.2.2.2.2.2.2.2.1 hlanes.2.2.2.2.2.2.2.2.2.2.2.1
      hs01 hs23 hs ha01 ha23 ha
    refine ⟨by omega, hComb.1, hComb.2.1, ?_⟩
    dsimp only; have hiNe : i.toNat ≠ 0 := by omega
    simp only [hiNe, ↓reduceIte]
    rw [h4q, foldl_range_four_lanes_c prodR q,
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
      dsimp only; rcases hEz idx.val idx.isLt with h0 | h0 <;> rw [h0] <;> grind), finSum_zero]
  have hδNN : 0 ≤ 32 * (n : Rat) * u64 * ((n : Rat) * A * B) + 32 * (n : Rat) * eta64 := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 32) (Rat.natCast_nonneg (a := n)))
      (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hA0 hB0))
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 32)
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt eta64_pos)
    grind
  dsimp only; rw [hd0, f64ValRat_zero]
  exact ⟨by grind, Rat.le_refl, Rat.le_refl, by grind⟩

set_option maxHeartbeats 600000 in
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
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnMax : n.toNat < 2 ^ 51 := by omega
  have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
    rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
    exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
      ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
  have hnNe0 : n ≠ 0#64 := fun h => by rw [h] at hn1; simp at hn1
  have hnLtMax : n < 2251799813685248#64 := by
    rw [BitVec.lt_def]; change n.toNat < 2 ^ 51; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      let n4 := (n &&& ~~~(3 : BitVec 64)).toNat
      have hn4_eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
      refine wp_loop_inv_same
        (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
        (fun (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) =>
          dotComp4Inv as bs n4 A B s0 s1 s2 s3 a0 a1 a2 a3 i)
        (fun (_, _, _, _, _, _, _, _, i, ()) => n4 - i.toNat)
        (fun J hJ => ?_) (fun J (s0, s1, s2, s3, a0, a1, a2, a3, i, ()) hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨Nat.zero_le _, rfl, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero,
              f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero,
              f64IsFinite_zero, ?_⟩
            simp [ratPow_zero]
            have h0 : f64ValRat 0#64 = 0 := f64ValRat_zero
            rw [h0]
            grind
      · have hinv0 := hinv
        rcases hinv with ⟨hiLe, hiMod4, hs0F, hs1F, hs2F, hs3F, ha0F, ha1F, ha2F, ha3F, hlanes⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n4 := by assumption
              have hn4Le : n4 ≤ n.toNat := by omega
              have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
              rw [hi4]; omega
          · tactic =>
              rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3 s0' hs0' s1' hs1' s2' hs2' s3' hs3'
                a0' ha0' a1' ha1' a2' ha2' ha3'
              have hiLt : i.toNat < n4 := by assumption
              have hi3 : i.toNat + 3 < n.toNat := by dsimp only [n4] at hn4_eq; omega
              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                getElem_eq_getD bs 0#64 (by omega) rfl] at hp0
              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                getElem_eq_getD bs 0#64 (by omega) rfl] at hp1
              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                getElem_eq_getD bs 0#64 (by omega) rfl] at hp2
              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                getElem_eq_getD bs 0#64 (by omega) rfl] at hp3
              exact dotComp_4lane_step hnM hA0 hB0 hSbd hEnt hiLt hn4_eq hinv0
                hp0 hp1 hp2 hp3 hs0' hs1' hs2' hs3' ha0' ha1' ha2' ha3'
          · ftactic =>
              have hiEq : i.toNat = n4 := by dsimp only [n4] at *; omega
              refine wp_loop_inv_same (ts := [i64, f64, f64])
                (fun (j, s, abs_s, ()) => dotCompTailInv as bs n.toNat A B s abs_s j)
                (fun (j, _, _, ()) => n.toNat - j.toNat)
                (fun Jt hJt => ?_) (fun Jt (j, s, abs_s, ()) hinvT ihT => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    rename_i s01 hs01 s23 hs23 s hs a01 ha01 a23 ha23 ha
                    exact dotComp_4lane_combine hnM hA0 hB0 hSbd hiEq hn4_eq hinv0
                      hs01 hs23 hs ha01 ha23 ha
              · rcases hinvT with ⟨hjLe, hsF, haF, hsErr, haLo, haHi, hPbd⟩
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : j.toNat < n.toNat := by assumption
                      rw [bv64_add1_toNat j (by omega)]; omega
                  · tactic =>
                      rename_i pNew hpNew sNew hsNew haNew
                      have hjLt : j.toNat < n.toNat := by assumption
                      have hj1 := bv64_add1_toNat j (by omega)
                      rw [getElem_eq_getD as 0#64 (by omega) rfl,
                        getElem_eq_getD bs 0#64 (by omega) rfl] at hpNew
                      let prodR (idx : Nat) : Rat :=
                        f64ValRat (f64Mul (as.getD idx 0#64) (bs.getD idx 0#64))
                      have hba := foldl_range_sum_abs_le_c prodR j.toNat
                      have hej := hEnt ⟨j.toNat, hjLt⟩
                      have hStep := dotComp_step_lane (n := n.toNat) (by omega) hnM hA0 hB0 hSbd
                        hej.1 hej.2.2.1 hej.2.1 hej.2.2.2 hsF haF hba.1 hba.2 hPbd
                        hsErr haLo haHi hpNew hsNew haNew
                      refine ⟨by rw [hj1]; omega, hStep.1, hStep.2.1, ?_⟩
                      dsimp only; rw [hj1]
                      simp only [Nat.add_one_ne_zero, ↓reduceIte,
                        Nat.add_sub_cancel, List.range_succ, List.foldl_append, List.foldl_cons,
                        List.foldl_nil]
                      exact hStep.2.2
                  · fstep
                    fsteps_nogrp
                    · fstep
                      ftactic =>
                        have hjEq : j.toNat = n.toNat := by omega
                        rw [hjEq] at hsErr haLo haHi hPbd
                        have hne0 : n.toNat ≠ 0 := by omega
                        simp only [hne0, ↓reduceIte] at hsErr haLo haHi
                        obtain ⟨habsNN, habsBd, hsAbsBd⟩ :=
                          dotComp_rump_prebounds hn1 hnM hA0 hB0 hSbd hsErr haLo haHi hPbd
                        have hnf := uitofp64_exact_lt_2_53 n.toNat (by omega)
                        obtain ⟨hnu33, hu4, he4, hne, h872⟩ :=
                          dotComp_rump_step_bounds hnM hA0 hB0 hSbd
                        have hRumpOk : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hnuAbs : (f64ValRat (f64OfInt (n.toNat : Int)) *
                                  f64ValRat ivUBits).abs ≤ pow2Z 950 := by
                                rw [hnf.2, ivUBits, f64ValRat_u64, rat_abs_eq,
                                  ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
                                    (Rat.le_of_lt u64_pos))]
                                exact Rat.le_trans hnu33 (pow2Z_le_of_le (by omega))
                              refine head_wp_call (vs := (f64OfInt (n.toNat : Int), ivUBits, ()))
                                rfl (hMulHi (f64OfInt (n.toNat : Int), ivUBits, ()) mem _ X
                                  ⟨hnf.1, f64IsFinite_u64, hnuAbs,
                                    fun nu_hi hnuF hnuGe hnuLe => ?_⟩)
                              rw [hnf.2, ivUBits, f64ValRat_u64] at hnuGe hnuLe
                              rw [rat_abs_eq, ite_eq_left
                                (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))] at hnuLe
                              obtain ⟨hnuNN, _, h2nuAbs, hPre1⟩ :=
                                dotComp_rump_pre_nu (nu_hi := nu_hi) hnu33 hu4 he4 hnuGe hnuLe
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine head_wp_call (vs := (0x4000000000000000#64, nu_hi, ())) rfl
                                    (hMulHi (0x4000000000000000#64, nu_hi, ()) mem _ X
                                      ⟨f64IsFinite_two, hnuF, by rw [f64ValRat_two]; exact h2nuAbs,
                                        fun two_nu_hi h2nuF h2nuGe h2nuLe => ?_⟩)
                                  rw [f64ValRat_two] at h2nuGe h2nuLe
                                  rw [rat_abs_eq, ite_eq_left (by grind)] at h2nuLe
                                  obtain ⟨h2nuHalf, hdenAbs, hPre2⟩ :=
                                    hPre1 two_nu_hi h2nuGe h2nuLe
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine head_wp_call
                                        (vs := (0x3FF0000000000000#64, two_nu_hi, ())) rfl
                                        (hSubLo (0x3FF0000000000000#64, two_nu_hi, ()) mem _ X
                                          ⟨f64IsFinite_one, h2nuF,
                                            by rw [f64ValRat_one]; exact hdenAbs,
                                            fun denom_lo hdenF hdenGe hdenLe => ?_⟩)
                                      rw [f64ValRat_one] at hdenGe hdenLe
                                      rw [rat_abs_eq, ite_eq_left (by grind)] at hdenGe
                                      obtain ⟨hdenPos, hcoeffAbs, hPre3⟩ := hPre2 denom_lo hdenGe
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            refine head_wp_call (vs := (nu_hi, denom_lo, ())) rfl
                                              (hDivHi (nu_hi, denom_lo, ()) mem _ X
                                                ⟨hnuF, hdenF, by grind, hcoeffAbs,
                                                  fun coeff_hi hcoeffF hcoeffGe hcoeffLe => ?_⟩)
                                            rw [rat_abs_eq,
                                              ite_eq_left (rat_div_nonneg hnuNN (by grind))]
                                                at hcoeffLe
                                            have hcoeffNN : 0 ≤ f64ValRat coeff_hi :=
                                              Rat.le_trans (rat_div_nonneg hnuNN (by grind))
                                                hcoeffGe
                                            have hcoeffLe1 := hPre3 coeff_hi hcoeffLe
                                            have habs872 : f64ValRat abs_s ≤ pow2Z 872 :=
                                              Rat.le_trans habsBd h872
                                            have hcabsAbs :
                                                (f64ValRat coeff_hi * f64ValRat abs_s).abs ≤
                                                pow2Z 950 := by
                                              rw [rat_abs_eq,
                                                ite_eq_left (Rat.mul_nonneg hcoeffNN habsNN)]
                                              have hm :=
                                                Rat.mul_le_mul_of_nonneg_right hcoeffLe1 habsNN
                                              have hle := pow2Z_le_of_le (show (872 : Int) ≤ 950 by
                                                omega)
                                              grind
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine head_wp_call (vs :=
                                                  (coeff_hi, abs_s, ())) rfl
                                                  (hMulHi (coeff_hi, abs_s, ()) mem _ X
                                                    ⟨hcoeffF, haF, hcabsAbs,
                                                      fun c_abs_hi hcabsF hcabsGe hcabsLe => ?_⟩)
                                                rw [rat_abs_eq,
                                                  ite_eq_left (Rat.mul_nonneg hcoeffNN habsNN)]
                                                  at hcabsLe
                                                have hnetaAbs :
                                                    (f64ValRat (f64OfInt (n.toNat : Int)) *
                                                    f64ValRat ivEtaBits).abs ≤ pow2Z 950 := by
                                                  rw [hnf.2, ivEtaBits, f64ValRat_ivEta, rat_abs_eq,
                                                    ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
                                                      (by have := eta64_pos; grind))]
                                                  exact Rat.le_trans hne (pow2Z_le_of_le (by omega))
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine head_wp_call
                                                      (vs :=
                                                        (f64OfInt (n.toNat : Int), ivEtaBits, ()))
                                                      rfl
                                                      (hMulHi (f64OfInt (n.toNat : Int), ivEtaBits,
                                                        ())
                                                        mem _ X
                                                        ⟨hnf.1, f64IsFinite_ivEta, hnetaAbs,
                                                          fun n_eta_hi hnetaF hnetaGe hnetaLe =>
                                                            ?_⟩)
                                                    rw [hnf.2, ivEtaBits, f64ValRat_ivEta]
                                                      at hnetaGe hnetaLe
                                                    rw [rat_abs_eq, ite_eq_left
                                                      (Rat.mul_nonneg Rat.natCast_nonneg
                                                        (by have := eta64_pos; grind))] at hnetaLe
                                                    have herrArgNN :
                                                        0 ≤
                                                          f64ValRat c_abs_hi +
                                                          f64ValRat n_eta_hi := by
                                                      have := Rat.mul_nonneg hcoeffNN habsNN
                                                      have := Rat.mul_nonneg
                                                        (Rat.natCast_nonneg (a := n.toNat))
                                                        (by
                                                          have := eta64_pos
                                                          grind : 0 ≤ 2 * eta64)
                                                      grind
                                                    have herrArgAbs :=
                                                      dotComp_rump_err_abs hu4 he4 hne
                                                      hcoeffNN hcoeffLe1 habsNN habs872 hcabsLe
                                                        hnetaLe
                                                      herrArgNN
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        refine head_wp_call
                                                          (vs := (c_abs_hi, n_eta_hi, ())) rfl
                                                          (hAddHi (c_abs_hi, n_eta_hi, ()) mem _ X
                                                            ⟨hcabsF, hnetaF, herrArgAbs,
                                                              fun err_hi herrF herrGe herrLe => ?_⟩)
                                                        rw [rat_abs_eq, ite_eq_left herrArgNN]
                                                          at herrLe
                                                        obtain ⟨_, herrUb, hloArgAbs, hhiArgAbs⟩ :=
                                                          dotComp_rump_chain_bounds hn1 hnM hA0 hB0
                                                            hSbd habsNN habsBd hsAbsBd hnuGe hnuLe
                                                            h2nuLe hdenGe hcoeffGe hcoeffLe hcabsGe
                                                            hcabsLe hnetaGe hnetaLe herrGe herrLe
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            refine head_wp_call
                                                              (vs := (s, err_hi, ())) rfl
                                                              (hSubLo (s, err_hi, ()) mem _ X
                                                                ⟨hsF, herrF, hloArgAbs,
                                                                  fun lo hloF hloGe hloLe => ?_⟩)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                refine head_wp_call
                                                                  (vs := (s, err_hi, ())) rfl
                                                                  (hAddHi (s, err_hi, ()) mem _ X
                                                                    ⟨hsF, herrF, hhiArgAbs,
                                                                      fun hi hhiF hhiGe hhiLe =>
                                                                        ?_⟩)
                                                                sym =>
                                                                  fsteps
                                                                  · tactic =>
                                                                      have hFin :=
                                                                        dotComp_rump_finish
                                                                          hasL hbsL hn1 hnM hA0 hB0
                                                                          hSbd hEnt hsErr haLo hPbd
                                                                          habsNN hnuGe h2nuGe hdenLe
                                                                          (by grind) hcoeffGe
                                                                          hcabsGe hnetaGe herrGe
                                                                          herrUb hsAbsBd hloGe hloLe
                                                                          hhiGe hhiLe
                                                                      exact hQp lo hi _
                                                                        ⟨by framecalc, hloF, hhiF,
                                                                         hFin.1, hFin.2.1,
                                                                         hFin.2.2.1, hFin.2.2.2⟩
                                                                  · tactic =>
                                                                      exact False.elim
                                                                        (not_iv_is_finite_false hhiF
                                                                          (by assumption))
                                                                  · tactic =>
                                                                      exact False.elim
                                                                        (not_iv_is_finite_false hloF
                                                                          (by assumption))
                                        · tactic =>
                                            have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr (by grind)
                                            have hfl : fcmpLeaf .gt .d denom_lo 0#64 = false := by
                                              assumption
                                            rw [hgt] at hfl; cases hfl
                                        · tactic =>
                                            exact False.elim (not_iv_is_finite_false hdenF
                                              (by assumption))
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          fstep
                          ftactic =>
                            have hJezOk : ∀ (ez : Bool) (k : BitVec 64),
                                (ez = true → ∀ idx < n.toNat,
                                  f64ValRat (as.getD idx 0#64) = 0 ∨
                                    f64ValRat (bs.getD idx 0#64) = 0) →
                                J (ez, k, ()) mem := by
                              intro ez k hEzAll
                              apply hJ (ez, k, ()) mem
                              sym =>
                                fsteps
                                · tactic =>
                                    have hF :=
                                      dotComp_exactZero_finish hA0 hB0 (hEzAll (by assumption))
                                    exact hQp 0#64 0#64 _
                                      ⟨by framecalc, f64IsFinite_zero, f64IsFinite_zero,
                                       hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
                            clear hJ
                            refine wp_loop_inv_same (ts := [i64])
                              (fun (k, ()) => k.toNat ≤ n.toNat ∧
                                ∀ idx < k.toNat,
                                  f64ValRat (as.getD idx 0#64) = 0 ∨
                                    f64ValRat (bs.getD idx 0#64) = 0)
                              (fun (k, ()) => n.toNat - k.toNat)
                              (fun Jz hJz => ?_) (fun Jz (k, ()) hinvZ ihZ => ?_)
                            · sym => fsteps; tactic =>
                                exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
                            · rcases hinvZ with ⟨hkLe, hEz⟩
                              sym =>
                                fsteps
                                · tactic => intro h; cases h
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    rw [bv64_add1_toNat k (by omega)]; omega
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 := bv64_add1_toNat k (by omega)
                                    refine ⟨by rw [hk1]; omega, fun idx hidx => ?_⟩
                                    rw [hk1] at hidx
                                    by_cases heq : idx = k.toNat
                                    · subst heq
                                      have he := hEnt ⟨k.toNat, hkLt⟩
                                      have hgb := getElem_eq_getD bs 0#64
                                        (i := k.toNat) (j := k.toNat) (by omega) rfl
                                      right
                                      by_cases hb0 : f64ValRat (bs.getD k.toNat 0#64) = 0
                                      · exact hb0
                                      · exfalso
                                        have h2 := (fcmpLeaf_ne_zero_iff he.2.2.1).mpr hb0
                                        have hcf : fcmpLeaf .ne .d (bs[k.toNat]'(by omega)) 0 =
                                          false := by
                                          assumption
                                        rw [hgb] at hcf
                                        exact Bool.false_ne_true (hcf.symm.trans h2)
                                    · exact hEz idx (by omega)
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    rw [bv64_add1_toNat k (by omega)]; omega
                                · tactic =>
                                    have hkLt : k.toNat < n.toNat := by assumption
                                    have hk1 := bv64_add1_toNat k (by omega)
                                    refine ⟨by rw [hk1]; omega, fun idx hidx => ?_⟩
                                    rw [hk1] at hidx
                                    by_cases heq : idx = k.toNat
                                    · subst heq
                                      have he := hEnt ⟨k.toNat, hkLt⟩
                                      have hga := getElem_eq_getD as 0#64
                                        (i := k.toNat) (j := k.toNat) (by omega) rfl
                                      left
                                      by_cases ha0 : f64ValRat (as.getD k.toNat 0#64) = 0
                                      · exact ha0
                                      · exfalso
                                        have h1 := (fcmpLeaf_ne_zero_iff he.1).mpr ha0
                                        have hcf : fcmpLeaf .ne .d (as[k.toNat]'(by omega)) 0 =
                                          false := by
                                          assumption
                                        rw [hga] at hcf
                                        exact Bool.false_ne_true (hcf.symm.trans h1)
                                    · exact hEz idx (by omega)
                                · tactic => intro _ idx hidx; exact hEz idx (by omega)
                    · tactic => exact False.elim (not_iv_is_finite_false haF (by assumption))
                    · tactic => exact False.elim (not_iv_is_finite_false hsF (by assumption))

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
  have hmDot : (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ (array64 aPtr as ⋆ R)) mem :=
    sep_cast hm (by ac_rfl)
  have hSbd' : (n.toNat : Rat) * A * A ≤ pow2Z 870 := by unfold ratSq at hSbd; grind
  sym =>
    fsteps
    ftactic =>
      refine head_wp_call (vs := (aPtr, aPtr, n, loPtr, hiPtr, ())) rfl
        (hDot (aPtr, aPtr, n, loPtr, hiPtr, ()) mem _ X
          ⟨as, as, lo0, hi0, array64 aPtr as ⋆ R, A, A, hmDot, hAlias, hasL, hasL, hn1, hnM,
            hA0, hA0, hSbd', fun i => ⟨(hEnt i).1, (hEnt i).2, (hEnt i).1, (hEnt i).2⟩,
            fun lo' hi' m1 hm1 hloF hhiF hloGe hloLe hhiGe hhiLe => ?_⟩)
      have hdotSelf : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) =
          normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) := dot_self _
      rw [hdotSelf] at hloGe hloLe hhiGe hhiLe
      have hsqEq : (n.toNat : Rat) * A * A = (n.toNat : Rat) * ratSq A := by unfold ratSq; grind
      rw [hsqEq] at hloGe hhiLe
      sym =>
        fsteps
        · tactic =>
            exact hQ 0#64 hi' _ (by framecalc) f64IsFinite_zero hhiF
              (by rw [f64ValRat_zero]; decide)
              (by rw [f64ValRat_zero]; exact normSq_nonneg _) hhiGe hhiLe
        · tactic =>
            have hloNN : 0 ≤ f64ValRat lo' := by
              by_cases hnn : 0 ≤ f64ValRat lo'
              · exact hnn
              · exfalso; have := (fcmpLeaf_lt_zero_iff hloF).mpr (by grind); simp_all
            exact hQ lo' hi' m1 (sep_cast hm1 (by ac_rfl)) hloF hhiF hloNN hloLe hhiGe hhiLe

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
