/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psTricks
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge2
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.El0psMathHelpers`: Pure Math for `EL0PS-1/2/4` Checker (`<= std3`)

Bridges `L0C1` node/pool invariants and `Spec.L0El0psScreen` / `Spec.L0El0psTricks` to the
upgraded Stage-2 checker (`bwen_l0_card_checker{,_avx512}.h`):
1. Exact IEEE-754 dyadic weight lemma `f64Mul_pow2_neg48_exact` (`mt * 2^-48`, `0` rounding error).
2. `CachedDualBound` constructors (single-cut `OP_SCREEN`, Kelley multi-cut `OP_MULTICUT_*`, and
   monotonicity across `OP_RESCREEN_MU` / `FIXED0` refinements).
3. `EvalCjTopPost` weak duality and soundness of all four verified screening rules (`FIX0`,
   `FIX1` non-`COMP_DISTINCT`, `FIX1` `COMP_DISTINCT` intra-cluster, `MP_COMP`, and `MP_DOM0`).
4. `L0C1PoolInv` preservation lemmas for `l0c1_apply_screen_ops` and `OP_MULTICUT_PRUNE`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers

/-! ## 1. Exact IEEE-754 Dyadic Simplex Weight Multiplication (`m * 2^-48`) -/

public section

theorem f64IsFinite_pow2_neg48 : f64IsFinite 0x3CF0000000000000#64 = true := by
  decide

theorem f64ValRat_pow2_neg48 : f64ValRat 0x3CF0000000000000#64 = pow2Z (-48) := by
  have hS : f64Sign 0x3CF0000000000000#64 = false := by decide
  have hE : f64Exp 0x3CF0000000000000#64 = 975 := by decide
  have hM : f64Mant 0x3CF0000000000000#64 = 0 := by decide
  unfold f64ValRat f64MagRat
  rw [hS, hE, hM]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, show (975 : Nat) ≠ 0 by decide,
    Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  rfl

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]
private theorem r_sq_sub (a b : Rat) : (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_mul, r_two_mul]; ac_rfl
private theorem r_half_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]
private theorem r_max_sub_max (x μ : Rat) :
    max (0 : Rat) (x - μ) - max (0 : Rat) (μ - x) = x - μ := by
  change (if (0 : Rat) ≤ x - μ then x - μ else 0) -
         (if (0 : Rat) ≤ μ - x then μ - x else 0) = x - μ
  by_cases h1 : (0 : Rat) ≤ x - μ
  · have hle : μ ≤ x := r_le_of_sub_nn h1
    by_cases h2 : (0 : Rat) ≤ μ - x
    · have heq : x = μ := Rat.le_antisymm (r_le_of_sub_nn h2) hle
      rw [ite_eq_left h1, ite_eq_left h2, heq, Rat.sub_self, Rat.sub_self]
    · rw [ite_eq_left h1, ite_eq_right h2, r_sub_zero]
  · have h2 : (0 : Rat) ≤ μ - x :=
      r_sub_nn (Rat.le_of_lt (Rat.not_le.mp fun hx => h1 (r_sub_nn hx)))
    rw [ite_eq_right h1, ite_eq_left h2, Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_max0_eq_of_le {a : Rat} (h : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; rw [ite_eq_left h]
private theorem r_max0_eq_zero {a : Rat} (h : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0
  by_cases h0 : (0 : Rat) ≤ a
  · rw [ite_eq_left h0, Rat.le_antisymm h h0]
  · rw [ite_eq_right h0]
private theorem rat_lt_of_lt_of_le {x y z : Rat} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {x y z : Rat} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_quad_dual {n : Nat} (y mv res θ : RVec n) (hres : res = vecSub y mv) :
    dot y θ - (1 / 2) * normSq θ ≤ (1 / 2) * normSq res + dot mv θ := by
  have hns : normSq (vecSub res θ) = normSq res - 2 * dot res θ + normSq θ := by
    unfold normSq dot vecSub ratSq
    rw [finSum_congr (g := fun i => res i * res i + ((-2) * (res i * θ i) + θ i * θ i))
        (fun i => r_sq_sub _ _), finSum_add, finSum_add, finSum_mul_left]
    simp only [Rat.sub_eq_add_neg, Rat.neg_mul]; ac_rfl
  have hdot : dot res θ = dot y θ - dot mv θ := by
    rw [hres]; unfold dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => r_sub_mul _ _ _
  have hnn : 0 ≤ (1 / 2) * normSq (vecSub res θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  apply r_le_of_sub_nn
  have heq : (1 / 2) * normSq res + dot mv θ - (dot y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub res θ) := by
    rw [hns, hdot, Rat.mul_add, r_mul_sub, ← Rat.mul_assoc, r_half_two, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rwa [heq]
private theorem r_eval_combine {dLo fit muK lam1 c1 mpNeg ub uSum mpSum obj : Rat}
    (hdec : fit - muK + lam1 - c1 - (uSum + mpSum) ≤ obj)
    (hsum : uSum + mpSum ≤ ub - mpNeg)
    (hDbd : dLo ≤ fit - muK + lam1 + mpNeg - (c1 + ub)) : dLo ≤ obj := by
  have h1 := r_sub_le (Rat.le_refl (a := fit - muK + lam1 - c1)) hsum
  have heq : fit - muK + lam1 - c1 - (ub - mpNeg) = fit - muK + lam1 + mpNeg - (c1 + ub) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq] at h1
  exact r_tr hDbd (r_tr h1 hdec)
private theorem r_contra_gap {uM dLo g obj δ : Rat}
    (hGap : uM - dLo ≤ g) (hU : obj ≤ uM) (hD : dLo + δ ≤ obj) (hscr : g < δ) : False := by
  have h1 : uM - dLo < δ := r_le_lt hGap hscr
  have h2 := Rat.add_lt_add_right (c := dLo).mpr h1
  rw [Rat.sub_add_cancel, Rat.add_comm δ dLo] at h2
  exact Rat.not_le.mpr (rat_lt_of_lt_of_le h2 hD) hU
private theorem r_sub_eq_of_sub_eq {a b c : Rat} (h : a - b = c) : b = a - c := by
  have h1 := congrArg (· + b - c) h
  simp only [Rat.sub_eq_add_neg] at h1
  rw [show a + -b + b + -c = a + -c + (-b + b) by ac_rfl,
    show c + b + -c = b + (c + -c) by ac_rfl,
    Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero] at h1
  rw [Rat.sub_eq_add_neg]; exact h1.symm

private theorem rat_eq_of_abs_sub_le_zero {x y : Rat} (h : (x - y).abs ≤ 0) : x = y := by
  have h0 : (x - y).abs = 0 := Rat.le_antisymm h (rat_abs_nonneg _)
  have h1 := rat_le_abs (x - y); have h2 := rat_neg_le_abs (x - y)
  rw [h0] at h1 h2
  have h2' := Rat.neg_le_neg h2; rw [Rat.neg_neg, Rat.neg_zero] at h2'
  have hz : x - y = 0 := Rat.le_antisymm h1 h2'
  have heq := congrArg (· + y) hz; rwa [Rat.sub_add_cancel, Rat.zero_add] at heq

private theorem f64Sign_false_lt_2_63 {a : BitVec 64} (h : f64Sign a = false) :
    a.toNat < 2 ^ 63 := by
  unfold f64Sign at h
  rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem (by decide)] at h
  simp only [Option.getD_some, BitVec.getElem_eq_testBit_toNat] at h
  have hlt64 : a.toNat < 2 * 2 ^ 63 := by
    have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    rw [← h264]; exact a.isLt
  have hpos : 0 < 2 ^ 63 := by decide
  have hle1 : a.toNat / 2 ^ 63 ≤ 1 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt64))
  have hdiv0 : a.toNat / 2 ^ 63 = 0 := Classical.byContradiction fun hne => by
    have heq1 : a.toNat / 2 ^ 63 = 1 := Nat.le_antisymm hle1 (Nat.pos_of_ne_zero hne)
    have htb : a.toNat.testBit 63 = true := by
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, heq1]; decide
    rw [htb] at h; cases h
  exact (Nat.div_eq_zero_iff_lt hpos).mp hdiv0

private theorem f64Sign_eq_false_of_lt {y : BitVec 64} (h : y.toNat < 2 ^ 63) :
    f64Sign y = false := by
  unfold f64Sign
  rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem (by decide)]
  simp only [Option.getD_some, BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow h

private theorem f64_bits_decomp (x : BitVec 64) :
    (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp x * 2 ^ 52 + f64Mant x := by
  unfold f64Exp f64Mant
  have h1 : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
    have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (x &&& 0x000FFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 52 := by
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have h3 : ((x >>> 52) &&& 0x7FF#64).toNat = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
    have hm : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [h1, h2, h3]
  have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
  have hdiv : (x.toNat % 2 ^ 63) / 2 ^ 52 = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have hmod : (x.toNat % 2 ^ 63) % 2 ^ 52 = x.toNat % 2 ^ 52 := by
    rw [hpow, Nat.mod_mul_right_mod]
  rw [← hdiv, ← hmod, Nat.mul_comm _ (2 ^ 52), Nat.div_add_mod]

/-- For any finite IEEE-754 `f64` `a` with `1 ≤ f64ValRat a`, multiplying by exact `2^-48`
(`0x3CF0000000000000#64`) has **zero rounding error** when finite (`f64ValRat (f64Mul a 2^-48) =
f64ValRat a * pow2Z (-48)`). -/
theorem f64Mul_pow2_neg48_exact {a : BitVec 64}
    (haF : f64IsFinite a = true) (haGe1 : (1 : Rat) ≤ f64ValRat a)
    (hmulF : f64IsFinite (f64Mul a 0x3CF0000000000000#64) = true) :
    f64ValRat (f64Mul a 0x3CF0000000000000#64) = f64ValRat a * pow2Z (-48) := by
  have hSign : f64Sign a = false := by
    cases hs : f64Sign a with
    | false => rfl
    | true =>
      have hmag := f64MagRat_nonneg a
      unfold f64ValRat at haGe1; rw [hs] at haGe1; simp only [↓reduceIte] at haGe1
      have hle0 : -f64MagRat a ≤ 0 := by
        have h := Rat.neg_le_neg hmag; rwa [Rat.neg_zero] at h
      exact absurd (r_tr haGe1 hle0) (by decide)
  have hExpLt : f64Exp a < 2047 := (f64IsFinite_iff_exp_lt a).mp haF
  have hMantLt : f64Mant a < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hExpGe : 1023 ≤ f64Exp a := Classical.byContradiction fun hlt => by
    have hle : f64Exp a ≤ 1022 := Nat.le_of_lt_succ (Nat.not_le.mp hlt)
    unfold f64ValRat f64MagRat at haGe1
    rw [hSign] at haGe1; simp only [Bool.false_eq_true, ↓reduceIte] at haGe1
    by_cases he0 : f64Exp a = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte] at haGe1
      have hm1 : (f64Mant a : Rat) < ((2 ^ 52 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hMantLt
      rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52] at hm1
      have hmul := Rat.mul_lt_mul_of_pos_right hm1 (pow2Z_pos (-1074))
      rw [← pow2Z_add] at hmul
      have hle1 : pow2Z ((52 : Int) + -1074) ≤ pow2Z 0 := pow2Z_le_of_le (by decide)
      rw [pow2Z_zero] at hle1
      exact (Rat.not_lt.mpr haGe1) (rat_lt_of_lt_of_le hmul hle1)
    · have hne : (f64Exp a == 0) = false := by simp [he0]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at haGe1
      have h253 : 2 ^ 52 + 2 ^ 52 = 2 ^ 53 := by decide
      have hm1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr (by rw [← h253]; exact Nat.add_lt_add_left hMantLt _)
      rw [← pow2Nat_eq_natCast 53, ← pow2Z_ofNat 53] at hm1
      have hmul := Rat.mul_lt_mul_of_pos_right hm1 (pow2Z_pos ((f64Exp a : Int) - 1075))
      rw [← pow2Z_add] at hmul
      have hle1 : pow2Z ((53 : Int) + ((f64Exp a : Int) - 1075)) ≤ pow2Z 0 := by
        apply pow2Z_le_of_le
        have hi : (f64Exp a : Int) ≤ 1022 := Int.ofNat_le.mpr hle
        exact Int.le_trans (Int.add_le_add_left (Int.sub_le_sub_right hi 1075) 53) (by decide)
      rw [pow2Z_zero] at hle1
      exact (Rat.not_lt.mpr haGe1) (rat_lt_of_lt_of_le hmul hle1)
  have haToNat : a.toNat = f64Exp a * 2 ^ 52 + f64Mant a := by
    have hlt63 := f64Sign_false_lt_2_63 hSign
    have h1 : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat = a.toNat := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63]
    rw [← h1, f64_bits_decomp a]
  let y : BitVec 64 := a - 0x0300000000000000#64
  have hsubNat : (0x0300000000000000#64 : BitVec 64).toNat = 48 * 2 ^ 52 := by decide
  have h48Le : 48 ≤ f64Exp a := Nat.le_trans (by decide) hExpGe
  have hyToNat : y.toNat = (f64Exp a - 48) * 2 ^ 52 + f64Mant a := by
    have hge : (0x0300000000000000#64 : BitVec 64) ≤ a := by
      rw [BitVec.le_def, hsubNat, haToNat]
      exact Nat.le_trans (Nat.mul_le_mul_right _ h48Le) (Nat.le_add_right _ _)
    dsimp only [y]
    rw [BitVec.toNat_sub_of_le hge, haToNat, hsubNat, Nat.sub_mul,
      ← Nat.sub_add_comm (Nat.mul_le_mul_right _ h48Le)]
  have hyLt63 : y.toNat < 2 ^ 63 := by
    have h263 : 2 ^ 63 = 2047 * 2 ^ 52 + 2 ^ 52 := by decide
    rw [hyToNat, h263]
    have h1 : (f64Exp a - 48) * 2 ^ 52 ≤ 2047 * 2 ^ 52 :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hExpLt))
    exact Nat.add_lt_add_of_le_of_lt h1 hMantLt
  have hySign : f64Sign y = false := f64Sign_eq_false_of_lt hyLt63
  have hyBits : y.toNat = f64Exp y * 2 ^ 52 + f64Mant y := by
    have h1 : (y &&& 0x7FFFFFFFFFFFFFFF#64).toNat = y.toNat := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hyLt63]
    rw [← h1, f64_bits_decomp y]
  have hyMantLt : f64Mant y < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hyExp : f64Exp y = f64Exp a - 48 := by
    have heq : (f64Exp y * 2 ^ 52 + f64Mant y) / 2 ^ 52 =
        ((f64Exp a - 48) * 2 ^ 52 + f64Mant a) / 2 ^ 52 := by
      rw [← hyBits, hyToNat]
    have hpos : 0 < 2 ^ 52 := by decide
    rw [Nat.mul_comm _ (2 ^ 52), Nat.mul_add_div hpos, Nat.div_eq_of_lt hyMantLt, Nat.add_zero,
      Nat.mul_comm _ (2 ^ 52), Nat.mul_add_div hpos, Nat.div_eq_of_lt hMantLt, Nat.add_zero] at heq
    exact heq
  have hyMant : f64Mant y = f64Mant a := by
    have heq : (f64Exp y * 2 ^ 52 + f64Mant y) % 2 ^ 52 =
        ((f64Exp a - 48) * 2 ^ 52 + f64Mant a) % 2 ^ 52 := by
      rw [← hyBits, hyToNat]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hyMantLt,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hMantLt] at heq
    exact heq
  have hyFin : f64IsFinite y = true :=
    (f64IsFinite_iff_exp_lt y).mpr (by rw [hyExp]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hExpLt)
  have hyVal : f64ValRat y = f64ValRat a * pow2Z (-48) := by
    unfold f64ValRat f64MagRat
    rw [hSign, hySign, hyExp, hyMant]
    have heNe : (f64Exp a == 0) = false := by
      simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1023) hExpGe)]
    have he'Ne : ((f64Exp a - 48) == 0) = false := by
      simp [Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 48 < 1023) hExpGe))]
    simp only [Bool.false_eq_true, ↓reduceIte, heNe, he'Ne]
    rw [Rat.mul_assoc, ← pow2Z_add]
    congr 2
    rw [Int.ofNat_sub h48Le, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
      Int.add_comm _ (-1075 : Int), ← Int.add_assoc, ← Int.sub_eq_add_neg]; rfl
  have hNear := fmul_isNearestF64 haF f64IsFinite_pow2_neg48 hmulF
  rw [f64ValRat_pow2_neg48] at hNear
  have hle0 := hNear.2 y hyFin
  rw [hyVal] at hle0
  have hz : (f64ValRat a * pow2Z (-48) - f64ValRat a * pow2Z (-48)).abs = 0 := by
    rw [Rat.sub_self]; decide
  rw [hz] at hle0
  exact rat_eq_of_abs_sub_le_zero hle0

theorem f64_u64_mul_pow2_neg48_exact {mt : BitVec 64}
    (h1 : 1 ≤ mt.toNat) (hhi : mt.toNat ≤ 2 ^ 48)
    (hmulF : f64IsFinite (f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64) = true) :
    f64ValRat (f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64) =
      (mt.toNat : Rat) * pow2Z (-48) := by
  have hflt := uitofp64_exact_lt_2_53 mt.toNat (Nat.lt_of_le_of_lt hhi (by decide))
  have haGe1 : (1 : Rat) ≤ f64ValRat (f64OfInt (mt.toNat : Int)) := by
    rw [hflt.2]; exact Rat.natCast_le_natCast.mpr h1
  have h := f64Mul_pow2_neg48_exact hflt.1 haGe1 hmulF
  rwa [hflt.2] at h

/-! ## 2. `CachedDualBound` Constructors (Single-Cut, Kelley Multi-Cut, & Monotonicity) -/

theorem cachedDualBound_of_single_cut {P : UnifiedProb} {lam0 : RVec P.p} {nd : L0C1Node P.p}
    {θ : RVec P.n} {fitBit : BitVec 64} {cjWs : List (BitVec 64)}
    (hfitF : f64IsFinite fitBit = true)
    (hfitLe : f64ValRat fitBit ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hC : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      f64IsFinite (cjWs.getD j.val 0#64) = true ∧
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat (cjWs.getD j.val 0#64)) :
    CachedDualBound P lam0 nd fitBit cjWs := by
  refine ⟨hfitF, fun j hj => (hC j hj).1, fun β hβ hF0 => ?_⟩
  have hquad : dot P.y θ - (1 / 2) * normSq θ ≤
      (1 / 2) * normSq (P.res β) + dot (P.matVec β) θ :=
    r_quad_dual P.y (P.matVec β) (P.res β) θ rfl
  have hmv : dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) :=
    unifiedL0_dot_matVec P β θ
  have hcoord : finSum (fun j : Fin P.p => β j * P.xtVec θ j) -
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) ≤
      finSum (fun j : Fin P.p =>
        if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j else 0) := by
    rw [← finSum_sub]; refine finSum_le fun j => ?_
    by_cases hz : β j = 0
    · rw [hz, unifiedL0_penCoord_zero P j]
      simp [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
    · have hne1 : nd.raw j ≠ 1#8 := fun h1 => hz (hF0 j h1)
      have hfc := (hC j hne1).2 (β j) (hβ j).1 (hβ j).2
      rw [Rat.mul_comm] at hfc
      simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 := r_sub_le (r_ar (c := -P.penCoord j (β j)) hfc) (Rat.le_refl (a := lam0 j))
      have hL : β j * P.xtVec θ j + -P.penCoord j (β j) - lam0 j =
          β j * P.xtVec θ j - (P.penCoord j (β j) + lam0 j) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      have hR : P.penCoord j (β j) + f64ValRat (cjWs.getD j.val 0#64) + -P.penCoord j (β j) -
          lam0 j = f64ValRat (cjWs.getD j.val 0#64) - lam0 j := by
        simp only [Rat.sub_eq_add_neg]
        rw [show P.penCoord j (β j) + f64ValRat (cjWs.getD j.val 0#64) + -P.penCoord j (β j) +
              -lam0 j =
            (P.penCoord j (β j) + -P.penCoord j (β j)) +
              (f64ValRat (cjWs.getD j.val 0#64) + -lam0 j) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rwa [hL, hR] at h1
  unfold unifiedL0Obj
  have hnzP : finSum (fun j : Fin P.p =>
      (if β j = 0 then (0 : Rat) else lam0 j) + P.penCoord j (β j)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) :=
    finSum_congr fun j => by
      by_cases h : β j = 0 <;> simp [h, Rat.add_comm]
  rw [hnzP]
  have h1 := r_sub_le (r_tr hfitLe hquad) hcoord
  rw [hmv] at h1
  have heq : (1 / 2) * normSq (P.res β) + finSum (fun j => β j * P.xtVec θ j) -
      (finSum (fun j => β j * P.xtVec θ j) -
        finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0)) =
      (1 / 2) * normSq (P.res β) +
        finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + finSum (fun j => β j * P.xtVec θ j) +
          (-(finSum (fun j => β j * P.xtVec θ j)) +
            finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0)) =
        (1 / 2) * normSq (P.res β) +
          finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) +
          (finSum (fun j => β j * P.xtVec θ j) + -(finSum (fun j => β j * P.xtVec θ j))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rwa [heq] at h1

/-- Kelley Outer-Approximation multi-cut `CachedDualBound` (`EL0PS-4`, directly using
`Spec.kelleyDataFit` from `L0El0psTricks.lean`!). -/
theorem cachedDualBound_of_kelley_multicut {P : UnifiedProb} {lam0 : RVec P.p} {nd : L0C1Node P.p}
    {T : Nat} {w : Fin T → Rat} {θ : Fin T → RVec P.n}
    {fitBit : BitVec 64} {cjWs : List (BitVec 64)}
    (hw : ∀ t : Fin T, 0 ≤ w t) (hw1 : finSum w = 1)
    (hfitF : f64IsFinite fitBit = true)
    (hfitLe : f64ValRat fitBit ≤ kelleyDataFit P.y w θ)
    (hC : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      f64IsFinite (cjWs.getD j.val 0#64) = true ∧
      ∃ ct : Fin T → Rat,
        (∀ t : Fin T, ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
          P.xtVec (θ t) j * z ≤ P.penCoord j z + ct t) ∧
        finSum (fun t : Fin T => w t * ct t) ≤ f64ValRat (cjWs.getD j.val 0#64)) :
    CachedDualBound P lam0 nd fitBit cjWs := by
  refine ⟨hfitF, fun j hj => (hC j hj).1, fun β hβ hF0 => ?_⟩
  let vAgg : Fin P.p → Rat := fun j => finSum fun t : Fin T => w t * P.xtVec (θ t) j
  have hfit_t : ∀ t : Fin T,
      dataFitDual P.y (θ t) ≤ (1 / 2) * normSq (P.res β) +
        finSum (fun j : Fin P.p => β j * P.xtVec (θ t) j) := fun t => by
    unfold dataFitDual
    rw [← unifiedL0_dot_matVec P β (θ t)]
    exact r_quad_dual P.y (P.matVec β) (P.res β) (θ t) rfl
  have hfit_agg : kelleyDataFit P.y w θ ≤
      (1 / 2) * normSq (P.res β) + finSum (fun j : Fin P.p => β j * vAgg j) := by
    unfold kelleyDataFit
    have h1 : finSum (fun t => w t * dataFitDual P.y (θ t)) ≤
        finSum (fun t => w t * ((1 / 2) * normSq (P.res β) +
          finSum (fun j => β j * P.xtVec (θ t) j))) :=
      finSum_le fun t => Rat.mul_le_mul_of_nonneg_left (hfit_t t) (hw t)
    have h2 : finSum (fun t => w t * ((1 / 2) * normSq (P.res β) +
          finSum (fun j => β j * P.xtVec (θ t) j))) =
        finSum (fun t => w t * ((1 / 2) * normSq (P.res β))) +
        finSum (fun t => finSum (fun j => w t * (β j * P.xtVec (θ t) j))) := by
      rw [← finSum_add]; refine finSum_congr fun t => ?_
      rw [Rat.mul_add, ← finSum_mul_left]
    have h3 : finSum (fun t => w t * ((1 / 2) * normSq (P.res β))) =
        (1 / 2) * normSq (P.res β) := by
      rw [finSum_congr (g := fun t => ((1 / 2) * normSq (P.res β)) * w t)
          (fun _ => Rat.mul_comm _ _),
        finSum_mul_left, hw1, Rat.mul_one]
    have h4 : finSum (fun t => finSum (fun j => w t * (β j * P.xtVec (θ t) j))) =
        finSum (fun j => β j * vAgg j) := by
      rw [finSum_swap]; refine finSum_congr fun j => ?_
      dsimp only [vAgg]; rw [← finSum_mul_left]
      exact finSum_congr fun t => by ac_rfl
    rwa [h2, h3, h4] at h1
  have hcoord : finSum (fun j : Fin P.p => β j * vAgg j) -
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) ≤
      finSum (fun j : Fin P.p =>
        if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j else 0) := by
    rw [← finSum_sub]; refine finSum_le fun j => ?_
    by_cases hz : β j = 0
    · rw [hz, unifiedL0_penCoord_zero P j]
      simp [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
    · have hne1 : nd.raw j ≠ 1#8 := fun h1 => hz (hF0 j h1)
      obtain ⟨ct, hct, hctSum⟩ := (hC j hne1).2
      have hterm : finSum (fun t : Fin T => w t * (β j * P.xtVec (θ t) j - P.penCoord j (β j))) ≤
          finSum (fun t : Fin T => w t * ct t) :=
        finSum_le fun t => Rat.mul_le_mul_of_nonneg_left (by
          have h := hct t (β j) (hβ j).1 (hβ j).2
          rw [Rat.mul_comm] at h
          have h1 := r_ar (c := -P.penCoord j (β j)) h
          rw [Rat.add_comm (P.penCoord j (β j)), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
            ← Rat.sub_eq_add_neg] at h1
          exact h1) (hw t)
      have hL : finSum (fun t : Fin T => w t * (β j * P.xtVec (θ t) j - P.penCoord j (β j))) =
          β j * vAgg j - P.penCoord j (β j) := by
        rw [finSum_congr (g := fun t => β j * (w t * P.xtVec (θ t) j) -
            P.penCoord j (β j) * w t) (fun t => by rw [r_mul_sub]; congr 1 <;> ac_rfl),
          finSum_sub, finSum_mul_left, finSum_mul_left, hw1, Rat.mul_one]
      rw [hL] at hterm
      simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 := r_sub_le (r_tr hterm hctSum) (Rat.le_refl (a := lam0 j))
      have heq : β j * vAgg j - P.penCoord j (β j) - lam0 j =
          β j * vAgg j - (P.penCoord j (β j) + lam0 j) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      rwa [heq] at h1
  unfold unifiedL0Obj
  have hnzP : finSum (fun j : Fin P.p =>
      (if β j = 0 then (0 : Rat) else lam0 j) + P.penCoord j (β j)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) :=
    finSum_congr fun j => by
      by_cases h : β j = 0 <;> simp [h, Rat.add_comm]
  rw [hnzP]
  have h1 := r_sub_le (r_tr hfitLe hfit_agg) hcoord
  have heq : (1 / 2) * normSq (P.res β) + finSum (fun j => β j * vAgg j) -
      (finSum (fun j => β j * vAgg j) -
        finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0)) =
      (1 / 2) * normSq (P.res β) +
        finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + finSum (fun j => β j * vAgg j) +
          (-(finSum (fun j => β j * vAgg j)) +
            finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0)) =
        (1 / 2) * normSq (P.res β) +
          finSum (fun j => P.penCoord j (β j) + if β j ≠ 0 then lam0 j else 0) +
          (finSum (fun j => β j * vAgg j) + -(finSum (fun j => β j * vAgg j))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rwa [heq] at h1

theorem cachedDualBound_mono_fix0 {P : UnifiedProb} {lam0 : RVec P.p}
    {nd nd' : L0C1Node P.p} {fitBit : BitVec 64} {cjWs : List (BitVec 64)}
    (h : CachedDualBound P lam0 nd fitBit cjWs)
    (hmono : ∀ j : Fin P.p, nd.raw j = 1#8 → nd'.raw j = 1#8) :
    CachedDualBound P lam0 nd' fitBit cjWs :=
  ⟨h.1, fun j hj => h.2.1 j (fun h1 => hj (hmono j h1)),
   fun β hβ hF0' => h.2.2 β hβ (fun j h1 => hF0' j (hmono j h1))⟩

/-! ## 3. Core Partition Decomposition for `CachedDualBound` (`<= std3`) -/

private theorem l0c1_finSum_partition_el {p : Nat} {flags : BitVec 64} {compId : Fin p → Nat}
    {nd : L0C1Node p} (hwf : L0C1NodeWf flags compId nd) (h : Fin p → Rat)
    (h1z : ∀ j : Fin p, nd.raw j = 1#8 → h j = 0)
    (h2z : ∀ j : Fin p, nd.raw j = 2#8 → h j = 0) :
    finSum h =
      finSum (fun j : Fin p => if nd.raw j = 0#8 then h j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
        else 0) := by
  have hsw : finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
      else 0) =
    finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j
      else 0)) := by
    rw [finSum_swap]; refine finSum_congr fun g => ?_
    by_cases hg : bit64Test nd.mm g.val = true <;> simp [hg, finSum_zero]
  rw [hsw, ← finSum_add]; refine finSum_congr fun j => ?_
  rcases hwf.1 j with h0 | h1 | h2 | ⟨g0, hraw0, hbit0⟩
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).1 (heq.symm.trans h0)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j
        else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    rw [hz, ite_eq_left h0, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).2.1 (heq.symm.trans h1)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j
        else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h1]; decide
    rw [hz, ite_eq_right hne0, h1z j h1, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).2.2 (heq.symm.trans h2)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j
        else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h2]; decide
    rw [hz, ite_eq_right hne0, h2z j h2, Rat.add_zero]
  · have hne0 : ¬(nd.raw j = 0#8) := by rw [hraw0]; exact (bv8_3_add_ne g0).1
    have hg0t : bit64Test nd.mm g0.val = true := (bit64Test_eq_true _ _).mpr hbit0
    have huniq : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0) =
        finSum (fun g : Fin 64 => if g = g0 then h j else 0) := by
      refine finSum_congr fun g => ?_
      by_cases hgg : g = g0
      · subst hgg; simp [hg0t, hraw0]
      · have hneq : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
          fun heq => hgg (bv8_3_add_inj (heq.symm.trans hraw0))
        simp [hgg, hneq]
    rw [huniq, finSum_ite_eq, ite_eq_right hne0, Rat.zero_add]

private theorem l0c1_cached_decomp_sum {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {fitBit : BitVec 64} {cjWs : List (BitVec 64)}
    {μ : Rat} {β : RVec P.p}
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ μ) :
    let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    f64ValRat fitBit - ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) -
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) -
      (finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if bit64Test nd.mm g.val then
           finSum (fun j : Fin P.p =>
             if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) ≤
      unifiedL0Obj P lam0 β := by
  intro C f
  have hbase := hcb.2.2 β hfeas.1 hcons.1
  have hcap : (l0c1CardMode flags K).cap = K := by unfold l0c1CardMode; split <;> rfl
  have hcard : supportCount β ≤ K := by have := cardFeas_le_cap hfeas.2.1; rwa [hcap] at this
  have hfix_le : finCount (fun j : Fin P.p => nd.raw j == 2#8) ≤ supportCount β :=
    Nat.le_trans (Nat.le_add_right _ _) (l0c1_fixed1_add_mp_le_support hcons)
  have hrem_cnt : finCount (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) =
      supportCount β - finCount (fun j : Fin P.p => nd.raw j == 2#8) := by
    have hsplit : (fun j : Fin P.p => decide (β j ≠ 0)) =
        (fun j : Fin P.p =>
          (nd.raw j == 2#8) || decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) := by
      funext j
      by_cases h2 : nd.raw j = 2#8
      · simp [h2, hcons.2.1 j h2]
      · by_cases h1 : nd.raw j = 1#8
        · simp [h1, hcons.1 j h1]
        · by_cases hz : β j = 0 <;> simp [h1, h2, hz]
    have hdisj : ∀ j : Fin P.p, (nd.raw j == 2#8) = true →
        decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = false := by
      intro j hj; simp only [beq_iff_eq] at hj; simp [hj]
    have hadd := finCount_add_disjoint (fun j : Fin P.p => nd.raw j == 2#8)
      (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) hdisj
    have hsupp : supportCount β = finCount (fun j : Fin P.p => decide (β j ≠ 0)) := by
      unfold supportCount; refine finCount_congr fun j => ?_
      by_cases hz : β j = 0 <;> simp [hz]
    rw [hsupp, hsplit, hadd, Nat.add_sub_cancel_left]
  have hrem_le : finCount (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) ≤
      K - finCount (fun j : Fin P.p => nd.raw j == 2#8) := by
    rw [hrem_cnt]; exact Nat.sub_le_sub_right hcard _
  have hmu_term :
      (finCount (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) : Rat) * μ ≤
        ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hrem_le) hμ
  have hsum_eq :
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum f +
      (finCount (fun j : Fin P.p =>
        decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) : Rat) * μ := by
    rw [finCount_cast_rat,
      show finSum (fun j : Fin P.p =>
          if decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = true then (1 : Rat) else 0) * μ =
        finSum (fun j : Fin P.p =>
          if decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = true then μ else 0) from by
        rw [Rat.mul_comm, ← finSum_mul_left]
        refine finSum_congr fun _ => by split <;> simp [Rat.mul_one, Rat.mul_zero]]
    rw [← finSum_sub, ← finSum_add, ← finSum_add]
    refine finSum_congr fun j => ?_
    dsimp only [f]
    by_cases h1 : nd.raw j = 1#8
    · have hz := hcons.1 j h1
      have hne2 : nd.raw j ≠ 2#8 := by rw [h1]; decide
      simp [hne2, hz, r_sub_zero, Rat.add_zero]
    · by_cases h2 : nd.raw j = 2#8
      · have hnz := hcons.2.1 j h2
        simp [h2, hnz, Rat.add_zero]
      · by_cases hz : β j = 0
        · simp [h1, h2, hz, r_sub_zero, Rat.add_zero]
        · simp only [h1, h2, hz, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            decide_eq_true_eq, r_sub_zero, Rat.zero_add, Rat.sub_add_cancel]
  have hpart := l0c1_finSum_partition_el hwf f
    (fun j h1 => by dsimp only [f]; simp [h1])
    (fun j h2 => by dsimp only [f]; simp [h2])
  rw [hpart] at hsum_eq
  rw [hsum_eq] at hbase
  have h1 := r_sub_le (Rat.le_refl (a := f64ValRat fitBit))
    (r_al (c := finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if bit64Test nd.mm g.val then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0))) hmu_term)
  have heq : f64ValRat fitBit - (finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if bit64Test nd.mm g.val then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) +
      ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ) =
      f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if bit64Test nd.mm g.val then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq] at h1
  exact r_tr h1 hbase

/-- Helper: bound the `MUST_PICK` sum under `COMP_DISTINCT` for `EvalCjTopPost`. -/
private theorem l0c1_mp_cd_bound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {C : Fin P.p → Rat} {mpMax : Fin 64 → Rat} (μ : Rat) {β : RVec P.p}
    (hcd : l0c1HasCompDist flags = true)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hmp : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) :
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
      else 0) ≤
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then max 0 (mpMax g - μ) - max 0 (μ - mpMax g) else 0) := by
  intro f
  refine finSum_le fun g => ?_
  by_cases hg : bit64Test nd.mm g.val = true
  · simp only [hg, ↓reduceIte]
    obtain ⟨j0, hraw0, hnz0⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
    have huniq : ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → j ≠ j0 → β j = 0 := by
      intro j hrj hne
      have hcid := hwf.2 hcd g j j0 hrj hraw0
      exact (hfeas.2.2.2 hcd j j0 hne hcid).resolve_right hnz0
    have heq : finSum (fun j : Fin P.p =>
        if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) = f j0 := by
      rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
        by_cases hj : j = j0
        · subst hj; simp [hraw0]
        · simp only [hj, ↓reduceIte]
          by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · have hzj := huniq j hrj hj
            dsimp only [f]; simp [hrj, hzj]
          · simp [hrj]), finSum_ite_eq]
    rw [heq]
    have hne1 : nd.raw j0 ≠ 1#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.1
    have hne2 : nd.raw j0 ≠ 2#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.2
    have hfj0 : f j0 = C j0 - lam0 j0 - μ := by dsimp only [f]; simp [hne1, hne2, hnz0]
    have hmg := hmp g hg j0 hraw0
    rw [hfj0, r_max_sub_max]; exact r_sub_le hmg Rat.le_refl
  · simp [hg]

/-- Helper: bound the `UNDEC` sum under `COMP_DISTINCT` using per-cluster caps `clG`. -/
private theorem l0c1_undec_cd_bound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {C : Fin P.p → Rat} {clG : Nat → Rat} {μ : Rat} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcl : ∀ c : Nat, c < nComps → 0 ≤ clG c ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → β j ≠ 0 → C j - lam0 j - μ ≤ clG c) :
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) ≤
      finSum (fun c : Fin nComps => clG c.val) := by
  intro f
  have hcompBd : ∀ j : Fin P.p, compId j < nComps := by
    have hv := hval.2.2.2.2; rw [ite_eq_left hcd] at hv; exact hv.2.2
  have hpart_cl : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) =
      finSum (fun c : Fin nComps =>
        finSum (fun j : Fin P.p =>
          if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0)) := by
    rw [finSum_swap]; refine finSum_congr fun j => ?_
    let cJ : Fin nComps := ⟨compId j, hcompBd j⟩
    rw [finSum_congr (g := fun c : Fin nComps =>
        if c = cJ then (if nd.raw j = 0#8 then f j else 0) else 0)
      (fun c => by
        by_cases hc : c = cJ
        · subst hc; simp [cJ]
        · have hne : compId j ≠ c.val := fun h => hc (Fin.ext h.symm)
          simp [hc, hne]), finSum_ite_eq]
  rw [hpart_cl]; refine finSum_le fun c => ?_
  by_cases hex : ∃ j0 : Fin P.p, compId j0 = c.val ∧ nd.raw j0 = 0#8 ∧ β j0 ≠ 0
  · obtain ⟨j0, hcj0, hu0, hnz0⟩ := hex
    have heq : finSum (fun j : Fin P.p =>
        if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) = f j0 := by
      rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
        by_cases hj : j = j0
        · subst hj; simp [hcj0, hu0]
        · simp only [hj, ↓reduceIte]
          by_cases hcj : compId j = c.val
          · have hzj := (hfeas.2.2.2 hcd j j0 hj (hcj.trans hcj0.symm)).resolve_right hnz0
            dsimp only [f]; simp [hcj, hzj]
          · simp [hcj]), finSum_ite_eq]
    rw [heq]
    have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
    have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
    have hfj0 : f j0 = C j0 - lam0 j0 - μ := by dsimp only [f]; simp [hu0, h01, h02, hnz0]
    rw [hfj0]; exact (hcl c.val c.isLt).2 j0 hcj0 hu0 hnz0
  · have hz : finSum (fun j : Fin P.p =>
        if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        by_cases hcj : compId j = c.val
        · by_cases hu : nd.raw j = 0#8
          · by_cases hnz : β j = 0
            · dsimp only [f]; simp [hcj, hu, hnz]
            · exact False.elim (hex ⟨j, hcj, hu, hnz⟩)
          · simp [hcj, hu]
        · simp [hcj]), finSum_zero]
    rw [hz]; exact (hcl c.val c.isLt).1

/-- Helper: bound the `MUST_PICK` sum when `!COMP_DISTINCT` (`!comp_d`). -/
private theorem l0c1_mp_noncd_bound {P : UnifiedProb} {lam0 : RVec P.p}
    {nd : L0C1Node P.p} {C : Fin P.p → Rat} {mpMax : Fin 64 → Rat} (μ : Rat) {β : RVec P.p}
    (hcons : L0C1NodeConsistent nd β)
    (hmp : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) :
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
      else 0) ≤
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin P.p =>
          if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
      else 0) -
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
  intro f
  rw [← finSum_sub]; refine finSum_le fun g => ?_
  by_cases hg : bit64Test nd.mm g.val = true
  · simp only [hg, ↓reduceIte]
    by_cases hlt : mpMax g < μ
    · obtain ⟨j0, hraw0, hnz0⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
      have hle_j : ∀ j : Fin P.p,
          (if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) ≤
          (if j = j0 then mpMax g - μ else 0) := by
        intro j; by_cases hj : j = j0
        · subst hj; simp only [hraw0, ↓reduceIte]
          have hne1 : nd.raw j ≠ 1#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.1
          have hne2 : nd.raw j ≠ 2#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.2
          have hmg := hmp g hg j hraw0; dsimp only [f]; simp [hne1, hne2, hnz0]
          exact r_sub_le hmg Rat.le_refl
        · simp only [hj, ↓reduceIte]
          by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · simp only [hrj, ↓reduceIte]
            by_cases hz : β j = 0
            · dsimp only [f]; simp [hz]
            · have hne1 : nd.raw j ≠ 1#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.1
              have hne2 : nd.raw j ≠ 2#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.2
              have hmg := hmp g hg j hrj; dsimp only [f]; simp [hne1, hne2, hz]
              have hle : mpMax g - μ ≤ 0 := by
                have h := r_sub_le (Rat.le_of_lt hlt) (Rat.le_refl (a := μ))
                rwa [Rat.sub_self] at h
              exact r_tr (r_sub_le hmg Rat.le_refl) hle
          · simp [hrj]
      have hsum_le := Rat.le_trans (finSum_le hle_j) (by rw [finSum_ite_eq]; exact Rat.le_refl)
      have hnn : 0 ≤ finSum (fun j : Fin P.p =>
          if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0) :=
        finSum_nonneg fun j => by
          split
          · exact L0BwenProb.rat_max_ge_left _ _
          · exact Rat.le_refl
      rw [r_max0_eq_of_le (r_sub_nn (Rat.le_of_lt hlt))]
      have h1 := r_sub_le hnn (Rat.le_refl (a := μ - mpMax g))
      have h0 : (0 : Rat) - (μ - mpMax g) = mpMax g - μ := by
        rw [Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          Rat.add_comm, ← Rat.sub_eq_add_neg]
      rw [h0] at h1; exact r_tr hsum_le h1
    · rw [r_max0_eq_zero (by
        have h := r_sub_le (Rat.not_lt.mp hlt) (Rat.le_refl (a := mpMax g))
        rwa [Rat.sub_self] at h), r_sub_zero]
      refine finSum_le fun j => ?_
      by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
      · simp only [hrj, ↓reduceIte]
        by_cases hz : β j = 0
        · dsimp only [f]; simp [hz]; exact L0BwenProb.rat_max_ge_left _ _
        · have hne1 : nd.raw j ≠ 1#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.1
          have hne2 : nd.raw j ≠ 2#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.2
          dsimp only [f]; simp [hne1, hne2, hz]; exact L0BwenProb.rat_max_ge_right _ _
      · simp [hrj]
  · simp [hg, Rat.sub_self]

/-- Split non-`COMP_DISTINCT` `EvalCjTopPost` conjugate sum into `FIXED1` + `UNDEC` + `MP`. -/
private theorem l0c1_noncd_conj_split {P : UnifiedProb} {flags : BitVec 64} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} (hwf : L0C1NodeWf flags compId nd) (C D g0 : Fin P.p → Rat) :
    finSum (fun j : Fin P.p =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
      else if nd.raw j = 0#8 then D j else g0 j) =
    finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
    finSum (fun j : Fin P.p => if nd.raw j = 0#8 then D j else 0) +
    finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then g0 j else 0)
      else 0) := by
  let hM : Fin P.p → Rat := fun j =>
    if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
    else if nd.raw j = 0#8 then D j else g0 j
  have h1 : finSum (fun j : Fin P.p =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
      else if nd.raw j = 0#8 then D j else g0 j) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) + finSum hM := by
    rw [← finSum_add]; refine finSum_congr fun j => ?_
    dsimp only [hM]
    by_cases h1 : nd.raw j = 1#8
    · simp [h1, Rat.add_zero]
    · by_cases h2 : nd.raw j = 2#8
      · simp [h2, Rat.add_zero]
      · simp [h1, h2, Rat.zero_add]
  have hpart := l0c1_finSum_partition_el hwf hM
    (fun j h1 => by dsimp only [hM]; simp [h1])
    (fun j h2 => by dsimp only [hM]; simp [h2])
  have hA : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then hM j else 0) =
      finSum (fun j : Fin P.p => if nd.raw j = 0#8 then D j else 0) :=
    finSum_congr fun j => by
      by_cases h0 : nd.raw j = 0#8
      · have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
        have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
        dsimp only [hM]; simp [h0, h01, h02]
      · simp [h0]
  have hB : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then hM j else 0)
        else 0) =
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then g0 j else 0)
        else 0) :=
    finSum_congr fun g => by
      by_cases hg : bit64Test nd.mm g.val = true
      · simp only [hg, ↓reduceIte]; refine finSum_congr fun j => ?_
        by_cases hr : nd.raw j = BitVec.ofNat 8 (3 + g.val)
        · have hne0 := (bv8_3_add_ne g).1
          have hne1 := (bv8_3_add_ne g).2.1
          have hne2 := (bv8_3_add_ne g).2.2
          dsimp only [hM]; simp [hr, hne0, hne1, hne2]
        · simp [hr]
      · simp [hg]
  rw [h1, hpart, hA, hB, Rat.add_assoc]

/-! ## 4. Weak Duality & All 4 Verified `EL0PS-1/2/4` Screening Soundness Theorems -/

private theorem bit64Test_eq_raw (mm : BitVec 64) (g : Nat) :
    (((mm >>> g) &&& 1#64) == 1#64) = bit64Test mm g := by
  cases h : bit64Test mm g with
  | true => exact beq_iff_eq.mpr ((bit64Test_eq_true mm g).mp h)
  | false =>
    cases h2 : (((mm >>> g) &&& 1#64) == 1#64) with
    | false => rfl
    | true =>
      have ht := (bit64Test_eq_true mm g).mpr (beq_iff_eq.mp h2)
      rw [h] at ht; cases ht

/-- **Weak Duality from `CachedDualBound` + `EvalCjTopPost` (`OP_MULTICUT_PRUNE`, `<= std3`):** -/
theorem l0c1_eval_cj_weak_duality {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs) :
    f64ValRat dLoBit ≤ unifiedL0Obj P lam0 β := by
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let μ := f64ValRat muB
  have hdec := l0c1_cached_decomp_sum hwf hfeas hcons hcb hμ
  rcases heval with ⟨_, _, _, _, _, _, _, _, hDprop, hmpP, hclP, hDbd⟩
  have hmpP' : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g :=
    fun g hg => (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2
  simp only [bit64Test_eq_raw] at hDbd
  by_cases hcd : l0c1HasCompDist flags = true
  · simp only [hcd, ↓reduceIte] at hDbd
    have hmpB := l0c1_mp_cd_bound μ hcd hwf hfeas hcons hmpP'
    have hundB := l0c1_undec_cd_bound hval hcd hfeas (fun c hc =>
      ⟨(hclP hcd c hc).2.1, fun j hcj hu _ =>
        Rat.le_trans (hDprop j hu).2.2 ((hclP hcd c hc).2.2 j hcj hu)⟩)
    have hsubMp : finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) - max 0 (μ - mpMax g) else 0) =
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun g => by split <;> simp [Rat.sub_self]
    rw [hsubMp] at hmpB; dsimp only [C, clG, mpMax, μ] at *
    have hsum := r_add_le hundB hmpB
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at hsum
    rw [Rat.add_assoc (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64)
      else 0))] at hDbd
    exact r_eval_combine hdec hsum hDbd
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hDbd
    have hmpB := l0c1_mp_noncd_bound μ hcons hmpP'
    have hundB : finSum (fun j : Fin P.p =>
          if nd.raw j = 0#8 then
            (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
             else if β j ≠ 0 then C j - lam0 j - μ else 0) else 0) ≤
        finSum (fun j : Fin P.p => if nd.raw j = 0#8 then D j else 0) := by
      refine finSum_le fun j => ?_
      by_cases hu : nd.raw j = 0#8
      · have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
        have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
        simp only [hu, h01, h02, ↓reduceIte]
        by_cases hz : β j = 0
        · simp [hz]; exact (hDprop j hu).2.1
        · simp [hz]; exact (hDprop j hu).2.2
      · simp [hu]
    have hsp := l0c1_noncd_conj_split hwf C D (fun j => max 0 (C j - lam0 j - μ))
    dsimp only [C, D, mpMax, μ] at *; rw [hsp] at hDbd
    have hsum := r_add_le hundB hmpB
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at hsum
    rw [Rat.add_assoc (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64)
      else 0))] at hDbd
    exact r_eval_combine hdec hsum hDbd

/-- **Rule 1 (`FIX0`) Soundness from `CachedDualBound` + `EvalCjTopPost` (`<= std3`):** -/
theorem l0c1_eval_cj_fix0_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hU : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (j₀ : Fin P.p) (hu : nd.raw j₀ = 0#8)
    (hscr : f64ValRat (cjWs.getD j₀.val 0#64) + f64ValRat (tfWs.getD 1 0#64) <
      lam0 j₀ + f64ValRat muB) :
    β j₀ = 0 := Classical.byContradiction fun hnz0 => by
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let μ := f64ValRat muB
  rcases heval with ⟨_, _, _, hGap, _, _, hk1Le, _, hDprop, hmpP, hclP, hDbd⟩
  simp only [bit64Test_eq_raw] at hDbd
  let nd' : L0C1Node P.p := ⟨fun j => if j = j₀ then 2#8 else nd.raw j, nd.mm⟩
  have hcons' : L0C1NodeConsistent nd' β := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
    · dsimp only [nd'] at h1; by_cases hj : j = j₀
      · subst hj; simp at h1
      · simp only [hj, ↓reduceIte] at h1; exact hcons.1 j h1
    · dsimp only [nd'] at h2; by_cases hj : j = j₀
      · subst hj; exact hnz0
      · simp only [hj, ↓reduceIte] at h2; exact hcons.2.1 j h2
    · obtain ⟨j, hj, hnz⟩ := hcons.2.2 g hg
      have hne : j ≠ j₀ := fun heq => (bv8_3_add_ne g).1 (hj.symm.trans (heq ▸ hu))
      exact ⟨j, by dsimp only [nd']; simp [hne, hj], hnz⟩
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · dsimp only [nd']; by_cases hj : j = j₀
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact hwf.1 j
    · dsimp only [nd'] at h1 h2
      have hne1 : j₁ ≠ j₀ := fun h => by
        subst h; simp only [↓reduceIte] at h1; exact (bv8_3_add_ne g).2.2 h1.symm
      have hne2 : j₂ ≠ j₀ := fun h => by
        subst h; simp only [↓reduceIte] at h2; exact (bv8_3_add_ne g).2.2 h2.symm
      simp only [hne1, hne2, ↓reduceIte] at h1 h2
      exact hwf.2 hcd g j₁ j₂ h1 h2
  have hcb' : CachedDualBound P lam0 nd' fitBit cjWs := by
    refine ⟨hcb.1, fun j hj => hcb.2.1 j (fun h1 => ?_), fun β' hβ' hF0' => hcb.2.2 β' hβ' ?_⟩
    · have hne : j ≠ j₀ := fun h => by subst h; rw [hu] at h1; cases h1
      dsimp only [nd'] at hj; simp only [hne, ↓reduceIte] at hj; exact hj h1
    · intro j h1
      have hne : j ≠ j₀ := fun h => by subst h; rw [hu] at h1; cases h1
      exact hF0' j (by dsimp only [nd']; simp [hne, h1])
  have hk1' : finCount (fun j : Fin P.p => nd'.raw j == 2#8) =
      finCount (fun j : Fin P.p => nd.raw j == 2#8) + 1 := by
    have hupd := finCount_update (fun j : Fin P.p => nd.raw j == 2#8) j₀ true
    have hEq : (fun j : Fin P.p => nd'.raw j == 2#8) =
        (fun j => if j = j₀ then true else (nd.raw j == 2#8)) := by
      funext j; dsimp only [nd']; by_cases hj : j = j₀ <;> simp [hj]
    simp only [hu, beq_iff_eq, show ¬(0#8 = 2#8) from by decide, ↓reduceIte, Nat.add_zero] at hupd
    rw [hEq]; exact hupd
  have hk1Le' : finCount (fun j : Fin P.p => nd'.raw j == 2#8) ≤ K := by
    have hle := l0c1_fixed1_add_mp_le_support hcons'
    have hc := cardFeas_le_cap hfeas.2.1
    have hcap : (l0c1CardMode flags K).cap = K := by unfold l0c1CardMode; split <;> rfl
    rw [hcap] at hc
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hle hc)
  have hdec' := l0c1_cached_decomp_sum hwf' hfeas hcons' hcb' hμ
  have hsubK : ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) =
      ((K - finCount (fun j : Fin P.p => nd'.raw j == 2#8) : Nat) : Rat) + 1 := by
    have h1 : K - finCount (fun j : Fin P.p => nd.raw j == 2#8) =
        (K - finCount (fun j : Fin P.p => nd'.raw j == 2#8)) + 1 := by
      rw [hk1']
      have hlt : finCount (fun j : Fin P.p => nd.raw j == 2#8) < K := by
        rw [hk1'] at hk1Le'; exact Nat.lt_of_succ_le hk1Le'
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
    rw [h1, Rat.natCast_add]; rfl
  have hlam' : finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then lam0 j else 0) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀ := by
    rw [← finSum_ite_eq j₀ (lam0 j₀), ← finSum_add]
    refine finSum_congr fun j => ?_; dsimp only [nd']; by_cases hj : j = j₀
    · subst hj; simp [hu, Rat.zero_add]
    · simp [hj, Rat.add_zero]
  have hC' : finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then C j else 0) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) + C j₀ := by
    rw [← finSum_ite_eq j₀ (C j₀), ← finSum_add]
    refine finSum_congr fun j => ?_; dsimp only [nd']; by_cases hj : j = j₀
    · subst hj; simp [hu, Rat.zero_add]
    · simp [hj, Rat.add_zero]
  have hmp' : ∀ g : Fin 64, bit64Test nd'.mm g.val = true →
      ∀ j : Fin P.p, nd'.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g := by
    intro g hg j hj; dsimp only [nd'] at hj
    have hne : j ≠ j₀ := fun h => by
      subst h; simp only [↓reduceIte] at hj; exact (bv8_3_add_ne g).2.2 hj.symm
    simp only [hne, ↓reduceIte] at hj; exact (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2 j hj
  have hmuE : ((K - finCount (fun j : Fin P.p => nd'.raw j == 2#8) : Nat) : Rat) * μ =
      ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ - μ := by
    rw [hsubK, Rat.add_mul, Rat.one_mul, Rat.add_sub_cancel]
  dsimp only at hdec'
  rw [hmuE, hlam', hC'] at hdec'
  have hscr' : f64ValRat (tfWs.getD 1 0#64) < lam0 j₀ + μ - C j₀ := by
    have h := Rat.add_lt_add_right (c := -C j₀).mpr hscr
    rwa [Rat.add_comm (C j₀), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h
  by_cases hcd : l0c1HasCompDist flags = true
  · simp only [hcd, ↓reduceIte] at hDbd
    have hmpB := l0c1_mp_cd_bound μ hcd hwf' hfeas hcons' hmp'
    have hundB := l0c1_undec_cd_bound (nd := nd') hval hcd hfeas (fun c hc =>
      ⟨(hclP hcd c hc).2.1, fun j hcj hu' _ => by
        have hne : j ≠ j₀ := fun h => by
          subst h; change (if j = j then 2#8 else nd.raw j) = 0#8 at hu'; simp at hu'
        have huj : nd.raw j = 0#8 := by
          change (if j = j₀ then 2#8 else nd.raw j) = 0#8 at hu'; simpa [hne] using hu'
        exact Rat.le_trans (hDprop j huj).2.2 ((hclP hcd c hc).2.2 j hcj huj)⟩)
    have hsubMp : finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) - max 0 (μ - mpMax g) else 0) =
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun g => by split <;> simp [Rat.sub_self]
    rw [hsubMp] at hmpB
    dsimp only [nd', C, clG, mpMax, μ] at hmpB hundB hdec' hDbd hGap hscr' ⊢
    have hsum := r_add_le hundB hmpB
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at hsum
    have hD2 : f64ValRat dLoBit + (lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) ≤
        f64ValRat fitBit - (((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) *
          f64ValRat muB - f64ValRat muB) +
        (finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
          else 0) -
        ((finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
          f64ValRat (cjWs.getD j₀.val 0#64)) +
         (finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) +
          finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB)
            else 0))) := by
      have h := r_ar (c := lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) hDbd
      have heq :
          f64ValRat fitBit -
            ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muB +
            finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then
                max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
              else 0) -
            (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
              finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then
                  max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB)
                else 0)) +
            (lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) =
          f64ValRat fitBit - (((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) *
              f64ValRat muB - f64ValRat muB) +
            (finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then
                max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
              else 0) -
            ((finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
              f64ValRat (cjWs.getD j₀.val 0#64)) +
             (finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then
                  max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB)
                else 0))) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rwa [heq] at h
    exact r_contra_gap hGap hU (r_eval_combine hdec' hsum hD2) hscr'
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hDbd
    have hmpB := l0c1_mp_noncd_bound μ hcons' hmp'
    have hmpEq : finSum (fun g : Fin 64 =>
          if bit64Test nd'.mm g.val then
            finSum (fun j : Fin P.p =>
              if nd'.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
          else 0) =
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then
            finSum (fun j : Fin P.p =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
          else 0) := by
      refine finSum_congr fun g => ?_; dsimp only [nd']
      by_cases hg : bit64Test nd.mm g.val = true
      · simp only [hg, ↓reduceIte]; refine finSum_congr fun j => ?_
        by_cases hj : j = j₀
        · subst hj
          have h2 : (2#8 : BitVec 8) ≠ BitVec.ofNat 8 (3 + g.val) := (bv8_3_add_ne g).2.2.symm
          have h0 : (0#8 : BitVec 8) ≠ BitVec.ofNat 8 (3 + g.val) := (bv8_3_add_ne g).1.symm
          simp [hu, h2, h0]
        · simp [hj]
      · simp [hg]
    have hundB : finSum (fun j : Fin P.p =>
          if nd'.raw j = 0#8 then
            (if nd'.raw j = 1#8 then 0 else if nd'.raw j = 2#8 then 0
             else if β j ≠ 0 then C j - lam0 j - μ else 0) else 0) ≤
        finSum (fun j : Fin P.p => if nd.raw j = 0#8 then D j else 0) := by
      refine finSum_le fun j => ?_
      by_cases hj : j = j₀
      · subst hj; dsimp only [nd']; simp [hu]; exact (hDprop j hu).2.1
      · dsimp only [nd']; simp only [hj, ↓reduceIte]
        by_cases hu' : nd.raw j = 0#8
        · have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
          have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
          simp only [hu', h01, h02, ↓reduceIte]
          by_cases hz : β j = 0
          · simp [hz]; exact (hDprop j hu').2.1
          · simp [hz]; exact (hDprop j hu').2.2
        · simp [hu']
    have hsp := l0c1_noncd_conj_split hwf C D (fun j => max 0 (C j - lam0 j - μ))
    rw [hmpEq] at hmpB; rw [hsp] at hDbd
    dsimp only [nd', C, D, mpMax, μ] at hmpB hundB hdec' hDbd hGap hscr' ⊢
    have hsum := r_add_le hundB hmpB
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at hsum
    have hD2 : f64ValRat dLoBit + (lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) ≤
        f64ValRat fitBit - (((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) *
          f64ValRat muB - f64ValRat muB) +
        (finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
          else 0) -
        ((finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
          f64ValRat (cjWs.getD j₀.val 0#64)) +
         (finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
          finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              finSum (fun j =>
                if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                  max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
                else 0)
            else 0))) := by
      have h := r_ar (c := lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) hDbd
      have heq :
          f64ValRat fitBit -
            ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muB +
            finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then
                max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
              else 0) -
            (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
              finSum (fun j =>
                if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then
                  finSum (fun j =>
                    if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                      max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
                    else 0)
                else 0)) +
            (lam0 j₀ + f64ValRat muB - f64ValRat (cjWs.getD j₀.val 0#64)) =
          f64ValRat fitBit - (((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) *
              f64ValRat muB - f64ValRat muB) +
            (finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then
                max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
              else 0) -
            ((finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
              f64ValRat (cjWs.getD j₀.val 0#64)) +
             (finSum (fun j =>
                if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then
                  finSum (fun j =>
                    if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                      max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
                    else 0)
                else 0))) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rwa [heq] at h
    exact r_contra_gap hGap hU (r_eval_combine hdec' hsum hD2) hscr'

/-- **Rule 2a (`FIX1` when `!COMP_DISTINCT`) Soundness via Outward Cancellation (`<= std3`):**
Notice that `D j₀` (`tmpBeta[j₀]`) cancels identically with `conj_hi` inside `EvalCjTopPost`! -/
theorem l0c1_eval_cj_fix1_noncd_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hncd : l0c1HasCompDist flags = false)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hU : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (j₀ : Fin P.p) (hu : nd.raw j₀ = 0#8)
    (hscr : f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j₀.val 0#64)) :
    β j₀ ≠ 0 := fun hbz => by
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let μ := f64ValRat muB
  rcases heval with ⟨_, _, _, hGap, _, _, _, _, hDprop, hmpP, _, hDbd⟩
  simp only [bit64Test_eq_raw] at hDbd
  rw [ite_eq_right (by rw [hncd]; decide)] at hDbd
  have hdec := l0c1_cached_decomp_sum hwf hfeas hcons hcb hμ
  have hmpB := l0c1_mp_noncd_bound μ hcons (fun g hg =>
    (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2)
  have hundB : finSum (fun j : Fin P.p =>
        if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then C j - lam0 j - μ else 0) else 0) + D j₀ ≤
      finSum (fun j : Fin P.p => if nd.raw j = 0#8 then D j else 0) := by
    rw [← finSum_ite_eq j₀ (D j₀), ← finSum_add]
    refine finSum_le fun j => ?_
    by_cases hj : j = j₀
    · subst hj; simp [hu, hbz, Rat.zero_add]
    · simp only [hj, ↓reduceIte, Rat.add_zero]
      by_cases hu' : nd.raw j = 0#8
      · have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
        have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
        simp only [hu', h01, h02, ↓reduceIte]
        by_cases hz : β j = 0
        · simp [hz]; exact (hDprop j hu').2.1
        · simp [hz]; exact (hDprop j hu').2.2
      · simp [hu']
  have hsp := l0c1_noncd_conj_split hwf C D (fun j => max 0 (C j - lam0 j - μ))
  dsimp only [C, D, mpMax, μ] at *; rw [hsp] at hDbd
  have hundB' : finSum (fun j =>
      if nd.raw j = 0#8 then
        (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
         else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB else 0)
      else 0) ≤
      finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) -
        f64ValRat (tmpBetaWs.getD j₀.val 0#64) := by
    have h := r_ar (c := -f64ValRat (tmpBetaWs.getD j₀.val 0#64)) hundB
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
  have hsum := r_add_le hundB' hmpB
  have hsum' :
      finSum (fun j =>
        if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB else 0)
        else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
              (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
               else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
               else 0)
            else 0)
        else 0) ≤
      (finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
       finSum (fun g : Fin 64 =>
         if bit64Test nd.mm g.val then
           finSum (fun j =>
             if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
               max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
             else 0)
         else 0) - f64ValRat (tmpBetaWs.getD j₀.val 0#64)) -
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
        else 0) := by
    have heq :
        finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) -
          f64ValRat (tmpBetaWs.getD j₀.val 0#64) +
        (finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then
            finSum (fun j =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
              else 0)
          else 0) -
         finSum (fun g : Fin 64 =>
           if bit64Test nd.mm g.val then
             max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
           else 0)) =
        (finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
         finSum (fun g : Fin 64 =>
           if bit64Test nd.mm g.val then
             finSum (fun j =>
               if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                 max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
               else 0)
           else 0) - f64ValRat (tmpBetaWs.getD j₀.val 0#64)) -
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
          else 0) := by simp only [Rat.sub_eq_add_neg]; ac_rfl
    rwa [heq] at hsum
  have hD2 : f64ValRat dLoBit + f64ValRat (tmpBetaWs.getD j₀.val 0#64) ≤
      f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muB +
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
        else 0) -
      (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
       (finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then
            finSum (fun j =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
              else 0)
          else 0) - f64ValRat (tmpBetaWs.getD j₀.val 0#64))) := by
    have h := r_ar (c := f64ValRat (tmpBetaWs.getD j₀.val 0#64)) hDbd
    have heq :
        f64ValRat fitBit -
          ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muB +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
            else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
           finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
           finSum (fun g : Fin 64 =>
             if bit64Test nd.mm g.val then
               finSum (fun j =>
                 if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                   max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
                 else 0)
             else 0)) + f64ValRat (tmpBetaWs.getD j₀.val 0#64) =
        f64ValRat fitBit -
          ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muB +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64))
            else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
           (finSum (fun j => if nd.raw j = 0#8 then f64ValRat (tmpBetaWs.getD j.val 0#64) else 0) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then
                finSum (fun j =>
                  if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                    max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB)
                  else 0)
              else 0) - f64ValRat (tmpBetaWs.getD j₀.val 0#64))) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rwa [heq] at h
  exact r_contra_gap hGap hU (r_eval_combine hdec hsum' hD2) hscr

/-- **Rule 2b (`FIX1` when `COMP_DISTINCT`) Soundness via Intra-Cluster Cancellation (`<= std3`):**
Handles intra-cluster `FIX1` even after prior ops in the same `l0c1_apply_screen_ops` loop refined
`nd` to `ndCur`! -/
theorem l0c1_eval_cj_fix1_cd_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin secHi : Rat} {compId : Fin P.p → Nat}
    {nd ndCur : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hconsCur : L0C1NodeConsistent ndCur β)
    (hcurUnd : ∀ j : Fin P.p, ndCur.raw j = 0#8 → nd.raw j = 0#8)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hU : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (j₀ : Fin P.p) (huCur : ndCur.raw j₀ = 0#8)
    (hNoF1Mp : ∀ j : Fin P.p, compId j = compId j₀ → ndCur.raw j = 0#8 ∨ ndCur.raw j = 1#8)
    (hSecNN : 0 ≤ secHi)
    (hSecGe : ∀ j : Fin P.p, j ≠ j₀ → compId j = compId j₀ → ndCur.raw j = 0#8 →
      f64ValRat (tmpBetaWs.getD j.val 0#64) ≤ secHi)
    (hscr : f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j₀.val 0#64) - secHi) :
    β j₀ ≠ 0 ∧ ∀ j : Fin P.p, compId j = compId j₀ → j ≠ j₀ → β j = 0 := by
  have hnz0 : β j₀ ≠ 0 := fun hbz => by
    let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
    let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
    let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
    let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
    let μ := f64ValRat muB
    rcases heval with ⟨_, _, _, hGap, _, _, _, _, hDprop, hmpP, hclP, hDbd⟩
    simp only [hcd, ↓reduceIte, bit64Test_eq_raw] at hDbd
    have hcompBd : ∀ j : Fin P.p, compId j < nComps := by
      have hv := hval.2.2.2.2; rw [ite_eq_left hcd] at hv; exact hv.2.2
    let c₀ : Fin nComps := ⟨compId j₀, hcompBd j₀⟩
    let clG' : Nat → Rat := fun c => if c = compId j₀ then secHi else clG c
    have hcl' : ∀ c : Nat, c < nComps → 0 ≤ clG' c ∧
        ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → β j ≠ 0 → C j - lam0 j - μ ≤ clG' c := by
      intro c hc; dsimp only [clG']
      by_cases heq : c = compId j₀
      · subst heq; simp only [↓reduceIte]; refine ⟨hSecNN, fun j hcj huj hnzj => ?_⟩
        have hne : j ≠ j₀ := fun h => hnzj (h ▸ hbz)
        rcases hNoF1Mp j hcj with huCurJ | hf0CurJ
        · exact Rat.le_trans (hDprop j huj).2.2 (hSecGe j hne hcj huCurJ)
        · exact False.elim (hnzj (hconsCur.1 j hf0CurJ))
      · simp only [heq, ↓reduceIte]
        exact ⟨(hclP hcd c hc).2.1, fun j hcj huj _ =>
          Rat.le_trans (hDprop j huj).2.2 ((hclP hcd c hc).2.2 j hcj huj)⟩
    have hdec := l0c1_cached_decomp_sum hwf hfeas hcons hcb hμ
    have hmpB := l0c1_mp_cd_bound μ hcd hwf hfeas hcons (fun g hg =>
      (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2)
    have hundB := l0c1_undec_cd_bound hval hcd hfeas hcl'
    have hclDiff : finSum (fun c : Fin nComps => clG c.val) -
        finSum (fun c : Fin nComps => clG' c.val) = clG (compId j₀) - secHi := by
      rw [← finSum_sub]
      rw [finSum_congr (g := fun c : Fin nComps =>
          if c = c₀ then clG (compId j₀) - secHi else 0)
        (fun c => by
          dsimp only [clG', c₀]
          by_cases hc : c = ⟨compId j₀, hcompBd j₀⟩
          · subst hc; simp
          · have hne : c.val ≠ compId j₀ := fun h => hc (Fin.ext h)
            simp [hc, hne, Rat.sub_self]), finSum_ite_eq]
    have hDj0Le : D j₀ ≤ clG (compId j₀) :=
      (hclP hcd (compId j₀) (hcompBd j₀)).2.2 j₀ rfl (hcurUnd j₀ huCur)
    have hsubMp : finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) - max 0 (μ - mpMax g) else 0) =
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun g => by split <;> simp [Rat.sub_self]
    rw [hsubMp] at hmpB
    have hclEq : finSum (fun c : Fin nComps => clG' c.val) =
        finSum (fun c : Fin nComps => clG c.val) - (clG (compId j₀) - secHi) :=
      r_sub_eq_of_sub_eq hclDiff
    rw [hclEq] at hundB
    have hsum := r_add_le hundB hmpB
    have hsum' :
        finSum (fun j =>
          if nd.raw j = 0#8 then
            (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
             else if β j ≠ 0 then C j - lam0 j - μ else 0)
          else 0) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then
            finSum (fun j =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
                (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
                 else if β j ≠ 0 then C j - lam0 j - μ else 0)
              else 0)
          else 0) ≤
        (finSum (fun c : Fin nComps => clG c.val) +
         finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
         (clG (compId j₀) - secHi)) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      have heq :
          finSum (fun c : Fin nComps => clG c.val) - (clG (compId j₀) - secHi) +
          (finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
           finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0)) =
          (finSum (fun c : Fin nComps => clG c.val) +
           finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
           (clG (compId j₀) - secHi)) -
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
        simp only [Rat.sub_eq_add_neg]; ac_rfl
      rwa [heq] at hsum
    have hD2 : f64ValRat dLoBit + (clG (compId j₀) - secHi) ≤
        f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
        finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
        (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
         (finSum (fun c : Fin nComps => clG c.val) +
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
          (clG (compId j₀) - secHi))) := by
      have h := r_ar (c := clG (compId j₀) - secHi) hDbd
      have heq :
          f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
            finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
            (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
              finSum (fun c : Fin nComps => clG c.val) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)) +
            (clG (compId j₀) - secHi) =
          f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
            finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
            (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
             (finSum (fun c : Fin nComps => clG c.val) +
              finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
              (clG (compId j₀) - secHi))) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rwa [heq] at h
    exact r_contra_gap hGap hU (r_eval_combine hdec hsum' hD2)
      (rat_lt_of_lt_of_le hscr (r_sub_le hDj0Le Rat.le_refl))
  exact ⟨hnz0, fun j hcj hne => (hfeas.2.2.2 hcd j j₀ hne hcj).resolve_right hnz0⟩

/-- **Rule 3 (`MP_COMP` under `COMP_DISTINCT`) Soundness (`<= std3`):** -/
theorem l0c1_eval_cj_mp_comp_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd ndCur : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hconsCur : L0C1NodeConsistent ndCur β)
    (hcurUnd : ∀ j : Fin P.p, ndCur.raw j = 0#8 → nd.raw j = 0#8)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hU : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (cid : Nat) (hcidLt : cid < nComps)
    (hNoF1Mp : ∀ j : Fin P.p, compId j = cid → ndCur.raw j = 0#8 ∨ ndCur.raw j = 1#8)
    (hWit : ∃ j₁ : Fin P.p, compId j₁ = cid ∧ ndCur.raw j₁ = 0#8 ∧
      f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j₁.val 0#64)) :
    ∃ j : Fin P.p, compId j = cid ∧ ndCur.raw j = 0#8 ∧ β j ≠ 0 :=
    Classical.byContradiction fun hno => by
  obtain ⟨j₁, hcj1, hu1, hscr1⟩ := hWit
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let μ := f64ValRat muB
  rcases heval with ⟨_, _, _, hGap, _, _, _, _, hDprop, hmpP, hclP, hDbd⟩
  simp only [hcd, ↓reduceIte, bit64Test_eq_raw] at hDbd
  let c₀ : Fin nComps := ⟨cid, hcidLt⟩
  let clG' : Nat → Rat := fun c => if c = cid then 0 else clG c
  have hcl' : ∀ c : Nat, c < nComps → 0 ≤ clG' c ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → β j ≠ 0 → C j - lam0 j - μ ≤ clG' c := by
    intro c hc; dsimp only [clG']
    by_cases heq : c = cid
    · subst heq; simp only [↓reduceIte]; refine ⟨Rat.le_refl, fun j hcj _ hnzj => ?_⟩
      rcases hNoF1Mp j hcj with huCurJ | hf0CurJ
      · exact False.elim (hno ⟨j, hcj, huCurJ, hnzj⟩)
      · exact False.elim (hnzj (hconsCur.1 j hf0CurJ))
    · simp only [heq, ↓reduceIte]
      exact ⟨(hclP hcd c hc).2.1, fun j hcj huj _ =>
        Rat.le_trans (hDprop j huj).2.2 ((hclP hcd c hc).2.2 j hcj huj)⟩
  have hdec := l0c1_cached_decomp_sum hwf hfeas hcons hcb hμ
  have hmpB := l0c1_mp_cd_bound μ hcd hwf hfeas hcons (fun g hg =>
    (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2)
  have hundB := l0c1_undec_cd_bound hval hcd hfeas hcl'
  have hclDiff : finSum (fun c : Fin nComps => clG c.val) -
      finSum (fun c : Fin nComps => clG' c.val) = clG cid := by
    rw [← finSum_sub]
    rw [finSum_congr (g := fun c : Fin nComps => if c = c₀ then clG cid else 0)
      (fun c => by
        dsimp only [clG', c₀]
        by_cases hc : c = ⟨cid, hcidLt⟩
        · subst hc; simp [r_sub_zero]
        · have hne : c.val ≠ cid := fun h => hc (Fin.ext h)
          simp [hc, hne, Rat.sub_self]), finSum_ite_eq]
  have hDj1Le : D j₁ ≤ clG cid := (hclP hcd cid hcidLt).2.2 j₁ hcj1 (hcurUnd j₁ hu1)
  have hsubMp : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mpMax g - μ) - max 0 (μ - mpMax g) else 0) =
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
    rw [← finSum_sub]; refine finSum_congr fun g => by split <;> simp [Rat.sub_self]
  rw [hsubMp] at hmpB
  have hclEq : finSum (fun c : Fin nComps => clG' c.val) =
      finSum (fun c : Fin nComps => clG c.val) - clG cid :=
    r_sub_eq_of_sub_eq hclDiff
  rw [hclEq] at hundB
  have hsum := r_add_le hundB hmpB
  have hsum' :
      finSum (fun j =>
        if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then C j - lam0 j - μ else 0)
        else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
              (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
               else if β j ≠ 0 then C j - lam0 j - μ else 0)
            else 0)
        else 0) ≤
      (finSum (fun c : Fin nComps => clG c.val) +
       finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
       clG cid) -
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
    have heq :
        finSum (fun c : Fin nComps => clG c.val) - clG cid +
        (finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
         finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0)) =
        (finSum (fun c : Fin nComps => clG c.val) +
         finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
         clG cid) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rwa [heq] at hsum
  have hD2 : f64ValRat dLoBit + clG cid ≤
      f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
      (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
       (finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        clG cid)) := by
    have h := r_ar (c := clG cid) hDbd
    have heq :
        f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
            finSum (fun c : Fin nComps => clG c.val) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)) + clG cid =
        f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
           (finSum (fun c : Fin nComps => clG c.val) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
            clG cid)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rwa [heq] at h
  exact r_contra_gap hGap hU (r_eval_combine hdec hsum' hD2) (rat_lt_of_lt_of_le hscr1 hDj1Le)

/-- **Rule 4 (`MP_DOM0` under `COMP_DISTINCT` on pre-existing `mm0` group `g₀`, `<= std3`):** -/
theorem l0c1_eval_cj_mp_dom0_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {poolPHiWs : List (BitVec 64)} {fitBit muB dLoBit : BitVec 64}
    {tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hcb : CachedDualBound P lam0 nd fitBit cjWs)
    (hμ : 0 ≤ f64ValRat muB)
    (heval : EvalCjTopPost P lam0 flags nComps K M compId nd poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hU : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (g₀ : Fin 64) (hg0 : bit64Test nd.mm g₀.val = true)
    (j₀ : Fin P.p) (hraw0 : nd.raw j₀ = BitVec.ofNat 8 (3 + g₀.val))
    (hscr : f64ValRat (tfWs.getD 1 0#64) <
      f64ValRat (mmaxWs.getD g₀.val 0#64) - (f64ValRat (cjWs.getD j₀.val 0#64) - lam0 j₀)) :
    β j₀ = 0 := Classical.byContradiction fun hnz0 => by
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let μ := f64ValRat muB
  rcases heval with ⟨_, _, _, hGap, _, _, _, _, hDprop, hmpP, hclP, hDbd⟩
  simp only [hcd, ↓reduceIte, bit64Test_eq_raw] at hDbd
  let mpMax' : Fin 64 → Rat := fun g => if g = g₀ then C j₀ - lam0 j₀ else mpMax g
  have hdec := l0c1_cached_decomp_sum hwf hfeas hcons hcb hμ
  have hundB := l0c1_undec_cd_bound hval hcd hfeas (fun c hc =>
    ⟨(hclP hcd c hc).2.1, fun j hcj hu _ =>
      Rat.le_trans (hDprop j hu).2.2 ((hclP hcd c hc).2.2 j hcj hu)⟩)
  let f : Fin P.p → Rat := fun j =>
    if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
    else if β j ≠ 0 then C j - lam0 j - μ else 0
  have hmpB' : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
        else 0) ≤
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mpMax' g - μ) - max 0 (μ - mpMax' g) else 0) := by
    refine finSum_le fun g => ?_
    by_cases hg : bit64Test nd.mm g.val = true
    · simp only [hg, ↓reduceIte]
      rw [r_max_sub_max]
      by_cases hgg : g = g₀
      · subst hgg; dsimp only [mpMax']; simp only [↓reduceIte]
        have huniq : ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → j ≠ j₀ → β j = 0 :=
          fun j hrj hne =>
            (hfeas.2.2.2 hcd j j₀ hne (hwf.2 hcd g j j₀ hrj hraw0)).resolve_right hnz0
        have heq : finSum (fun j : Fin P.p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) = f j₀ := by
          rw [finSum_congr (g := fun j => if j = j₀ then f j₀ else 0) (fun j => by
            by_cases hj : j = j₀
            · subst hj; simp [hraw0]
            · simp only [hj, ↓reduceIte]
              by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
              · dsimp only [f]; simp [hrj, huniq j hrj hj]
              · simp [hrj]), finSum_ite_eq]
        rw [heq]
        have hne1 : nd.raw j₀ ≠ 1#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.1
        have hne2 : nd.raw j₀ ≠ 2#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.2
        dsimp only [f]; simp [hne1, hne2, hnz0]
      · dsimp only [mpMax']; simp only [hgg, ↓reduceIte]
        obtain ⟨j1, hraw1, hnz1⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
        have huniq : ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → j ≠ j1 → β j = 0 :=
          fun j hrj hne =>
            (hfeas.2.2.2 hcd j j1 hne (hwf.2 hcd g j j1 hrj hraw1)).resolve_right hnz1
        have heq : finSum (fun j : Fin P.p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) = f j1 := by
          rw [finSum_congr (g := fun j => if j = j1 then f j1 else 0) (fun j => by
            by_cases hj : j = j1
            · subst hj; simp [hraw1]
            · simp only [hj, ↓reduceIte]
              by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
              · dsimp only [f]; simp [hrj, huniq j hrj hj]
              · simp [hrj]), finSum_ite_eq]
        rw [heq]
        have hne1 : nd.raw j1 ≠ 1#8 := by rw [hraw1]; exact (bv8_3_add_ne g).2.1
        have hne2 : nd.raw j1 ≠ 2#8 := by rw [hraw1]; exact (bv8_3_add_ne g).2.2
        have hmg := (hmpP g (by rw [bit64Test_eq_raw]; exact hg)).2.2 j1 hraw1
        dsimp only [f]; simp [hne1, hne2, hnz1]; exact r_sub_le hmg Rat.le_refl
    · simp [hg]
  have hmpDiff :
      (finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
       finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0)) -
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mpMax' g - μ) - max 0 (μ - mpMax' g) else 0) =
      mpMax g₀ - (C j₀ - lam0 j₀) := by
    rw [← finSum_sub, ← finSum_sub]
    rw [finSum_congr (g := fun g : Fin 64 =>
        if g = g₀ then mpMax g₀ - (C j₀ - lam0 j₀) else 0)
      (fun g => by
        by_cases hgg : g = g₀
        · subst hgg; dsimp only [mpMax']
          simp only [hg0, ↓reduceIte, r_max_sub_max]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show mpMax g + -μ + (-(C j₀) + lam0 j₀ + μ) =
              mpMax g + (-(C j₀) + lam0 j₀) + (-μ + μ) by ac_rfl,
            Rat.neg_add_cancel, Rat.add_zero]
        · dsimp only [mpMax']; simp only [hgg, ↓reduceIte]
          by_cases hg : bit64Test nd.mm g.val = true <;> simp [hg, Rat.sub_self]), finSum_ite_eq]
  have hmpEq : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mpMax' g - μ) - max 0 (μ - mpMax' g) else 0) =
      (finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
       finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0)) -
      (mpMax g₀ - (C j₀ - lam0 j₀)) :=
    r_sub_eq_of_sub_eq hmpDiff
  rw [hmpEq] at hmpB'
  have hsum := r_add_le hundB hmpB'
  have hsum' :
      finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
        else 0) ≤
      (finSum (fun c : Fin nComps => clG c.val) +
       finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
       (mpMax g₀ - (C j₀ - lam0 j₀))) -
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
    have heq :
        finSum (fun c : Fin nComps => clG c.val) +
        (finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
         finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
         (mpMax g₀ - (C j₀ - lam0 j₀))) =
        (finSum (fun c : Fin nComps => clG c.val) +
         finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
         (mpMax g₀ - (C j₀ - lam0 j₀))) -
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rwa [heq] at hsum
  have hD2 : f64ValRat dLoBit + (mpMax g₀ - (C j₀ - lam0 j₀)) ≤
      f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
      (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
       (finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        (mpMax g₀ - (C j₀ - lam0 j₀)))) := by
    have h := r_ar (c := mpMax g₀ - (C j₀ - lam0 j₀)) hDbd
    have heq :
        f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
            finSum (fun c : Fin nComps => clG c.val) +
            finSum (fun g : Fin 64 =>
              if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)) +
          (mpMax g₀ - (C j₀ - lam0 j₀)) =
        f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
          finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
          (finSum (fun j => if nd.raw j = 2#8 then C j else 0) +
           (finSum (fun c : Fin nComps => clG c.val) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
            (mpMax g₀ - (C j₀ - lam0 j₀)))) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rwa [heq] at h
  exact r_contra_gap hGap hU (r_eval_combine hdec hsum' hD2) hscr

/-! ## 5. `L0C1PoolInv` Preservation for `l0c1_apply_screen_ops` & `OP_MULTICUT_PRUNE` -/

/-- Generic single-step `L0C1PoolInv` preservation on stack top when every `β` with
`unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1)` consistent with `ndCur` remains consistent with `ndNew`.
-/
theorem l0c1_poolInv_screen_top_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hfull : pool.len = M) (hMpos : 0 < M) (htol : 0 ≤ tol)
    (hwfNew : L0C1NodeWf flags compId ndNew)
    (hsound : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      L0C1NodeConsistent ndCur β → unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1) →
      L0C1NodeConsistent ndNew β) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra := by
  refine ⟨hinv.1, (fun nd hnd => ?_), (fun _ h => by cases h), (fun β hβ => ?_)⟩
  · simp only [List.mem_cons] at hnd
    rcases hnd with rfl | hr
    · exact hwfNew
    · exact hinv.2.1 nd (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with hp | ⟨nd, hnd, hcons⟩ | ⟨_, htl, _⟩ | hcut | hex
    · exact Or.inl hp
    · simp only [List.mem_cons] at hnd
      rcases hnd with rfl | hr
      · by_cases hle : unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1)
        · exact Or.inr (Or.inl ⟨ndNew, List.mem_cons_self, hsound β hβ hcons hle⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfull, hMpos,
            r_tr (by
              have h := r_sub_le (Rat.le_of_lt (Rat.not_le.mp hle))
                (Rat.le_refl (a := unifiedL0Obj P lam0 β))
              rwa [Rat.sub_self] at h) htol⟩)))
      · exact Or.inr (Or.inl ⟨nd, List.mem_cons_of_mem _ hr, hcons⟩)
    · cases htl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcut)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `L0C1PoolInv` preservation for `OP_MULTICUT_PRUNE` (popping top when `gap_hi ≤ tol`). -/
theorem l0c1_poolInv_multicut_prune {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {ndTop : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndTop :: rest) [] extra)
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hbd : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → L0C1NodeConsistent ndTop β →
      pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol rest [] extra := by
  refine ⟨hinv.1, (fun nd hnd => hinv.2.1 nd (List.mem_cons_of_mem _ hnd)),
    (fun _ h => by cases h), (fun β hβ => ?_)⟩
  rcases hinv.2.2.2 β hβ with hp | ⟨nd, hnd, hcons⟩ | ⟨_, htl, _⟩ | hcut | hex
  · exact Or.inl hp
  · simp only [List.mem_cons] at hnd
    rcases hnd with rfl | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfull, hMpos, hbd β hβ hcons⟩)))
    · exact Or.inr (Or.inl ⟨nd, hr, hcons⟩)
  · cases htl
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcut)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

end

#assert_std3 f64IsFinite_pow2_neg48
#assert_std3 f64ValRat_pow2_neg48
#assert_std3 f64Mul_pow2_neg48_exact
#assert_std3 f64_u64_mul_pow2_neg48_exact
#assert_std3 cachedDualBound_of_single_cut
#assert_std3 cachedDualBound_of_kelley_multicut
#assert_std3 cachedDualBound_mono_fix0
#assert_std3 l0c1_eval_cj_weak_duality
#assert_std3 l0c1_eval_cj_fix0_sound
#assert_std3 l0c1_eval_cj_fix1_noncd_sound
#assert_std3 l0c1_eval_cj_fix1_cd_sound
#assert_std3 l0c1_eval_cj_mp_comp_sound
#assert_std3 l0c1_eval_cj_mp_dom0_sound
#assert_std3 l0c1_poolInv_screen_top_step
#assert_std3 l0c1_poolInv_multicut_prune

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
