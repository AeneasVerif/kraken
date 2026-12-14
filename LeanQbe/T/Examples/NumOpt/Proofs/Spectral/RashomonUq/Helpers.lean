/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.Helpers`: Shared Pure & Framing Lemmas (`<= std3`)

Shared zero-duplication pure lemmas imported by all 6 `Proofs/Spectral/RashomonUq/*` WP leaves:
1. Binary64 constant values (`0.7`, `15.0`, `709.0`, `ln2_lo`, `ln2_hi`) & `fcmpLeaf` bridges.
2. Exact IEEE-754 exponent extraction (`subnormal_mul_pow2_54_exact`, `ln_mant_decomp_exact`) and
   exact `2^{-k}` construction (`f64ValRat_pow2_neg_k`).
3. Bitmask set-equality & order lemmas (`bitmask_full_getLsbD`, `strictlySorted_of_adj_lt`).
4. Exact standalone reconstruction of `decodeRuqPoolWords` and `decodeRuqCertWords`, plus
   8-byte aligned `bytes` ↔ `array64` framing helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

public section

/-! ## 1. Binary64 Constant Values & `fcmpLeaf` Bridges -/

theorem f64IsFinite_zero_c : f64IsFinite 0#64 = true := by decide
theorem f64IsFinite_one_c : f64IsFinite 0x3FF0000000000000#64 = true := by decide
theorem f64IsFinite_half_c : f64IsFinite 0x3FE0000000000000#64 = true := by decide
theorem f64IsFinite_two_c : f64IsFinite 0x4000000000000000#64 = true := by decide
theorem f64IsFinite_pt7_c : f64IsFinite 0x3FE6666666666666#64 = true := by decide
theorem f64IsFinite_15_c : f64IsFinite 0x402E000000000000#64 = true := by decide
theorem f64IsFinite_709_c : f64IsFinite 0x4086280000000000#64 = true := by decide
theorem f64IsFinite_ln2Lo_c : f64IsFinite ruqLn2LoBits = true := by decide
theorem f64IsFinite_ln2Hi_c : f64IsFinite ruqLn2HiBits = true := by decide
theorem f64IsFinite_minNorm_c : f64IsFinite ruqMinNormBits = true := by decide
theorem f64IsFinite_pow2_54_c : f64IsFinite ruqPow2_54Bits = true := by decide

theorem f64ValRat_pt7 :
    f64ValRat 0x3FE6666666666666#64 =
      ((6305039478318694 : Nat) : Rat) / ((9007199254740992 : Nat) : Rat) := by
  have hs : f64Sign 0x3FE6666666666666#64 = false := by decide
  have he : f64Exp 0x3FE6666666666666#64 = 1022 := by decide
  have hm : f64Mant 0x3FE6666666666666#64 = 1801439850948198 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]; simp only [Bool.false_eq_true, ↓reduceIte]
  change ((2 ^ 52 + 1801439850948198 : Nat) : Rat) * pow2Z (-53) = _
  rw [show (-53 : Int) = -((53 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : 2 ^ 52 + 1801439850948198 = 6305039478318694 := by decide
  have h2 : 2 ^ 53 = 9007199254740992 := by decide
  rw [h1, h2]; grind

theorem f64ValRat_pt7_le : f64ValRat 0x3FE6666666666666#64 ≤ 7 / 10 := by
  rw [f64ValRat_pt7]; grind

theorem f64ValRat_15 : f64ValRat 0x402E000000000000#64 = 15 := by
  have hs : f64Sign 0x402E000000000000#64 = false := by decide
  have he : f64Exp 0x402E000000000000#64 = 1026 := by decide
  have hm : f64Mant 0x402E000000000000#64 = 3940649673949184 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]; simp only [Bool.false_eq_true, ↓reduceIte]
  change ((2 ^ 52 + 3940649673949184 : Nat) : Rat) * pow2Z (-49) = 15
  rw [show (-49 : Int) = -((49 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : 2 ^ 52 + 3940649673949184 = 15 * 2 ^ 49 := by decide
  rw [h1, Rat.natCast_mul]
  have hpos : (0 : Rat) < ((2 ^ 49 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
  grind

theorem f64ValRat_709 : f64ValRat 0x4086280000000000#64 = 709 := by
  have hs : f64Sign 0x4086280000000000#64 = false := by decide
  have he : f64Exp 0x4086280000000000#64 = 1032 := by decide
  have hm : f64Mant 0x4086280000000000#64 = 1732830325374976 := by decide
  unfold f64ValRat f64MagRat
  rw [hs, he, hm]; simp only [Bool.false_eq_true, ↓reduceIte]
  change ((2 ^ 52 + 1732830325374976 : Nat) : Rat) * pow2Z (-43) = 709
  rw [show (-43 : Int) = -((43 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : 2 ^ 52 + 1732830325374976 = 709 * 2 ^ 43 := by decide
  rw [h1, Rat.natCast_mul]
  have hpos : (0 : Rat) < ((2 ^ 43 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
  grind

/-! ## 2. Exact IEEE-754 Bit-Level Exponent Extraction & `2^{-k}` Construction -/

theorem f64Sign_false_of_val_pos {x : BitVec 64} (hpos : 0 < f64ValRat x) :
    f64Sign x = false := by
  unfold f64ValRat at hpos
  cases hs : f64Sign x
  · rfl
  · rw [hs] at hpos; simp only [↓reduceIte] at hpos
    have hnn := f64MagRat_nonneg x; grind

private theorem mask_exp_bit_true :
    ∀ k : Fin 11, (0x7FF0000000000000#64 : BitVec 64).getLsbD (52 + k.val) = true := by decide

private theorem mask_exp_bit_false :
    ∀ i : Fin 64, ¬(52 ≤ i.val ∧ i.val < 63) →
      (0x7FF0000000000000#64 : BitVec 64).getLsbD i.val = false := by decide

private theorem mask_7ff_bit_true :
    ∀ k : Fin 11, (0x7FF#64 : BitVec 64).getLsbD k.val = true := by decide

private theorem mask_7ff_bit_false :
    ∀ i : Fin 64, 11 ≤ i.val → (0x7FF#64 : BitVec 64).getLsbD i.val = false := by decide

theorem f64Exp_eq_zero_iff_mask (x : BitVec 64) :
    (x &&& ivExpMask) = 0#64 ↔ f64Exp x = 0 := by
  unfold f64Exp ivExpMask
  constructor
  · intro h
    suffices hbv : (x >>> 52 &&& 0x7FF#64) = 0#64 by rw [hbv]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h11 : i < 11
    · have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (52 + i)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
        mask_exp_bit_true ⟨i, h11⟩, Bool.and_true] at hbit
      rw [hbit]; rfl
    · have hge11 : 11 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      rw [mask_7ff_bit_false ⟨i, hi⟩ hge11, Bool.and_false]
  · intro h
    have hbv : (x >>> 52 &&& 0x7FF#64) = 0#64 := BitVec.eq_of_toNat_eq h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hr : 52 ≤ i ∧ i < 63
    · have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (i - 52)) hbv
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
        mask_7ff_bit_true ⟨i - 52, by omega⟩, Bool.and_true,
        show 52 + (i - 52) = i by omega] at hbit
      rw [hbit]; rfl
    · have hnr : ¬(52 ≤ (⟨i, hi⟩ : Fin 64).val ∧ (⟨i, hi⟩ : Fin 64).val < 63) := by dsimp; exact hr
      rw [mask_exp_bit_false ⟨i, hi⟩ hnr, Bool.and_false]

private theorem rat_eq_of_abs_le_zero {a b : Rat} (h : (a - b).abs ≤ 0) : a = b := by
  have hnn := rat_abs_nonneg (a - b)
  have h0 : (a - b).abs = 0 := by grind
  rw [rat_abs_eq] at h0; split at h0 <;> grind

private theorem subnormal_witness_w {x : BitVec 64}
    (hxPos : 0 < f64ValRat x) (hsub : (x &&& ivExpMask) = 0#64) :
    ∃ w : BitVec 64,
      f64IsFinite w = true ∧ f64Sign w = false ∧ f64Exp w ≤ 55 ∧
      f64ValRat w = f64ValRat x * pow2Z 54 := by
  have hxExp0 : f64Exp x = 0 := (f64Exp_eq_zero_iff_mask x).mp hsub
  have hxSign : f64Sign x = false := f64Sign_false_of_val_pos hxPos
  have hxVal : f64ValRat x = (f64Mant x : Rat) * pow2Z (-1074) := by
    unfold f64ValRat f64MagRat; rw [hxSign, hxExp0]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  have hmPos : 0 < f64Mant x := by
    by_cases h0 : f64Mant x = 0
    · exfalso
      rw [h0] at hxVal
      have hzero : ((0 : Nat) : Rat) * pow2Z (-1074) = 0 := Rat.zero_mul _
      rw [hzero] at hxVal
      exact Rat.lt_irrefl (hxVal ▸ hxPos)
    · omega
  have hmLt : f64Mant x < 2 ^ 52 := f64Mant_lt x
  let l := (f64Mant x).log2
  have hlLt : l < 52 := (Nat.log2_lt (by omega)).mpr hmLt
  have hlLo : 2 ^ l ≤ f64Mant x := Nat.log2_self_le (by omega)
  have hlHi : f64Mant x < 2 ^ (l + 1) := Nat.lt_log2_self
  let sh := 52 - l
  let sig := f64Mant x * 2 ^ sh
  have hsigLo : 2 ^ 52 ≤ sig := by
    dsimp only [sig]
    have hmul : 2 ^ l * 2 ^ sh = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
    rw [← hmul]; exact Nat.mul_le_mul_right _ hlLo
  have hsigHi : sig < 2 ^ 53 := by
    dsimp only [sig]
    have hmul : 2 ^ (l + 1) * 2 ^ sh = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right hlHi (Nat.two_pow_pos sh)
  let eW : Nat := l + 3
  let mW : Nat := sig - 2 ^ 52
  let w : BitVec 64 := BitVec.ofNat 64 (eW * 2 ^ 52 + mW)
  have hmWLt : mW < 2 ^ 52 := by
    have : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
    omega
  have heWLt : eW < 2047 := by omega
  have hwTotLt : eW * 2 ^ 52 + mW < 2 ^ 63 := by
    have h1 : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
    have h2 : eW * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hwToNat : w.toNat = eW * 2 ^ 52 + mW := by
    dsimp only [w]; rw [BitVec.toNat_ofNat]
    have : 2 ^ 63 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hwSign : f64Sign w = false := by
    unfold f64Sign; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hwToNat]
    rw [Nat.div_eq_of_lt hwTotLt]; rfl
  have hwExp : f64Exp w = eW := by
    unfold f64Exp
    have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, hwToNat, Nat.mul_comm eW, Nat.mul_add_div (Nat.two_pow_pos 52),
      Nat.div_eq_of_lt hmWLt, Nat.add_zero]
    have h2048 : 2 ^ 11 = 2048 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hwMant : f64Mant w = mW := by
    unfold f64Mant
    have hm2 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm2, Nat.and_two_pow_sub_one_eq_mod, hwToNat,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmWLt]
  have hwFin : f64IsFinite w = true := (f64IsFinite_iff_exp_lt w).mpr (by rw [hwExp]; exact heWLt)
  have hwVal : f64ValRat w = f64ValRat x * pow2Z 54 := by
    conv => lhs; unfold f64ValRat f64MagRat
    rw [hwSign, hwExp, hwMant]
    have heNe : (eW == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [Bool.false_eq_true, heNe, ↓reduceIte]
    rw [show 2 ^ 52 + mW = sig by omega, hxVal]
    dsimp only [sig]
    rw [Rat.natCast_mul, ← pow2Nat_eq_natCast sh, ← pow2Z_ofNat sh]
    have hexp : pow2Z (sh : Int) * pow2Z ((eW : Int) - 1075) = pow2Z (-1074) * pow2Z 54 := by
      rw [← pow2Z_add, ← pow2Z_add]
      exact congrArg pow2Z (by omega)
    rw [Rat.mul_assoc, hexp, ← Rat.mul_assoc]
  exact ⟨w, hwFin, hwSign, by rw [hwExp]; omega, hwVal⟩

private theorem f64ValRat_lt_maxFinP_of_exp_le {w : BitVec 64}
    (hwSign : f64Sign w = false) (hwExp : f64Exp w ≤ 55) :
    f64ValRat w < f64ValRat ivMaxFinP := by
  have hltAbs : (w &&& 0x7FFFFFFFFFFFFFFF#64).toNat <
      (ivMaxFinP &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
    rw [f64AbsBits_eq_exp_mant w, f64AbsBits_eq_exp_mant ivMaxFinP]
    have hme : f64Exp ivMaxFinP = 2046 := by decide
    have hmw : f64Mant w < 2 ^ 52 := f64Mant_lt w
    have h1 : f64Exp w * 2 ^ 52 ≤ 55 * 2 ^ 52 := Nat.mul_le_mul_right _ hwExp
    have h2 : 55 * 2 ^ 52 + 2 ^ 52 ≤ 2046 * 2 ^ 52 := by decide
    rw [hme]; omega
  have hmaxFin : f64IsFinite ivMaxFinP = true := by decide
  have hmaxSign : f64Sign ivMaxFinP = false := by decide
  have hmagLt := f64MagRat_lt_of_absBits_lt hltAbs hmaxFin
  unfold f64ValRat
  rw [hwSign, hmaxSign]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hmagLt

/-- Exact subnormal scaling by `2^54`: for any finite positive subnormal `x`, `f64Mul x (2^54)`
is finite, normal (`f64Exp ≥ 1`), non-negative (`f64Sign = false`), and EXACT
(`f64ValRat (f64Mul x (2^54)) = f64ValRat x * pow2Z 54`)! -/
theorem subnormal_mul_pow2_54_exact {x : BitVec 64}
    (hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hsub : (x &&& ivExpMask) = 0#64) :
    let y := f64Mul x ruqPow2_54Bits
    f64IsFinite y = true ∧ f64Sign y = false ∧ 1 ≤ f64Exp y ∧
    f64ValRat y = f64ValRat x * pow2Z 54 := by
  have hxExp0 : f64Exp x = 0 := (f64Exp_eq_zero_iff_mask x).mp hsub
  have hxSign : f64Sign x = false := f64Sign_false_of_val_pos hxPos
  have hxVal : f64ValRat x = (f64Mant x : Rat) * pow2Z (-1074) := by
    unfold f64ValRat f64MagRat; rw [hxSign, hxExp0]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  have hmPos : 0 < f64Mant x := by
    by_cases h0 : f64Mant x = 0
    · exfalso
      rw [h0] at hxVal
      have hzero : ((0 : Nat) : Rat) * pow2Z (-1074) = 0 := Rat.zero_mul _
      rw [hzero] at hxVal
      exact Rat.lt_irrefl (hxVal ▸ hxPos)
    · omega
  obtain ⟨w, hwFin, hwSign, hwExp, hwVal⟩ := subnormal_witness_w hxPos hsub
  have ⟨_, hno⟩ := fmul_nearestOrOverflow hxFin f64IsFinite_pow2_54_c
  rw [f64ValRat_ruqPow2_54] at hno
  have hltMax : (f64ValRat x * pow2Z 54).abs < f64ValRat ivMaxFinP := by
    rw [← hwVal]
    have hnn : 0 ≤ f64ValRat w := by
      rw [hwVal]; exact Rat.mul_nonneg (Rat.le_of_lt hxPos) (Rat.le_of_lt (pow2Z_pos 54))
    rw [rat_abs_eq]; simp only [hnn, ↓reduceIte]
    exact f64ValRat_lt_maxFinP_of_exp_le hwSign hwExp
  have hyFin : f64IsFinite (f64Mul x ruqPow2_54Bits) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno hltMax
  have hyNear := fmul_isNearestF64 hxFin f64IsFinite_pow2_54_c hyFin
  rw [f64ValRat_ruqPow2_54] at hyNear
  have hdist0 := hyNear.2 w hwFin
  have h0abs : ((0 : Rat)).abs = 0 := by decide
  rw [hwVal, Rat.sub_self, h0abs] at hdist0
  have hyEq : f64ValRat (f64Mul x ruqPow2_54Bits) = f64ValRat x * pow2Z 54 :=
    rat_eq_of_abs_le_zero hdist0
  have hyPos : 0 < f64ValRat (f64Mul x ruqPow2_54Bits) := by
    rw [hyEq]; exact rat_mul_pos hxPos (pow2Z_pos 54)
  have hySign : f64Sign (f64Mul x ruqPow2_54Bits) = false := f64Sign_false_of_val_pos hyPos
  have hyExpPos : 1 ≤ f64Exp (f64Mul x ruqPow2_54Bits) := by
    by_cases he0 : f64Exp (f64Mul x ruqPow2_54Bits) = 0
    · exfalso
      have hySub : f64ValRat (f64Mul x ruqPow2_54Bits) =
          (f64Mant (f64Mul x ruqPow2_54Bits) : Rat) * pow2Z (-1074) := by
        unfold f64ValRat f64MagRat; rw [hySign, he0]
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      have hEq := hySub.symm.trans (hyEq.trans (by rw [hxVal]))
      have h54 : pow2Z 54 = ((2 ^ 54 : Nat) : Rat) :=
        (pow2Z_ofNat 54).trans (pow2Nat_eq_natCast 54)
      rw [h54] at hEq
      have hpos := pow2Z_pos (-1074)
      have hmul : (f64Mant (f64Mul x ruqPow2_54Bits) : Rat) =
          ((f64Mant x * 2 ^ 54 : Nat) : Rat) := by
        rw [Rat.natCast_mul]
        clear hxVal hySub hyEq hxPos hyPos hdist0 hyNear hno hltMax hwVal hwFin
        generalize pow2Z (-1074) = P at hEq hpos
        grind
      have hnat : f64Mant (f64Mul x ruqPow2_54Bits) = f64Mant x * 2 ^ 54 :=
        Rat.natCast_inj.mp hmul
      have hlt52 : f64Mant (f64Mul x ruqPow2_54Bits) < 2 ^ 52 := f64Mant_lt _
      have h52 : 2 ^ 52 < 2 ^ 54 := by decide
      have hge54 : 2 ^ 54 ≤ f64Mant x * 2 ^ 54 := Nat.le_mul_of_pos_left _ hmPos
      omega
    · omega
  exact ⟨hyFin, hySign, hyExpPos, hyEq⟩

private theorem mask52_bit_hi_false :
    ∀ i : Fin 64, 52 ≤ i.val → (0x000FFFFFFFFFFFFF#64 : BitVec 64).getLsbD i.val = false := by
  decide

private theorem expHalf_bit_lo_false :
    ∀ i : Fin 64, i.val < 52 → (0x3FE0000000000000#64 : BitVec 64).getLsbD i.val = false := by
  decide

private theorem expOne_bit_lo_false :
    ∀ i : Fin 64, i.val < 52 → (0x3FF0000000000000#64 : BitVec 64).getLsbD i.val = false := by
  decide

private theorem mant_or_props (hiBits : BitVec 64) (eConst : Nat)
    (heLt : eConst < 2047)
    (hSignHi : hiBits.getLsbD 63 = false)
    (hLoHi : ∀ i : Fin 64, i.val < 52 → hiBits.getLsbD i.val = false)
    (hExpHi : f64Exp hiBits = eConst) (x : BitVec 64) :
    let mb := hiBits ||| (x &&& 0x000FFFFFFFFFFFFF#64)
    f64IsFinite mb = true ∧ f64Sign mb = false ∧ f64Exp mb = eConst ∧
    f64Mant mb = f64Mant x := by
  have hsign : f64Sign (hiBits ||| (x &&& 0x000FFFFFFFFFFFFF#64)) = false := by
    unfold f64Sign
    have h63 : 52 ≤ (⟨63, by decide⟩ : Fin 64).val := by decide
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hSignHi,
      mask52_bit_hi_false ⟨63, by decide⟩ h63, Bool.and_false, Bool.or_false]
  have hexp : f64Exp (hiBits ||| (x &&& 0x000FFFFFFFFFFFFF#64)) = eConst := by
    rw [← hExpHi]; unfold f64Exp; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
    by_cases h11 : i < 11
    · have h52ge : 52 ≤ (⟨52 + i, by omega⟩ : Fin 64).val := by dsimp; omega
      rw [mask52_bit_hi_false ⟨52 + i, by omega⟩ h52ge, Bool.and_false, Bool.or_false]
    · have h11ge : 11 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      rw [mask_7ff_bit_false ⟨i, hi⟩ h11ge, Bool.and_false, Bool.and_false]
  have hmant : f64Mant (hiBits ||| (x &&& 0x000FFFFFFFFFFFFF#64)) = f64Mant x := by
    unfold f64Mant; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h52 : i < 52
    · rw [hLoHi ⟨i, hi⟩ h52, Bool.false_or]
      cases x.getLsbD i <;>
        cases (0x000FFFFFFFFFFFFF#64 : BitVec 64).getLsbD i <;> rfl
    · have h52ge : 52 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      rw [mask52_bit_hi_false ⟨i, hi⟩ h52ge, Bool.and_false, Bool.and_false]
  exact ⟨(f64IsFinite_iff_exp_lt _).mpr (by rw [hexp]; exact heLt), hsign, hexp, hmant⟩

/-- Exact normal mantissa decomposition for `iv_ln_f64`: given normal positive `x` with `bias`
(`1023` or `1077`), extracting `mant` and splitting at `ruqSqrt2Mant` yields finite `m ∈ [0.7, 1.5]`
and exact exponent `e` with `f64ValRat x * pow2Z (1023 - bias) = f64ValRat m * pow2Z e`! -/
theorem ln_mant_decomp_exact {x : BitVec 64} {bias : Nat}
    (hxFin : f64IsFinite x = true) (hxSign : f64Sign x = false) (hxExp : 1 ≤ f64Exp x) :
    let expU : BitVec 64 := (x >>> 52#64) &&& 0x7FF#64
    let mant : BitVec 64 := x &&& 0x000FFFFFFFFFFFFF#64
    let geSq2 : Bool := decide (ruqSqrt2Mant ≤ mant)
    let mBits : BitVec 64 := if geSq2 then (0x3FE0000000000000#64 ||| mant)
                             else (0x3FF0000000000000#64 ||| mant)
    let expU' : BitVec 64 := if geSq2 then expU + 1#64 else expU
    expU'.toNat ≤ 2047 ∧
    f64IsFinite mBits = true ∧
    7 / 10 ≤ f64ValRat mBits ∧ f64ValRat mBits ≤ 15 / 10 ∧
    f64ValRat x * pow2Z (1023 - (bias : Int)) =
      f64ValRat mBits * pow2Z ((expU'.toNat : Int) - (bias : Int)) := by
  have hexpLt : f64Exp x < 2047 := (f64IsFinite_iff_exp_lt x).mp hxFin
  have hmantLt : f64Mant x < 2 ^ 52 := f64Mant_lt x
  have hxVal : f64ValRat x =
      ((2 ^ 52 + f64Mant x : Nat) : Rat) * pow2Z ((f64Exp x : Int) - 1075) := by
    unfold f64ValRat f64MagRat; rw [hxSign]
    have heNe : (f64Exp x == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [Bool.false_eq_true, heNe, ↓reduceIte]
  have hexpUEq : ((x >>> 52#64) &&& 0x7FF#64).toNat = f64Exp x := rfl
  have h2_52 : 2 ^ 52 = 4503599627370496 := by decide
  have h2_53 : 2 ^ 53 = 9007199254740992 := by decide
  dsimp only
  by_cases hge : ruqSqrt2Mant ≤ (x &&& 0x000FFFFFFFFFFFFF#64)
  · simp only [hge, decide_true, ↓reduceIte]
    have hprops := mant_or_props 0x3FE0000000000000#64 1022 (by omega) (by decide)
      expHalf_bit_lo_false (by decide) x
    have hmVal : f64ValRat (0x3FE0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) =
        ((2 ^ 52 + f64Mant x : Nat) : Rat) * pow2Z (-53) := by
      unfold f64ValRat f64MagRat; rw [hprops.2.1, hprops.2.2.1, hprops.2.2.2]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    have hePlus : (((x >>> 52#64) &&& 0x7FF#64) + 1#64).toNat = f64Exp x + 1 := by
      rw [BitVec.toNat_add, hexpUEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hmantGe : 0x0006A09E667F3BCD ≤ f64Mant x := hge
    have hlo : 7 / 10 ≤ f64ValRat (0x3FE0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) := by
      rw [hmVal, show (-53 : Int) = -((53 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat,
        pow2Nat_eq_natCast]
      have hgeN : ((2 ^ 52 + 0x0006A09E667F3BCD : Nat) : Rat) ≤
          ((2 ^ 52 + f64Mant x : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have h1 : (2 ^ 52 + 0x0006A09E667F3BCD : Nat) = 6369051672525773 := by decide
      rw [h1] at hgeN; rw [h2_53]; grind
    have hhi : f64ValRat (0x3FE0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) ≤ 15 / 10 := by
      rw [hmVal, show (-53 : Int) = -((53 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat,
        pow2Nat_eq_natCast]
      have hleN : ((2 ^ 52 + f64Mant x : Nat) : Rat) ≤ ((2 ^ 53 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      rw [h2_53] at hleN ⊢; grind
    refine ⟨by omega, hprops.1, hlo, hhi, ?_⟩
    rw [hxVal, hmVal, hePlus, Rat.mul_assoc, Rat.mul_assoc, ← pow2Z_add, ← pow2Z_add]
    exact congrArg (((2 ^ 52 + f64Mant x : Nat) : Rat) * pow2Z ·) (by omega)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hprops := mant_or_props 0x3FF0000000000000#64 1023 (by omega) (by decide)
      expOne_bit_lo_false (by decide) x
    have hmVal : f64ValRat (0x3FF0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) =
        ((2 ^ 52 + f64Mant x : Nat) : Rat) * pow2Z (-52) := by
      unfold f64ValRat f64MagRat; rw [hprops.2.1, hprops.2.2.1, hprops.2.2.2]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    have hmantLtSq : f64Mant x < 0x0006A09E667F3BCD := by
      have : ¬(ruqSqrt2Mant.toNat ≤ (x &&& 0x000FFFFFFFFFFFFF#64).toNat) := hge
      change ¬(0x0006A09E667F3BCD ≤ f64Mant x) at this; omega
    have hlo : 7 / 10 ≤ f64ValRat (0x3FF0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) := by
      rw [hmVal, show (-52 : Int) = -((52 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat,
        pow2Nat_eq_natCast]
      have hgeN : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant x : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
      rw [h2_52] at hgeN ⊢; grind
    have hhi : f64ValRat (0x3FF0000000000000#64 ||| (x &&& 0x000FFFFFFFFFFFFF#64)) ≤ 15 / 10 := by
      rw [hmVal, show (-52 : Int) = -((52 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat,
        pow2Nat_eq_natCast]
      have hleN : ((2 ^ 52 + f64Mant x : Nat) : Rat) ≤
          ((2 ^ 52 + 0x0006A09E667F3BCD : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have h1 : (2 ^ 52 + 0x0006A09E667F3BCD : Nat) = 6369051672525773 := by decide
      rw [h1] at hleN; rw [h2_52]; grind
    refine ⟨by omega, hprops.1, hlo, hhi, ?_⟩
    rw [hxVal, hmVal, hexpUEq, Rat.mul_assoc, Rat.mul_assoc, ← pow2Z_add, ← pow2Z_add]
    exact congrArg (((2 ^ 52 + f64Mant x : Nat) : Rat) * pow2Z ·) (by omega)

/-- Exact IEEE-754 construction of `2^{-k}` (`(1023 - k) << 52`) for `k ≤ 1022` (`<= std3`). -/
theorem f64ValRat_pow2_neg_k {k : BitVec 64} (hk : k.toNat ≤ 1022) :
    let w := (1023#64 - k) <<< 52#64
    f64IsFinite w = true ∧ f64ValRat w = pow2Z (-(k.toNat : Int)) := by
  have hsub : (1023#64 - k).toNat = 1023 - k.toNat := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - k.toNat + 1023) % 2 ^ 64 = 1023 - k.toNat
    have : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  have hshEq : (1023#64 - k) <<< 52#64 = (1023#64 - k) <<< (52 : Nat) := rfl
  have htoNat : ((1023#64 - k) <<< 52#64).toNat = (1023 - k.toNat) * 2 ^ 52 := by
    rw [hshEq, BitVec.toNat_shiftLeft, hsub, Nat.shiftLeft_eq]
    have hlt : (1023 - k.toNat) * 2 ^ 52 < 2 ^ 63 := by
      have : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
      have := Nat.mul_le_mul_right (2 ^ 52) (show 1023 - k.toNat ≤ 1023 by omega)
      omega
    have : 2 ^ 63 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hlt63 : (1023 - k.toNat) * 2 ^ 52 < 2 ^ 63 := by
    have : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
    have := Nat.mul_le_mul_right (2 ^ 52) (show 1023 - k.toNat ≤ 1023 by omega)
    omega
  have hs : f64Sign ((1023#64 - k) <<< 52#64) = false := by
    unfold f64Sign; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, htoNat,
      Nat.div_eq_of_lt hlt63]; rfl
  have he : f64Exp ((1023#64 - k) <<< 52#64) = 1023 - k.toNat := by
    unfold f64Exp
    have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, htoNat, Nat.mul_div_cancel _ (Nat.two_pow_pos 52)]
    have h2048 : 2 ^ 11 = 2048 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hm : f64Mant ((1023#64 - k) <<< 52#64) = 0 := by
    unfold f64Mant
    have hm2 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm2, Nat.and_two_pow_sub_one_eq_mod, htoNat, Nat.mul_mod_left]
  refine ⟨(f64IsFinite_iff_exp_lt _).mpr (by rw [he]; omega), ?_⟩
  unfold f64ValRat f64MagRat; rw [hs, he, hm]
  have hne0 : (1023 - k.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [Bool.false_eq_true, hne0, ↓reduceIte, Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  have hexpEq :
      ((52 : Nat) : Int) + (((1023 - k.toNat : Nat) : Int) - 1075) = -(k.toNat : Int) := by
    omega
  rw [hexpEq]

/-! ## 3. Bitmask Set-Equality & Strictly Sorted List Helpers -/

theorem bitmask_full_getLsbD {km : BitVec 64} (hkm : km.toNat ≤ 63) {t : Nat} (ht : t < km.toNat) :
    ((1#64 <<< km) - 1#64).getLsbD t = true := by
  have hshEq : (1#64 : BitVec 64) <<< km = (1#64 : BitVec 64) <<< km.toNat := rfl
  have hsh : (1#64 <<< km).toNat = 2 ^ km.toNat := by
    rw [hshEq, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hsub : ((1#64 <<< km) - 1#64).toNat = 2 ^ km.toNat - 1 := by
    rw [BitVec.toNat_sub, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hpos : 1 ≤ 2 ^ km.toNat := Nat.two_pow_pos _
    have hlt : 2 ^ km.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [BitVec.getLsbD, hsub, Nat.testBit_two_pow_sub_one]; simp [ht]

theorem bitmask_or_bit_getLsbD {seen tBV : BitVec 64} (ht : tBV.toNat < 64) {i : Nat} :
    (seen ||| (1#64 <<< tBV)).getLsbD i = (seen.getLsbD i || decide (i = tBV.toNat)) := by
  rw [BitVec.getLsbD_or]
  congr 1
  have hshEq : (1#64 : BitVec 64) <<< tBV = (1#64 : BitVec 64) <<< tBV.toNat := rfl
  have hsh : (1#64 <<< tBV).toNat = 2 ^ tBV.toNat := by
    rw [hshEq, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) ht)]
  rw [BitVec.getLsbD, hsh, Nat.testBit_two_pow]
  by_cases h : i = tBV.toNat <;> simp [h, eq_comm]

theorem strictlySorted_of_adj_lt : ∀ (l : List Nat),
    (∀ i : Nat, i + 1 < l.length → l.getD i 0 < l.getD (i + 1) 0) → StrictlySorted l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, hadj => by
    have hab : a < b := hadj 0 (by simp)
    have htail : StrictlySorted (b :: t) :=
      strictlySorted_of_adj_lt (b :: t) fun i hi => hadj (i + 1) (by simp at hi ⊢; omega)
    rw [StrictlySorted, List.pairwise_cons]
    refine ⟨fun x hx => ?_, htail⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact hab
    · exact Nat.lt_trans hab ((List.pairwise_cons.mp htail).1 x hxt)

/-! ## 4. Standalone `decodeRuq*` Reconstruction & Byte Framing Helpers -/

theorem decodeRuqPoolWords_of_valid {pws cws : List (BitVec 64)}
    (hh : PoolHdrValid pws) (hd : DedupValid pws cws) :
    ∃ P : RuqPoolSpec,
      decodeRuqPoolWords pws = some P ∧
      P.nRaw = (pws.getD 2 0#64).toNat ∧
      P.p = (pws.getD 3 0#64).toNat ∧
      P.nComps = (pws.getD 4 0#64).toNat ∧
      P.nPool = (pws.getD 5 0#64).toNat ∧
      P.kCap = (pws.getD 6 0#64).toNat ∧
      P.flags = pws.getD 7 0#64 ∧
      P.nEff = f64ValRat (pws.getD 8 0#64) ∧
      P.gamma = f64ValRat (pws.getD 9 0#64) ∧
      P.unseenRssLo = f64ValRat (pws.getD 10 0#64) ∧
      P.kMinUnseen = (pws.getD 11 0#64).toNat ∧
      (∀ j : Fin P.p, P.compId j = (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat) ∧
      (∀ a : Fin P.nPool,
        P.rss a = f64ValRat (pws.getD (ruqPoolHdrWords + P.p + a.val) 0#64) ∧
        P.supp a =
          (List.range (pws.getD (ruqPoolHdrWords + P.p + P.nPool + a.val) 0#64).toNat).map
            fun i => (pws.getD (ruqPoolHdrWords + P.p + P.nPool + P.nPool +
              a.val * P.kCap + i) 0#64).toNat) := by
  rcases hh with ⟨hlen12, hmag, hver, hnR1, hnRM, hp1, hpM, hnc1, hncM, hnp1, hnpM,
    hkM, hkNC, hkP, hfl, hneF, hne2, hgaF, hga0, htail1, htail0, hsz⟩
  rcases hd with ⟨hcid, _, _, hpool, _⟩
  have hnotLt : ¬(pws.length < ruqPoolHdrWords) := by omega
  have hhdrTrue :
      (pws.getD 0 0#64 == ruqPoolMagic && pws.getD 1 0#64 == ruqWireVer &&
       decide (1 ≤ (pws.getD 2 0#64).toNat) && decide ((pws.getD 2 0#64).toNat ≤ ruqMaxNRaw) &&
       decide (1 ≤ (pws.getD 3 0#64).toNat) && decide ((pws.getD 3 0#64).toNat ≤ ruqMaxComps) &&
       decide (1 ≤ (pws.getD 4 0#64).toNat) && decide ((pws.getD 4 0#64).toNat ≤ ruqMaxComps) &&
       decide (1 ≤ (pws.getD 5 0#64).toNat) && decide ((pws.getD 5 0#64).toNat ≤ ruqMaxPool) &&
       decide ((pws.getD 6 0#64).toNat ≤ ruqMaxK) &&
       decide ((pws.getD 6 0#64).toNat ≤ (pws.getD 4 0#64).toNat) &&
       decide ((pws.getD 6 0#64).toNat ≤ (pws.getD 3 0#64).toNat) &&
       ((pws.getD 7 0#64 &&& ~~~ruqFlagTailBound) == 0#64) &&
       f64IsFinite (pws.getD 8 0#64) && decide ((2 : Rat) ≤ f64ValRat (pws.getD 8 0#64)) &&
       f64IsFinite (pws.getD 9 0#64) && decide ((0 : Rat) ≤ f64ValRat (pws.getD 9 0#64)) &&
       (if (pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64 then
         f64IsFinite (pws.getD 10 0#64) && decide ((0 : Rat) < f64ValRat (pws.getD 10 0#64)) &&
         decide ((pws.getD 11 0#64).toNat ≤ (pws.getD 6 0#64).toNat)
        else (pws.getD 10 0#64 == 0#64) && ((pws.getD 11 0#64).toNat == 0)) &&
       (pws.length * 8 == ruqPoolBytesSize (pws.getD 3 0#64).toNat (pws.getD 5 0#64).toNat
         (pws.getD 6 0#64).toNat)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmag, hver⟩, hnR1⟩, hnRM⟩, hp1⟩, hpM⟩, hnc1⟩, hncM⟩,
      hnp1⟩, hnpM⟩, hkM⟩, hkNC⟩, hkP⟩, hfl⟩, hneF⟩, hne2⟩, hgaF⟩, hga0⟩, ?_⟩, hsz⟩
    by_cases ht : (pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64
    · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      obtain ⟨a, b, c⟩ := htail1 ht; exact ⟨⟨a, b⟩, c⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      have h0 : (pws.getD 7 0#64 &&& ruqFlagTailBound) = 0#64 := by
        cases hc : (pws.getD 7 0#64 &&& ruqFlagTailBound == 0#64)
        · exact absurd (bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hc)) ht
        · exact beq_iff_eq.mp hc
      exact htail0 h0
  have hcidTrue : ((List.range (pws.getD 3 0#64).toNat).all fun j =>
      decide ((pws.getD (ruqPoolHdrWords + j) 0#64).toNat < (pws.getD 4 0#64).toNat)) = true := by
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    exact decide_eq_true (hcid ⟨j, hj⟩)
  have hpoolTrue : ((List.range (pws.getD 5 0#64).toNat).all fun a =>
      let rBit := pws.getD (ruqPoolHdrWords + (pws.getD 3 0#64).toNat + a) 0#64
      let ka := (pws.getD (ruqPoolHdrWords + (pws.getD 3 0#64).toNat +
        (pws.getD 5 0#64).toNat + a) 0#64).toNat
      f64IsFinite rBit && decide ((0 : Rat) < f64ValRat rBit) &&
      decide (ka ≤ (pws.getD 6 0#64).toNat) &&
      (List.range ka).all fun i =>
        decide ((pws.getD (ruqPoolHdrWords + (pws.getD 3 0#64).toNat +
          (pws.getD 5 0#64).toNat + (pws.getD 5 0#64).toNat +
          a * (pws.getD 6 0#64).toNat + i) 0#64).toNat < (pws.getD 3 0#64).toNat)) = true := by
    rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
    obtain ⟨hf, hpos, hka, hsupp, _⟩ := hpool a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨⟨⟨hf, hpos⟩, hka⟩, fun i hi => hsupp i hi⟩
  unfold decodeRuqPoolWords
  simp only [hnotLt, ↓reduceIte, hhdrTrue, hcidTrue, hpoolTrue, Bool.and_self,
    Bool.not_true, Bool.false_eq_true]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem decodeRuqCertWords_of_valid {pws cws : List (BitVec 64)} {P : RuqPoolSpec}
    (hc : CertHdrValid pws cws) (hd : DedupValid pws cws)
    (hNP : P.nPool = (pws.getD 5 0#64).toNat) (hKC : P.kCap = (pws.getD 6 0#64).toNat) :
    ∃ C : RuqCertSpec P,
      decodeRuqCertWords P cws = some C ∧
      C.mDedup = (cws.getD 2 0#64).toNat ∧
      C.bestIdx.val = (cws.getD 3 0#64).toNat ∧
      C.tieTol = f64ValRat (cws.getD 4 0#64) ∧
      (∀ a : Fin P.nPool, (C.mapIdx a).val = (cws.getD (ruqCertHdrWords + a.val) 0#64).toNat) ∧
      (∀ m : Fin C.mDedup,
        (C.repIdx m).val = (cws.getD (ruqCertHdrWords + P.nPool + m.val) 0#64).toNat ∧
        C.rss m = f64ValRat (cws.getD (ruqCertHdrWords + P.nPool + C.mDedup + m.val) 0#64) ∧
        C.cset m =
          (List.range (cws.getD (ruqCertHdrWords + P.nPool + C.mDedup + C.mDedup + m.val)
            0#64).toNat).map fun t =>
              (cws.getD (ruqCertHdrWords + P.nPool + C.mDedup + C.mDedup + C.mDedup +
                m.val * P.kCap + t) 0#64).toNat) := by
  rcases hc with ⟨hc8, hmag, hver, hm1, hmNP, hbest, htolF, htol0, hf5, hf6, htot, hcsz⟩
  rcases hd with ⟨_, hded, _, hpool, hrep⟩
  have hnotLt : ¬(cws.length < ruqCertHdrWords) := by omega
  have hOk :
      cws.getD 0 0#64 = ruqCertMagic ∧ cws.getD 1 0#64 = ruqWireVer ∧
      1 ≤ (cws.getD 2 0#64).toNat ∧ (cws.getD 2 0#64).toNat ≤ P.nPool ∧
      (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat ∧
      f64IsFinite (cws.getD 4 0#64) = true ∧ (0 : Rat) ≤ f64ValRat (cws.getD 4 0#64) ∧
      cws.getD 5 0#64 = 0#64 ∧ cws.getD 6 0#64 = 0#64 ∧
      cws.length * 8 = ruqCertBytesSize P.nPool (cws.getD 2 0#64).toNat P.kCap ∧
      (cws.getD 7 0#64).toNat = cws.length * 8 :=
    ⟨hmag, hver, hm1, hNP ▸ hmNP, hbest, htolF, htol0, hf5, hf6, hNP ▸ hKC ▸ hcsz, htot⟩
  have hPay :
      (∀ a : Fin P.nPool,
        (cws.getD (ruqCertHdrWords + a.val) 0#64).toNat < (cws.getD 2 0#64).toNat) ∧
      (∀ m : Fin (cws.getD 2 0#64).toNat,
        (cws.getD (ruqCertHdrWords + P.nPool + m.val) 0#64).toNat < P.nPool ∧
        f64IsFinite (cws.getD (ruqCertHdrWords + P.nPool + (cws.getD 2 0#64).toNat + m.val) 0#64) =
          true ∧
        (0 : Rat) < f64ValRat
          (cws.getD (ruqCertHdrWords + P.nPool + (cws.getD 2 0#64).toNat + m.val) 0#64) ∧
        (cws.getD (ruqCertHdrWords + P.nPool + (cws.getD 2 0#64).toNat +
          (cws.getD 2 0#64).toNat + m.val) 0#64).toNat ≤ P.kCap) := by
    refine ⟨fun a => (hpool a.val (hNP ▸ a.isLt)).2.2.2.2.1, fun m => ?_⟩
    have hr := hrep m.val m.isLt
    have hdM := hded m.val m.isLt
    exact ⟨hNP ▸ hr.1, hNP ▸ hdM.1, hNP ▸ hdM.2.1, hNP ▸ hKC ▸ hdM.2.2.1⟩
  unfold decodeRuqCertWords
  simp only [hnotLt, ↓reduceIte, dite_eq_left hOk, dite_eq_left hPay]
  exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem bytes_mod8_to_array64 {p : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (hlt : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64),
      bytes64 ws = bs ∧ ws.length * 8 = bs.length ∧ array64 p ws = bytes p bs := by
  obtain ⟨ws, hlen, hbytes⟩ := FC.exists_words64 (bs.length / 8) bs (by omega)
  refine ⟨ws, hbytes, by omega, ?_⟩
  rw [array64_eq_bytes p ws (by omega), hbytes]

theorem mod8_of_and7_eq_zero {x : BitVec 64} (h : (x &&& 7#64) = 0#64) :
    x.toNat % 8 = 0 := by
  have h1 : (x &&& 7#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and] at h1
  change x.toNat &&& (2 ^ 3 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

theorem bv64_or_and7_zero_left {a b : BitVec 64} (h : ((a ||| b) &&& 7#64) = 0#64) :
    (a &&& 7#64) = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases ha : a[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp only [ha, h7,
    Bool.and_true, Bool.and_false, Bool.true_or] at hi' ⊢
  exact hi'

theorem bv64_or_and7_zero_right {a b : BitVec 64} (h : ((a ||| b) &&& 7#64) = 0#64) :
    (b &&& 7#64) = 0#64 := by
  rw [BitVec.or_comm] at h; exact bv64_or_and7_zero_left h

theorem array64_hdr8_split {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 8) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64) ⋆
       cell64 (p + 32#64) (ws.getD 4 0#64) ⋆ cell64 (p + 40#64) (ws.getD 5 0#64) ⋆
       cell64 (p + 48#64) (ws.getD 6 0#64) ⋆ cell64 (p + 56#64) (ws.getD 7 0#64)) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at h <;>
    try omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, array64_cons, array64_nil, sep_emp]
  have ha1 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : p + 32#64 + 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 40#64 + 8 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : p + 48#64 + 8 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3, ha4, ha5, ha6]; fperm

theorem array64_hdr8_join (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
     cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
     cell64 (p + 56#64) w7) =
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have h := array64_hdr8_split (p := p) (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) rfl
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] using h.symm

theorem wp_join_let {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val ts → Expr Val Cont rs) (entry : Tup Cont [ts] → Expr Val Cont rs)
    (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (Js : Tup Cont [ts]),
      (∀ (xs : Tup Val ts) (m : Mem 64), P xs m → Js.fst xs m) →
      wp Γ Q X (entry Js) m)
    (hbody : ∀ (xs : Tup Val ts) (m : Mem 64), P xs m → wp Γ Q X (body xs) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  gc_wp_join_tup body entry P hbody hentry

theorem fcmpLeaf_lt_false_ge {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .lt .d a b = false) : f64ValRat b ≤ f64ValRat a := by
  by_cases hlt : f64ValRat a < f64ValRat b
  · have ht := (fcmpLeaf_eq_rat_lt ha hb).mpr hlt; rw [h] at ht; cases ht
  · grind

theorem fcmpLeaf_le_false_gt {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .le .d a b = false) : f64ValRat b < f64ValRat a := by
  by_cases hle : f64ValRat a ≤ f64ValRat b
  · have ht := (fcmpLeaf_eq_rat_le ha hb).mpr hle; rw [h] at ht; cases ht
  · grind

end

#assert_std3 subnormal_mul_pow2_54_exact
#assert_std3 ln_mant_decomp_exact
#assert_std3 f64ValRat_pow2_neg_k
#assert_std3 bitmask_full_getLsbD
#assert_std3 decodeRuqPoolWords_of_valid
#assert_std3 decodeRuqCertWords_of_valid

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
