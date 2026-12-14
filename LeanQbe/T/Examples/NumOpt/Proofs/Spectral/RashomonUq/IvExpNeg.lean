/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.IvExpNeg`: FrameCalc V2 WP Proof for `iv_exp_neg_f64`

Verifies `iv_exp_neg_f64(x_lo, x_hi, lo_out, hi_out)` against `ivExpNegF64Spec` (`<= std3`,
`0` sorry, `0` maxHeartbeats) via `c0_subexpr!`-sliced phases (`expHiPart`, `expS14Sub`,
`expLoPart`, `expS15Sub`):
1. Fails closed on non-finite, `< 0`, or `x_lo > x_hi` inputs; handles `x_lo ≥ 709` underflow.
2. Upper bound: 10-step binary search `k1 ≤ 1022`, `r_lo ∈ [0, 0.7]`, 14-term Leibniz sum
   `S_14(r_lo) * 2^{-k1}` clamped to `≤ 1`.
3. Lower bound: `x_hi ≥ 709` fast path (`lo = 0`), 10-step binary search `k2 ≤ 1022`,
   `r_hi ∈ [0, 0.7]`, 15-term Leibniz sum `S_15(r_hi) * 2^{-k2}` clamped to `≥ 0`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvExpNeg

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Alternating Taylor Polynomial & Binary-Search Helpers -/

private def expEvenQ (r : Rat) (n : Nat) : Rat :=
  (List.range (n + 1)).foldl
    (fun acc i => if i % 2 = 0 then acc + ratPow r i / (natFact i : Rat) else acc) 0

private def expOddQ (r : Rat) (n : Nat) : Rat :=
  (List.range (n + 1)).foldl
    (fun acc i => if i % 2 = 0 then acc else acc + ratPow r i / (natFact i : Rat)) 0

private theorem expEvenQ_zero (r : Rat) : expEvenQ r 0 = 1 := by
  unfold expEvenQ
  simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mod, ↓reduceIte, ratPow_zero, natFact_zero]
  change 0 + 1 / ((1 : Nat) : Rat) = 1
  rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind

private theorem expOddQ_zero (r : Rat) : expOddQ r 0 = 0 := by
  unfold expOddQ
  simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mod, ↓reduceIte]

private theorem expEvenQ_succ (r : Rat) (n : Nat) :
    expEvenQ r (n + 1) =
      if (n + 1) % 2 = 0 then expEvenQ r n + ratPow r (n + 1) / (natFact (n + 1) : Rat)
      else expEvenQ r n := by
  unfold expEvenQ; rw [List.range_succ, List.foldl_append]; rfl

private theorem expOddQ_succ (r : Rat) (n : Nat) :
    expOddQ r (n + 1) =
      if (n + 1) % 2 = 0 then expOddQ r n
      else expOddQ r n + ratPow r (n + 1) / (natFact (n + 1) : Rat) := by
  unfold expOddQ; rw [List.range_succ, List.foldl_append]; rfl

private theorem altExpPolyQ_succ (n : Nat) (r : Rat) :
    altExpPolyQ (n + 1) r =
      if (n + 1) % 2 = 0 then altExpPolyQ n r + ratPow r (n + 1) / (natFact (n + 1) : Rat)
      else altExpPolyQ n r - ratPow r (n + 1) / (natFact (n + 1) : Rat) := by
  unfold altExpPolyQ; rw [List.range_succ, List.foldl_append]; rfl

private theorem altExpPolyQ_eq_even_sub_odd (r : Rat) : ∀ n : Nat,
    altExpPolyQ n r = expEvenQ r n - expOddQ r n
  | 0 => by
      rw [expEvenQ_zero, expOddQ_zero]
      unfold altExpPolyQ
      simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
        List.foldl_nil, Nat.zero_mod, ↓reduceIte, ratPow_zero, natFact_zero]
      change 0 + 1 / ((1 : Nat) : Rat) = 1 - 0
      rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  | n + 1 => by
      rw [altExpPolyQ_succ, expEvenQ_succ, expOddQ_succ, altExpPolyQ_eq_even_sub_odd r n]
      by_cases h : (n + 1) % 2 = 0 <;> simp only [h, ↓reduceIte] <;> grind

private theorem expTerm_succ (r : Rat) (k : Nat) :
    ratPow r (k + 1) / (natFact (k + 1) : Rat) =
      (ratPow r k / (natFact k : Rat)) * r / ((k + 1 : Nat) : Rat) := by
  rw [ratPow_succ, natFact_succ, Rat.natCast_mul]
  have hfPos : (0 : Rat) < (natFact k : Rat) := Rat.natCast_pos.mpr (natFact_pos k)
  have hkPos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  grind

private theorem altExpPolyQ_even_le_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ m : Nat, altExpPolyQ (2 * m) r ≤ 1
  | 0 => by
      rw [Nat.mul_zero, altExpPolyQ_eq_even_sub_odd, expEvenQ_zero, expOddQ_zero]; grind
  | m + 1 => by
      have ih := altExpPolyQ_even_le_one hr0 hr1 m
      have hstep : altExpPolyQ (2 * (m + 1)) r =
          altExpPolyQ (2 * m) r - ratPow r (2 * m + 1) / (natFact (2 * m + 1) : Rat) +
            ratPow r (2 * m + 2) / (natFact (2 * m + 2) : Rat) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, altExpPolyQ_succ, altExpPolyQ_succ]
        have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [hstep]
      have hterm := expTerm_succ r (2 * m + 1)
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega] at hterm
      rw [hterm]
      have htNN : 0 ≤ ratPow r (2 * m + 1) / (natFact (2 * m + 1) : Rat) :=
        rat_div_nonneg (ratPow_nonneg hr0 _) (Rat.natCast_pos.mpr (natFact_pos _))
      have hdGe1 : (1 : Rat) ≤ ((2 * m + 2 : Nat) : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 1 ≤ 2 * m + 2 by omega); exact this
      have hsub : (ratPow r (2 * m + 1) / (natFact (2 * m + 1) : Rat)) * r /
          ((2 * m + 2 : Nat) : Rat) ≤
          ratPow r (2 * m + 1) / (natFact (2 * m + 1) : Rat) := by
        rw [rat_div_le_iff (by grind)]
        have h1 := Rat.mul_le_mul_of_nonneg_left hr1 htNN
        have h2 := Rat.mul_le_mul_of_nonneg_left hdGe1 htNN
        grind
      grind

private theorem pow2Z_neg_nat_le_one (k : Nat) : pow2Z (-(k : Int)) ≤ 1 := by
  rw [pow2Z_neg, pow2Z_ofNat]
  have h1 : (1 : Rat) ≤ pow2Nat k := by
    rw [pow2Nat_eq_natCast]
    exact Rat.natCast_le_natCast.mpr (Nat.two_pow_pos k)
  rw [rat_div_le_iff (pow2Nat_pos k)]; grind

private theorem bv64_lshr1_lt {s : BitVec 64} (h : 0 < s.toNat) :
    (s >>> (1 : BitVec 64)).toNat < s.toNat := by
  have h1 : (s >>> (1 : BitVec 64)).toNat = s.toNat / 2 := by
    rw [show s >>> (1 : BitVec 64) = s >>> (1 : Nat) from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_and1_ne_zero_iff (i : BitVec 64) :
    (i &&& (1 : BitVec 64)) ≠ (0 : BitVec 64) ↔ i.toNat % 2 = 1 := by
  have h1 : (i &&& (1 : BitVec 64)).toNat = i.toNat % 2 := by
    change (i &&& 1#64).toNat = i.toNat % 2
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne
    have hne0 : (i &&& (1 : BitVec 64)).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  · intro hodd heq
    have h0 : (i &&& (1 : BitVec 64)).toNat = 0 := by rw [heq]; rfl
    omega

private theorem fcmpLeaf_ge_rat {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .ge .d a b = true) : f64ValRat b ≤ f64ValRat a :=
  (fcmpLeaf_eq_rat_ge ha hb).mp h

private theorem fcmpLeaf_gt_false_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hle : f64ValRat a ≤ f64ValRat b
  · exact hle
  · exfalso
    have hgt : f64ValRat b < f64ValRat a := by grind
    have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr hgt
    rw [h] at ht; cases ht

private def exp14Inv (rLo : Rat) (tLo tHi evHi odLo i : BitVec 64) : Prop :=
  1 ≤ i.toNat ∧ i.toNat ≤ 15 ∧
  let k := i.toNat - 1
  (f64IsFinite tLo = true →
    0 ≤ f64ValRat tLo ∧ f64ValRat tLo ≤ ratPow rLo k / (natFact k : Rat)) ∧
  (f64IsFinite tHi = true → ratPow rLo k / (natFact k : Rat) ≤ f64ValRat tHi) ∧
  (f64IsFinite evHi = true → expEvenQ rLo k ≤ f64ValRat evHi) ∧
  (f64IsFinite odLo = true → f64ValRat odLo ≤ expOddQ rLo k)

private def exp15Inv (rHi : Rat) (tLo tHi i evLo odHi : BitVec 64) : Prop :=
  1 ≤ i.toNat ∧ i.toNat ≤ 16 ∧
  let k := i.toNat - 1
  (f64IsFinite tLo = true →
    0 ≤ f64ValRat tLo ∧ f64ValRat tLo ≤ ratPow rHi k / (natFact k : Rat)) ∧
  (f64IsFinite tHi = true → ratPow rHi k / (natFact k : Rat) ≤ f64ValRat tHi) ∧
  (f64IsFinite evLo = true → f64ValRat evLo ≤ expEvenQ rHi k) ∧
  (f64IsFinite odHi = true → expOddQ rHi k ≤ f64ValRat odHi)

private theorem exp14Inv_init (rLo : Rat) :
    exp14Inv rLo 0x3FF0000000000000#64 0x3FF0000000000000#64
      0x3FF0000000000000#64 0#64 1#64 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, ratPow_zero, natFact_zero]
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, ratPow_zero, natFact_zero]
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, expEvenQ_zero]
    exact Rat.le_refl
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_zero, expOddQ_zero]
    exact Rat.le_refl

private theorem exp15Inv_init (rHi : Rat) :
    exp15Inv rHi 0x3FF0000000000000#64 0x3FF0000000000000#64
      1#64 0x3FF0000000000000#64 0#64 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, ratPow_zero, natFact_zero]
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, ratPow_zero, natFact_zero]
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_one, expEvenQ_zero]
    exact Rat.le_refl
  · intro _
    rw [show ((1#64 : BitVec 64).toNat - 1) = 0 by decide, f64ValRat_zero, expOddQ_zero]
    exact Rat.le_refl

private theorem expTerm_step_lo {r : Rat} {tLo mLo tLo' : BitVec 64} {k : Nat}
    (hrNN : 0 ≤ r)
    (htLoI : f64IsFinite tLo = true →
      0 ≤ f64ValRat tLo ∧ f64ValRat tLo ≤ ratPow r k / (natFact k : Rat))
    (hmLo : f64IsFinite mLo = true →
      f64IsFinite tLo = true ∧ f64ValRat mLo ≤ f64ValRat tLo * r)
    (htLo' : f64IsFinite tLo' = true →
      0 ≤ f64ValRat tLo' ∧
      (f64ValRat tLo' = 0 ∨
        (f64IsFinite mLo = true ∧ f64ValRat tLo' ≤ f64ValRat mLo / ((k + 1 : Nat) : Rat)))) :
    f64IsFinite tLo' = true →
      0 ≤ f64ValRat tLo' ∧ f64ValRat tLo' ≤ ratPow r (k + 1) / (natFact (k + 1) : Rat) := by
  intro hf
  obtain ⟨hnn, hcase⟩ := htLo' hf
  refine ⟨hnn, ?_⟩
  rw [expTerm_succ]
  rcases hcase with h0 | ⟨hmF, hdiv⟩
  · rw [h0]
    exact rat_div_nonneg
      (Rat.mul_nonneg (rat_div_nonneg (ratPow_nonneg hrNN k) (Rat.natCast_pos.mpr (natFact_pos k)))
        hrNN)
      (Rat.natCast_pos.mpr (by omega))
  · obtain ⟨htF, hmul⟩ := hmLo hmF
    obtain ⟨_, htLe⟩ := htLoI htF
    have hkPos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    refine Rat.le_trans hdiv ?_
    rw [rat_div_le_iff hkPos]
    have hcan : (ratPow r k / (natFact k : Rat)) * r / ((k + 1 : Nat) : Rat) *
        ((k + 1 : Nat) : Rat) = (ratPow r k / (natFact k : Rat)) * r := by grind
    rw [hcan]
    exact Rat.le_trans hmul (Rat.mul_le_mul_of_nonneg_right htLe hrNN)

private theorem expTerm_step_hi {r : Rat} {tHi mHi tHi' : BitVec 64} {k : Nat}
    (hrNN : 0 ≤ r)
    (htHiI : f64IsFinite tHi = true → ratPow r k / (natFact k : Rat) ≤ f64ValRat tHi)
    (hmHi : f64IsFinite mHi = true →
      f64IsFinite tHi = true ∧ f64ValRat tHi * r ≤ f64ValRat mHi)
    (htHi' : f64IsFinite tHi' = true →
      f64IsFinite mHi = true ∧ f64ValRat mHi / ((k + 1 : Nat) : Rat) ≤ f64ValRat tHi') :
    f64IsFinite tHi' = true →
      ratPow r (k + 1) / (natFact (k + 1) : Rat) ≤ f64ValRat tHi' := by
  intro hf
  obtain ⟨hmF, hdiv⟩ := htHi' hf
  obtain ⟨htF, hmul⟩ := hmHi hmF
  have htGe := htHiI htF
  rw [expTerm_succ]
  have hkPos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  refine Rat.le_trans ?_ hdiv
  rw [rat_div_le_iff hkPos]
  have hcan : f64ValRat mHi / ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) = f64ValRat mHi := by
    grind
  rw [hcan]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right htGe hrNN) hmul

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `iv_exp_neg_f64` -/

private c0_subexpr! expHiPart from iv_exp_neg_f64_body at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_jnz 1, jnzF]

private c0_subexpr! expS14Sub from expHiPart at [to_loop 2]

private c0_subexpr! expLoPart from expS14Sub at
  [to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0]

private c0_subexpr! expS15Sub from expLoPart at [to_loop 2]

/-! ## 3. Phase 4: 15-Term Lower-Bound Loop & Final Clamping (`expS15Sub`) -/

private theorem iv_exp_s15_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {xLo xHi loPtr hiPtr hi k2 rHi lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxLo0 : 0 ≤ f64ValRat xLo) (hxLe : f64ValRat xLo ≤ f64ValRat xHi)
    (hhiF : f64IsFinite hi = true) (hhi1 : f64ValRat hi ≤ 1)
    (hHiPart :
      (709 ≤ f64ValRat xLo ∧ f64ValRat ruqMinNormBits ≤ f64ValRat hi) ∨
      ∃ (k1 : Nat) (rLo : Rat),
        0 ≤ rLo ∧ rLo ≤ 7 / 10 ∧ rLo ≤ f64ValRat xLo - (k1 : Rat) * f64ValRat ruqLn2HiBits ∧
        altExpPolyQ 14 rLo * pow2Z (-(k1 : Int)) ≤ f64ValRat hi)
    (hk2Bd : k2.toNat ≤ 1022)
    (hrHi0 : 0 ≤ f64ValRat rHi) (hrHi7 : f64ValRat rHi ≤ 7 / 10)
    (hrHiGe : f64ValRat xHi - (k2.toNat : Rat) * f64ValRat ruqLn2LoBits ≤ f64ValRat rHi)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi') →
      Q (true, ()) m') :
    wp Γ Q X (expS15Sub loPtr hiPtr hi k2 rHi) mem := by
  unfold expS15Sub
  refine wp_loop_inv_same (ts := [f64, f64, i64, f64, f64])
    (fun (tLo, tHi, i, evLo, odHi, ()) => exp15Inv (f64ValRat rHi) tLo tHi i evLo odHi)
    (fun (_, _, i, _, _, ()) => 16 - i.toNat)
    (fun J hJ => ?_) (fun J (tLo, tHi, i, evLo, odHi, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact exp15Inv_init (f64ValRat rHi)
  · rcases hinv with ⟨hi1, hi16, htLoI, htHiI, hevLoI, hodHiI⟩
    sym =>
      fsteps_nogrp
      · fcall hMulLo; rename_i mLo hmLo; fsteps_nogrp
        fcall hDivLo; rename_i dLo hdLo; fsteps_nogrp
        ftactic =>
          have hiLe : i.toNat ≤ 15 := by
            have h : i.toNat ≤ (15 : BitVec 64).toNat := by assumption
            simpa using h
          have hfiEx := uitofp64_exact_lt_2_53 i.toNat (by omega)
          have hfiVal : f64ValRat (packFloat .d
              (Float.Model.UnpackedFloat.ofInt .binary64 (i.toNat : Int))) = (i.toNat : Rat) :=
            hfiEx.2
          have hiEqK : (i.toNat - 1) + 1 = i.toNat := by omega
          refine wp_join_let _ _ (fun (tLo', ()) m' =>
            m' = mem ∧ (f64IsFinite tLo' = true →
              0 ≤ f64ValRat tLo' ∧
              f64ValRat tLo' ≤ ratPow (f64ValRat rHi) i.toNat / (natFact i.toNat : Rat))) ?_ ?_
          · intro JsT hJsT
            sym =>
              fsteps_nogrp
              · tactic => exact hJsT _ mem ⟨rfl, fun _ =>
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                   by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]
                      exact rat_div_nonneg (ratPow_nonneg hrHi0 _)
                        (Rat.natCast_pos.mpr (natFact_pos _))⟩⟩
              · tactic => exact hJsT _ mem ⟨rfl, fun hf => by
                  have hstep := expTerm_step_lo (k := i.toNat - 1) hrHi0 htLoI
                    (fun h => ⟨(hmLo h).1, (hmLo h).2.2⟩)
                    (fun h => by
                      have hge := fcmpLeaf_lt_false_ge h f64IsFinite_zero_c (by assumption)
                      rw [f64ValRat_zero] at hge
                      obtain ⟨h1, _, _, h4⟩ := hdLo h
                      rw [hfiVal, ← hiEqK] at h4
                      exact ⟨hge, Or.inr ⟨h1, h4⟩⟩) hf
                  rwa [hiEqK] at hstep⟩
          rintro ⟨tLo', ⟨⟩⟩ m' ⟨hm', htLo'Bd⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i mHi hmHi; fsteps_nogrp
            fcall hDivHi; rename_i tHi' htHi'; fsteps_nogrp
            ftactic =>
              have htHi'Bd : f64IsFinite tHi' = true →
                  ratPow (f64ValRat rHi) i.toNat / (natFact i.toNat : Rat) ≤ f64ValRat tHi' := by
                intro hf
                have hstep := expTerm_step_hi (k := i.toNat - 1) hrHi0 htHiI
                  (fun h => ⟨(hmHi h).1, (hmHi h).2.2⟩)
                  (fun h => by
                    obtain ⟨h1, _, _, h4⟩ := htHi' h; rw [hfiVal, ← hiEqK] at h4; exact ⟨h1, h4⟩) hf
                rwa [hiEqK] at hstep
              refine wp_join_let _ _ (fun (evLo', odHi', ()) m' =>
                m' = mem ∧
                (f64IsFinite evLo' = true → f64ValRat evLo' ≤ expEvenQ (f64ValRat rHi) i.toNat) ∧
                (f64IsFinite odHi' = true → expOddQ (f64ValRat rHi) i.toNat ≤ f64ValRat odHi'))
                ?_ ?_
              · intro JsS hJsS
                sym =>
                  fsteps_nogrp
                  · fcall hAddHi; rename_i odHi' hodHi'; fsteps_nogrp
                    tactic =>
                      have hodd : i.toNat % 2 = 1 :=
                        (bv64_and1_ne_zero_iff i).mp (by assumption)
                      have hne0 : ¬((i.toNat - 1 + 1) % 2 = 0) := by omega
                      exact hJsS _ mem ⟨rfl,
                        fun hf => by
                          rw [← hiEqK, expEvenQ_succ]
                          simp only [hne0, ↓reduceIte]; exact hevLoI hf,
                        fun hf => by
                          obtain ⟨hoF, htF, hadd⟩ := hodHi' hf
                          have h1 := hodHiI hoF; have h2 := htHi'Bd htF
                          rw [← hiEqK, expOddQ_succ]; simp only [hne0, ↓reduceIte]
                          rw [hiEqK]; grind⟩
                  · fcall hAddLo; rename_i evLo' hevLo'; fsteps_nogrp
                    tactic =>
                      have hev : i.toNat % 2 = 0 := by
                        have h0 : (i &&& (1 : BitVec 64)) = (0 : BitVec 64) := by assumption
                        by_cases hpar : i.toNat % 2 = 0
                        · exact hpar
                        · exfalso
                          have hodd : i.toNat % 2 = 1 := by omega
                          exact (bv64_and1_ne_zero_iff i).mpr hodd h0
                      have h0e : (i.toNat - 1 + 1) % 2 = 0 := by omega
                      exact hJsS _ mem ⟨rfl,
                        fun hf => by
                          obtain ⟨heF, htF, hadd⟩ := hevLo' hf
                          have h1 := hevLoI heF; have h2 := (htLo'Bd htF).2
                          rw [← hiEqK, expEvenQ_succ]; simp only [h0e, ↓reduceIte]
                          rw [hiEqK]; grind,
                        fun hf => by
                          rw [← hiEqK, expOddQ_succ]; simp only [h0e, ↓reduceIte]; exact hodHiI hf⟩
              rintro ⟨evLo', odHi', ⟨⟩⟩ m' ⟨hm', hevLo'Bd, hodHi'Bd⟩; subst m'
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hi1N : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi1N]; omega
                · tactic =>
                    have hi1N : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨by rw [hi1N]; omega, by rw [hi1N]; omega, ?_, ?_, ?_, ?_⟩ <;>
                      (rw [hi1N, show i.toNat + 1 - 1 = i.toNat by omega]; assumption)
      · -- Exit loop (`i = 16`): `s15_lo`, scale by `2^{-k2}`, clamp `lo ≥ 0`
        fcall hSubLo; rename_i s15Lo0 hs15Lo0; fsteps_nogrp
        ftactic =>
          have hi16Eq : i.toNat = 16 := by
            have hnot : ¬i.toNat ≤ (15 : BitVec 64).toNat := by assumption
            have h15 : (15 : BitVec 64).toNat = 15 := rfl
            omega
          refine wp_join_let _ _ (fun (s15Lo, ()) m' =>
            m' = mem ∧ (f64IsFinite s15Lo = true →
              0 ≤ f64ValRat s15Lo ∧
              (f64ValRat s15Lo = 0 ∨ f64ValRat s15Lo ≤ altExpPolyQ 15 (f64ValRat rHi)))) ?_ ?_
          · intro JsS15 hJsS15
            sym =>
              fsteps_nogrp
              · tactic => exact hJsS15 _ mem ⟨rfl, fun _ =>
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                   Or.inl f64ValRat_zero⟩⟩
              · tactic => exact hJsS15 _ mem ⟨rfl, fun hf => by
                  have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge
                  obtain ⟨heF, hoF, hsub⟩ := hs15Lo0 hf
                  have h1 := hevLoI heF; have h2 := hodHiI hoF
                  rw [hi16Eq, show 16 - 1 = 15 by decide] at h1 h2
                  rw [altExpPolyQ_eq_even_sub_odd]
                  exact ⟨hge, Or.inr (by grind)⟩⟩
          rintro ⟨s15Lo, ⟨⟩⟩ m' ⟨hm', hs15Bd⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hMulLo; rename_i loRaw hloRaw; fsteps_nogrp
            · ftactic =>
                have hloRawF : f64IsFinite loRaw = true :=
                  (f64IsFinite_iff_expMask loRaw).mpr (by assumption)
                obtain ⟨hs15F, _, hmul⟩ := hloRaw hloRawF
                have hpow := f64ValRat_pow2_neg_k hk2Bd
                have hpowVal : f64ValRat (((1023 : BitVec 64) - k2) <<< (52 : Nat)) =
                    pow2Z (-(k2.toNat : Int)) := hpow.2
                rw [hpowVal] at hmul
                obtain ⟨_, hs15Case⟩ := hs15Bd hs15F
                refine wp_join_let _ _ (fun (loFin, ()) m' =>
                  m' = mem ∧ f64IsFinite loFin = true ∧ 0 ≤ f64ValRat loFin ∧
                  (f64ValRat loFin = 0 ∨
                    f64ValRat loFin ≤ altExpPolyQ 15 (f64ValRat rHi) *
                      pow2Z (-(k2.toNat : Int)))) ?_ ?_
                · intro JsC hJsC
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hJsC _ mem ⟨rfl, f64IsFinite_zero_c,
                        by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                        Or.inl f64ValRat_zero⟩
                    · tactic =>
                        have hge := fcmpLeaf_lt_false_ge hloRawF f64IsFinite_zero_c
                          (by assumption)
                        rw [f64ValRat_zero] at hge
                        refine hJsC _ mem ⟨rfl, hloRawF, hge, ?_⟩
                        rcases hs15Case with h0 | hle
                        · rw [h0, Rat.zero_mul] at hmul; exact Or.inl (by grind)
                        · exact Or.inr (Rat.le_trans hmul
                            (Rat.mul_le_mul_of_nonneg_right hle
                              (Rat.le_of_lt (pow2Z_pos _))))
                rintro ⟨loFin, ⟨⟩⟩ m' ⟨hm', hloFinF, hloNN, hloCase⟩; subst m'
                sym =>
                  fsteps
                  tactic =>
                    refine hOk _ _ _ (by assumption) hloFinF hhiF
                      ⟨hxLo0, hxLe, hloNN, hhi1, hHiPart, ?_⟩
                    rcases hloCase with h0 | hle
                    · exact Or.inl h0
                    · exact Or.inr ⟨k2.toNat, f64ValRat rHi, hrHi0, hrHi7, hrHiGe, hle⟩
            · tactic => exact hFail _ _ _ (by assumption)

/-! ## 4. Phase 3: Lower-Bound `x_hi ≥ 709` Check & `k2` Binary Search (`expLoPart`) -/

private theorem iv_exp_lo_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {xLo xHi loPtr hiPtr hi lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxLo0 : 0 ≤ f64ValRat xLo) (hxLe : f64ValRat xLo ≤ f64ValRat xHi)
    (hhiF : f64IsFinite hi = true) (hhi1 : f64ValRat hi ≤ 1)
    (hHiPart :
      (709 ≤ f64ValRat xLo ∧ f64ValRat ruqMinNormBits ≤ f64ValRat hi) ∨
      ∃ (k1 : Nat) (rLo : Rat),
        0 ≤ rLo ∧ rLo ≤ 7 / 10 ∧ rLo ≤ f64ValRat xLo - (k1 : Rat) * f64ValRat ruqLn2HiBits ∧
        altExpPolyQ 14 rLo * pow2Z (-(k1 : Int)) ≤ f64ValRat hi)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi') →
      Q (true, ()) m') :
    wp Γ Q X (expLoPart xHi loPtr hiPtr ruqLn2LoBits hi) mem := by
  unfold expLoPart
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hOk _ _ _ (by assumption) f64IsFinite_zero_c hhiF
          ⟨hxLo0, hxLe, by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
           hhi1, hHiPart, Or.inl f64ValRat_zero⟩
    · ftactic =>
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (step, k2, ()) => step.toNat ≤ 512 ∧ k2.toNat ≤ 1022)
          (fun (step, _, ()) => step.toNat)
          (fun J hJ => ?_) (fun J (step, k2, ()) hinv ih => ?_)
        · sym => fsteps; tactic => decide
        · rcases hinv with ⟨hstepBd, hk2Bd⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hstepPos : 0 < step.toNat := by
                  have h : (0 : BitVec 64).toNat < step.toNat := by assumption
                  simpa using h
                refine wp_join_let _ _ (fun (k2', ()) m' => m' = mem ∧ k2'.toNat ≤ 1022) ?_ ?_
                · intro JsK hJsK
                  sym =>
                    fsteps_nogrp
                    · fcall hMulLo; rename_i cm hcm; fsteps_nogrp
                      · tactic =>
                          have hcLe : (k2 + step).toNat ≤ 1022 := by
                            have h : k2.toNat + step.toNat ≤ 1022 := by assumption
                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact h
                          exact hJsK _ mem ⟨rfl, hcLe⟩
                      · tactic => exact hJsK _ mem ⟨rfl, hk2Bd⟩
                    · tactic => exact hJsK _ mem ⟨rfl, hk2Bd⟩
                rintro ⟨k2', ⟨⟩⟩ m' ⟨hm', hk2'Bd⟩; subst m'
                sym =>
                  fsteps_nogrp
                  · tactic => exact bv64_lshr1_lt hstepPos
                  · tactic => exact ⟨Nat.le_trans (Nat.le_of_lt (bv64_lshr1_lt hstepPos)) hstepBd,
                      hk2'Bd⟩
            · fcall hMulLo; rename_i k2Ln hk2Ln; fsteps_nogrp
              fcall hSubHi; rename_i rHi hrHi; fsteps_nogrp
              ftactic =>
                fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
                · rintro ⟨⟩ m' hm'; subst m'
                  sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
                intro JsR hJsR
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hrHiF : f64IsFinite rHi = true :=
                        (f64IsFinite_iff_expMask rHi).mpr (by assumption)
                      have hrHi0 : 0 ≤ f64ValRat rHi := by
                        have h := fcmpLeaf_ge_rat hrHiF f64IsFinite_zero_c (by assumption)
                        rwa [f64ValRat_zero] at h
                      have hrHi7 : f64ValRat rHi ≤ 7 / 10 :=
                        Rat.le_trans ((fcmpLeaf_eq_rat_le hrHiF f64IsFinite_pt7_c).mp
                          (by assumption)) f64ValRat_pt7_le
                      obtain ⟨_, hk2LnF, hsub⟩ := hrHi hrHiF
                      obtain ⟨_, _, hmul⟩ := hk2Ln hk2LnF
                      have hk2Ex := uitofp64_exact_lt_2_53 k2.toNat (by omega)
                      have hk2Val : f64ValRat (packFloat .d
                          (Float.Model.UnpackedFloat.ofInt .binary64 (k2.toNat : Int))) =
                          (k2.toNat : Rat) := hk2Ex.2
                      rw [hk2Val] at hmul
                      have hrHiGe :
                          f64ValRat xHi - (k2.toNat : Rat) * f64ValRat ruqLn2LoBits ≤
                            f64ValRat rHi := by
                        grind
                      exact iv_exp_s15_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivLo hDivHi hm
                        hxLo0 hxLe hhiF hhi1 hHiPart hk2Bd hrHi0 hrHi7 hrHiGe hFail hOk
                  · tactic => exact hJsR () mem rfl
                  · tactic => exact hJsR () mem rfl
                  · tactic => exact hJsR () mem rfl

/-! ## 5. Phase 2: 14-Term Upper-Bound Loop (`expS14Sub`) -/

private theorem iv_exp_s14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {xLo xHi loPtr hiPtr k1 rLo lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxLo0 : 0 ≤ f64ValRat xLo) (hxLe : f64ValRat xLo ≤ f64ValRat xHi)
    (hk1Bd : k1.toNat ≤ 1022)
    (hrLo0 : 0 ≤ f64ValRat rLo) (hrLo7 : f64ValRat rLo ≤ 7 / 10)
    (hrLoLe : f64ValRat rLo ≤ f64ValRat xLo - (k1.toNat : Rat) * f64ValRat ruqLn2HiBits)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi') →
      Q (true, ()) m') :
    wp Γ Q X (expS14Sub xHi loPtr hiPtr ruqLn2LoBits k1 rLo) mem := by
  unfold expS14Sub
  refine wp_loop_inv_same (ts := [f64, f64, f64, f64, i64])
    (fun (tLo, tHi, evHi, odLo, i, ()) => exp14Inv (f64ValRat rLo) tLo tHi evHi odLo i)
    (fun (_, _, _, _, i, ()) => 15 - i.toNat)
    (fun J hJ => ?_) (fun J (tLo, tHi, evHi, odLo, i, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact exp14Inv_init (f64ValRat rLo)
  · rcases hinv with ⟨hi1, hi15, htLoI, htHiI, hevHiI, hodLoI⟩
    sym =>
      fsteps_nogrp
      · fcall hMulLo; rename_i mLo hmLo; fsteps_nogrp
        fcall hDivLo; rename_i dLo hdLo; fsteps_nogrp
        ftactic =>
          have hiLe : i.toNat ≤ 14 := by
            have h : i.toNat ≤ (14 : BitVec 64).toNat := by assumption
            simpa using h
          have hfiEx := uitofp64_exact_lt_2_53 i.toNat (by omega)
          have hfiVal : f64ValRat (packFloat .d
              (Float.Model.UnpackedFloat.ofInt .binary64 (i.toNat : Int))) = (i.toNat : Rat) :=
            hfiEx.2
          have hiEqK : (i.toNat - 1) + 1 = i.toNat := by omega
          refine wp_join_let _ _ (fun (tLo', ()) m' =>
            m' = mem ∧ (f64IsFinite tLo' = true →
              0 ≤ f64ValRat tLo' ∧
              f64ValRat tLo' ≤ ratPow (f64ValRat rLo) i.toNat / (natFact i.toNat : Rat))) ?_ ?_
          · intro JsT hJsT
            sym =>
              fsteps_nogrp
              · tactic => exact hJsT _ mem ⟨rfl, fun _ =>
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                   by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]
                      exact rat_div_nonneg (ratPow_nonneg hrLo0 _)
                        (Rat.natCast_pos.mpr (natFact_pos _))⟩⟩
              · tactic => exact hJsT _ mem ⟨rfl, fun hf => by
                  have hstep := expTerm_step_lo (k := i.toNat - 1) hrLo0 htLoI
                    (fun h => ⟨(hmLo h).1, (hmLo h).2.2⟩)
                    (fun h => by
                      have hge := fcmpLeaf_lt_false_ge h f64IsFinite_zero_c (by assumption)
                      rw [f64ValRat_zero] at hge
                      obtain ⟨h1, _, _, h4⟩ := hdLo h
                      rw [hfiVal, ← hiEqK] at h4
                      exact ⟨hge, Or.inr ⟨h1, h4⟩⟩) hf
                  rwa [hiEqK] at hstep⟩
          rintro ⟨tLo', ⟨⟩⟩ m' ⟨hm', htLo'Bd⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i mHi hmHi; fsteps_nogrp
            fcall hDivHi; rename_i tHi' htHi'; fsteps_nogrp
            ftactic =>
              have htHi'Bd : f64IsFinite tHi' = true →
                  ratPow (f64ValRat rLo) i.toNat / (natFact i.toNat : Rat) ≤ f64ValRat tHi' := by
                intro hf
                have hstep := expTerm_step_hi (k := i.toNat - 1) hrLo0 htHiI
                  (fun h => ⟨(hmHi h).1, (hmHi h).2.2⟩)
                  (fun h => by
                    obtain ⟨h1, _, _, h4⟩ := htHi' h; rw [hfiVal, ← hiEqK] at h4; exact ⟨h1, h4⟩) hf
                rwa [hiEqK] at hstep
              refine wp_join_let _ _ (fun (evHi', odLo', ()) m' =>
                m' = mem ∧
                (f64IsFinite evHi' = true → expEvenQ (f64ValRat rLo) i.toNat ≤ f64ValRat evHi') ∧
                (f64IsFinite odLo' = true → f64ValRat odLo' ≤ expOddQ (f64ValRat rLo) i.toNat))
                ?_ ?_
              · intro JsS hJsS
                sym =>
                  fsteps_nogrp
                  · fcall hAddLo; rename_i odLo' hodLo'; fsteps_nogrp
                    tactic =>
                      have hodd : i.toNat % 2 = 1 :=
                        (bv64_and1_ne_zero_iff i).mp (by assumption)
                      have hne0 : ¬((i.toNat - 1 + 1) % 2 = 0) := by omega
                      exact hJsS _ mem ⟨rfl,
                        fun hf => by
                          rw [← hiEqK, expEvenQ_succ]
                          simp only [hne0, ↓reduceIte]; exact hevHiI hf,
                        fun hf => by
                          obtain ⟨hoF, htF, hadd⟩ := hodLo' hf
                          have h1 := hodLoI hoF; have h2 := (htLo'Bd htF).2
                          rw [← hiEqK, expOddQ_succ]; simp only [hne0, ↓reduceIte]
                          rw [hiEqK]; grind⟩
                  · fcall hAddHi; rename_i evHi' hevHi'; fsteps_nogrp
                    tactic =>
                      have hev : i.toNat % 2 = 0 := by
                        have h0 : (i &&& (1 : BitVec 64)) = (0 : BitVec 64) := by assumption
                        by_cases hpar : i.toNat % 2 = 0
                        · exact hpar
                        · exfalso
                          have hodd : i.toNat % 2 = 1 := by omega
                          exact (bv64_and1_ne_zero_iff i).mpr hodd h0
                      have h0e : (i.toNat - 1 + 1) % 2 = 0 := by omega
                      exact hJsS _ mem ⟨rfl,
                        fun hf => by
                          obtain ⟨heF, htF, hadd⟩ := hevHi' hf
                          have h1 := hevHiI heF; have h2 := htHi'Bd htF
                          rw [← hiEqK, expEvenQ_succ]; simp only [h0e, ↓reduceIte]
                          rw [hiEqK]; grind,
                        fun hf => by
                          rw [← hiEqK, expOddQ_succ]; simp only [h0e, ↓reduceIte]; exact hodLoI hf⟩
              rintro ⟨evHi', odLo', ⟨⟩⟩ m' ⟨hm', hevHi'Bd, hodLo'Bd⟩; subst m'
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hi1N : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi1N]; omega
                · tactic =>
                    have hi1N : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨by rw [hi1N]; omega, by rw [hi1N]; omega, ?_, ?_, ?_, ?_⟩ <;>
                      (rw [hi1N, show i.toNat + 1 - 1 = i.toNat by omega]; assumption)
      · -- Exit loop (`i = 15`): `s14_hi`, scale by `2^{-k1}`, clamp `hi ≤ 1`
        fcall hSubHi; rename_i s14Hi hs14Hi; fsteps_nogrp
        fcall hMulHi; rename_i hiRaw hhiRaw; fsteps_nogrp
        ftactic =>
          have hi15Eq : i.toNat = 15 := by
            have hnot : ¬i.toNat ≤ (14 : BitVec 64).toNat := by assumption
            have h14 : (14 : BitVec 64).toNat = 14 := rfl
            omega
          fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
          · rintro ⟨⟩ m' hm'; subst m'
            sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
          intro JsHF hJsHF
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hhiRawF : f64IsFinite hiRaw = true :=
                  (f64IsFinite_iff_expMask hiRaw).mpr (by assumption)
                obtain ⟨hs14F, _, hmul⟩ := hhiRaw hhiRawF
                obtain ⟨hevF, hodF, hsub⟩ := hs14Hi hs14F
                have h1 := hevHiI hevF; have h2 := hodLoI hodF
                rw [hi15Eq, show 15 - 1 = 14 by decide] at h1 h2
                have hs14Ge : altExpPolyQ 14 (f64ValRat rLo) ≤ f64ValRat s14Hi := by
                  rw [altExpPolyQ_eq_even_sub_odd]; grind
                have hpow := f64ValRat_pow2_neg_k hk1Bd
                have hpowVal : f64ValRat (((1023 : BitVec 64) - k1) <<< (52 : Nat)) =
                    pow2Z (-(k1.toNat : Int)) := hpow.2
                rw [hpowVal] at hmul
                have hhiRawGe : altExpPolyQ 14 (f64ValRat rLo) * pow2Z (-(k1.toNat : Int)) ≤
                    f64ValRat hiRaw :=
                  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hs14Ge (Rat.le_of_lt (pow2Z_pos _)))
                    hmul
                refine wp_join_let _ _ (fun (hiFin, ()) m' =>
                  m' = mem ∧ f64IsFinite hiFin = true ∧ f64ValRat hiFin ≤ 1 ∧
                  altExpPolyQ 14 (f64ValRat rLo) * pow2Z (-(k1.toNat : Int)) ≤ f64ValRat hiFin)
                  ?_ ?_
                · intro JsC hJsC
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hle1 : altExpPolyQ 14 (f64ValRat rLo) ≤ 1 := by
                          simpa [show 2 * 7 = 14 by decide] using
                            altExpPolyQ_even_le_one hrLo0 (by grind) 7
                        have hprod1 : altExpPolyQ 14 (f64ValRat rLo) * pow2Z (-(k1.toNat : Int)) ≤
                            1 := by
                          have hp1 := pow2Z_neg_nat_le_one k1.toNat
                          have hpPos := Rat.le_of_lt (pow2Z_pos (-(k1.toNat : Int)))
                          have hm1 := Rat.mul_le_mul_of_nonneg_right hle1 hpPos
                          grind
                        exact hJsC _ mem ⟨rfl, f64IsFinite_one_c,
                          by change f64ValRat 0x3FF0000000000000#64 ≤ 1; rw [f64ValRat_one]
                             exact Rat.le_refl,
                          by change _ ≤ f64ValRat 0x3FF0000000000000#64; rwa [f64ValRat_one]⟩
                    · tactic =>
                        have hle : f64ValRat hiRaw ≤ 1 := by
                          have h := fcmpLeaf_gt_false_le hhiRawF f64IsFinite_one_c (by assumption)
                          rwa [f64ValRat_one] at h
                        exact hJsC _ mem ⟨rfl, hhiRawF, hle, hhiRawGe⟩
                rintro ⟨hiFin, ⟨⟩⟩ m' ⟨hm', hhiFinF, hhi1, hhiGe⟩; subst m'
                exact iv_exp_lo_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hm
                  hxLo0 hxLe hhiFinF hhi1
                  (Or.inr ⟨k1.toNat, f64ValRat rLo, hrLo0, hrLo7, hrLoLe, hhiGe⟩) hFail hOk
            · tactic => exact hJsHF () mem rfl
            · tactic => exact hJsHF () mem rfl

/-! ## 6. Phase 1: `k1` Binary Search & `r_lo` Range Check (`expHiPart`) -/

private theorem iv_exp_hi_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {xLo xHi loPtr hiPtr lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxLoF : f64IsFinite xLo = true) (hxLo0 : 0 ≤ f64ValRat xLo)
    (hxLe : f64ValRat xLo ≤ f64ValRat xHi)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi') →
      Q (true, ()) m') :
    wp Γ Q X (expHiPart xLo xHi loPtr hiPtr ruqLn2LoBits ruqLn2HiBits) mem := by
  unfold expHiPart
  refine wp_loop_inv_same (ts := [i64, i64])
    (fun (k1, step, ()) => k1.toNat ≤ 1022 ∧ step.toNat ≤ 512)
    (fun (_, step, ()) => step.toNat)
    (fun J hJ => ?_) (fun J (k1, step, ()) hinv ih => ?_)
  · sym => fsteps; tactic => decide
  · rcases hinv with ⟨hk1Bd, hstepBd⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hstepPos : 0 < step.toNat := by
            have h : (0 : BitVec 64).toNat < step.toNat := by assumption
            simpa using h
          refine wp_join_let _ _ (fun (k1', ()) m' => m' = mem ∧ k1'.toNat ≤ 1022) ?_ ?_
          · intro JsK hJsK
            sym =>
              fsteps_nogrp
              · fcall hMulHi; rename_i cm hcm; fsteps_nogrp
                · tactic =>
                    have hcLe : (k1 + step).toNat ≤ 1022 := by
                      have h : k1.toNat + step.toNat ≤ 1022 := by assumption
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact h
                    exact hJsK _ mem ⟨rfl, hcLe⟩
                · tactic => exact hJsK _ mem ⟨rfl, hk1Bd⟩
              · tactic => exact hJsK _ mem ⟨rfl, hk1Bd⟩
          rintro ⟨k1', ⟨⟩⟩ m' ⟨hm', hk1'Bd⟩; subst m'
          sym =>
            fsteps_nogrp
            · tactic => exact bv64_lshr1_lt hstepPos
            · tactic => exact ⟨hk1'Bd, Nat.le_trans (Nat.le_of_lt (bv64_lshr1_lt hstepPos)) hstepBd⟩
      · fcall hMulHi; rename_i k1Ln hk1Ln; fsteps_nogrp
        ftactic =>
          fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
          · rintro ⟨⟩ m' hm'; subst m'
            sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
          intro JsK1 hJsK1
          sym =>
            fsteps_nogrp
            · fcall hSubLo; rename_i rLo0 hrLo0; fsteps_nogrp
              ftactic =>
                have hk1LnF : f64IsFinite k1Ln = true :=
                  (f64IsFinite_iff_expMask k1Ln).mpr (by assumption)
                have hk1LnLe : f64ValRat k1Ln ≤ f64ValRat xLo :=
                  (fcmpLeaf_eq_rat_le hk1LnF hxLoF).mp (by assumption)
                obtain ⟨_, _, hk1Mul⟩ := hk1Ln hk1LnF
                have hk1Ex := uitofp64_exact_lt_2_53 k1.toNat (by omega)
                have hk1Val : f64ValRat (packFloat .d
                    (Float.Model.UnpackedFloat.ofInt .binary64 (k1.toNat : Int))) =
                    (k1.toNat : Rat) := hk1Ex.2
                rw [hk1Val] at hk1Mul
                refine wp_join_let _ _ (fun (rLo, ()) m' =>
                  m' = mem ∧ (f64IsFinite rLo = true →
                    0 ≤ f64ValRat rLo ∧
                    f64ValRat rLo ≤ f64ValRat xLo - (k1.toNat : Rat) * f64ValRat ruqLn2HiBits))
                  ?_ ?_
                · intro JsRL hJsRL
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hJsRL _ mem ⟨rfl, fun _ =>
                        ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                         by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; grind⟩⟩
                    · tactic => exact hJsRL _ mem ⟨rfl, fun hf => by
                        have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                        rw [f64ValRat_zero] at hge
                        obtain ⟨_, _, hsub⟩ := hrLo0 hf
                        exact ⟨hge, by grind⟩⟩
                rintro ⟨rLo, ⟨⟩⟩ m' ⟨hm', hrLoBd⟩; subst m'
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
                    · rintro ⟨⟩ m' hm'; subst m'
                      sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
                    intro JsRF hJsRF
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hrLoF : f64IsFinite rLo = true :=
                            (f64IsFinite_iff_expMask rLo).mpr (by assumption)
                          obtain ⟨hrLo0, hrLoLe⟩ := hrLoBd hrLoF
                          have hrLo7 : f64ValRat rLo ≤ 7 / 10 :=
                            Rat.le_trans ((fcmpLeaf_eq_rat_le hrLoF f64IsFinite_pt7_c).mp
                              (by assumption)) f64ValRat_pt7_le
                          exact iv_exp_s14_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo
                            hDivHi hm hxLo0 hxLe hk1Bd hrLo0 hrLo7 hrLoLe hFail hOk
                      · tactic => exact hJsRF () mem rfl
                      · tactic => exact hJsRF () mem rfl
            · tactic => exact hJsK1 () mem rfl
            · tactic => exact hJsK1 () mem rfl

/-! ## 7. Top-Level WP Theorem (`iv_exp_neg_f64_wp`, `<= std3`) -/

/-- `iv_exp_neg_f64` satisfies `ivExpNegF64Spec` (`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem iv_exp_neg_f64_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, ivExpNegF64Spec xs m Q X → Func.wp Γ iv_exp_neg_f64_body xs m Q X := by
  rintro ⟨xLo, xHi, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨lo0, hi0, R, hMem, hPost⟩
  have hMemR : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem := sep_cast hMem (by fperm)
  have hFail : ∀ lo' hi' m',
      (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m' := fun lo' hi' m' hm =>
    hPost false lo' hi' m' (sep_cast hm (by fperm)) (fun h => Bool.noConfusion h)
  unfold Func.wp iv_exp_neg_f64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
      · rintro ⟨⟩ m' hm'; subst m'
        sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
      intro Js0 hJs0
      sym =>
        fsteps_nogrp
        · tactic =>
            have hxLoF : f64IsFinite xLo = true :=
              (f64IsFinite_iff_expMask xLo).mpr (by assumption)
            have hxHiF : f64IsFinite xHi = true :=
              (f64IsFinite_iff_expMask xHi).mpr (by assumption)
            have hxLo0 : 0 ≤ f64ValRat xLo := by
              have h := fcmpLeaf_ge_rat hxLoF f64IsFinite_zero_c (by assumption)
              rwa [f64ValRat_zero] at h
            have hxLe : f64ValRat xLo ≤ f64ValRat xHi :=
              (fcmpLeaf_eq_rat_le hxLoF hxHiF).mp (by assumption)
            have hx709 : 709 ≤ f64ValRat xLo := by
              have h := fcmpLeaf_ge_rat hxLoF f64IsFinite_709_c (by assumption)
              rwa [f64ValRat_709] at h
            have hminLe1 : f64ValRat ruqMinNormBits ≤ 1 := by
              rw [f64ValRat_ruqMinNorm]; exact pow2Z_neg_nat_le_one 1022
            exact hPost true _ _ _ (sep_cast (by assumption) (by fperm)) fun _ =>
              ⟨hxLoF, hxHiF, f64IsFinite_zero_c, f64IsFinite_minNorm_c,
               ⟨hxLo0, hxLe,
                by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                hminLe1, Or.inl ⟨hx709, Rat.le_refl⟩, Or.inl f64ValRat_zero⟩⟩
        · ftactic =>
            have hxLoF : f64IsFinite xLo = true :=
              (f64IsFinite_iff_expMask xLo).mpr (by assumption)
            have hxHiF : f64IsFinite xHi = true :=
              (f64IsFinite_iff_expMask xHi).mpr (by assumption)
            have hxLo0 : 0 ≤ f64ValRat xLo := by
              have h := fcmpLeaf_ge_rat hxLoF f64IsFinite_zero_c (by assumption)
              rwa [f64ValRat_zero] at h
            have hxLe : f64ValRat xLo ≤ f64ValRat xHi :=
              (fcmpLeaf_eq_rat_le hxLoF hxHiF).mp (by assumption)
            have hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
                f64IsFinite lo' = true → f64IsFinite hi' = true →
                ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi') →
                Q (true, ()) m' := fun lo' hi' m' hm hloF hhiF hbr =>
              hPost true lo' hi' m' (sep_cast hm (by fperm)) fun _ =>
                ⟨hxLoF, hxHiF, hloF, hhiF, hbr⟩
            exact iv_exp_hi_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hMemR
              hxLoF hxLo0 hxLe hFail hOk
        · tactic => exact hJs0 () mem rfl
        · tactic => exact hJs0 () mem rfl
        · tactic => exact hJs0 () mem rfl
        · tactic => exact hJs0 () mem rfl

#assert_std3 iv_exp_neg_f64_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvExpNeg
