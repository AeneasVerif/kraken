/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockConvergence
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2FpKit`: IEEE-754 Completeness & Outward-Rounding Kit (`<= std3`)

Provides the Tier-2 IEEE-754 foundation shared by `Tier2PreNormRate`, `Tier2ElitistRate`,
`Tier2SglRate`, and `Tier2BlockRate`:
1. Exact `ivNextUp` / `ivNextDn` finiteness & ULP distance bounds (`f64ValRat_ivNextUp_le`,
   `f64ValRat_ivNextDn_ge`) and pure-`Rat` two-sided `f64Sqrt` rounding bounds
   (`f64Sqrt_le_of_le_ratSq`, `le_f64Sqrt_of_ratSq_le`, `f64SqrtHi_ratSq_le`).
2. Extended `Option Rat` `iv_clamp` & `vsolvScalarProxStep` rounding lemmas covering finite,
   half-infinite, and unconstrained boxes (`ivClampOpt_eq_optClamp`,
   `scalar_prox_step_opt_ieee754_err`).
3. Completeness-strengthened WP specs, spec-weakening lemmas, and WP proofs for the 5
   outward-rounded `iv64.h` primitives (`f64_{add,mul,div,sqrt}_hi`, `f64_sub_lo`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure IEEE-754 `ivNextUp` / `ivNextDn` / `f64Sqrt` / `optClamp` Bounds -/

private theorem rat_abs_of_nonneg' {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rw [rat_abs_eq]; simp [h]

private theorem f64ValRat_zero0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem pow2Z_neg_nat (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) := by
  have hlt : ¬((0 : Int) ≤ -(k : Int)) := by omega
  unfold pow2Z
  simp only [hlt, ↓reduceIte, Int.neg_neg, Int.toNat_natCast, pow2Nat_eq_natCast]

private theorem f64ValRat_abs_eq_mag (b : BitVec 64) :
    (f64ValRat b).abs = f64MagRat b := by
  unfold f64ValRat
  have hnn := f64MagRat_nonneg b
  cases f64Sign b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact rat_abs_of_nonneg' hnn
  · simp only [↓reduceIte]; rw [rat_abs_neg]; exact rat_abs_of_nonneg' hnn

private theorem pow2Z_lt_of_lt' {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have hle : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (by omega)
  rw [pow2Z_add_one] at hle
  have hp := pow2Z_pos a; grind

public theorem f64UlpRat_le_two_u64_mag (b : BitVec 64) :
    f64UlpRat b ≤ 2 * u64 * f64MagRat b + 2 * eta64 := by
  unfold f64UlpRat f64MagRat
  by_cases he0 : (f64Exp b == 0) = true
  · simp only [he0, ↓reduceIte]
    have h1 : pow2Z (-1074) = 2 * eta64 := two_mul_eta64.symm
    have h2 : 0 ≤ 2 * u64 * ((f64Mant b : Rat) * pow2Z (-1074)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos (-1074))))
    grind
  · simp only [he0, Bool.false_eq_true, ↓reduceIte]
    have h52 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    have h2u52 : 2 * u64 * ((2 ^ 52 : Nat) : Rat) = 1 := by
      unfold u64
      have hpow : ((2 ^ 52 : Nat) : Rat) = pow2Z 52 := by
        rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
      rw [hpow, show 2 * pow2Z (-53) * pow2Z 52 = pow2Z (-53 + 1) * pow2Z 52 by
        rw [pow2Z_add_one], ← pow2Z_add]; rfl
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left h52 (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
        (Rat.le_of_lt u64_pos))) (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
    have h1 : 2 * u64 * ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075) =
        pow2Z ((f64Exp b : Int) - 1075) := by rw [h2u52]; grind
    have h2 : 0 ≤ 2 * eta64 := by have := eta64_pos; grind
    grind

public theorem f64Exp_lt_of_mag_lt_pow2Z {b : BitVec 64} {e : Int}
    (he : -1022 ≤ e) (hmag : f64MagRat b < pow2Z e) :
    (f64Exp b : Int) < e + 1024 := by
  by_cases hge : e + 1024 ≤ (f64Exp b : Int)
  · exfalso
    have hne : (f64Exp b == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    unfold f64MagRat at hmag; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmag
    have h52 : pow2Z 52 ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
      rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
      exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    have hp : pow2Z (e - 52) ≤ pow2Z ((f64Exp b : Int) - 1075) := pow2Z_le_of_le (by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_right h52 (Rat.le_of_lt (pow2Z_pos (e - 52)))
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hp (Rat.natCast_nonneg (a := 2 ^ 52 + f64Mant b))
    rw [← pow2Z_add, show (52 : Int) + (e - 52) = e by omega] at hmul
    grind
  · omega

public theorem f64IsFinite_nextUp_of_lt_pow2Z {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextUp b) = true := by
  rw [f64ValRat_abs_eq_mag] at hmag
  have hexp : f64Exp b < 1974 := by
    have := f64Exp_lt_of_mag_lt_pow2Z (e := 950) (by omega) hmag; omega
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    have hnan := isFloatNaN_of_f64IsFinite_true hb
    intro h; rw [(f64IsNaN_iff b).mpr h] at hnan; cases hnan
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp [f64IsFinite] at hb
  unfold f64NextUp; dsimp only; simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
  · simp [hz, f64IsFinite]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hdecomp := f64_toNat_decomp b
    have hmlt := f64Mant_lt b
    have hlt64 := b.isLt
    have h2047 : 2047 * 2 ^ 52 < 2 ^ 63 := by
      have : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
      omega
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      simp only [hs, ↓reduceIte] at hdecomp
      have habsPos : 0 < f64Exp b * 2 ^ 52 + f64Mant b := by
        cases h0 : f64Exp b * 2 ^ 52 + f64Mant b with
        | succ _ => exact Nat.succ_pos _
        | zero =>
          exfalso
          have hzero : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [f64AbsBits_toNat]; change (b.toNat % 2 ^ 63) = 0; omega
          exact absurd (beq_iff_eq.mpr hzero) hz
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hde' := f64_toNat_decomp (b - 1#64)
      have hs' : f64Sign (b - 1#64) = true := by rw [f64Sign_iff_ge, hpred]; omega
      simp only [hs', ↓reduceIte, hpred] at hde'
      rw [f64IsFinite_iff_exp_lt]; have := f64Mant_lt (b - 1#64); omega
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecomp
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      have hde' := f64_toNat_decomp (b + 1#64)
      have hs' : f64Sign (b + 1#64) = false := Bool.eq_false_iff.mpr fun h => by
        rw [f64Sign_iff_ge, hsucc] at h; omega
      simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsucc] at hde'
      rw [f64IsFinite_iff_exp_lt]; have := f64Mant_lt (b + 1#64); omega

public theorem f64IsFinite_nextDn_of_lt_pow2Z {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextDn b) = true := by
  unfold f64NextDn; rw [f64IsFinite_fneg]
  refine f64IsFinite_nextUp_of_lt_pow2Z (by rwa [f64IsFinite_fneg]) ?_
  rwa [f64ValRat_neg, rat_abs_neg]

public theorem f64ValRat_nextUp_le {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextUp b) = true ∧
    f64ValRat (f64NextUp b) ≤ f64ValRat b + 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hfin' := f64IsFinite_nextUp_of_lt_pow2Z hb hmag
  refine ⟨hfin', ?_⟩
  by_cases hs : f64Sign b = false
  · rw [f64ValRat_nextUp_nonneg hs hb hfin', f64ValRat_abs_eq_mag]
    have := f64UlpRat_le_two_u64_mag b; grind
  · have hst : f64Sign b = true := by
      cases h : f64Sign b <;> simp_all
    let nb := b ^^^ 0x8000000000000000#64
    have hnbS : f64Sign nb = false := by
      unfold nb f64Sign at hst ⊢; simp [hst]
    have hnbF : f64IsFinite nb = true := by unfold nb; rwa [f64IsFinite_fneg]
    have hnbV : f64ValRat nb = -f64ValRat b := f64ValRat_neg b
    have hnextEq : f64NextUp b = (f64NextDn nb) ^^^ 0x8000000000000000#64 := by
      unfold f64NextDn nb
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hnextEq, f64ValRat_neg]
    by_cases hnb0 : nb = 0#64
    · have hb0 : b = 0x8000000000000000#64 := by
        have := congrArg (· ^^^ 0x8000000000000000#64) hnb0
        dsimp only [nb] at this
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
        exact this
      have hdn0 : f64ValRat (f64NextDn 0#64) = -pow2Z (-1074) := by
        have heq : f64NextDn 0#64 = 0x8000000000000001#64 := by decide
        rw [heq]; unfold f64ValRat f64MagRat f64Sign f64Exp f64Mant; simp
      rw [hnb0, hb0, hdn0, f64ValRat_negZero]
      have h1 : pow2Z (-1074) = 2 * eta64 := two_mul_eta64.symm
      have h2 : (0 : Rat).abs = 0 := by decide
      rw [h1, h2]; grind
    · rw [f64ValRat_nextDn_pos hnbS hnbF hnb0]
      have hulp := f64UlpRat_le_two_u64_mag nb
      have hmagEq : f64MagRat nb = (f64ValRat b).abs := by
        rw [← f64ValRat_abs_eq_mag nb, hnbV, rat_abs_neg]
      have hulpNN : 0 ≤ f64UlpRat nb := by
        unfold f64UlpRat; dsimp only; split <;> exact Rat.le_of_lt (pow2Z_pos _)
      rw [hmagEq] at hulp
      split <;> grind

public theorem f64ValRat_nextDn_ge {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextDn b) = true ∧
    f64ValRat b - (2 * u64 * (f64ValRat b).abs + 2 * eta64) ≤ f64ValRat (f64NextDn b) := by
  have hnbF : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hnbM : (f64ValRat (b ^^^ 0x8000000000000000#64)).abs < pow2Z 950 := by
    rwa [f64ValRat_neg, rat_abs_neg]
  have ⟨hf, hle⟩ := f64ValRat_nextUp_le hnbF hnbM
  unfold f64NextDn; rw [f64IsFinite_fneg, f64ValRat_neg]
  rw [f64ValRat_neg, rat_abs_neg] at hle
  exact ⟨hf, by grind⟩

public theorem f64ValRat_ivNextUp_le {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (ivNextUp b) = true ∧
    f64ValRat (ivNextUp b) ≤ f64ValRat b + 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hnn := isFloatNaN_of_f64IsFinite_true hb
  rw [f64IsFinite_ivNextUp b hnn, ivNextUp_valRat_eq_f64NextUp b hnn]
  exact f64ValRat_nextUp_le hb hmag

public theorem f64ValRat_ivNextDn_ge {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (ivNextDn b) = true ∧
    f64ValRat b - (2 * u64 * (f64ValRat b).abs + 2 * eta64) ≤ f64ValRat (ivNextDn b) := by
  have hnn := isFloatNaN_of_f64IsFinite_true hb
  rw [f64IsFinite_ivNextDn b hnn, ivNextDn_valRat_eq_f64NextDn b hnn]
  exact f64ValRat_nextDn_ge hb hmag

private theorem f64NextDn_pos_finite_nonneg {y : BitVec 64}
    (hyF : f64IsFinite y = true) (hyPos : 0 < f64ValRat y) :
    f64IsFinite (f64NextDn y) = true ∧ 0 ≤ f64ValRat (f64NextDn y) := by
  have hnn := isFloatNaN_of_f64IsFinite_true hyF
  have hsFalse : f64Sign y = false := by
    cases hs : f64Sign y
    · rfl
    · unfold f64ValRat at hyPos; simp [hs] at hyPos
      have := f64MagRat_nonneg y; grind
  have hyNe0 : y ≠ 0#64 := fun h => by rw [h, f64ValRat_zero] at hyPos; grind
  have hnotNan : ¬(0x7FF0000000000000#64 < (y &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    intro h; rw [(f64IsNaN_iff _).mpr h] at hnn; cases hnn
  have hnotNinf : (y == 0xFFF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hyF; simp [f64IsFinite] at hyF
  have hde := f64_toNat_decomp y
  simp only [hsFalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hde
  have hexp := (f64IsFinite_iff_exp_lt _).mp hyF
  have hmlt := f64Mant_lt y
  have h2047 : 2047 * 2 ^ 52 < 2 ^ 63 := by decide
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  have hposN : 0 < y.toNat := by
    cases h : y.toNat with
    | succ _ => exact Nat.succ_pos _
    | zero => exact absurd (BitVec.eq_of_toNat_eq (h.trans h0n.symm)) hyNe0
  have hnotZ : ((y &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have h1 : (y &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [heq]; rfl
    rw [f64AbsBits_toNat] at h1
    exact hyNe0 (BitVec.eq_of_toNat_eq (by omega))
  have hs0 : ((y &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
    by_cases hne : (y &&& 0x8000000000000000#64) ≠ 0#64
    · have := (f64Sign_iff_mask y).mpr hne; rw [this] at hsFalse; cases hsFalse
    · exact Classical.not_not.mp hne)
  have hdnEq : f64NextDn y = y - 1#64 := by
    have h1 := ivNextDn_eq_f64NextDn y hnn
    rw [← h1]; unfold ivNextDn; dsimp only
    simp only [hnotNan, hnotNinf, hnotZ, hs0, Bool.false_eq_true, ↓reduceIte]
  have hsub : (y - 1#64).toNat = y.toNat - 1 := by
    have := y.isLt; rw [BitVec.toNat_sub]; simp; omega
  have hde' := f64_toNat_decomp (y - 1#64)
  have hs' : f64Sign (y - 1#64) = false := Bool.eq_false_iff.mpr fun h => by
    rw [f64Sign_iff_ge, hsub] at h; omega
  simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsub] at hde'
  rw [hdnEq]
  refine ⟨(f64IsFinite_iff_exp_lt _).mpr (by have := f64Mant_lt (y - 1#64); omega), ?_⟩
  unfold f64ValRat; simp [hs', f64MagRat_nonneg]

/-- Pure-`Rat` upper bound on `f64Sqrt x` when `f64ValRat x ≤ ratSq s` (`s ≥ 0`). -/
public theorem f64Sqrt_le_of_le_ratSq {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 900) (hsNN : 0 ≤ s) (hle : f64ValRat x ≤ ratSq s) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * s + 4 * eta64 := by
  have ⟨_, hrFin⟩ := fsqrt_finite_of_nonneg hxF hxNN
  have ⟨hrNN, hdnSq, _⟩ := sqrt_bracket_rat hxF hxNN hrFin
  refine ⟨hrFin, hrNN, ?_⟩
  by_cases hr0 : f64ValRat (f64Sqrt x) = 0
  · rw [hr0]
    have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64) hsNN
    have h2 := eta64_pos; grind
  · have hrPos : 0 < f64ValRat (f64Sqrt x) := by grind
    have ⟨hdnFin0, hdnNN0⟩ := f64NextDn_pos_finite_nonneg hrFin hrPos
    have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
      rw [rat_abs_of_nonneg' hrNN]
      by_cases hge : pow2Z 950 ≤ f64ValRat (f64Sqrt x)
      · exfalso
        have hsFalse : f64Sign (f64Sqrt x) = false := by
          cases hs : f64Sign (f64Sqrt x)
          · rfl
          · unfold f64ValRat at hrPos; simp [hs] at hrPos
            have := f64MagRat_nonneg (f64Sqrt x); grind
        have hrNe0 : f64Sqrt x ≠ 0#64 := fun h => by rw [h, f64ValRat_zero] at hrPos; grind
        have hdnEq := f64ValRat_nextDn_pos hsFalse hrFin hrNe0
        have hulp := f64UlpRat_le_two_u64_mag (f64Sqrt x)
        have hmagEq : f64MagRat (f64Sqrt x) = f64ValRat (f64Sqrt x) := by
          unfold f64ValRat; simp [hsFalse]
        have hu14 : 2 * u64 ≤ 1 / 4 := by
          unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -3 by omega)
          have h2 : pow2Z (-3) = 1 / 8 := pow2Z_neg_nat 3 (by omega)
          rw [h2] at h1; grind
        have heta1 : 2 * eta64 ≤ 1 := by
          unfold eta64; have h1 := pow2Z_le_of_le (show (-1075 : Int) ≤ -1 by omega)
          rw [pow2Z_neg_one] at h1; grind
        have hdnGe : pow2Z 949 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
          have h950 : pow2Z 950 = 2 * pow2Z 949 := by rw [← pow2Z_add_one]; rfl
          have h1 : 2 * u64 * f64ValRat (f64Sqrt x) ≤ (1 / 4) * f64ValRat (f64Sqrt x) :=
            Rat.mul_le_mul_of_nonneg_right hu14 hrNN
          have h949ge : (2 : Rat) ≤ pow2Z 949 := by
            have h21 : (2 : Rat) = pow2Z 1 := by
              rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; grind
            rw [h21]; exact pow2Z_le_of_le (by omega)
          have hulpNN : 0 ≤ f64UlpRat (f64Sqrt x) := by
            unfold f64UlpRat; dsimp only; split <;> exact Rat.le_of_lt (pow2Z_pos _)
          rw [hmagEq] at hulp; rw [hdnEq]; split <;> grind
        have hsqGe : pow2Z 1898 ≤ ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
          have h1 := rat_sq_le_sq_of_abs_le (a := pow2Z 949)
            (b := f64ValRat (f64NextDn (f64Sqrt x)))
            (by rw [rat_abs_of_nonneg' (Rat.le_of_lt (pow2Z_pos 949)),
                  rat_abs_of_nonneg' hdnNN0]; exact hdnGe)
          have h2 : ratSq (pow2Z 949) = pow2Z 1898 := by
            unfold ratSq; rw [← pow2Z_add]; rfl
          rwa [h2] at h1
        have hsqLe := hdnSq hdnFin0 hdnNN0
        have h900lt := pow2Z_lt_of_lt' (show (900 : Int) < 1898 by omega)
        grind
      · grind
    have ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nonneg' hrNN] at hdnGe
    have hdnLeS : f64ValRat (f64NextDn (f64Sqrt x)) ≤ s :=
      rat_le_of_sq_le hdnNN0 hsNN (Rat.le_trans (hdnSq hdnFin hdnNN0) hle)
    have h1m2u : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ s + 2 * eta64 := by grind
    have huHalf : 2 * u64 ≤ 1 / 2 := by
      unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -2 by omega)
      have h2 : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat 2 (by omega)
      rw [h2] at h1; grind
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      have hden : 0 < 1 - 2 * u64 := by grind
      rw [rat_div_le_iff hden]
      have h1 : 0 ≤ 2 * u64 * (1 - 4 * u64) :=
        Rat.mul_nonneg (by have := u64_pos; grind) (by grind)
      grind
    have hden : 0 < 1 - 2 * u64 := by grind
    have hmul1 := Rat.mul_le_mul_of_nonneg_left h1m2u
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hden)
    have hL : 1 / (1 - 2 * u64) * ((1 - 2 * u64) * f64ValRat (f64Sqrt x)) =
        f64ValRat (f64Sqrt x) := by
      have : 1 - 2 * u64 ≠ 0 := by grind
      grind
    rw [hL] at hmul1
    have hmul2 := Rat.mul_le_mul_of_nonneg_right hinv
      (by have := eta64_pos; grind : 0 ≤ s + 2 * eta64)
    have h4e : (1 + 4 * u64) * (2 * eta64) ≤ 4 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 2 by grind)
        (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
      grind
    grind

/-- Pure-`Rat` lower bound on `f64Sqrt x` when `ratSq s ≤ f64ValRat x` (`s ≥ 0`). -/
public theorem le_f64Sqrt_of_ratSq_le {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 900) (hsNN : 0 ≤ s) (hle : ratSq s ≤ f64ValRat x) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    s ≤ (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
  have ⟨hrFin, hrNN, hrBd⟩ := f64Sqrt_le_of_le_ratSq hxF hxNN hxLe (s := pow2Z 450)
    (Rat.le_of_lt (pow2Z_pos 450))
    (by have hsq : ratSq (pow2Z 450) = pow2Z 900 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
    rw [rat_abs_of_nonneg' hrNN]
    have h1 : (1 + 4 * u64) * pow2Z 450 ≤ 2 * pow2Z 450 := by
      have hu : 4 * u64 ≤ 1 := by
        unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -2 by omega)
        have h2 : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat 2 (by omega)
        rw [h2] at h1; grind
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 4 * eta64 ≤ pow2Z 450 := by
      unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 448 by omega)
      have : 4 * pow2Z 448 = pow2Z 450 := by
        rw [show (450 : Int) = 448 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
      grind
    have hlt := pow2Z_lt_of_lt' (show (452 : Int) < 950 by omega)
    have h452 : 4 * pow2Z 450 = pow2Z 452 := by
      rw [show (452 : Int) = 450 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_pos 450; grind
  have ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrLt950
  have ⟨_, _, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    Rat.le_trans hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
  have hsLeUp : s ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    rat_le_of_sq_le hsNN hupNN (Rat.le_trans hle (hupSq hupFin))
  rw [rat_abs_of_nonneg' hrNN] at hupLe
  exact ⟨hrFin, hrNN, by grind⟩

/-- Pure-`Rat` quadratic upper bound on `ivNextUp (f64Sqrt x)`: `ratSq r ≤ 3 * x + 1` for
`0 ≤ x ≤ pow2Z 800`. -/
public theorem f64SqrtHi_ratSq_le {x : BitVec 64}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxLe : f64ValRat x ≤ pow2Z 800) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
    f64ValRat x ≤ ratSq (f64ValRat r) ∧
    ratSq (f64ValRat r) ≤ 3 * f64ValRat x + 1 := by
  intro r
  have hx900 : f64ValRat x ≤ pow2Z 900 :=
    Rat.le_trans hxLe (pow2Z_le_of_le (by omega))
  have ⟨hrFin, hrNN, hrBd⟩ := f64Sqrt_le_of_le_ratSq hxF hxNN hx900 (s := pow2Z 450)
    (Rat.le_of_lt (pow2Z_pos 450))
    (by have hsq : ratSq (pow2Z 450) = pow2Z 900 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
    rw [rat_abs_of_nonneg' hrNN]
    have hu : 4 * u64 ≤ 1 := by
      unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -2 by omega)
      have h2 : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat 2 (by omega)
      rw [h2] at h1; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 2 by grind)
      (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 4 * eta64 ≤ pow2Z 450 := by
      unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 448 by omega)
      have : 4 * pow2Z 448 = pow2Z 450 := by
        rw [show (450 : Int) = 448 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
      grind
    have hlt := pow2Z_lt_of_lt' (show (452 : Int) < 950 by omega)
    have h452 : 4 * pow2Z 450 = pow2Z 452 := by
      rw [show (452 : Int) = 450 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_pos 450; grind
  have hnn := isFloatNaN_of_f64IsFinite_true hrFin
  have ⟨hupFin, hupLe⟩ := f64ValRat_ivNextUp_le hrFin hrLt950
  have ⟨_, hdnSq, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupF2 : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
    rwa [← f64IsFinite_ivNextUp (f64Sqrt x) hnn]
  have hrNN2 : 0 ≤ f64ValRat r := by
    dsimp only [r]; rw [ivNextUp_valRat_eq_f64NextUp _ hnn]
    exact Rat.le_trans hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupF2))
  have hloSq : f64ValRat x ≤ ratSq (f64ValRat r) := by
    dsimp only [r]; rw [ivNextUp_valRat_eq_f64NextUp _ hnn]; exact hupSq hupF2
  refine ⟨hupFin, hrNN2, hloSq, ?_⟩
  rw [rat_abs_of_nonneg' hrNN] at hupLe
  by_cases hs0 : f64ValRat (f64Sqrt x) = 0
  · have hrSmall : f64ValRat r ≤ 2 * eta64 := by dsimp only [r]; rw [hs0] at hupLe; grind
    have hsq := rat_sq_le_sq_of_abs_le (a := f64ValRat r) (b := 1)
      (by rw [rat_abs_of_nonneg' hrNN2, rat_abs_of_nonneg' (by decide)]
          have h1 : 2 * eta64 ≤ 1 := by
            unfold eta64; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -1 by omega)
            rw [pow2Z_neg_one] at this; grind
          grind)
    have : ratSq (1 : Rat) = 1 := by unfold ratSq; grind
    grind
  · have hrPos : 0 < f64ValRat (f64Sqrt x) := by grind
    have ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nonneg' hrNN] at hdnGe
    have ⟨_, hdnNN⟩ := f64NextDn_pos_finite_nonneg hrFin hrPos
    have hdSq : ratSq (f64ValRat (f64NextDn (f64Sqrt x))) ≤ f64ValRat x := hdnSq hdnFin hdnNN
    have hu18 : 2 * u64 ≤ 1 / 8 := by
      unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -4 by omega)
      have h2 : pow2Z (-4) = 1 / 16 := pow2Z_neg_nat 4 (by omega)
      rw [h2] at h1; grind
    have hrLeD : f64ValRat r ≤ (11 / 10) * f64ValRat (f64NextDn (f64Sqrt x)) + 6 * eta64 := by
      have h1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤
          f64ValRat (f64NextDn (f64Sqrt x)) + 2 * eta64 := by grind
      have h2 : f64ValRat (f64Sqrt x) ≤
          (105 / 100) * (f64ValRat (f64NextDn (f64Sqrt x)) + 2 * eta64) := by
        have h3 : (100 / 105 : Rat) ≤ 1 - 2 * u64 := by
          unfold u64; have h1' := pow2Z_le_of_le (show (-53 : Int) ≤ -10 by omega)
          have h2' : pow2Z (-10) = 1 / 1024 := pow2Z_neg_nat 10 (by omega)
          rw [h2'] at h1'; grind
        have hm := Rat.mul_le_mul_of_nonneg_right h3 hrNN
        grind
      have h3 : f64ValRat r ≤ (101 / 100) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
        have h4 : 1 + 2 * u64 ≤ 101 / 100 := by
          unfold u64; have h1' := pow2Z_le_of_le (show (-53 : Int) ≤ -10 by omega)
          have h2' : pow2Z (-10) = 1 / 1024 := pow2Z_neg_nat 10 (by omega)
          rw [h2'] at h1'; grind
        have hm := Rat.mul_le_mul_of_nonneg_right h4 hrNN; dsimp only [r]; grind
      have h4 := Rat.mul_le_mul_of_nonneg_left h2 (by grind : (0 : Rat) ≤ 101 / 100)
      have := eta64_pos; grind
    have hsq1 := rat_sq_le_sq_of_abs_le (a := f64ValRat r)
      (b := (11 / 10) * f64ValRat (f64NextDn (f64Sqrt x)) + 6 * eta64)
      (by
        have hbn : 0 ≤ (11 / 10) * f64ValRat (f64NextDn (f64Sqrt x)) + 6 * eta64 := by
          have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 11 / 10) hdnNN
          have := eta64_pos; grind
        rw [rat_abs_of_nonneg' hrNN2, rat_abs_of_nonneg' hbn]; exact hrLeD)
    have hsq2 := rat_sq_add_le_two_mul ((11 / 10) * f64ValRat (f64NextDn (f64Sqrt x))) (6 * eta64)
    have h11 : 2 * ratSq ((11 / 10) * f64ValRat (f64NextDn (f64Sqrt x))) ≤ 3 * f64ValRat x := by
      have heq : 2 * ratSq ((11 / 10) * f64ValRat (f64NextDn (f64Sqrt x))) =
          (242 / 100) * ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by unfold ratSq; grind
      rw [heq]
      have hm1 := Rat.mul_le_mul_of_nonneg_left hdSq (by grind : (0 : Rat) ≤ 242 / 100)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : (242 / 100 : Rat) ≤ 3) hxNN
      grind
    have h6e : 2 * ratSq (6 * eta64) ≤ 1 := by
      have h1 : 6 * eta64 ≤ 1 / 2 := by
        unfold eta64; have h1' := pow2Z_le_of_le (show (-1075 : Int) ≤ -4 by omega)
        have h2' : pow2Z (-4) = 1 / 16 := pow2Z_neg_nat 4 (by omega)
        rw [h2'] at h1'; grind
      have h2 := rat_sq_le_sq_of_abs_le (a := 6 * eta64) (b := 1 / 2)
        (by rw [rat_abs_of_nonneg' (by have := eta64_pos; grind),
              rat_abs_of_nonneg' (by grind)]; exact h1)
      have h3 : ratSq (1 / 2 : Rat) = 1 / 4 := by unfold ratSq; grind
      rw [h3] at h2; grind
    grind

/-! ## 2. Extended `Option Rat` `iv_clamp` & `vsolvScalarProxStep` Lemmas -/

/-- Exact IEEE-754 `iv_clamp` matching `optClamp` on arbitrary `Option Rat` bounds (`some/none`). -/
public theorem ivClampOpt_eq_optClamp {x loW hiW : BitVec 64} {loOpt hiOpt : Option Rat}
    (hxF : f64IsFinite x = true)
    (hloD : decodeLoBound loW = some loOpt) (hhiD : decodeHiBound hiW = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true) :
    let w := if fcmpLeaf .lt .d x loW then loW
             else if fcmpLeaf .gt .d x hiW then hiW
             else x
    f64IsFinite w = true ∧ f64ValRat w = optClamp loOpt hiOpt (f64ValRat x) := by
  intro w
  have hltNinf : fcmpLeaf .lt .d x 0xFFF0000000000000#64 = false := by
    have hu : (unpackFloat .d x).isFinite = true := (f64IsFinite_iff_isFinite x).symm.trans hxF
    unfold fcmpLeaf; dsimp only [UnpackedFloat.lt]
    cases hx : unpackFloat .d x <;> rw [hx] at hu <;> (try cases hu) <;> rfl
  have hgtPinf : fcmpLeaf .gt .d x 0x7FF0000000000000#64 = false := by
    have hu : (unpackFloat .d x).isFinite = true := (f64IsFinite_iff_isFinite x).symm.trans hxF
    unfold fcmpLeaf; dsimp only [UnpackedFloat.lt]
    cases hx : unpackFloat .d x <;> rw [hx] at hu <;> (try cases hu) <;> rfl
  cases loOpt with
  | none =>
    have hloEq : loW = 0xFFF0000000000000#64 := by
      unfold decodeLoBound at hloD
      by_cases hf : f64IsFinite loW = true
      · simp only [hf, ↓reduceIte] at hloD; cases hloD
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
        split at hloD
        · exact beq_iff_eq.mp ‹_›
        · cases hloD
    dsimp only [w]; rw [hloEq, hltNinf]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hiOpt with
    | none =>
      have hhiEq : hiW = 0x7FF0000000000000#64 := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite hiW = true
        · simp only [hf, ↓reduceIte] at hhiD; cases hhiD
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
          split at hhiD
          · exact beq_iff_eq.mp ‹_›
          · cases hhiD
      rw [hhiEq, hgtPinf]; exact ⟨hxF, rfl⟩
    | some h =>
      have ⟨hhiF, hhiV⟩ : f64IsFinite hiW = true ∧ f64ValRat hiW = h := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite hiW = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD; split at hhiD <;> cases hhiD
      unfold optClamp; dsimp only
      by_cases hgt : fcmpLeaf .gt .d x hiW = true
      · have hgtR : h < f64ValRat x := hhiV ▸ (fcmpLeaf_eq_rat_gt hxF hhiF).mp hgt
        simp only [hgt, hgtR, ↓reduceIte]; exact ⟨hhiF, hhiV⟩
      · have hngtR : ¬(h < f64ValRat x) := fun hc =>
          hgt ((fcmpLeaf_eq_rat_gt hxF hhiF).mpr (hhiV.symm ▸ hc))
        simp only [hgt, hngtR, Bool.false_eq_true, ↓reduceIte]; exact ⟨hxF, trivial⟩
  | some l =>
    have ⟨hloF, hloV⟩ : f64IsFinite loW = true ∧ f64ValRat loW = l := by
      unfold decodeLoBound at hloD
      by_cases hf : f64IsFinite loW = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD; split at hloD <;> cases hloD
    cases hiOpt with
    | none =>
      have hhiEq : hiW = 0x7FF0000000000000#64 := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite hiW = true
        · simp only [hf, ↓reduceIte] at hhiD; cases hhiD
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
          split at hhiD
          · exact beq_iff_eq.mp ‹_›
          · cases hhiD
      dsimp only [w]; rw [hhiEq, hgtPinf]; unfold optClamp; dsimp only
      by_cases hlt : fcmpLeaf .lt .d x loW = true
      · have hltR : f64ValRat x < l := hloV ▸ (fcmpLeaf_eq_rat_lt hxF hloF).mp hlt
        simp only [hlt, hltR, ↓reduceIte]; exact ⟨hloF, hloV⟩
      · have hnltR : ¬(f64ValRat x < l) := fun hc =>
          hlt ((fcmpLeaf_eq_rat_lt hxF hloF).mpr (hloV.symm ▸ hc))
        simp only [hlt, hnltR, Bool.false_eq_true, ↓reduceIte]; exact ⟨hxF, trivial⟩
    | some h =>
      have ⟨hhiF, hhiV⟩ : f64IsFinite hiW = true ∧ f64ValRat hiW = h := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite hiW = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD; split at hhiD <;> cases hhiD
      have hlh : l ≤ h := of_decide_eq_true hbox
      have ⟨hf, hv⟩ := ivClamp_finite_eq_ratClamp hxF hloF hhiF
      rw [hloV, hhiV] at hv
      have heq : ratClamp l h (f64ValRat x) = optClamp (some l) (some h) (f64ValRat x) := by
        unfold ratClamp optClamp; dsimp only
        by_cases h1 : f64ValRat x < l
        · simp only [h1, ↓reduceIte]; split <;> grind
        · simp only [h1, ↓reduceIte]
      exact ⟨hf, hv.trans heq⟩

/-- Generalized 1-Lipschitzness of `ratSoftAsym` in ALL 3 arguments `(lp, ln, x)`. -/
public theorem ratSoftAsym_lipschitz3 {lp1 ln1 x1 lp2 ln2 x2 : Rat}
    (h1 : 0 ≤ lp1 + ln1) (_h2 : 0 ≤ lp2 + ln2) :
    (ratSoftAsym lp1 ln1 x1 - ratSoftAsym lp2 ln2 x2).abs ≤
      (x1 - x2).abs +
        (if (lp1 - lp2).abs ≤ (ln1 - ln2).abs then (ln1 - ln2).abs else (lp1 - lp2).abs) := by
  let δl := if (lp1 - lp2).abs ≤ (ln1 - ln2).abs then (ln1 - ln2).abs else (lp1 - lp2).abs
  have hlp : (lp1 - lp2).abs ≤ δl := by dsimp only [δl]; split <;> grind
  have hln : (ln1 - ln2).abs ≤ δl := by dsimp only [δl]; split <;> grind
  have htri := rat_abs_add_le (ratSoftAsym lp1 ln1 x1 - ratSoftAsym lp1 ln1 x2)
    (ratSoftAsym lp1 ln1 x2 - ratSoftAsym lp2 ln2 x2)
  have hcomb : ratSoftAsym lp1 ln1 x1 - ratSoftAsym lp1 ln1 x2 +
      (ratSoftAsym lp1 ln1 x2 - ratSoftAsym lp2 ln2 x2) =
      ratSoftAsym lp1 ln1 x1 - ratSoftAsym lp2 ln2 x2 := by grind
  rw [hcomb] at htri
  have hx := ratSoftAsym_lipschitz (lp := lp1) (ln := ln1) (x := x1) (y := x2) h1
  have hl : (ratSoftAsym lp1 ln1 x2 - ratSoftAsym lp2 ln2 x2).abs ≤ δl := by
    unfold ratSoftAsym
    rw [rat_abs_le_iff] at hlp hln
    by_cases ha1 : lp1 < x2 <;> by_cases hb1 : x2 < -ln1 <;>
      by_cases ha2 : lp2 < x2 <;> by_cases hb2 : x2 < -ln2 <;>
      simp only [ha1, hb1, ha2, hb2, ↓reduceIte, rat_abs_eq] <;>
      (try split) <;> grind
  dsimp only [δl] at hl ⊢; grind

/-- Extended-box IEEE-754 scalar proximal-step rounding bound allowing perturbations in
`cJ`, `aJ`, AND `(lp, ln)` simultaneously! -/
public theorem scalar_prox_step_opt_ieee754_err
    {cJ aJ lp ln numFl quotFl newB : BitVec 64} {loOpt hiOpt : Option Rat}
    {gEx dEx lpEx lnEx δc δa δl : Rat}
    (_hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true)
    (hlam1 : 0 ≤ f64ValRat lp + f64ValRat ln) (hlam2 : 0 ≤ lpEx + lnEx)
    (hbox : optBoundLe loOpt hiOpt = true)
    (haPos : 0 < f64ValRat aJ) (hdPos : 0 < dEx)
    (hδc : (f64ValRat cJ - gEx).abs ≤ δc)
    (hδa : (f64ValRat aJ - dEx).abs ≤ δa)
    (hδlp : (f64ValRat lp - lpEx).abs ≤ δl) (hδln : (f64ValRat ln - lnEx).abs ≤ δl)
    (hnumF : f64IsFinite numFl = true)
    (hnumErr : (f64ValRat numFl - ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs ≤
      u64 * (ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)).abs)
    (hquotF : f64IsFinite quotFl = true)
    (hquotEq : quotFl = f64Div numFl aJ)
    (hnewEq : f64ValRat newB = optClamp loOpt hiOpt (f64ValRat quotFl)) :
    let sC := ratSoftAsym (f64ValRat lp) (f64ValRat ln) (f64ValRat cJ)
    let sEx := ratSoftAsym lpEx lnEx gEx
    (loSat loOpt (f64ValRat newB) ∧ hiSat hiOpt (f64ValRat newB)) ∧
    (f64ValRat newB - optClamp loOpt hiOpt (sEx / dEx)).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ +
      u64 * sC.abs / f64ValRat aJ +
      (δc + δl) / f64ValRat aJ + sEx.abs * δa / (f64ValRat aJ * dEx) + eta64 := by
  intro sC sEx
  refine ⟨hnewEq ▸ optClamp_sat hbox _, ?_⟩
  rw [hnewEq]
  have hcl := optClamp_nonexpansive hbox (f64ValRat quotFl) (sEx / dEx)
  have hdivErr : MixedRnErr u64 eta64 (f64ValRat numFl / f64ValRat aJ) (f64ValRat quotFl) := by
    rw [hquotEq]; exact fdiv_mixedRnErr hnumF haF (by grind) (hquotEq ▸ hquotF)
  unfold MixedRnErr at hdivErr
  have haAbs : (f64ValRat aJ).abs = f64ValRat aJ := by rw [rat_abs_eq]; simp [Rat.le_of_lt haPos]
  have hnumAbs : (f64ValRat numFl).abs ≤ (1 + u64) * sC.abs := by
    have h1 := rat_abs_add_le (f64ValRat numFl - sC) sC
    rw [show f64ValRat numFl - sC + sC = f64ValRat numFl by grind] at h1; grind
  have hdiv1 : (f64ValRat numFl / f64ValRat aJ).abs ≤ (1 + u64) * sC.abs / f64ValRat aJ := by
    have h1 : (f64ValRat numFl / f64ValRat aJ).abs = (f64ValRat numFl).abs / f64ValRat aJ := by
      have hm := rat_abs_mul (f64ValRat numFl / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show f64ValRat numFl / f64ValRat aJ * f64ValRat aJ = f64ValRat numFl by
        grind] at hm
      have : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right hnumAbs haPos
  have hdiv2 : (f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ).abs ≤
      u64 * sC.abs / f64ValRat aJ := by
    have heq : f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ =
        (f64ValRat numFl - sC) / f64ValRat aJ := by grind
    rw [heq]
    have h1 : ((f64ValRat numFl - sC) / f64ValRat aJ).abs =
        (f64ValRat numFl - sC).abs / f64ValRat aJ := by
      have hm := rat_abs_mul ((f64ValRat numFl - sC) / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show (f64ValRat numFl - sC) / f64ValRat aJ * f64ValRat aJ =
        f64ValRat numFl - sC by grind] at hm
      have : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right hnumErr haPos
  have hlip := ratSoftAsym_lipschitz3 (x1 := f64ValRat cJ) (x2 := gEx) hlam1 hlam2
  have hsDiff : (sC - sEx).abs ≤ δc + δl := by
    dsimp only [sC, sEx]; split at hlip <;> grind
  have hdiv3 : (sC / f64ValRat aJ - sEx / f64ValRat aJ).abs ≤ (δc + δl) / f64ValRat aJ := by
    have heq : sC / f64ValRat aJ - sEx / f64ValRat aJ = (sC - sEx) / f64ValRat aJ := by grind
    rw [heq]
    have h1 : ((sC - sEx) / f64ValRat aJ).abs = (sC - sEx).abs / f64ValRat aJ := by
      have hm := rat_abs_mul ((sC - sEx) / f64ValRat aJ) (f64ValRat aJ)
      rw [haAbs, show (sC - sEx) / f64ValRat aJ * f64ValRat aJ = sC - sEx by grind] at hm
      have : f64ValRat aJ ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right hsDiff haPos
  have hdiv4 : (sEx / f64ValRat aJ - sEx / dEx).abs ≤ sEx.abs * δa / (f64ValRat aJ * dEx) := by
    have hposProd := rat_mul_pos haPos hdPos
    have heq : sEx / f64ValRat aJ - sEx / dEx =
        (sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx) := by
      have : f64ValRat aJ ≠ 0 := by grind
      have : dEx ≠ 0 := by grind
      grind
    rw [heq]
    have h1 : ((sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx)).abs =
        (sEx.abs * (f64ValRat aJ - dEx).abs) / (f64ValRat aJ * dEx) := by
      have hpa : (f64ValRat aJ * dEx).abs = f64ValRat aJ * dEx := by
        rw [rat_abs_eq]; simp [Rat.le_of_lt hposProd]
      have hm := rat_abs_mul ((sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx))
        (f64ValRat aJ * dEx)
      rw [hpa, show (sEx * (dEx - f64ValRat aJ)) / (f64ValRat aJ * dEx) * (f64ValRat aJ * dEx) =
        sEx * (dEx - f64ValRat aJ) by grind, rat_abs_mul,
        show (dEx - f64ValRat aJ).abs = (f64ValRat aJ - dEx).abs by
          rw [show dEx - f64ValRat aJ = -(f64ValRat aJ - dEx) by grind, rat_abs_neg]] at hm
      have : f64ValRat aJ * dEx ≠ 0 := by grind
      grind
    rw [h1]
    exact rat_div_le_div_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hδa (rat_abs_nonneg _)) hposProd
  have htri1 := rat_abs_add_le (f64ValRat quotFl - f64ValRat numFl / f64ValRat aJ)
    (f64ValRat numFl / f64ValRat aJ - sEx / dEx)
  have htri2 := rat_abs_add_le (f64ValRat numFl / f64ValRat aJ - sC / f64ValRat aJ)
    (sC / f64ValRat aJ - sEx / dEx)
  have htri3 := rat_abs_add_le (sC / f64ValRat aJ - sEx / f64ValRat aJ)
    (sEx / f64ValRat aJ - sEx / dEx)
  have hu := Rat.mul_le_mul_of_nonneg_left hdiv1 (Rat.le_of_lt u64_pos)
  have huEq : u64 * ((1 + u64) * sC.abs / f64ValRat aJ) =
      (1 + u64) * u64 * sC.abs / f64ValRat aJ := by grind
  rw [huEq] at hu; grind

/-! ## 3. Strengthened Outward-Rounded `iv64` Specs & WP Proofs (`5` Functions) -/

@[expose] public def f64AddHiTier2Spec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧
          f64ValRat a + f64ValRat b ≤ f64ValRat r) ∧
       (f64IsFinite a = true → f64IsFinite b = true →
          (f64ValRat a + f64ValRat b).abs ≤ pow2Z 800 →
          f64IsFinite r = true ∧
          f64ValRat r ≤ f64ValRat a + f64ValRat b +
            4 * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64)) →
      Q (r, ()) m

@[expose] public def f64SubLoTier2Spec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧
          f64ValRat r ≤ f64ValRat a - f64ValRat b) ∧
       (f64IsFinite a = true → f64IsFinite b = true →
          (f64ValRat a - f64ValRat b).abs ≤ pow2Z 800 →
          f64IsFinite r = true ∧
          f64ValRat a - f64ValRat b -
            (4 * u64 * (f64ValRat a - f64ValRat b).abs + 4 * eta64) ≤ f64ValRat r)) →
      Q (r, ()) m

@[expose] public def f64MulHiTier2Spec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧
          f64ValRat a * f64ValRat b ≤ f64ValRat r) ∧
       (f64IsFinite a = true → f64IsFinite b = true →
          (f64ValRat a * f64ValRat b).abs ≤ pow2Z 800 →
          f64IsFinite r = true ∧
          f64ValRat r ≤ f64ValRat a * f64ValRat b +
            4 * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64)) →
      Q (r, ()) m

@[expose] public def f64DivHiTier2Spec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0 ∧
          f64ValRat a / f64ValRat b ≤ f64ValRat r) ∧
       (f64IsFinite a = true → f64IsFinite b = true → f64ValRat b ≠ 0 →
          (f64ValRat a / f64ValRat b).abs ≤ pow2Z 800 →
          f64IsFinite r = true ∧
          f64ValRat r ≤ f64ValRat a / f64ValRat b +
            4 * u64 * (f64ValRat a / f64ValRat b).abs + 4 * eta64)) →
      Q (r, ()) m

@[expose] public def f64SqrtHiTier2Spec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ 0 ≤ f64ValRat r ∧
          f64ValRat x ≤ ratSq (f64ValRat r)) ∧
       (f64IsFinite x = true → 0 ≤ f64ValRat x → f64ValRat x ≤ pow2Z 800 →
          f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
          f64ValRat x ≤ ratSq (f64ValRat r) ∧ ratSq (f64ValRat r) ≤ 3 * f64ValRat x + 1)) →
      Q (r, ()) m

private theorem mixedRnErr_nextUp_le {y : Rat} {z : BitVec 64}
    (hzF : f64IsFinite z = true) (hmix : MixedRnErr u64 eta64 y (f64ValRat z))
    (hy : y.abs ≤ pow2Z 800) :
    f64IsFinite (ivNextUp z) = true ∧
    f64ValRat (ivNextUp z) ≤ y + 4 * u64 * y.abs + 4 * eta64 := by
  unfold MixedRnErr at hmix
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * y.abs + eta64 := by
    have h1 := rat_abs_add_le (f64ValRat z - y) y
    rw [show f64ValRat z - y + y = f64ValRat z by grind] at h1; grind
  have hzLt950 : (f64ValRat z).abs < pow2Z 950 := by
    have hu : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 1 + u64 ≤ 2 by grind) (rat_abs_nonneg y)
    have h2 : 2 * y.abs ≤ pow2Z 801 := by
      rw [show (801 : Int) = 800 + 1 by omega, pow2Z_add_one]; grind
    have h3 : eta64 ≤ pow2Z 801 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 802 < pow2Z 950 := pow2Z_lt_of_lt' (by omega)
    have h5 : 2 * pow2Z 801 = pow2Z 802 := by rw [← pow2Z_add_one]; rfl
    grind
  have ⟨hf, hle⟩ := f64ValRat_ivNextUp_le hzF hzLt950
  refine ⟨hf, ?_⟩
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have h2 : 2 * u64 * ((1 + u64) * y.abs + eta64) ≤ 3 * u64 * y.abs + eta64 := by
    have ha := Rat.mul_le_mul_of_nonneg_right (show 2 * (1 + u64) ≤ 3 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg y))
    have hb := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
    grind
  rw [rat_abs_le_iff] at hmix; grind

private theorem mixedRnErr_nextDn_ge {y : Rat} {z : BitVec 64}
    (hzF : f64IsFinite z = true) (hmix : MixedRnErr u64 eta64 y (f64ValRat z))
    (hy : y.abs ≤ pow2Z 800) :
    f64IsFinite (ivNextDn z) = true ∧
    y - (4 * u64 * y.abs + 4 * eta64) ≤ f64ValRat (ivNextDn z) := by
  unfold MixedRnErr at hmix
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * y.abs + eta64 := by
    have h1 := rat_abs_add_le (f64ValRat z - y) y
    rw [show f64ValRat z - y + y = f64ValRat z by grind] at h1; grind
  have hzLt950 : (f64ValRat z).abs < pow2Z 950 := by
    have hu : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 1 + u64 ≤ 2 by grind) (rat_abs_nonneg y)
    have h2 : 2 * y.abs ≤ pow2Z 801 := by
      rw [show (801 : Int) = 800 + 1 by omega, pow2Z_add_one]; grind
    have h3 : eta64 ≤ pow2Z 801 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 802 < pow2Z 950 := pow2Z_lt_of_lt' (by omega)
    have h5 : 2 * pow2Z 801 = pow2Z 802 := by rw [← pow2Z_add_one]; rfl
    grind
  have ⟨hf, hge⟩ := f64ValRat_ivNextDn_ge hzF hzLt950
  refine ⟨hf, ?_⟩
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have h2 : 2 * u64 * ((1 + u64) * y.abs + eta64) ≤ 3 * u64 * y.abs + eta64 := by
    have ha := Rat.mul_le_mul_of_nonneg_right (show 2 * (1 + u64) ≤ 3 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg y))
    have hb := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
    grind
  rw [rat_abs_le_iff] at hmix; grind

private theorem pow2Z800_lt_maxFinP : pow2Z 800 < f64ValRat ivMaxFinP :=
  lt_trans (pow2Z_lt_of_lt' (by omega : (800 : Int) < 900)) pow2Z_900_lt_maxFinP

public theorem f64_add_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiTier2Spec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_add_hi_body
  have h4nn : ∀ y : Rat, 0 ≤ 4 * u64 * y.abs + 4 * eta64 := fun y => by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      (rat_abs_nonneg y)
    have := eta64_pos; grind
  sym =>
    fsteps
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [hb0]; grind⟩,
          fun _ _ _ => ⟨ha, by have := h4nn (f64ValRat a + f64ValRat b); rw [hb0] at *; grind⟩⟩
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [ha0]; grind⟩,
          fun _ _ _ => ⟨hb, by have := h4nn (f64ValRat a + f64ValRat b); rw [ha0] at *; grind⟩⟩
    · fcall hUp
      fsteps
      tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        refine ⟨fun hrf => ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩,
          fun _ _ hbd => ?_⟩
        have hsFin : f64IsFinite (f64Add a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (lt_of_le_of_lt hbd pow2Z800_lt_maxFinP)
        rw [hseq]
        exact mixedRnErr_nextUp_le hsFin (fadd_mixedRnErr ha hb hsFin) hbd
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩

public theorem f64_sub_lo_tier2_wp (Γ : Env) (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoTier2Spec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sub_lo_body
  have h4nn : ∀ y : Rat, 0 ≤ 4 * u64 * y.abs + 4 * eta64 := fun y => by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      (rat_abs_nonneg y)
    have := eta64_pos; grind
  sym =>
    fsteps
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [hb0]; grind⟩,
          fun _ _ _ => ⟨ha, by have := h4nn (f64ValRat a - f64ValRat b); rw [hb0] at *; grind⟩⟩
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnegF : f64IsFinite (b ^^^ 9223372036854775808#64) = true := by
          rw [f64IsFinite_fneg]; exact hb
        exact ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_neg, ha0]; grind⟩,
          fun _ _ _ => ⟨hnegF, by
            have := h4nn (f64ValRat a - f64ValRat b)
            rw [f64ValRat_neg, ha0] at *; grind⟩⟩
    · fcall hDn
      fsteps
      tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        refine ⟨fun hrf => ⟨ha, hb, hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hrf)⟩,
          fun _ _ hbd => ?_⟩
        have hsFin : f64IsFinite (f64Sub a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (lt_of_le_of_lt hbd pow2Z800_lt_maxFinP)
        rw [hseq]
        exact mixedRnErr_nextDn_ge hsFin (fsub_mixedRnErr ha hb hsFin) hbd
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩

public theorem f64_mul_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiTier2Spec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_mul_hi_body
  have h4nn : ∀ y : Rat, 0 ≤ 4 * u64 * y.abs + 4 * eta64 := fun y => by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      (rat_abs_nonneg y)
    have := eta64_pos; grind
  sym =>
    fsteps
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero0, ha0]; grind⟩,
          fun _ _ _ => ⟨f64IsFinite_zero, by
            have := h4nn (f64ValRat a * f64ValRat b); rw [f64ValRat_zero0, ha0] at *; grind⟩⟩
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero0, hb0]; grind⟩,
          fun _ _ _ => ⟨f64IsFinite_zero, by
            have := h4nn (f64ValRat a * f64ValRat b); rw [f64ValRat_zero0, hb0] at *; grind⟩⟩
    · fcall hUp
      fsteps
      tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        refine ⟨fun hrf => ⟨ha, hb, hpeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩,
          fun _ _ hbd => ?_⟩
        have hpFin : f64IsFinite (f64Mul a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (lt_of_le_of_lt hbd pow2Z800_lt_maxFinP)
        rw [hpeq]
        exact mixedRnErr_nextUp_le hpFin (fmul_mixedRnErr ha hb hpFin) hbd
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩

public theorem f64_div_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiTier2Spec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_div_hi_body
  have h4nn : ∀ y : Rat, 0 ≤ 4 * u64 * y.abs + 4 * eta64 := fun y => by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      (rat_abs_nonneg y)
    have := eta64_pos; grind
  sym =>
    fsteps
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun _ hb hbNe _ =>
          absurd ((fcmpLeaf_eq_zero_iff hb).mp (by assumption)) hbNe⟩
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, hb0, by rw [f64ValRat_zero0, ha0]; grind⟩,
          fun _ _ _ _ => ⟨f64IsFinite_zero, by
            have := h4nn (f64ValRat a / f64ValRat b); rw [f64ValRat_zero0, ha0] at *; grind⟩⟩
    · fcall hUp
      fsteps
      tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b ≠ 0 := fun h0 => by
          have := (fcmpLeaf_eq_zero_iff hb).mpr h0; simp_all
        obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
        have hqeq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        refine ⟨fun hrf => ⟨ha, hb, hb0, hqeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hqeq ▸ hrf)⟩,
          fun _ _ _ hbd => ?_⟩
        have hqFin : f64IsFinite (f64Div a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (lt_of_le_of_lt hbd pow2Z800_lt_maxFinP)
        rw [hqeq]
        exact mixedRnErr_nextUp_le hqFin (fdiv_mixedRnErr ha hb hb0 hqFin) hbd
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩

public theorem f64_sqrt_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiTier2Spec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp f64_sqrt_hi_body
  sym =>
    fsteps
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun hx hxNN _ => by
          have hlt : f64ValRat x < 0 := (fcmpLeaf_lt_zero_iff hx).mp (by assumption)
          grind⟩
    · tactic =>
        have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp (by assumption)
        exact ⟨fun _ => ⟨hx, by rw [hx0]; decide, by rw [f64ValRat_zero0]; decide,
            by rw [f64ValRat_zero0, hx0]; unfold ratSq; grind⟩,
          fun _ _ _ => ⟨f64IsFinite_zero, by rw [f64ValRat_zero0]; decide,
            by rw [f64ValRat_zero0, hx0]; unfold ratSq; grind,
            by rw [f64ValRat_zero0, hx0]; unfold ratSq; grind⟩⟩
    · fcall hUp
      fsteps
      tactic =>
        have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
        have hxNN : 0 ≤ f64ValRat x := by
          by_cases hnn : 0 ≤ f64ValRat x
          · exact hnn
          · exfalso; have := (fcmpLeaf_lt_zero_iff hx).mpr (by grind); simp_all
        obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have ⟨hrNN, _, hupSq⟩ := sqrt_bracket_rat hx hxNN hrFin
        have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
        refine ⟨fun hhiFin => ?_, fun _ _ hxLe => ?_⟩
        · rw [hreq] at hhiFin ⊢
          have hupFin : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
            rwa [← f64IsFinite_ivNextUp (f64Sqrt x) hrNotNan]
          have hlt := f64ValRat_lt_nextUp hrFin hupFin
          rw [ivNextUp_valRat_eq_f64NextUp (f64Sqrt x) hrNotNan]
          exact ⟨hx, hxNN, by grind, hupSq hupFin⟩
        · rw [hreq]; exact f64SqrtHi_ratSq_le hx hxNN hxLe
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide),
          fun hx _ _ => absurd (by assumption) ((f64IsFinite_iff_expMask x).mp hx)⟩

/-! ## 4. Spec-Weakening Bridges to `CheckerSpecs` -/

public theorem f64AddHiTier2Spec_implies {xs m Q X}
    (h : f64AddHiSpec xs m Q X) : f64AddHiTier2Spec xs m Q X :=
  fun r hBoth => h r hBoth.1

public theorem f64SubLoTier2Spec_implies {xs m Q X}
    (h : f64SubLoSpec xs m Q X) : f64SubLoTier2Spec xs m Q X :=
  fun r hBoth => h r hBoth.1

public theorem f64MulHiTier2Spec_implies {xs m Q X}
    (h : f64MulHiSpec xs m Q X) : f64MulHiTier2Spec xs m Q X :=
  fun r hBoth => h r hBoth.1

public theorem f64DivHiTier2Spec_implies {xs m Q X}
    (h : f64DivHiSpec xs m Q X) : f64DivHiTier2Spec xs m Q X :=
  fun r hBoth => h r hBoth.1

public theorem f64SqrtHiTier2Spec_implies {xs m Q X}
    (h : f64SqrtHiSpec xs m Q X) : f64SqrtHiTier2Spec xs m Q X :=
  fun r hBoth => h r hBoth.1

#assert_std3 f64_add_hi_tier2_wp
#assert_std3 f64_sub_lo_tier2_wp
#assert_std3 f64_mul_hi_tier2_wp
#assert_std3 f64_div_hi_tier2_wp
#assert_std3 f64_sqrt_hi_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
