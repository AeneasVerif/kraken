/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockConvergence
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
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

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit

open LeanQbe.T FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
  (decodeLoBound_some_some decodeHiBound_some_some)
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit
open Float.Model

/-! ## 0. Minimal Private Pure-Kernel Helper Kit -/

private theorem r_lt_irrefl {a : Rat} (h : a < a) : False := Rat.not_le.mpr h Rat.le_refl

private theorem r_lt_of_le_ne {a b : Rat} (h : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.not_le.mp fun hba => hne (Rat.le_antisymm h hba)

private theorem r_neg_le_of_neg_le {a b : Rat} (h : -a ≤ b) : -b ≤ a :=
  Rat.neg_neg a ▸ Rat.neg_le_neg h

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem f64UlpRat_nonneg (b : BitVec 64) : 0 ≤ f64UlpRat b := by
  unfold f64UlpRat; dsimp only
  by_cases h : (f64Exp b == 0) = true
  · exact (ite_eq_left h).symm ▸ Rat.le_of_lt (pow2Z_pos _)
  · exact (ite_eq_right h).symm ▸ Rat.le_of_lt (pow2Z_pos _)

/-! ## 1. Pure IEEE-754 `ivNextUp` / `ivNextDn` / `f64Sqrt` / `optClamp` Bounds -/

private theorem f64ValRat_abs_eq_mag (b : BitVec 64) :
    (f64ValRat b).abs = f64MagRat b := by
  unfold f64ValRat
  cases f64Sign b
  · rw [ite_eq_right Bool.false_ne_true]; exact rat_abs_of_nonneg (f64MagRat_nonneg b)
  · rw [ite_eq_left rfl, rat_abs_neg]; exact rat_abs_of_nonneg (f64MagRat_nonneg b)

private theorem pow2Z_lt_of_lt' {a b : Int} (h : a < b) : pow2Z a < pow2Z b := by
  have hle : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (Int.add_one_le_of_lt h)
  rw [pow2Z_add_one, r_two_mul] at hle
  have hp := pow2Z_pos a
  have hlt : pow2Z a < pow2Z a + pow2Z a :=
    r_lt_of_le_ne (r_le_add_r (Rat.le_of_lt hp)) fun heq =>
      Rat.ne_of_gt hp (by
        have h1 := congrArg (· + -pow2Z a) heq.symm
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1; exact h1)
  exact r_lt_le hlt hle

private theorem exp_lt_of_mul_add_le {B K e1 m1 e2 m2 : Nat}
    (he2 : e2 < K) (hm2 : m2 < B) (hle : e1 * B + m1 ≤ e2 * B + m2) : e1 < K := by
  have h1 : e1 * B < (e2 + 1) * B := by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) (Nat.add_lt_add_left hm2 _)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h1) he2

public theorem f64UlpRat_le_two_u64_mag (b : BitVec 64) :
    f64UlpRat b ≤ 2 * u64 * f64MagRat b + 2 * eta64 := by
  have h2uNN : (0 : Rat) ≤ 2 * u64 := r_mn (r_nle 0 2 rfl) r_u_nn
  unfold f64UlpRat f64MagRat
  by_cases he0 : (f64Exp b == 0) = true
  · rw [ite_eq_left he0, ite_eq_left he0]
    have h1 : 2 * eta64 = pow2Z (-1074) := two_mul_eta64
    exact h1.symm ▸ r_le_add_l (r_mn h2uNN
      (r_mn Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos (-1074)))))
  · rw [ite_eq_right he0, ite_eq_right he0]
    have h52 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    have h2u52 : 2 * u64 * ((2 ^ 52 : Nat) : Rat) = 1 := by
      unfold u64
      have hpow : ((2 ^ 52 : Nat) : Rat) = pow2Z 52 := by
        rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
      rw [hpow, show 2 * pow2Z (-53) * pow2Z 52 = pow2Z (-53 + 1) * pow2Z 52 by
        rw [pow2Z_add_one], ← pow2Z_add]; rfl
    have hmul := r_mr (r_ml h52 h2uNN) (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
    rw [h2u52, Rat.one_mul, Rat.mul_assoc] at hmul
    exact r_tr hmul (r_le_add_r (r_mn (r_nle 0 2 rfl) r_e_nn))

public theorem f64Exp_lt_of_mag_lt_pow2Z {b : BitVec 64} {e : Int}
    (he : -1022 ≤ e) (hmag : f64MagRat b < pow2Z e) :
    (f64Exp b : Int) < e + 1024 := by
  by_cases hge : e + 1024 ≤ (f64Exp b : Int)
  · exfalso
    have hne : ¬((f64Exp b == 0) = true) := fun h0 =>
      absurd (Int.le_trans (Int.add_le_add_right he 1024) (beq_iff_eq.mp h0 ▸ hge)) (by decide)
    unfold f64MagRat at hmag; rw [ite_eq_right hne] at hmag
    have h52 : pow2Z 52 ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
      rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
      exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    have hexpLe : e - 52 ≤ (f64Exp b : Int) - 1075 := Int.le_trans (by
      rw [Int.sub_eq_add_neg, Int.add_sub_assoc]
      exact Int.add_le_add_left (by decide : (-52 : Int) ≤ 1024 - 1075) e)
      (Int.sub_le_sub_right hge 1075)
    have hmul := r_mr h52 (Rat.le_of_lt (pow2Z_pos (e - 52)))
    have hmul2 := r_ml (pow2Z_le_of_le hexpLe) (Rat.natCast_nonneg (a := 2 ^ 52 + f64Mant b))
    rw [← pow2Z_add,
      show (52 : Int) + (e - 52) = e by rw [Int.add_comm, Int.sub_add_cancel]] at hmul
    exact Rat.not_le.mpr hmag (r_tr hmul hmul2)
  · exact Int.lt_of_not_ge hge

public theorem f64IsFinite_nextUp_of_lt_pow2Z {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextUp b) = true := by
  have hexp : f64Exp b < 1974 :=
    Int.ofNat_lt.mp (f64Exp_lt_of_mag_lt_pow2Z (e := 950) (by decide)
      (f64ValRat_abs_eq_mag b ▸ hmag))
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h =>
    Bool.false_ne_true ((isFloatNaN_of_f64IsFinite_true hb).symm.trans ((f64IsNaN_iff b).mpr h))
  have hnotInf : ¬((b == 0x7FF0000000000000#64) = true) := fun h =>
    absurd (beq_iff_eq.mp h ▸ hb) (by decide)
  have h12 : f64NextUp b =
      if ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true then 1#64
      else if f64Sign b = true then b - 1#64 else b + 1#64 :=
    (ite_eq_right hnotNan).trans (ite_eq_right hnotInf)
  by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
  · exact (h12.trans (ite_eq_left hz)).symm ▸ (by decide : f64IsFinite 1#64 = true)
  · have h123 : f64NextUp b = if f64Sign b = true then b - 1#64 else b + 1#64 :=
      h12.trans (ite_eq_right hz)
    have hdecomp := f64_toNat_decomp b
    by_cases hs : f64Sign b = true
    · have hdec : b.toNat = 2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b) :=
        ((ite_eq_left hs) ▸ hdecomp).trans (Nat.add_assoc _ _ _)
      have habsPos : 1 ≤ f64Exp b * 2 ^ 52 + f64Mant b := by
        cases h0 : f64Exp b * 2 ^ 52 + f64Mant b with
        | succ _ => exact Nat.succ_pos _
        | zero =>
          have hzero : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 := BitVec.eq_of_toNat_eq
            ((f64AbsBits_toNat b).trans (by
              change b.toNat % 2 ^ 63 = 0; rw [hdec, h0, Nat.add_zero, Nat.mod_self]))
          exact absurd (beq_iff_eq.mpr hzero) hz
      have hbPos : 1 ≤ b.toNat := by
        rw [hdec]; exact Nat.le_trans habsPos (Nat.le_add_left _ _)
      have hpred : (b - 1#64).toNat = b.toNat - 1 := BitVec.toNat_sub_of_le hbPos
      have hs' : f64Sign (b - 1#64) = true := (f64Sign_iff_ge _).mpr
        (by rw [hpred, hdec]; exact Nat.le_sub_of_add_le (Nat.add_le_add_left habsPos (2 ^ 63)))
      have hde' : b.toNat - 1 = 2 ^ 63 + (f64Exp (b - 1#64) * 2 ^ 52 + f64Mant (b - 1#64)) :=
        hpred.symm.trans (((ite_eq_left hs') ▸ f64_toNat_decomp (b - 1#64)).trans
          (Nat.add_assoc _ _ _))
      exact (h123.trans (ite_eq_left hs)).symm ▸ (f64IsFinite_iff_exp_lt _).mpr
        (exp_lt_of_mul_add_le (Nat.lt_trans hexp (by decide)) (f64Mant_lt b)
          (Nat.le_of_add_le_add_left (a := 2 ^ 63)
            (by rw [← hde', ← hdec]; exact Nat.sub_le b.toNat 1)))
    · have hdec : b.toNat = f64Exp b * 2 ^ 52 + f64Mant b :=
        ((ite_eq_right hs) ▸ hdecomp).trans (congrArg (· + _) (Nat.zero_add _))
      have hbLt1974 : b.toNat < 1974 * 2 ^ 52 := by
        have h1 : (f64Exp b + 1) * 2 ^ 52 ≤ 1974 * 2 ^ 52 := Nat.mul_le_mul_right _ hexp
        rw [Nat.succ_mul] at h1
        exact hdec.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f64Mant_lt b) _) h1
      have hsucc : (b + 1#64).toNat = b.toNat + 1 :=
        (BitVec.toNat_add b 1#64).trans
          (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbLt1974 (by decide)))
      have hs' : ¬(f64Sign (b + 1#64) = true) := fun h =>
        Nat.not_le_of_gt (Nat.lt_of_le_of_lt hbLt1974 (by decide))
          (hsucc ▸ (f64Sign_iff_ge _).mp h)
      have hde' : b.toNat + 1 = f64Exp (b + 1#64) * 2 ^ 52 + f64Mant (b + 1#64) :=
        hsucc.symm.trans (((ite_eq_right hs') ▸ f64_toNat_decomp (b + 1#64)).trans
          (congrArg (· + _) (Nat.zero_add _)))
      exact (h123.trans (ite_eq_right hs)).symm ▸ (f64IsFinite_iff_exp_lt _).mpr
        (exp_lt_of_mul_add_le (B := 2 ^ 52) (e2 := 1974) (m2 := 0) (by decide) (by decide)
          (by rw [← hde', Nat.add_zero]; exact hbLt1974))

public theorem f64IsFinite_nextDn_of_lt_pow2Z {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextDn b) = true :=
  (f64IsFinite_fneg _).symm ▸ f64IsFinite_nextUp_of_lt_pow2Z
    ((f64IsFinite_fneg b).symm ▸ hb)
    ((f64ValRat_neg b).symm ▸ (rat_abs_neg (f64ValRat b)).symm ▸ hmag)

public theorem f64ValRat_nextUp_le {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextUp b) = true ∧
    f64ValRat (f64NextUp b) ≤ f64ValRat b + 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hfin' := f64IsFinite_nextUp_of_lt_pow2Z hb hmag
  refine ⟨hfin', ?_⟩
  by_cases hs : f64Sign b = false
  · rw [f64ValRat_nextUp_nonneg hs hb hfin', f64ValRat_abs_eq_mag, Rat.add_assoc]
    exact r_al (f64UlpRat_le_two_u64_mag b)
  · have hst : f64Sign b = true := by cases h : f64Sign b; exact absurd h hs; rfl
    let nb := b ^^^ 0x8000000000000000#64
    have hnbS : f64Sign nb = false := by
      unfold nb f64Sign at hst ⊢; rw [BitVec.getLsbD_xor, hst]; rfl
    have hnbF : f64IsFinite nb = true := (f64IsFinite_fneg b).symm ▸ hb
    have hnbV : f64ValRat nb = -f64ValRat b := f64ValRat_neg b
    have hnextEq : f64NextUp b = (f64NextDn nb) ^^^ 0x8000000000000000#64 := by
      unfold f64NextDn nb
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hnextEq, f64ValRat_neg]
    by_cases hnb0 : nb = 0#64
    · have hb0 : b = 0x8000000000000000#64 := by
        have h := congrArg (· ^^^ 0x8000000000000000#64) hnb0
        dsimp only [nb] at h
        rwa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h
      have hdn0 : f64ValRat (f64NextDn 0#64) = -(2 * eta64) := by
        have heq : f64NextDn 0#64 = 0x8000000000000001#64 := by decide
        have h1 : pow2Z (-1074) = 2 * eta64 := two_mul_eta64.symm
        rw [heq]; unfold f64ValRat f64MagRat
        rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        change -((1 : Rat) * pow2Z (-1074)) = -(2 * eta64)
        rw [Rat.one_mul, h1]
      rw [hnb0, hb0, hdn0, f64ValRat_negZero,
        show (0 : Rat).abs = 0 by decide, Rat.neg_neg, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
      exact Rat.le_refl
    · rw [f64ValRat_nextDn_pos hnbS hnbF hnb0, Rat.add_assoc]
      have hmagEq : f64MagRat nb = (f64ValRat b).abs :=
        (f64ValRat_abs_eq_mag nb).symm.trans ((congrArg Rat.abs hnbV).trans (rat_abs_neg _))
      have hulp : f64UlpRat nb ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 :=
        hmagEq ▸ f64UlpRat_le_two_u64_mag nb
      have hstep : ∀ {u m : Rat}, u ≤ m → -(f64ValRat nb - u) ≤ f64ValRat b + m := fun hu => by
        rw [r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm, hnbV, Rat.neg_neg]; exact r_al hu
      by_cases hpow : 1 < f64Exp nb ∧ f64Mant nb = 0
      · exact (ite_eq_left hpow).symm ▸ hstep (r_tr
          (by rw [r_div2_eq]; exact r_le_one_mul (r_qle_n 1 2 1 rfl) (f64UlpRat_nonneg nb)) hulp)
      · exact (ite_eq_right hpow).symm ▸ hstep hulp

public theorem f64ValRat_nextDn_ge {b : BitVec 64}
    (hb : f64IsFinite b = true) (hmag : (f64ValRat b).abs < pow2Z 950) :
    f64IsFinite (f64NextDn b) = true ∧
    f64ValRat b - (2 * u64 * (f64ValRat b).abs + 2 * eta64) ≤ f64ValRat (f64NextDn b) := by
  have hnbF : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := (f64IsFinite_fneg b).symm ▸ hb
  have hnbM : (f64ValRat (b ^^^ 0x8000000000000000#64)).abs < pow2Z 950 :=
    (f64ValRat_neg b).symm ▸ (rat_abs_neg (f64ValRat b)).symm ▸ hmag
  obtain ⟨hf, hle⟩ := f64ValRat_nextUp_le hnbF hnbM
  unfold f64NextDn; rw [f64IsFinite_fneg, f64ValRat_neg]
  rw [f64ValRat_neg, rat_abs_neg, Rat.add_assoc] at hle
  have hneg := Rat.neg_le_neg hle
  rw [Rat.neg_add, Rat.neg_neg, ← Rat.sub_eq_add_neg] at hneg
  exact ⟨hf, hneg⟩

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
    · unfold f64ValRat at hyPos; rw [hs, ite_eq_left rfl] at hyPos
      exact absurd (r_lt_le hyPos (Rat.neg_zero ▸ Rat.neg_le_neg (f64MagRat_nonneg y))) r_lt_irrefl
  have hyNe0 : y ≠ 0#64 := fun h => r_lt_irrefl (f64ValRat_zero ▸ h ▸ hyPos)
  have hnotNan : ¬(0x7FF0000000000000#64 < (y &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h =>
    Bool.false_ne_true (hnn.symm.trans ((f64IsNaN_iff y).mpr h))
  have hnotNinf : ¬((y == 0xFFF0000000000000#64) = true) := fun h =>
    absurd (beq_iff_eq.mp h ▸ hyF) (by decide)
  have hde : y.toNat = f64Exp y * 2 ^ 52 + f64Mant y :=
    ((ite_eq_right (hsFalse ▸ Bool.false_ne_true)) ▸ f64_toNat_decomp y).trans
      (congrArg (· + _) (Nat.zero_add _))
  have hexp := (f64IsFinite_iff_exp_lt _).mp hyF
  have hposN : 0 < y.toNat := by
    cases h : y.toNat with
    | succ _ => exact Nat.succ_pos _
    | zero => exact absurd (BitVec.eq_of_toNat_eq h) hyNe0
  have hyLt63 : y.toNat < 2 ^ 63 := by
    have h1 : (f64Exp y + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ hexp
    rw [Nat.succ_mul] at h1
    exact Nat.lt_trans (hde.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f64Mant_lt y) _) h1)
      (by decide)
  have hnotZ : ¬(((y &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true) := fun h => by
    have h1 : y.toNat % 2 ^ 63 = 0 :=
      (f64AbsBits_toNat y).symm.trans (congrArg BitVec.toNat (beq_iff_eq.mp h))
    exact hyNe0 (BitVec.eq_of_toNat_eq ((Nat.mod_eq_of_lt hyLt63).symm.trans h1))
  have hs0 : ((y &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
    by_cases hne : (y &&& 0x8000000000000000#64) ≠ 0#64
    · exact absurd ((f64Sign_iff_mask y).mpr hne) (hsFalse ▸ Bool.false_ne_true)
    · exact Classical.not_not.mp hne)
  have hdnEq : f64NextDn y = y - 1#64 :=
    (ivNextDn_eq_f64NextDn y hnn).symm.trans
      ((((ite_eq_right hnotNan).trans (ite_eq_right hnotNinf)).trans
        (ite_eq_right hnotZ)).trans (ite_eq_left hs0))
  have hsub : (y - 1#64).toNat = y.toNat - 1 := BitVec.toNat_sub_of_le hposN
  have hs' : ¬(f64Sign (y - 1#64) = true) := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le y.toNat 1) hyLt63)
      (hsub ▸ (f64Sign_iff_ge _).mp h)
  have hde' : y.toNat - 1 = f64Exp (y - 1#64) * 2 ^ 52 + f64Mant (y - 1#64) :=
    hsub.symm.trans (((ite_eq_right hs') ▸ f64_toNat_decomp (y - 1#64)).trans
      (congrArg (· + _) (Nat.zero_add _)))
  have hval : f64ValRat (y - 1#64) = f64MagRat (y - 1#64) := ite_eq_right hs'
  exact hdnEq.symm ▸
    ⟨(f64IsFinite_iff_exp_lt _).mpr (exp_lt_of_mul_add_le hexp (f64Mant_lt y)
      (by rw [← hde', ← hde]; exact Nat.sub_le y.toNat 1)),
     hval.symm ▸ f64MagRat_nonneg _⟩

/-- Pure-`Rat` upper bound on `f64Sqrt x` when `f64ValRat x ≤ ratSq s` (`s ≥ 0`). -/
public theorem f64Sqrt_le_of_le_ratSq {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 900) (hsNN : 0 ≤ s) (hle : f64ValRat x ≤ ratSq s) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * s + 4 * eta64 := by
  obtain ⟨_, hrFin⟩ := fsqrt_finite_of_nonneg hxF hxNN
  obtain ⟨hrNN, hdnSq, _⟩ := sqrt_bracket_rat hxF hxNN hrFin
  refine ⟨hrFin, hrNN, ?_⟩
  by_cases hr0 : f64ValRat (f64Sqrt x) = 0
  · exact hr0.symm ▸
      r_an (r_mn (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 4 rfl) r_u_nn)) hsNN)
        (r_mn (r_nle 0 4 rfl) r_e_nn)
  · have hrPos : 0 < f64ValRat (f64Sqrt x) := r_lt_of_le_ne hrNN (Ne.symm hr0)
    obtain ⟨hdnFin0, hdnNN0⟩ := f64NextDn_pos_finite_nonneg hrFin hrPos
    have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
      rw [rat_abs_of_nonneg hrNN]
      by_cases hge : pow2Z 950 ≤ f64ValRat (f64Sqrt x)
      · exfalso
        have hsFalse : f64Sign (f64Sqrt x) = false := by
          cases hs : f64Sign (f64Sqrt x)
          · rfl
          · unfold f64ValRat at hrPos; rw [hs, ite_eq_left rfl] at hrPos
            exact absurd (r_lt_le hrPos (Rat.neg_zero ▸ Rat.neg_le_neg (f64MagRat_nonneg _)))
              r_lt_irrefl
        have hrNe0 : f64Sqrt x ≠ 0#64 := fun h => r_lt_irrefl (f64ValRat_zero ▸ h ▸ hrPos)
        have hdnEq := f64ValRat_nextDn_pos hsFalse hrFin hrNe0
        have hmagEq : f64MagRat (f64Sqrt x) = f64ValRat (f64Sqrt x) :=
          (ite_eq_right (hsFalse ▸ Bool.false_ne_true)).symm
        have hulp : f64UlpRat (f64Sqrt x) ≤ 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 :=
          hmagEq ▸ f64UlpRat_le_two_u64_mag (f64Sqrt x)
        have hdnGe : pow2Z 949 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
          have hlo : pow2Z 949 ≤
              f64ValRat (f64Sqrt x) - (2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64) := by
            let v := f64ValRat (f64Sqrt x)
            have h950 : pow2Z 950 = 2 * pow2Z 949 := (pow2Z_add_one 949).symm
            have hhalf : pow2Z 949 ≤ v / 2 :=
              (rat_le_div_iff r_two_pos).mpr (by rw [Rat.mul_comm]; exact h950 ▸ hge)
            have h4pos : (0 : Rat) < 4 := r_nat_pos (n := 4) rfl
            have hu4 : 2 * u64 * v ≤ v / 4 := (rat_le_div_iff h4pos).mpr (by
              rw [Rat.mul_comm (2 * u64 * v) 4, ← Rat.mul_assoc, ← Rat.mul_assoc,
                r_nmul 4 2 8 rfl]
              exact r_le_one_mul (r_tr (r_u_mul_le 8 1 1 rfl) (r_qle_n 1 1 1 rfl)) hrNN)
            have he4 : 2 * eta64 ≤ v / 4 := (rat_le_div_iff h4pos).mpr (by
              rw [Rat.mul_comm (2 * eta64) 4, ← Rat.mul_assoc, r_nmul 4 2 8 rfl]
              have h8 : 8 * eta64 = pow2Z (-1072) := r_p2_mul8_eq (-1075)
              exact r_tr (h8.symm ▸ pow2Z_le_of_le (show (-1072 : Int) ≤ 950 by decide)) hge)
            have hq : v / 4 + v / 4 = v / 2 := by
              rw [r_add_div, ← r_two_mul, Rat.mul_comm 2 v,
                show (4 : Rat) = 2 * 2 from (r_nmul 2 2 4 rfl).symm]
              exact r_mul_div_mul_r (r_nat_ne (n := 2) rfl) (r_nat_ne (n := 2) rfl)
            have h2 : v / 2 + v / 2 = v := by
              rw [r_add_div, ← r_two_mul, Rat.mul_comm 2 v]
              exact Rat.mul_div_cancel (r_nat_ne (n := 2) rfl)
            have hadd := r_add_le hhalf (r_add_le hu4 he4)
            rw [hq, h2] at hadd
            have hsub := r_ar (c := -(2 * u64 * v + 2 * eta64)) hadd
            rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
          by_cases hpow : 1 < f64Exp (f64Sqrt x) ∧ f64Mant (f64Sqrt x) = 0
          · exact (hdnEq.trans (ite_eq_left hpow)).symm ▸ r_tr hlo (r_sub_le Rat.le_refl (r_tr
              (by rw [r_div2_eq]; exact r_le_one_mul (r_qle_n 1 2 1 rfl) (f64UlpRat_nonneg _))
              hulp))
          · exact (hdnEq.trans (ite_eq_right hpow)).symm ▸ r_tr hlo (r_sub_le Rat.le_refl hulp)
        have hsqGe : pow2Z 1898 ≤ ratSq (f64ValRat (f64NextDn (f64Sqrt x))) :=
          (pow2Z_add 949 949) ▸ rat_sq_le_sq_of_abs_le (a := pow2Z 949)
            (b := f64ValRat (f64NextDn (f64Sqrt x)))
            ((rat_abs_of_nonneg (Rat.le_of_lt (pow2Z_pos 949))).symm ▸
              (rat_abs_of_nonneg hdnNN0).symm ▸ hdnGe)
        exact Rat.not_le.mpr (pow2Z_lt_of_lt' (show (900 : Int) < 1898 by decide))
          (r_tr hsqGe (r_tr (hdnSq hdnFin0 hdnNN0) hxLe))
      · exact Rat.not_le.mp hge
    obtain ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nonneg hrNN] at hdnGe
    have hdnLeS : f64ValRat (f64NextDn (f64Sqrt x)) ≤ s :=
      rat_le_of_sq_le hdnNN0 hsNN (r_tr (hdnSq hdnFin hdnNN0) hle)
    have h1m2u : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ s + 2 * eta64 := by
      have h1 := r_tr hdnGe hdnLeS
      rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg] at h1
      rw [r_sub_mul, Rat.one_mul]; exact Rat.sub_right_le_iff_le_add.mp h1
    have huHalf : 2 * u64 ≤ 1 / 2 := r_u_mul_le 2 1 2 rfl
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      have h := r_inv_one_sub_le (r_mn (r_nle 0 2 rfl) r_u_nn) huHalf
      rwa [← Rat.mul_assoc, r_nmul 2 2 4 rfl] at h
    have hden : 0 < 1 - 2 * u64 := r_sub_pos (r_le_lt huHalf (r_qlt_n 1 2 1 rfl))
    have hmul1 := r_ml h1m2u (rat_div_nonneg (r_nle 0 1 rfl) hden)
    have hL : 1 / (1 - 2 * u64) * ((1 - 2 * u64) * f64ValRat (f64Sqrt x)) =
        f64ValRat (f64Sqrt x) := by
      rw [← Rat.mul_assoc, r_div_mul_cancel (Rat.ne_of_gt hden), Rat.one_mul]
    rw [hL] at hmul1
    have h2eNN : (0 : Rat) ≤ 2 * eta64 := r_mn (r_nle 0 2 rfl) r_e_nn
    have hmul2 : 1 / (1 - 2 * u64) * (s + 2 * eta64) ≤
        (1 + 4 * u64) * s + (1 + 4 * u64) * (2 * eta64) :=
      (Rat.mul_add (1 + 4 * u64) s (2 * eta64)).symm ▸ r_mr hinv (r_an hsNN h2eNN)
    have h4e : (1 + 4 * u64) * (2 * eta64) ≤ 4 * eta64 := by
      have h14le2 : 1 + 4 * u64 ≤ 2 :=
        r_nadd 1 1 2 rfl ▸ r_al (r_tr (r_u_mul_le 4 1 1 rfl) (r_qle_n 1 1 1 rfl))
      exact r_tr (r_mr h14le2 h2eNN) (by rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl]; exact Rat.le_refl)
    exact r_tr hmul1 (r_tr hmul2 (r_al h4e))

private theorem f64Sqrt_lt_pow2Z950 {x : BitVec 64}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hx900 : f64ValRat x ≤ pow2Z 900) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
  obtain ⟨hrFin, hrNN, hrBd⟩ := f64Sqrt_le_of_le_ratSq hxF hxNN hx900 (s := pow2Z 450)
    (Rat.le_of_lt (pow2Z_pos 450))
    (by have hsq : ratSq (pow2Z 450) = pow2Z 900 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  refine ⟨hrFin, hrNN, (rat_abs_of_nonneg hrNN).symm ▸ ?_⟩
  have hp450 := Rat.le_of_lt (pow2Z_pos 450)
  have h1 := r_mr (show 1 + 4 * u64 ≤ 2 from
    r_nadd 1 1 2 rfl ▸ r_al (r_tr (r_u_mul_le 4 1 1 rfl) (r_qle_n 1 1 1 rfl))) hp450
  have h2 : 4 * eta64 ≤ pow2Z 450 :=
    r_p2_mul4_eq 448 ▸ r_ml (pow2Z_le_of_le (show (-1075 : Int) ≤ 448 by decide)) (r_nle 0 4 rfl)
  have h3 : 2 * pow2Z 450 + pow2Z 450 ≤ 4 * pow2Z 450 := by
    have h21 : 2 * pow2Z 450 + pow2Z 450 = 3 * pow2Z 450 := by
      rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]
    exact h21.symm ▸ r_mr (r_nle 3 4 rfl) hp450
  have hlt : 4 * pow2Z 450 < pow2Z 950 :=
    (r_p2_mul4_eq 450).symm ▸ pow2Z_lt_of_lt' (show (452 : Int) < 950 by decide)
  exact r_le_lt (r_tr hrBd (r_tr (r_add_le h1 h2) h3)) hlt

/-- Pure-`Rat` lower bound on `f64Sqrt x` when `ratSq s ≤ f64ValRat x` (`s ≥ 0`). -/
public theorem le_f64Sqrt_of_ratSq_le {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 900) (hsNN : 0 ≤ s) (hle : ratSq s ≤ f64ValRat x) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    s ≤ (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
  obtain ⟨hrFin, hrNN, hrLt950⟩ := f64Sqrt_lt_pow2Z950 hxF hxNN hxLe
  obtain ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrLt950
  obtain ⟨_, _, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    r_tr hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
  have hsLeUp : s ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    rat_le_of_sq_le hsNN hupNN (r_tr hle (hupSq hupFin))
  rw [rat_abs_of_nonneg hrNN] at hupLe
  exact ⟨hrFin, hrNN, by rw [Rat.add_mul, Rat.one_mul]; exact r_tr hsLeUp hupLe⟩

/-- Pure-`Rat` quadratic upper bound on `ivNextUp (f64Sqrt x)`: `ratSq r ≤ 3 * x + 1` for
`0 ≤ x ≤ pow2Z 800`. -/
public theorem f64SqrtHi_ratSq_le {x : BitVec 64}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxLe : f64ValRat x ≤ pow2Z 800) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
    f64ValRat x ≤ ratSq (f64ValRat r) ∧
    ratSq (f64ValRat r) ≤ 3 * f64ValRat x + 1 := by
  intro r
  obtain ⟨hrFin, hrNN, hrLt950⟩ :=
    f64Sqrt_lt_pow2Z950 hxF hxNN (r_tr hxLe (pow2Z_le_of_le (by decide)))
  have hnn := isFloatNaN_of_f64IsFinite_true hrFin
  obtain ⟨hupFin, hupLe⟩ := f64ValRat_ivNextUp_le hrFin hrLt950
  obtain ⟨_, hdnSq, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupF2 : f64IsFinite (f64NextUp (f64Sqrt x)) = true :=
    (f64IsFinite_ivNextUp (f64Sqrt x) hnn) ▸ hupFin
  have hreq : f64ValRat r = f64ValRat (f64NextUp (f64Sqrt x)) :=
    ivNextUp_valRat_eq_f64NextUp _ hnn
  have hrNN2 : 0 ≤ f64ValRat r :=
    hreq.symm ▸ r_tr hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupF2))
  refine ⟨hupFin, hrNN2, hreq.symm ▸ hupSq hupF2, ?_⟩
  rw [rat_abs_of_nonneg hrNN] at hupLe
  by_cases hs0 : f64ValRat (f64Sqrt x) = 0
  · have hrSmall : f64ValRat r ≤ 2 * eta64 := by
      dsimp only [r]; rw [hs0, Rat.mul_zero, Rat.add_zero, Rat.zero_add] at hupLe; exact hupLe
    have h2e1 : 2 * eta64 ≤ 1 := by
      have h1 : 2 * eta64 = pow2Z (-1074) := two_mul_eta64
      exact h1.symm ▸ pow2Z_zero ▸ pow2Z_le_of_le (show (-1074 : Int) ≤ 0 by decide)
    have hsq : ratSq (f64ValRat r) ≤ 1 :=
      Rat.mul_one (1 : Rat) ▸ rat_sq_le_sq_of_abs_le (a := f64ValRat r) (b := 1)
        ((rat_abs_of_nonneg hrNN2).symm ▸ (rat_abs_of_nonneg (r_nle 0 1 rfl)).symm ▸
          r_tr hrSmall h2e1)
    exact r_tr hsq (r_le_add_l (r_mn (r_nle 0 3 rfl) hxNN))
  · have hrPos : 0 < f64ValRat (f64Sqrt x) := r_lt_of_le_ne hrNN (Ne.symm hs0)
    obtain ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nonneg hrNN] at hdnGe
    obtain ⟨_, hdnNN⟩ := f64NextDn_pos_finite_nonneg hrFin hrPos
    let vr := f64ValRat r; let vv := f64ValRat (f64Sqrt x)
    let vd := f64ValRat (f64NextDn (f64Sqrt x)); let vx := f64ValRat x
    have h1m2u : (1 - 2 * u64) * vv ≤ vd + 2 * eta64 := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg] at hdnGe
      rw [r_sub_mul, Rat.one_mul]; exact Rat.sub_right_le_iff_le_add.mp hdnGe
    have hv : vv ≤ (11 / 10) * (vd + 2 * eta64) := by
      have h10 : (10 / 11 : Rat) ≤ 1 - 2 * u64 := by
        have h := r_al (c := (10 / 11 : Rat)) (r_u_mul_le 2 1 11 rfl)
        rw [r_add_div, r_nadd 10 1 11 rfl, r_qeq_n 11 11 1 rfl] at h
        have hs := r_ar (c := -(2 * u64)) h
        rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hs
      have hm := r_ml (r_tr (r_mr h10 hrNN) h1m2u) (r_qnn 11 10 rfl)
      rwa [← Rat.mul_assoc, r_qmul_q 11 10 10 11 1 1 rfl, r_qeq_n 1 1 1 rfl, Rat.one_mul] at hm
    have h11_2 : 1 + 2 * u64 ≤ 11 / 10 :=
      r_nadd_q 1 1 10 11 rfl ▸ r_al (c := (1 : Rat)) (r_u_mul_le 2 1 10 rfl)
    have hr1 : vr ≤ (11 / 10) * vv + 2 * eta64 := by
      have hm := r_ar (c := 2 * eta64) (r_mr h11_2 hrNN)
      rw [Rat.add_mul, Rat.one_mul] at hm; exact r_tr hupLe hm
    have hr2 := r_tr hr1 (r_ar (c := 2 * eta64) (r_ml hv (r_qnn 11 10 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 11 10 11 10 121 100 rfl, Rat.mul_add, Rat.add_assoc] at hr2
    have hetaC : (121 / 100 : Rat) * (2 * eta64) + 2 * eta64 ≤ 8 * eta64 := by
      have hm : (121 / 100 : Rat) * (2 * eta64) ≤ 6 * eta64 :=
        r_tr (r_mr (r_qle_n 121 100 3 rfl) (r_mn (r_nle 0 2 rfl) r_e_nn))
          (by rw [← Rat.mul_assoc, r_nmul 3 2 6 rfl]; exact Rat.le_refl)
      exact r_nadd 6 2 8 rfl ▸ Rat.add_mul 6 2 eta64 ▸ r_ar (c := 2 * eta64) hm
    have hrLe : vr ≤ (121 / 100) * vd + 8 * eta64 := r_tr hr2 (r_al hetaC)
    have hbn : 0 ≤ (121 / 100) * vd + 8 * eta64 :=
      r_an (r_mn (r_qnn 121 100 rfl) hdnNN) (r_mn (r_nle 0 8 rfl) r_e_nn)
    have hsq1 := rat_sq_le_sq_of_abs_le (a := vr) (b := (121 / 100) * vd + 8 * eta64)
      ((rat_abs_of_nonneg hrNN2).symm ▸ (rat_abs_of_nonneg hbn).symm ▸ hrLe)
    have h121 : 2 * ratSq ((121 / 100) * vd) ≤ 3 * vx := by
      have heq : 2 * ratSq ((121 / 100) * vd) = (29282 / 10000) * ratSq vd := by
        rw [r_sq_mul, ← Rat.mul_assoc]; congr 1; unfold ratSq
        rw [r_qmul_q 121 100 121 100 14641 10000 rfl, Rat.div_def, ← Rat.mul_assoc,
          ← Rat.div_def, r_nmul 2 14641 29282 rfl]
      exact heq.symm ▸ r_tr (r_ml (hdnSq hdnFin hdnNN) (r_qnn 29282 10000 rfl))
        (r_mr (r_qle_n 29282 10000 3 rfl) hxNN)
    have h8e : 2 * ratSq (8 * eta64) ≤ 1 := by
      have h8 : 8 * eta64 = pow2Z (-1072) := r_p2_mul8_eq (-1075)
      have hsq : ratSq (pow2Z (-1072)) = pow2Z (-2144) := (pow2Z_add (-1072) (-1072)).symm
      have h2 : 2 * pow2Z (-2144) = pow2Z (-2143) := (pow2Z_add_one (-2144)).symm
      rw [h8, hsq, h2, ← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    exact r_tr hsq1 (r_tr (rat_sq_add_le_two_mul _ _) (r_add_le h121 h8e))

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
  have hcmpInfs : ∀ {u : UnpackedFloat}, u.isFinite = true →
      u.compare (unpackFloat .d 0xFFF0000000000000#64) = some .gt ∧
      u.compare (unpackFloat .d 0x7FF0000000000000#64) = some .lt := by
    intro u hu
    cases u with
    | zero _ => exact ⟨rfl, rfl⟩
    | finite _ _ _ => exact ⟨rfl, rfl⟩
    | infinity _ => exact nomatch hu
    | notANumber => exact nomatch hu
  obtain ⟨hc1, hc2⟩ := hcmpInfs ((f64IsFinite_iff_isFinite x).symm.trans hxF)
  have hltNinf : fcmpLeaf .lt .d x 0xFFF0000000000000#64 = false := by unfold fcmpLeaf; rw [hc1]
  have hgtPinf : fcmpLeaf .gt .d x 0x7FF0000000000000#64 = false := by unfold fcmpLeaf; rw [hc2]
  have hhiNone : decodeHiBound hiW = some none → hiW = 0x7FF0000000000000#64 := fun h => by
    by_cases hf : f64IsFinite hiW = true
    · exact nomatch (ite_eq_left hf).symm.trans h
    · have h1 := (ite_eq_right hf).symm.trans h
      by_cases hb : (hiW == 0x7FF0000000000000#64) = true
      · exact beq_iff_eq.mp hb
      · exact nomatch (ite_eq_right hb).symm.trans h1
  cases loOpt with
  | none =>
    have hloEq : loW = 0xFFF0000000000000#64 := by
      by_cases hf : f64IsFinite loW = true
      · exact nomatch (ite_eq_left hf).symm.trans hloD
      · have h1 := (ite_eq_right hf).symm.trans hloD
        by_cases hb : (loW == 0xFFF0000000000000#64) = true
        · exact beq_iff_eq.mp hb
        · exact nomatch (ite_eq_right hb).symm.trans h1
    have hltF : ¬(fcmpLeaf .lt .d x loW = true) := fun hc =>
      Bool.false_ne_true ((hloEq.symm ▸ hltNinf).symm.trans hc)
    have hw1 : w = if fcmpLeaf .gt .d x hiW = true then hiW else x := ite_eq_right hltF
    cases hiOpt with
    | none =>
      have hgtF : ¬(fcmpLeaf .gt .d x hiW = true) := fun hc =>
        Bool.false_ne_true (((hhiNone hhiD).symm ▸ hgtPinf).symm.trans hc)
      exact (hw1.trans (ite_eq_right hgtF)).symm ▸ ⟨hxF, rfl⟩
    | some h =>
      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_some hhiD
      by_cases hgt : fcmpLeaf .gt .d x hiW = true
      · have hgtR : h < f64ValRat x := hhiV ▸ (fcmpLeaf_eq_rat_gt hxF hhiF).mp hgt
        exact (hw1.trans (ite_eq_left hgt)).symm ▸ ⟨hhiF, hhiV.trans (ite_eq_left hgtR).symm⟩
      · have hngtR : ¬(h < f64ValRat x) := fun hc =>
          hgt ((fcmpLeaf_eq_rat_gt hxF hhiF).mpr (hhiV.symm ▸ hc))
        exact (hw1.trans (ite_eq_right hgt)).symm ▸ ⟨hxF, (ite_eq_right hngtR).symm⟩
  | some l =>
    obtain ⟨hloF, hloV⟩ := decodeLoBound_some_some hloD
    cases hiOpt with
    | none =>
      have hgtF : ¬(fcmpLeaf .gt .d x hiW = true) := fun hc =>
        Bool.false_ne_true (((hhiNone hhiD).symm ▸ hgtPinf).symm.trans hc)
      by_cases hlt : fcmpLeaf .lt .d x loW = true
      · have hw : w = loW := ite_eq_left hlt
        have hltR : f64ValRat x < l := hloV ▸ (fcmpLeaf_eq_rat_lt hxF hloF).mp hlt
        exact hw.symm ▸ ⟨hloF, hloV.trans (ite_eq_left hltR).symm⟩
      · have hw : w = x := (ite_eq_right hlt).trans (ite_eq_right hgtF)
        have hnltR : ¬(f64ValRat x < l) := fun hc =>
          hlt ((fcmpLeaf_eq_rat_lt hxF hloF).mpr (hloV.symm ▸ hc))
        exact hw.symm ▸ ⟨hxF, (ite_eq_right hnltR).symm⟩
    | some h =>
      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_some hhiD
      have hlh : l ≤ h := of_decide_eq_true hbox
      obtain ⟨hf, hv⟩ := ivClamp_finite_eq_ratClamp hxF hloF hhiF
      have heq : ratClamp l h (f64ValRat x) = optClamp (some l) (some h) (f64ValRat x) := by
        unfold ratClamp optClamp; dsimp only
        by_cases h1 : f64ValRat x < l
        · exact (ite_eq_left h1).trans
            ((ite_eq_right (Rat.not_lt.mpr hlh)).symm.trans
              (congrArg (fun z => if h < z then h else z) (ite_eq_left h1).symm))
        · exact (ite_eq_right h1).trans
            (congrArg (fun z => if h < z then h else z) (ite_eq_right h1).symm)
      exact ⟨hf, (hloV ▸ hhiV ▸ hv).trans heq⟩

/-- Generalized 1-Lipschitzness of `ratSoftAsym` in ALL 3 arguments `(lp, ln, x)`. -/
public theorem ratSoftAsym_lipschitz3 {lp1 ln1 x1 lp2 ln2 x2 : Rat}
    (h1 : 0 ≤ lp1 + ln1) (_h2 : 0 ≤ lp2 + ln2) :
    (ratSoftAsym lp1 ln1 x1 - ratSoftAsym lp2 ln2 x2).abs ≤
      (x1 - x2).abs +
        (if (lp1 - lp2).abs ≤ (ln1 - ln2).abs then (ln1 - ln2).abs else (lp1 - lp2).abs) := by
  let δl := if (lp1 - lp2).abs ≤ (ln1 - ln2).abs then (ln1 - ln2).abs else (lp1 - lp2).abs
  have hlp : (lp1 - lp2).abs ≤ δl := by
    dsimp only [δl]
    by_cases hc : (lp1 - lp2).abs ≤ (ln1 - ln2).abs
    · exact (ite_eq_left hc).symm ▸ hc
    · exact (ite_eq_right hc).symm ▸ Rat.le_refl
  have hln : (ln1 - ln2).abs ≤ δl := by
    dsimp only [δl]
    by_cases hc : (lp1 - lp2).abs ≤ (ln1 - ln2).abs
    · exact (ite_eq_left hc).symm ▸ Rat.le_refl
    · exact (ite_eq_right hc).symm ▸ Rat.le_of_lt (Rat.not_le.mp hc)
  have hδnn : 0 ≤ δl := r_tr (rat_abs_nonneg _) hlp
  have hsubLe : ∀ {a1 b1 a2 b2 : Rat}, 0 ≤ a2 + b2 → a2 - a1 ≤ δl → b1 - b2 ≤ δl →
      ratSoftAsym a1 b1 x2 - ratSoftAsym a2 b2 x2 ≤ δl := by
    intro a1 b1 a2 b2 h2 hlp' hln'
    have hge : x2 - a2 ≤ ratSoftAsym a2 b2 x2 := by
      unfold ratSoftAsym
      by_cases ha : a2 < x2
      · exact (ite_eq_left ha).symm ▸ Rat.le_refl
      · by_cases hb : x2 < -b2
        · have h1' : -a2 ≤ b2 := by
            have h' := r_ar (c := -a2) h2
            rwa [Rat.zero_add, Rat.add_comm a2 b2, Rat.add_assoc, Rat.add_neg_cancel,
              Rat.add_zero] at h'
          exact ((ite_eq_right ha).trans (ite_eq_left hb)).symm ▸
            (Rat.sub_eq_add_neg x2 a2).symm ▸ r_al h1'
        · exact ((ite_eq_right ha).trans (ite_eq_right hb)).symm ▸
            Rat.sub_right_le_iff_le_add.mpr ((Rat.zero_add a2).symm ▸ Rat.not_lt.mp ha)
    have hnnOr : 0 ≤ ratSoftAsym a2 b2 x2 ∨ ratSoftAsym a2 b2 x2 = x2 + b2 := by
      unfold ratSoftAsym
      by_cases ha : a2 < x2
      · exact Or.inl ((ite_eq_left ha).symm ▸ r_sub_nn (Rat.le_of_lt ha))
      · by_cases hb : x2 < -b2
        · exact Or.inr ((ite_eq_right ha).trans (ite_eq_left hb))
        · exact Or.inl (((ite_eq_right ha).trans (ite_eq_right hb)).symm ▸ Rat.le_refl)
    refine r_sub_le_of_le_add ?_
    by_cases ha1 : a1 < x2
    · have hEq : ratSoftAsym a1 b1 x2 = x2 - a1 := ite_eq_left ha1
      have hcan : x2 - a2 + (a2 - a1) = x2 - a1 := by
        rw [Rat.sub_eq_add_neg x2 a2, Rat.sub_eq_add_neg a2 a1, Rat.add_assoc x2 (-a2),
          ← Rat.add_assoc (-a2) a2, Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
      exact hEq.symm ▸ (hcan ▸ r_add_le hge hlp')
    · by_cases hb1 : x2 < -b1
      · have hEq : ratSoftAsym a1 b1 x2 = x2 + b1 := (ite_eq_right ha1).trans (ite_eq_left hb1)
        refine hEq.symm ▸ ?_
        rcases hnnOr with hnn | heq2
        · exact r_tr (Rat.neg_add_cancel b1 ▸ r_ar (c := b1) (Rat.le_of_lt hb1)) (r_an hnn hδnn)
        · have hcan : x2 + b2 + (b1 - b2) = x2 + b1 := by
            rw [Rat.sub_eq_add_neg b1 b2, Rat.add_comm b1 (-b2), Rat.add_assoc x2 b2,
              ← Rat.add_assoc b2 (-b2), Rat.add_neg_cancel, Rat.zero_add]
          exact heq2.symm ▸ (hcan ▸ r_al (c := x2 + b2) hln')
      · have hEq : ratSoftAsym a1 b1 x2 = 0 := (ite_eq_right ha1).trans (ite_eq_right hb1)
        refine hEq.symm ▸ ?_
        rcases hnnOr with hnn | heq2
        · exact r_an hnn hδnn
        · exact heq2.symm ▸ (Rat.add_assoc x2 b2 δl).symm ▸
            (Rat.neg_add_cancel b1 ▸ r_add_le (Rat.not_lt.mp hb1) (r_le_add_comm_of_sub hln'))
  have hlp' := rat_abs_le_iff.mp hlp
  have hln' := rat_abs_le_iff.mp hln
  have hl : (ratSoftAsym lp1 ln1 x2 - ratSoftAsym lp2 ln2 x2).abs ≤ δl :=
    rat_abs_le_iff.mpr
      ⟨r_neg_le_of_neg_le ((r_neg_sub _ _).symm ▸
        hsubLe h1 hlp'.2 (r_neg_sub ln1 ln2 ▸ r_neg_le_of_neg_le hln'.1)),
       hsubLe _h2 (r_neg_sub lp1 lp2 ▸ r_neg_le_of_neg_le hlp'.1) hln'.2⟩
  exact r_tr (r_tri_sub _ (ratSoftAsym lp1 ln1 x2) _)
    (r_add_le (ratSoftAsym_lipschitz (lp := lp1) (ln := ln1) (x := x1) (y := x2) h1) hl)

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
  refine ⟨hnewEq ▸ optClamp_sat hbox _, hnewEq.symm ▸ ?_⟩
  have hSubDiv : ∀ a b d : Rat, a / d - b / d = (a - b) / d := fun a b d => by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_sub_mul]
  have hAbsSubDiv : ∀ {a b m : Rat}, (a - b).abs ≤ m →
      (a / f64ValRat aJ - b / f64ValRat aJ).abs ≤ m / f64ValRat aJ := fun h => by
    rw [hSubDiv, r_abs_div_pos haPos]; exact rat_div_le_div_of_nonneg_right h haPos
  have hcl := optClamp_nonexpansive hbox (f64ValRat quotFl) (sEx / dEx)
  have hdivErr : (f64ValRat quotFl - f64ValRat numFl / f64ValRat aJ).abs ≤
      u64 * (f64ValRat numFl / f64ValRat aJ).abs + eta64 :=
    hquotEq.symm ▸ fdiv_mixedRnErr hnumF haF (Rat.ne_of_gt haPos) (hquotEq ▸ hquotF)
  have hnumAbs : (f64ValRat numFl).abs ≤ (1 + u64) * sC.abs := by
    have h2 := r_ar (c := sC.abs) hnumErr
    rw [show u64 * sC.abs + sC.abs = (1 + u64) * sC.abs by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at h2
    exact r_tr (r_tri_abs (f64ValRat numFl) sC) h2
  have hdiv1 : (f64ValRat numFl / f64ValRat aJ).abs ≤ (1 + u64) * sC.abs / f64ValRat aJ :=
    (r_abs_div_pos haPos).symm ▸ rat_div_le_div_of_nonneg_right hnumAbs haPos
  have hsDiff : (sC - sEx).abs ≤ δc + δl := by
    have hmax : (if (f64ValRat lp - lpEx).abs ≤ (f64ValRat ln - lnEx).abs
        then (f64ValRat ln - lnEx).abs else (f64ValRat lp - lpEx).abs) ≤ δl := by
      by_cases hc : (f64ValRat lp - lpEx).abs ≤ (f64ValRat ln - lnEx).abs
      · exact (ite_eq_left hc).symm ▸ hδln
      · exact (ite_eq_right hc).symm ▸ hδlp
    exact r_tr (ratSoftAsym_lipschitz3 (x1 := f64ValRat cJ) (x2 := gEx) hlam1 hlam2)
      (r_add_le hδc hmax)
  have hdiv4 : (sEx / f64ValRat aJ - sEx / dEx).abs ≤ sEx.abs * δa / (f64ValRat aJ * dEx) := by
    have hp := rat_mul_pos haPos hdPos
    have heq : sEx / f64ValRat aJ - sEx / dEx =
        sEx * (dEx - f64ValRat aJ) / (f64ValRat aJ * dEx) := by
      rw [← r_mul_div_mul_r (Rat.ne_of_gt haPos) (Rat.ne_of_gt hdPos),
        ← r_mul_div_mul_r (Rat.ne_of_gt hdPos) (Rat.ne_of_gt haPos),
        Rat.mul_comm dEx (f64ValRat aJ), hSubDiv, r_mul_sub]
    rw [heq, r_abs_div_pos hp, rat_abs_mul, ← r_neg_sub (f64ValRat aJ) dEx, rat_abs_neg]
    exact rat_div_le_div_of_nonneg_right (r_ml hδa (rat_abs_nonneg sEx)) hp
  have hu : u64 * (f64ValRat numFl / f64ValRat aJ).abs ≤
      (1 + u64) * u64 * sC.abs / f64ValRat aJ := by
    have heq : u64 * ((1 + u64) * sC.abs / f64ValRat aJ) =
        (1 + u64) * u64 * sC.abs / f64ValRat aJ := by
      rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm u64 (1 + u64)]
    exact heq ▸ r_ml hdiv1 r_u_nn
  have hsum := r_add_le (r_tr hdivErr (r_ar (c := eta64) hu))
    (r_tr (r_tri_sub _ (sC / f64ValRat aJ) _)
      (r_add_le (hAbsSubDiv hnumErr)
        (r_tr (r_tri_sub _ (sEx / f64ValRat aJ) _)
          (r_add_le (hAbsSubDiv hsDiff) hdiv4))))
  have hre : ∀ a b c d e : Rat, a + e + (b + (c + d)) = a + b + c + d + e := fun a b c d e => by
    rw [Rat.add_assoc a e, Rat.add_comm e, ← Rat.add_assoc a, ← Rat.add_assoc a b,
      ← Rat.add_assoc (a + b) c]
  exact r_tr hcl (r_tr (r_tri_sub _ (f64ValRat numFl / f64ValRat aJ) _) (hre _ _ _ _ _ ▸ hsum))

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

private theorem mixedRnErr_aux_bounds {y : Rat} {z : BitVec 64}
    (hmix : MixedRnErr u64 eta64 y (f64ValRat z)) (hy : y.abs ≤ pow2Z 800) :
    (f64ValRat z).abs < pow2Z 950 ∧
    (u64 * y.abs + eta64) + (2 * u64 * (f64ValRat z).abs + 2 * eta64) ≤
      4 * u64 * y.abs + 4 * eta64 := by
  unfold MixedRnErr at hmix
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * y.abs + eta64 := by
    have heq : u64 * y.abs + eta64 + y.abs = (1 + u64) * y.abs + eta64 := by
      rw [Rat.add_mul 1 u64 y.abs, Rat.one_mul, Rat.add_comm y.abs (u64 * y.abs),
        Rat.add_assoc (u64 * y.abs) y.abs eta64, Rat.add_comm y.abs eta64, ← Rat.add_assoc]
    exact r_tr (r_tri_abs (f64ValRat z) y) (heq ▸ r_ar (c := y.abs) hmix)
  refine ⟨?_, ?_⟩
  · have h2 : 2 * y.abs ≤ pow2Z 801 :=
      (pow2Z_add_one 800).symm ▸ r_ml hy (r_nle 0 2 rfl)
    have h3 : eta64 ≤ pow2Z 801 := by unfold eta64; exact pow2Z_le_of_le (by decide)
    have h5 : pow2Z 801 + pow2Z 801 = pow2Z 802 := (r_two_mul _).symm.trans (pow2Z_add_one 801).symm
    have h123 := r_add_le (r_tr (r_mr r_1pu_le2 (rat_abs_nonneg y)) h2) h3
    rw [h5] at h123
    exact r_le_lt (r_tr hzAbs h123) (pow2Z_lt_of_lt' (by decide))
  · have h2u1 : 2 * u64 ≤ 1 := r_tr (r_u_mul_le 2 1 1 rfl) (r_qle_n 1 1 1 rfl)
    have h23 : 2 * (1 + u64) ≤ 3 := by
      rw [Rat.mul_add, Rat.mul_one, ← r_nadd 2 1 3 rfl]; exact r_al h2u1
    have ha : 2 * u64 * ((1 + u64) * y.abs) ≤ 3 * u64 * y.abs := by
      have hm := r_mr h23 (r_mn r_u_nn (rat_abs_nonneg y))
      rw [Rat.mul_assoc 2 u64, ← Rat.mul_assoc u64 (1 + u64), Rat.mul_comm u64 (1 + u64),
        Rat.mul_assoc (1 + u64) u64, ← Rat.mul_assoc 2 (1 + u64), Rat.mul_assoc 3 u64]
      exact hm
    have h2u : 2 * u64 * (f64ValRat z).abs ≤ 3 * u64 * y.abs + eta64 :=
      r_tr (Rat.mul_add (2 * u64) _ eta64 ▸ r_ml hzAbs (r_mn (r_nle 0 2 rfl) r_u_nn))
        (r_add_le ha (r_le_one_mul h2u1 r_e_nn))
    have hsum := r_al (c := u64 * y.abs + eta64) (r_ar (c := 2 * eta64) h2u)
    have heq : u64 * y.abs + eta64 + (3 * u64 * y.abs + eta64 + 2 * eta64) =
        4 * u64 * y.abs + 4 * eta64 := by
      have h1 : u64 * y.abs + eta64 + (3 * u64 * y.abs + eta64) =
          (u64 * y.abs + 3 * u64 * y.abs) + (eta64 + eta64) := by
        rw [Rat.add_assoc (u64 * y.abs) eta64, ← Rat.add_assoc eta64 (3 * u64 * y.abs),
          Rat.add_comm eta64 (3 * u64 * y.abs), Rat.add_assoc (3 * u64 * y.abs) eta64,
          ← Rat.add_assoc (u64 * y.abs) (3 * u64 * y.abs)]
      have hu : u64 * y.abs + 3 * u64 * y.abs = 4 * u64 * y.abs := by
        rw [show u64 * y.abs = 1 * (u64 * y.abs) from (Rat.one_mul _).symm,
          Rat.mul_assoc 3 u64 y.abs, ← Rat.add_mul, r_nadd 1 3 4 rfl, ← Rat.mul_assoc]
      have he : eta64 + eta64 + 2 * eta64 = 4 * eta64 := by
        rw [← r_two_mul eta64, ← Rat.add_mul, r_nadd 2 2 4 rfl]
      rw [← Rat.add_assoc (u64 * y.abs + eta64), h1, Rat.add_assoc, hu, he]
    exact heq ▸ hsum

private theorem mixedRnErr_nextUp_le {y : Rat} {z : BitVec 64}
    (hzF : f64IsFinite z = true) (hmix : MixedRnErr u64 eta64 y (f64ValRat z))
    (hy : y.abs ≤ pow2Z 800) :
    f64IsFinite (ivNextUp z) = true ∧
    f64ValRat (ivNextUp z) ≤ y + 4 * u64 * y.abs + 4 * eta64 := by
  obtain ⟨hzLt950, herr⟩ := mixedRnErr_aux_bounds hmix hy
  obtain ⟨hf, hle⟩ := f64ValRat_ivNextUp_le hzF hzLt950
  have hzLe := r_le_add_comm_of_sub (rat_abs_le_iff.mp hmix).2
  have h1 := r_tr (Rat.add_assoc (f64ValRat z) _ _ ▸ hle)
    (r_ar (c := 2 * u64 * (f64ValRat z).abs + 2 * eta64) hzLe)
  rw [Rat.add_assoc y] at h1
  exact ⟨hf, (Rat.add_assoc y (4 * u64 * y.abs) (4 * eta64)).symm ▸ r_tr h1 (r_al herr)⟩

private theorem pow2Z800_lt_maxFinP : pow2Z 800 < f64ValRat ivMaxFinP :=
  r_le_lt (Rat.le_of_lt (pow2Z_lt_of_lt' (by decide : (800 : Int) < 900))) pow2Z_900_lt_maxFinP

private theorem four_u64_eta_nonneg (y : Rat) : 0 ≤ 4 * u64 * y.abs + 4 * eta64 :=
  r_an (r_mn (r_mn (r_nle 0 4 rfl) r_u_nn) (rat_abs_nonneg y)) (r_mn (r_nle 0 4 rfl) r_e_nn)

public theorem f64_add_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiTier2Spec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, f64_add_hi_body]
  fsteps_straight
  refine wp_join0_same_eb (P := ¬(f64IsFinite a = true ∧ f64IsFinite b = true))
    (fun J hJ => ?_) (fun _ hBad => ?_)
  · refine wp_jnz_split (fun haF0 => ?_) (fun haBad => ?_)
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (of_decide_eq_true haF0)
      clear haF0; fsteps_straight
      refine wp_jnz_split (fun hbF0 => ?_) (fun hbBad => ?_)
      · have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (of_decide_eq_true hbF0)
        clear hbF0; fsteps_straight
        refine wp_jnz_split (fun hbZ => ?_) (fun _ => ?_)
        · fsteps_straight
          have heq : f64ValRat a + f64ValRat b = f64ValRat a :=
            ((fcmpLeaf_eq_zero_iff hb).mp hbZ).symm ▸ Rat.add_zero _
          exact hQ a ⟨fun _ => ⟨ha, hb, by rw [heq]; exact Rat.le_refl⟩, fun _ _ _ => ⟨ha, by
            rw [heq, Rat.add_assoc]; exact r_le_add_r (four_u64_eta_nonneg _)⟩⟩
        · fsteps_straight
          refine wp_jnz_split (fun haZ => ?_) (fun _ => ?_)
          · fsteps_straight
            have heq : f64ValRat a + f64ValRat b = f64ValRat b :=
              ((fcmpLeaf_eq_zero_iff ha).mp haZ).symm ▸ Rat.zero_add _
            exact hQ b ⟨fun _ => ⟨ha, hb, by rw [heq]; exact Rat.le_refl⟩, fun _ _ _ => ⟨hb, by
              rw [heq, Rat.add_assoc]; exact r_le_add_r (four_u64_eta_nonneg _)⟩⟩
          · fsteps_straight; rename_i hRel
            refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
            obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
            have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact hQ (ivNextUp r) (hseq.symm ▸
              ⟨fun hrf => ⟨ha, hb, le_ivNextUp_of_nearestOrOverflow hno hrf⟩,
               fun _ _ hbd =>
                 let hfin :=
                   f64IsFinite_of_nearestOrOverflow_lt hno (r_le_lt hbd pow2Z800_lt_maxFinP)
                 mixedRnErr_nextUp_le hfin (fadd_mixedRnErr ha hb hfin) hbd⟩)
      · exact hJ fun h => absurd ((f64IsFinite_iff_expMask b).mp h.2) (of_decide_eq_false hbBad)
    · exact hJ fun h => absurd ((f64IsFinite_iff_expMask a).mp h.1) (of_decide_eq_false haBad)
  · fsteps_straight
    exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), fun ha hb _ => absurd ⟨ha, hb⟩ hBad⟩

public theorem f64_sub_lo_tier2_wp (Γ : Env) (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64SubLoTier2Spec xs m Q X → Func.wp Γ f64_sub_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, f64_sub_lo_body]
  fsteps_straight
  refine wp_join0_same_eb (P := ¬(f64IsFinite a = true ∧ f64IsFinite b = true))
    (fun J hJ => ?_) (fun _ hBad => ?_)
  · refine wp_jnz_split (fun haF0 => ?_) (fun haBad => ?_)
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (of_decide_eq_true haF0)
      clear haF0; fsteps_straight
      refine wp_jnz_split (fun hbF0 => ?_) (fun hbBad => ?_)
      · have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (of_decide_eq_true hbF0)
        clear hbF0; fsteps_straight
        refine wp_jnz_split (fun hbZ => ?_) (fun _ => ?_)
        · fsteps_straight
          have heq : f64ValRat a - f64ValRat b = f64ValRat a := by
            rw [(fcmpLeaf_eq_zero_iff hb).mp hbZ, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
          exact hQ a ⟨fun _ => ⟨ha, hb, by rw [heq]; exact Rat.le_refl⟩, fun _ _ _ => ⟨ha, by
            rw [heq]; exact r_sub_le_self (four_u64_eta_nonneg _)⟩⟩
        · fsteps_straight
          refine wp_jnz_split (fun haZ => ?_) (fun _ => ?_)
          · fsteps_straight
            have heq : f64ValRat a - f64ValRat b = f64ValRat (b ^^^ 9223372036854775808#64) := by
              rw [(fcmpLeaf_eq_zero_iff ha).mp haZ, Rat.sub_eq_add_neg, Rat.zero_add,
                ← f64ValRat_neg]
            exact hQ _ ⟨fun _ => ⟨ha, hb, heq ▸ Rat.le_refl⟩, fun _ _ _ =>
              ⟨(f64IsFinite_fneg b).symm ▸ hb, heq.symm ▸ r_sub_le_self (four_u64_eta_nonneg _)⟩⟩
          · fsteps_straight; rename_i hRel
            refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
            obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
            have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            refine hQ (ivNextDn r) (hseq.symm ▸
              ⟨fun hrf => ⟨ha, hb, ivNextDn_le_of_nearestOrOverflow hno hrf⟩, fun _ _ hbd => ?_⟩)
            have hfin := f64IsFinite_of_nearestOrOverflow_lt hno (r_le_lt hbd pow2Z800_lt_maxFinP)
            have hmix := fsub_mixedRnErr ha hb hfin
            obtain ⟨hzLt950, herr⟩ := mixedRnErr_aux_bounds hmix hbd
            obtain ⟨hf, hge⟩ := f64ValRat_ivNextDn_ge hfin hzLt950
            have hzGe : f64ValRat a - f64ValRat b -
                (u64 * (f64ValRat a - f64ValRat b).abs + eta64) ≤ f64ValRat (f64Sub a b) :=
              Rat.sub_right_le_iff_le_add.mpr (r_le_add_comm_of_sub
                (r_neg_sub _ _ ▸ r_neg_le_of_neg_le (rat_abs_le_iff.mp hmix).1))
            have h1 : f64ValRat a - f64ValRat b - (4 * u64 * (f64ValRat a - f64ValRat b).abs +
                4 * eta64) ≤ f64ValRat (f64Sub a b) -
                (2 * u64 * (f64ValRat (f64Sub a b)).abs + 2 * eta64) := by
              have hsub2 := r_sub_le hzGe
                (Rat.le_refl (a := 2 * u64 * (f64ValRat (f64Sub a b)).abs + 2 * eta64))
              have hre : ∀ x p q : Rat, x - p - q = x - (p + q) := fun x p q => by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.neg_add,
                  ← Rat.sub_eq_add_neg]
              rw [hre] at hsub2
              exact r_tr (r_sub_le Rat.le_refl herr) hsub2
            exact ⟨hf, r_tr h1 hge⟩
      · exact hJ fun h => absurd ((f64IsFinite_iff_expMask b).mp h.2) (of_decide_eq_false hbBad)
    · exact hJ fun h => absurd ((f64IsFinite_iff_expMask a).mp h.1) (of_decide_eq_false haBad)
  · fsteps_straight
    exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), fun ha hb _ => absurd ⟨ha, hb⟩ hBad⟩

public theorem f64_mul_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiTier2Spec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, f64_mul_hi_body]
  fsteps_straight
  refine wp_join0_same_eb (P := ¬(f64IsFinite a = true ∧ f64IsFinite b = true))
    (fun J hJ => ?_) (fun _ hBad => ?_)
  · refine wp_jnz_split (fun haF0 => ?_) (fun haBad => ?_)
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (of_decide_eq_true haF0)
      clear haF0; fsteps_straight
      refine wp_jnz_split (fun hbF0 => ?_) (fun hbBad => ?_)
      · have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (of_decide_eq_true hbF0)
        clear hbF0; fsteps_straight
        refine wp_jnz_split (fun haZ => ?_) (fun _ => ?_)
        · fsteps_straight
          have heq : f64ValRat a * f64ValRat b = f64ValRat 0#64 :=
            ((congrArg (· * _) ((fcmpLeaf_eq_zero_iff ha).mp haZ)).trans (Rat.zero_mul _)).trans
              f64ValRat_zero.symm
          exact hQ 0#64 ⟨fun _ => ⟨ha, hb, heq ▸ Rat.le_refl⟩, fun _ _ _ => ⟨f64IsFinite_zero,
            heq.symm ▸ (Rat.add_assoc (f64ValRat 0#64) _ _).symm ▸
              r_le_add_r (four_u64_eta_nonneg _)⟩⟩
        · fsteps_straight
          refine wp_jnz_split (fun hbZ => ?_) (fun _ => ?_)
          · fsteps_straight
            have heq : f64ValRat a * f64ValRat b = f64ValRat 0#64 :=
              ((congrArg (_ * ·) ((fcmpLeaf_eq_zero_iff hb).mp hbZ)).trans (Rat.mul_zero _)).trans
                f64ValRat_zero.symm
            exact hQ 0#64 ⟨fun _ => ⟨ha, hb, heq ▸ Rat.le_refl⟩, fun _ _ _ => ⟨f64IsFinite_zero,
              heq.symm ▸ (Rat.add_assoc (f64ValRat 0#64) _ _).symm ▸
                r_le_add_r (four_u64_eta_nonneg _)⟩⟩
          · fsteps_straight; rename_i hRel
            refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
            obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
            have hseq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact hQ (ivNextUp r) (hseq.symm ▸
              ⟨fun hrf => ⟨ha, hb, le_ivNextUp_of_nearestOrOverflow hno hrf⟩,
               fun _ _ hbd =>
                 let hfin :=
                   f64IsFinite_of_nearestOrOverflow_lt hno (r_le_lt hbd pow2Z800_lt_maxFinP)
                 mixedRnErr_nextUp_le hfin (fmul_mixedRnErr ha hb hfin) hbd⟩)
      · exact hJ fun h => absurd ((f64IsFinite_iff_expMask b).mp h.2) (of_decide_eq_false hbBad)
    · exact hJ fun h => absurd ((f64IsFinite_iff_expMask a).mp h.1) (of_decide_eq_false haBad)
  · fsteps_straight
    exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), fun ha hb _ => absurd ⟨ha, hb⟩ hBad⟩

public theorem f64_div_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64DivHiTier2Spec xs m Q X → Func.wp Γ f64_div_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, f64_div_hi_body]
  fsteps_straight
  refine wp_join0_same_eb (P := ¬(f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0))
    (fun J hJ => ?_) (fun _ hBad => ?_)
  · refine wp_jnz_split (fun haF0 => ?_) (fun haBad => ?_)
    · have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (of_decide_eq_true haF0)
      clear haF0; fsteps_straight
      refine wp_jnz_split (fun hbF0 => ?_) (fun hbBad => ?_)
      · have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (of_decide_eq_true hbF0)
        clear hbF0; fsteps_straight
        refine wp_jnz_split (fun hbZ => ?_) (fun hbNZ => ?_)
        · exact hJ fun h => h.2.2 ((fcmpLeaf_eq_zero_iff hb).mp hbZ)
        · have hb0 : f64ValRat b ≠ 0 := fun h0 =>
            Bool.false_ne_true (hbNZ.symm.trans ((fcmpLeaf_eq_zero_iff hb).mpr h0))
          clear hbNZ; fsteps_straight
          refine wp_jnz_split (fun haZ => ?_) (fun _ => ?_)
          · fsteps_straight
            have heq : f64ValRat a / f64ValRat b = f64ValRat 0#64 :=
              ((congrArg (· / _) ((fcmpLeaf_eq_zero_iff ha).mp haZ)).trans
                ((Rat.div_def 0 _).trans (Rat.zero_mul _))).trans f64ValRat_zero.symm
            exact hQ 0#64 ⟨fun _ => ⟨ha, hb, hb0, heq ▸ Rat.le_refl⟩, fun _ _ _ _ =>
              ⟨f64IsFinite_zero, heq.symm ▸ (Rat.add_assoc (f64ValRat 0#64) _ _).symm ▸
                r_le_add_r (four_u64_eta_nonneg _)⟩⟩
          · fsteps_straight; rename_i hRel
            refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
            obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
            have hseq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact hQ (ivNextUp r) (hseq.symm ▸
              ⟨fun hrf => ⟨ha, hb, hb0, le_ivNextUp_of_nearestOrOverflow hno hrf⟩,
               fun _ _ _ hbd =>
                 let hfin :=
                   f64IsFinite_of_nearestOrOverflow_lt hno (r_le_lt hbd pow2Z800_lt_maxFinP)
                 mixedRnErr_nextUp_le hfin (fdiv_mixedRnErr ha hb hb0 hfin) hbd⟩)
      · exact hJ fun h => absurd ((f64IsFinite_iff_expMask b).mp h.2.1) (of_decide_eq_false hbBad)
    · exact hJ fun h => absurd ((f64IsFinite_iff_expMask a).mp h.1) (of_decide_eq_false haBad)
  · fsteps_straight
    exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide),
      fun ha hb hbNe _ => absurd ⟨ha, hb, hbNe⟩ hBad⟩

public theorem f64_sqrt_hi_tier2_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiTier2Spec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, f64_sqrt_hi_body]
  fsteps_straight
  refine wp_join0_same_eb (P := ¬(f64IsFinite x = true ∧ 0 ≤ f64ValRat x))
    (fun J hJ => ?_) (fun _ hBad => ?_)
  · refine wp_jnz_split (fun hxF0 => ?_) (fun hxBad => ?_)
    · have hx : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (of_decide_eq_true hxF0)
      clear hxF0; fsteps_straight
      refine wp_jnz_split (fun hxLt => ?_) (fun hxNotLt => ?_)
      · exact hJ fun h => absurd (r_le_lt h.2 ((fcmpLeaf_lt_zero_iff hx).mp hxLt)) r_lt_irrefl
      · have hxNN : 0 ≤ f64ValRat x := Rat.not_lt.mp fun hlt =>
          Bool.false_ne_true (hxNotLt.symm.trans ((fcmpLeaf_lt_zero_iff hx).mpr hlt))
        clear hxNotLt; fsteps_straight
        refine wp_jnz_split (fun hxZ => ?_) (fun _ => ?_)
        · fsteps_straight
          have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hxZ
          have hzSq : ratSq (f64ValRat 0#64) = 0 := f64ValRat_zero.symm ▸ Rat.zero_mul 0
          have h0le0 : f64ValRat x ≤ ratSq (f64ValRat 0#64) :=
            hx0.symm ▸ hzSq.symm ▸ Rat.le_refl
          exact hQ 0#64
            ⟨fun _ => ⟨hx, hx0.symm ▸ Rat.le_refl, f64ValRat_zero.symm ▸ Rat.le_refl, h0le0⟩,
             fun _ _ _ => ⟨f64IsFinite_zero, f64ValRat_zero.symm ▸ Rat.le_refl, h0le0,
              hzSq.symm ▸ hx0.symm ▸ (Rat.mul_zero 3).symm ▸ (Rat.zero_add 1).symm ▸
                r_nle 0 1 rfl⟩⟩
        · fsteps_straight; rename_i hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          obtain ⟨hnan, hrFin⟩ := fsqrt_finite_of_nonneg hx hxNN
          have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
          obtain ⟨hrNN, _, hupSq⟩ := sqrt_bracket_rat hx hxNN hrFin
          have hrNotNan := isFloatNaN_of_f64IsFinite_true hrFin
          refine hQ (ivNextUp r) ⟨fun hhiFin => ?_, fun _ _ hxLe => hreq.symm ▸
            f64SqrtHi_ratSq_le hx hxNN hxLe⟩
          have hupFin : f64IsFinite (f64NextUp (f64Sqrt x)) = true :=
            (f64IsFinite_ivNextUp (f64Sqrt x) hrNotNan) ▸ (hreq ▸ hhiFin)
          have hval : f64ValRat (ivNextUp r) = f64ValRat (f64NextUp (f64Sqrt x)) :=
            (congrArg (fun z => f64ValRat (ivNextUp z)) hreq).trans
              (ivNextUp_valRat_eq_f64NextUp (f64Sqrt x) hrNotNan)
          exact ⟨hx, hxNN, hval.symm ▸ r_tr hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin)),
            hval.symm ▸ hupSq hupFin⟩
    · exact hJ fun h => absurd ((f64IsFinite_iff_expMask x).mp h.1) (of_decide_eq_false hxBad)
  · fsteps_straight
    exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), fun hx hxNN _ => absurd ⟨hx, hxNN⟩ hBad⟩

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
