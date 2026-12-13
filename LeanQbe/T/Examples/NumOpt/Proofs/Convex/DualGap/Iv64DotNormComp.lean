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
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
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
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure FMA & Vector-Add Overflow-Free Finiteness Lemmas -/

private theorem ratPow_one_add_u64_le_5_4_dn {k : Nat} (hk : k ≤ bwenMaxDim) :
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
  have hle := Rat.le_trans hgam hdiv; grind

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
  congr 1
  · congr 1; omega
  · omega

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
  have hltMax := pow2Z_le_lt_maxFinP_1000 hbd (by omega)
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
          · omega
          · have hge := Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)
            have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
        · have hge := Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)
          have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
      have hprodEq : f64ValRat a * f64ValRat b + f64ValRat c =
          signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) := by
        rw [← hva, ← hvb, ← hvc, signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
      have hx_eq : ((ma * mb : Nat) : Rat) * pow2Z (ea + eb) =
          (f64ValRat a * f64ValRat b + f64ValRat c).abs := by
        rw [hprodEq, rat_abs_mul]
        have hsr : (signRat (sa * sb)).abs = 1 := by cases sa <;> cases sb <;> decide
        have hnn : 0 ≤ ((ma * mb : Nat) : Rat) * pow2Z (ea + eb) :=
          Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _))
        rw [hsr, rat_abs_eq, ite_eq_left hnn]; grind
      unfold UnpackedFloat.fma at hfinF
      obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := sa * sb) (acc := .exact)
        hle (x := (f64ValRat a * f64ValRat b + f64ValRat c).abs)
        (by unfold AccBracket; exact hx_eq.symm) hfinF
      grind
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
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have : pow2Z ((ea + eb - se).toNat : Int) * pow2Z se = pow2Z (ea + eb) := by
            rw [← pow2Z_add]; congr 1; dsimp only [se]; omega
          grind
        have h2 : ((mc <<< (ec - se).toNat : Nat) : Rat) * pow2Z se =
            (mc : Rat) * pow2Z ec := by
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have : pow2Z ((ec - se).toNat : Int) * pow2Z se = pow2Z ec := by
            rw [← pow2Z_add]; congr 1; dsimp only [se]; omega
          grind
        calc (signRat (sa * sb) * (((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) +
              signRat sc * ((mc <<< (ec - se).toNat : Nat) : Rat)) * pow2Z se
            = signRat (sa * sb) *
                ((((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) * pow2Z se) +
              signRat sc * (((mc <<< (ec - se).toNat : Nat) : Rat) * pow2Z se) := by grind
          _ = signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) +
              signRat sc * ((mc : Rat) * pow2Z ec) := by rw [h1, h2]
          _ = _ := by rw [signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
      unfold UnpackedFloat.normalize at hfinF
      generalize hcmp : compare mant 0 = ord at hfinF
      cases ord with
      | eq => rw [(pack_zero_props _).1] at hfinF; cases hfinF
      | lt =>
        have hmpos : 0 < (-mant).toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp
          split at hcmp
          · omega
          · split at hcmp <;> cases hcmp
        let te := min se (Format.binary64.targetExponent (totalExponent (-mant).toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .negative
              ((-mant).toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy_loc .negative (-mant).toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent ((-mant).toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : ((-mant).toNat <<< sh).log2 = (-mant).toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : (((-mant).toNat <<< sh : Nat) : Rat) * pow2Z te =
            -(f64ValRat a * f64ValRat b + f64ValRat c) := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hnegm : (((-mant).toNat : Nat) : Rat) = -(mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_neg]
          grind
        obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := .negative) (acc := .exact)
          hte_le (x := -(f64ValRat a * f64ValRat b + f64ValRat c))
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        rw [rat_abs_eq] at hltMax; split at hltMax <;> grind
      | gt =>
        have hmpos : 0 < mant.toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp
          split at hcmp
          · cases hcmp
          · split at hcmp
            · cases hcmp
            · omega
        let te := min se (Format.binary64.targetExponent (totalExponent mant.toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .positive
              (mant.toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy_loc .positive mant.toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent (mant.toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : (mant.toNat <<< sh).log2 = mant.toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : ((mant.toNat <<< sh : Nat) : Rat) * pow2Z te =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hposm : ((mant.toNat : Nat) : Rat) = (mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
          grind
        obtain ⟨_, hge⟩ := roundWithAccuracy_overflow_bound (s := .positive) (acc := .exact)
          hte_le (x := f64ValRat a * f64ValRat b + f64ValRat c)
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        rw [rat_abs_eq] at hltMax; split at hltMax <;> grind

private def EntBounds (as bs : List (BitVec 64)) (n : Nat) (A B : Rat) : Prop :=
  1 ≤ n ∧ n ≤ bwenMaxDim ∧ 0 ≤ A ∧ 0 ≤ B ∧ (n : Rat) * A * B ≤ pow2Z 870 ∧
  ∀ i : Fin n,
    f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A ∧
    f64IsFinite (bs.getD i.val 0#64) = true ∧ (f64ValRat (bs.getD i.val 0#64)).abs ≤ B

private theorem rangeFold_le_const (f : Nat → Rat) (C : Rat) :
    ∀ m : Nat, (∀ k < m, f k ≤ C) → rangeFold f m ≤ (m : Rat) * C
  | 0, _ => by simp [rangeFold_zero]
  | m + 1, h => by
    rw [rangeFold_succ, Rat.natCast_add]
    have ih := rangeFold_le_const f C m (fun k hk => h k (by omega))
    have hm := h m (by omega)
    grind

private theorem entBounds_n_eta_le {n : Nat} (hnM : n ≤ bwenMaxDim) :
    (n : Rat) * eta64 ≤ pow2Z 870 := by
  have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hm := Rat.mul_le_mul_of_nonneg_right h20 (Rat.le_of_lt eta64_pos)
  have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
    unfold eta64; rw [← pow2Z_add]; rfl
  have hle := pow2Z_le_of_le (show (-1055 : Int) ≤ 870 by omega)
  grind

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
  have hqLe : q ≤ n := by
    have : L * q = i.toNat := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hiMod)
    have : q ≤ L * q := Nat.le_mul_of_pos_left q hLpos
    omega
  have hpow : ratPow (1 + u64) depth ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4_dn (by omega)
  let fa (k : Nat) : Rat := f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hfaBd : ∀ k < q, (fa (L * k + l.val)).abs ≤ A * B := fun k hk => by
    have hidx : L * k + l.val < n := by
      have h1 : L * (k + 1) ≤ L * q := Nat.mul_le_mul_left L hk
      have h2 : L * q = i.toNat := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hiMod)
      have := l.isLt; rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have he := hE ⟨L * k + l.val, hidx⟩
    dsimp only [fa]; rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
  have hSumA : rangeFold (fun k => (fa (L * k + l.val)).abs) q ≤ (q : Rat) * (A * B) :=
    rangeFold_le_const _ (A * B) q hfaBd
  have hSumE := rangeFold_abs_le_sum (fun k => fa (L * k + l.val)) q
  have hqAB : (q : Rat) * (A * B) ≤ pow2Z 870 := by
    have hqR : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hqLe
    have hm := Rat.mul_le_mul_of_nonneg_right hqR (Rat.mul_nonneg hA0 hB0)
    grind
  have hqEta : (q : Rat) * eta64 ≤ pow2Z 870 := by
    have hqR : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hqLe
    have hm := Rat.mul_le_mul_of_nonneg_right hqR (Rat.le_of_lt eta64_pos)
    exact Rat.le_trans hm (entBounds_n_eta_le hnM)
  have hcEta : c * eta64 ≤ (5 / 4) * pow2Z 870 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hpow (Rat.natCast_nonneg (a := q))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcLe hm1) (Rat.le_of_lt eta64_pos)
    grind
  have htri := rat_abs_add_le
    (f64ValRat (laneVal l) - rangeFold (fun k => fa (L * k + l.val)) q)
    (rangeFold (fun k => fa (L * k + l.val)) q)
  rw [show f64ValRat (laneVal l) - rangeFold (fun k => fa (L * k + l.val)) q +
      rangeFold (fun k => fa (L * k + l.val)) q = f64ValRat (laneVal l) by grind] at htri
  have hmP := Rat.mul_le_mul_of_nonneg_right hpow hSumE.1
  have := pow2Z_pos 870
  grind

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
    have h873 : pow2Z 873 = 8 * pow2Z 870 := by
      rw [show (873 : Int) = 872 + 1 by omega, pow2Z_add_one,
          show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (873 : Int) ≤ 950 by omega)
    have := pow2Z_pos 870; grind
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
    have h873 : pow2Z 873 = 8 * pow2Z 870 := by
      rw [show (873 : Int) = 872 + 1 by omega, pow2Z_add_one,
          show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (873 : Int) ≤ 950 by omega)
    have := pow2Z_pos 870; grind
  have hf := f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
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
  have hdepth : i.toNat / 2 ^ (d + 1) ≤ n := Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hAB : A * B ≤ pow2Z 870 := by
    have hSbd := hEnt.2.2.2.2.1
    have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hEnt.1
    have hm := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg hEnt.2.2.1 hEnt.2.2.2.1)
    grind
  have hiMod := hInv.2.2.1
  have hstepLe : i.toNat + 2 ^ (d + 1) ≤ nL := by
    have h1 : i.toNat / 2 ^ (d + 1) * 2 ^ (d + 1) = i.toNat :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hiMod)
    have h2 : nL / 2 ^ (d + 1) * 2 ^ (d + 1) = nL :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnLMod)
    have hq : i.toNat / 2 ^ (d + 1) + 1 ≤ nL / 2 ^ (d + 1) := by
      by_cases hlt : i.toNat / 2 ^ (d + 1) < nL / 2 ^ (d + 1)
      · omega
      · exfalso
        have hge := Nat.mul_le_mul_right (2 ^ (d + 1)) (Nat.le_of_not_lt hlt)
        omega
    have hm := Nat.mul_le_mul_right (2 ^ (d + 1)) hq
    rw [Nat.add_mul, Nat.one_mul, h1, h2] at hm; exact hm
  have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  intro l
  dsimp only [pairLane]
  split
  · rename_i hl
    have hidx : i.toNat + l.val < n := by have := l.isLt; omega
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
    have hl2 : l.val - 2 ^ d < 2 ^ d := by have := l.isLt; omega
    have hidx : i.toNat + 2 ^ d + (l.val - 2 ^ d) < n := by have := l.isLt; omega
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
  have hdepth : i.toNat / 2 ^ d ≤ n := Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hAB : A * B ≤ pow2Z 870 := by
    have hSbd := hEnt.2.2.2.2.1
    have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hEnt.1
    have hm := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg hEnt.2.2.1 hEnt.2.2.2.1)
    grind
  have hiMod := hInv.2.2.1
  have hstepLe : i.toNat + 2 ^ d ≤ nL := by
    have h1 : i.toNat / 2 ^ d * 2 ^ d = i.toNat :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hiMod)
    have h2 : nL / 2 ^ d * 2 ^ d = nL :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnLMod)
    have hq : i.toNat / 2 ^ d + 1 ≤ nL / 2 ^ d := by
      by_cases hlt : i.toNat / 2 ^ d < nL / 2 ^ d
      · omega
      · exfalso; have hge := Nat.mul_le_mul_right (2 ^ d) (Nat.le_of_not_lt hlt); omega
    have hm := Nat.mul_le_mul_right (2 ^ d) hq
    rw [Nat.add_mul, Nat.one_mul, h1, h2] at hm; exact hm
  intro l
  have hidx : i.toNat + l.val < n := by have := l.isLt; omega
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
    Nat.le_trans (Nat.div_le_self _ _) (by have := hInv.2.1; omega)
  have hAbs := vecFmaTree_lane_abs_le hEnt hnL hdepth hInv hFin
  have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  intro l
  let l0 : Fin (2 ^ (k + 1)) := ⟨l.val, by have := l.isLt; omega⟩
  let l1 : Fin (2 ^ (k + 1)) := ⟨l.val + 2 ^ k, by have := l.isLt; omega⟩
  have hf0 : f64IsFinite (lane k v0 l.val) = true := by
    have := hFin l0; dsimp only [pairLane, l0] at this; simp only [l.isLt, ↓reduceIte] at this
    exact this
  have hf1 : f64IsFinite (lane k v1 l.val) = true := by
    have := hFin l1; dsimp only [pairLane, l1] at this
    have hnot : ¬(l.val + 2 ^ k < 2 ^ k) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at this; exact this
  have hb0 : (f64ValRat (lane k v0 l.val)).abs ≤ 4 * pow2Z 870 := by
    have := hAbs l0; dsimp only [pairLane, l0] at this; simp only [l.isLt, ↓reduceIte] at this
    exact this
  have hb1 : (f64ValRat (lane k v1 l.val)).abs ≤ 4 * pow2Z 870 := by
    have := hAbs l1; dsimp only [pairLane, l1] at this
    have hnot : ¬(l.val + 2 ^ k < 2 ^ k) := by omega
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
  have hAbs4 := vecFmaTree_lane_abs_le hEnt hnL (by omega) hInv hFin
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
    rw [show f64ValRat z - (f64ValRat x + f64ValRat y) + (f64ValRat x + f64ValRat y) =
      f64ValRat z by grind] at htri1
    have htri2 := rat_abs_add_le (f64ValRat x) (f64ValRat y)
    have hu : u64 ≤ (1 : Rat) / 4 := by
      unfold u64; have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
        rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
      rw [h4]; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right hu (rat_abs_nonneg (f64ValRat x + f64ValRat y))
    have := pow2Z_pos 870; grind
  have h01Bd := hAbsAdd _ _ _ (hFin ⟨0, by decide⟩) (hFin ⟨1, by decide⟩) h01F h01Eq
    (hAbs4 ⟨0, by decide⟩) (hAbs4 ⟨1, by decide⟩)
  have h23Bd := hAbsAdd _ _ _ (hFin ⟨2, by decide⟩) (hFin ⟨3, by decide⟩) h23F h23Eq
    (hAbs4 ⟨2, by decide⟩) (hAbs4 ⟨3, by decide⟩)
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow h01F h23F
  have habs : (f64ValRat s01 + f64ValRat s23).abs ≤ pow2Z 950 := by
    have htri := rat_abs_add_le (f64ValRat s01) (f64ValRat s23)
    have h875 : pow2Z 875 = 32 * pow2Z 870 := by
      rw [show (875 : Int) = 874 + 1 by omega, pow2Z_add_one,
          show (874 : Int) = 873 + 1 by omega, pow2Z_add_one,
          show (873 : Int) = 872 + 1 by omega, pow2Z_add_one,
          show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (875 : Int) ≤ 950 by omega)
    have := pow2Z_pos 870; grind
  have hf := f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
  exact (floatResultRel_eq_pack_of_res_not_nan hRes hnan) ▸ hf

private theorem fmaTail_step_fin {n : Nat} {as bs : List (BitVec 64)} {A B : Rat}
    {s s' k : BitVec 64}
    (hEnt : EntBounds as bs n A B) (hkLt : k.toNat < n)
    (hInv : FmaTailInv as bs n s k) (hsF : f64IsFinite s = true)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD k.toNat 0#64)) (unpackFloat .d (bs.getD k.toNat 0#64))
      (unpackFloat .d s)) s') :
    f64IsFinite s' = true := by
  rcases hEnt with ⟨hn1, hnM, hA0, hB0, hSbd, hE⟩
  obtain ⟨_, d, c, hdLe, hcLe, herr⟩ := hInv.2 hsF
  have hkLe := hInv.1
  have hpow : ratPow (1 + u64) d ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4_dn (by omega)
  let fa (idx : Nat) : Rat := f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)
  have hfaBd : ∀ j < k.toNat, (fa j).abs ≤ A * B := fun j hj => by
    have he := hE ⟨j, by omega⟩
    dsimp only [fa]; rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) he.2.1 he.2.2.2
  have hSumA : rangeFold (fun j => (fa j).abs) k.toNat ≤ (k.toNat : Rat) * (A * B) :=
    rangeFold_le_const _ (A * B) k.toNat hfaBd
  have hSumE := rangeFold_abs_le_sum fa k.toNat
  have hkR : (k.toNat : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hkLe
  have hkAB : (k.toNat : Rat) * (A * B) ≤ pow2Z 870 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hkR (Rat.mul_nonneg hA0 hB0); grind
  have hkEta : (k.toNat : Rat) * eta64 ≤ pow2Z 870 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hkR (Rat.le_of_lt eta64_pos))
      (entBounds_n_eta_le hnM)
  have hcEta : c * eta64 ≤ (5 / 4) * pow2Z 870 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hpow (Rat.natCast_nonneg (a := k.toNat))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcLe hm1) (Rat.le_of_lt eta64_pos)
    grind
  have htri := rat_abs_add_le (f64ValRat s - rangeFold fa k.toNat) (rangeFold fa k.toNat)
  rw [show f64ValRat s - rangeFold fa k.toNat + rangeFold fa k.toNat = f64ValRat s by grind] at htri
  have hmP := Rat.mul_le_mul_of_nonneg_right hpow hSumE.1
  have hsBd : (f64ValRat s).abs ≤ 4 * pow2Z 870 := by have := pow2Z_pos 870; grind
  have hAB : A * B ≤ pow2Z 870 := by
    have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.mul_nonneg hA0 hB0); grind
  have he := hE ⟨k.toNat, hkLt⟩
  exact fma_rel_finite_of_bound he.1 he.2.2.1 hsF hA0 hB0 hAB he.2.1 he.2.2.2 hsBd hsRel

private theorem fmaTailInv_step_comp {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hInv : FmaTailInv as bs n s i)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1) := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hi1]; omega, fun hs'F => ?_⟩
  rw [hi1]
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hsRel hs'F).2
  obtain ⟨haF, hbF, hsF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hs'F)
  obtain ⟨hfinPrev, d0, c0, hd0, hc0, herr0⟩ := hInv.2 hsF
  refine ⟨fun k hk => if h : k < i.toNat then hfinPrev k h else by
      have hkEq : k = i.toNat := by omega
      rw [hkEq]; exact ⟨haF, hbF⟩, d0 + 1, (1 + u64) * c0 + 1, by omega, ?_, ?_⟩
  · have h1 : 1 ≤ ratPow (1 + u64) (d0 + 1) := by
      have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (d0 + 1))
      rwa [ratPow_zero] at this
    have h2 := Rat.mul_le_mul_of_nonneg_left hc0 (by have := u64_pos; grind : 0 ≤ 1 + u64)
    rw [show (1 + u64) * ((i.toNat : Rat) * ratPow (1 + u64) d0) =
        (i.toNat : Rat) * ratPow (1 + u64) (d0 + 1) by rw [ratPow_succ]; grind] at h2
    rw [Rat.natCast_add]; grind
  · have hba := rangeFold_abs_le_sum
      (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) i.toNat
    have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hba.1 hba.2 herr0
      (hsEq ▸ ffma_mixedRnErr haF hbF hsF (hsEq ▸ hs'F))
    rw [rangeFold_succ, rangeFold_succ]
    exact hstep

/-! ## 2. 3-Tier `iv_dot_and_norm_f64` Completeness WP Proofs -/

private theorem pairLane_zeroV8_comp :
    pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0) (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hl => omega

private theorem pairLane_zeroV4_comp :
    pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => omega

private theorem vecFmaNonneg_zeroV8_comp : VecFmaNonneg 3 (((0, 0), 0, 0), (0, 0), 0, 0) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact f64IsNonnegOrPosInfOrNaN_zero
    | _ + 8, hl => omega

private theorem vecFmaNonneg_zeroV4_comp : VecFmaNonneg 2 ((0, 0), 0, 0) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsNonnegOrPosInfOrNaN_zero
    | _ + 4, hl => omega

private theorem vecFmaNonneg_unpair_comp {k : Nat} {v : Val (Ty.vec (k + 1) f64)}
    (hv : VecFmaNonneg (k + 1) v) : VecFmaNonneg k v.1 ∧ VecFmaNonneg k v.2 :=
  ⟨fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simpa [lane, l.isLt] using hv ⟨l.val, by omega⟩,
   fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := by omega
    simpa [lane, hnot, Nat.add_sub_cancel_left] using hv ⟨2 ^ k + l.val, by omega⟩⟩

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
  · have hnot : isFloatNaN .d sNew = false := by cases hb : isFloatNaN .d sNew <;> simp_all
    rw [(floatResultRel_eq_pack_of_not_nan hRel hnot).2]
    exact f64Fma_self_nonneg_closed a hsOld

private c0_subexpr! ivDotAndNormCompTier1Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormCompTier2Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormCompTier3Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hnM := hEntS.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn16Eq : (n.toNat &&& 18446744073709551600) = n.toNat - n.toNat % 16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  sym =>
    fsteps_nogrp
    ftactic =>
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
          sym => fsteps_nogrp; tactic =>
            rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
                (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8_comp]
            exact ⟨vecFmaDotInv_init (by decide) as bs n16,
              vecFmaDotInv_init (by decide) as as n16,
              fun _ => f64IsFinite_zero, fun _ => f64IsFinite_zero,
              vecFmaNonneg_zeroV8_comp, vecFmaNonneg_zeroV8_comp⟩)
        (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn0, hnn1⟩
      have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
      have hiMul : i.toNat = 16 * (i.toNat / 16) := by omega
      have hn16Mul : (n.toNat &&& 18446744073709551600) = 16 * (n.toNat / 16) := by omega
      have hn16Bound : 16 * (n.toNat / 16) ≤ n.toNat := by omega
      sym =>
        fsteps_nogrp
        · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n16 := by omega
              have hi16 : (i + (16 : BitVec 64)).toNat = i.toNat + 16 :=
                bv64_add_toNat i 16 (by change i.toNat + 16 < 2 ^ 64; omega)
              rw [hi16]; omega
          · tactic =>
              rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
              have hiLt : i.toNat < n16 := by omega
              have ha0 := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := i.toNat)
                (xs := as) (by omega) l.isLt
              have hb0 := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := i.toNat)
                (xs := bs) (by omega) l.isLt
              have ha1 := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                (xs := as) (by omega) l.isLt
              have hb1 := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                (xs := bs) (by omega) l.isLt
              exact ⟨vecFmaDotInv_step2 (d := 3) (by decide) hiLt (by omega) (by omega)
                  hSinv hS0 hS1 ha0 hb0 ha1 hb1,
                vecFmaDotInv_step2 (d := 3) (by decide) hiLt (by omega) (by omega)
                  hXinv hX0 hX1 ha0 ha0 ha1 ha1,
                vecFma_step2_fin (d := 3) hEntS (by omega) (by omega) hiLt hSinv hSfin
                  hS0 hS1 ha0 hb0 ha1 hb1,
                vecFma_step2_fin (d := 3) hEntX (by omega) (by omega) hiLt hXinv hXfin
                  hX0 hX1 ha0 ha0 ha1 ha1,
                vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
        · ftactic =>
            rename_i vs hAddS hAddX
            have hiEq : i.toNat = n16 := by omega
            have hS8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) i :=
              vecFmaTreeInv_to_dotInv_nL_comp (by omega) (by omega)
                (vecFmaDotInv_halve (k := 3) hSinv hAddS)
            have hX8 : VecFmaDotInv 8 as as n8 (fun l => lane 3 r l.val) i :=
              vecFmaTreeInv_to_dotInv_nL_comp (by omega) (by omega)
                (vecFmaDotInv_halve (k := 3) hXinv hAddX)
            have hS8f := vecFma_halve_fin (k := 3) hEntS (by omega) hSinv hSfin hAddS
            have hX8f := vecFma_halve_fin (k := 3) hEntX (by omega) hXinv hXfin hAddX
            have hnn8 : VecFmaNonneg 3 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
            refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
              (fun (k, vs, vx, ()) =>
                VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) k ∧
                VecFmaDotInv 8 as as n8 (fun l => lane 3 vx l.val) k ∧
                (∀ l : Fin 8, f64IsFinite (lane 3 vs l.val) = true) ∧
                (∀ l : Fin 8, f64IsFinite (lane 3 vx l.val) = true) ∧
                VecFmaNonneg 3 vx)
              (fun (k, _, _, ()) => n8 - k.toNat)
              (fun J2 hJ2 => by
                sym => fsteps_nogrp; tactic => exact ⟨hS8, hX8, hS8f, hX8f, hnn8⟩)
              (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
            rcases hinv2 with ⟨hS2, hX2, hS2f, hX2f, hnn2⟩
            have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
            have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
            have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by omega
            have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
            sym =>
              fsteps_nogrp
              · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n8 := by omega
                    have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                      bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                    rw [hk8]; omega
                · tactic =>
                    rename_i vs' hSrel hXrel
                    have hkLt : k.toNat < n8 := by omega
                    have ha := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := k.toNat)
                      (xs := as) (by omega) l.isLt
                    have hb := fun l : Fin 8 => lane_vecF64OfList_slice (d := 3) (i := k.toNat)
                      (xs := bs) (by omega) l.isLt
                    exact ⟨vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega)
                        hS2 hSrel ha hb,
                      vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega)
                        hX2 hXrel ha ha,
                      vecFma_step1_fin (d := 3) hEntS (by omega) (by omega) hkLt hS2 hS2f
                        hSrel ha hb,
                      vecFma_step1_fin (d := 3) hEntX (by omega) (by omega) hkLt hX2 hX2f
                        hXrel ha ha,
                      vecFmaNonneg_step hnn2 hXrel⟩
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hS4 := vecFmaDotInv_halve (k := 2)
                    (by rwa [pairLane_eq_lane_succ 2 vs]) hs4
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hS4 hsa01 hsa23 hsRes) (fun _ => by omega)
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hX4 := vecFmaDotInv_halve (k := 2)
                    (by rwa [pairLane_eq_lane_succ 2 vx]) hx4
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hX4 hxa01 hxa23 hxRes) (fun _ => by omega)
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hS2p : VecFmaDotInv 8 as bs n8 (pairLane 2 vs.1 vs.2) k := by
                    rwa [pairLane_eq_lane_succ 2 vs]
                  have hS2fp : ∀ l : Fin 8, f64IsFinite (pairLane 2 vs.1 vs.2 l) = true := by
                    rw [pairLane_eq_lane_succ 2 vs]; exact hS2f
                  have hS4 := vecFmaDotInv_halve (k := 2) hS2p hs4
                  have hS4f := vecFma_halve_fin (k := 2) hEntS (by omega) hS2p hS2fp hs4
                  exact vecFma_hsum4_fin hEntS (by omega) (by omega) hS4 hS4f hsa01 hsa23 hsRes
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hX2p : VecFmaDotInv 8 as as n8 (pairLane 2 vx.1 vx.2) k := by
                    rwa [pairLane_eq_lane_succ 2 vx]
                  have hX2fp : ∀ l : Fin 8, f64IsFinite (pairLane 2 vx.1 vx.2 l) = true := by
                    rw [pairLane_eq_lane_succ 2 vx]; exact hX2f
                  have hX4 := vecFmaDotInv_halve (k := 2) hX2p hx4
                  have hX4f := vecFma_halve_fin (k := 2) hEntX (by omega) hX2p hX2fp hx4
                  exact vecFma_hsum4_fin hEntX (by omega) (by omega) hX4 hX4f hxa01 hxa23 hxRes
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have ⟨hlo, hhi⟩ := vecFmaNonneg_unpair_comp hnn2
                  exact vecFmaNonneg_hsum4 (vecFmaNonneg_halve hlo hhi hx4) hxa01 hxa23 hxRes

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hnM := hEntS.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  sym =>
    fsteps_nogrp
    ftactic =>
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
          sym => fsteps_nogrp; tactic =>
            rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64
              from pairLane_zeroV4_comp]
            exact ⟨vecFmaDotInv_init (by decide) as bs n8,
              vecFmaDotInv_init (by decide) as as n8,
              fun _ => f64IsFinite_zero, fun _ => f64IsFinite_zero,
              vecFmaNonneg_zeroV4_comp, vecFmaNonneg_zeroV4_comp⟩)
        (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn0, hnn1⟩
      have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
      have hiMul : i.toNat = 8 * (i.toNat / 8) := by omega
      have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by omega
      have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
      sym =>
        fsteps_nogrp
        · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n8 := by omega
              have hi8 : (i + (8 : BitVec 64)).toNat = i.toNat + 8 :=
                bv64_add_toNat i 8 (by change i.toNat + 8 < 2 ^ 64; omega)
              rw [hi8]; omega
          · tactic =>
              rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
              have hiLt : i.toNat < n8 := by omega
              have ha0 := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := i.toNat)
                (xs := as) (by omega) l.isLt
              have hb0 := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := i.toNat)
                (xs := bs) (by omega) l.isLt
              have ha1 := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                (xs := as) (by omega) l.isLt
              have hb1 := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                (xs := bs) (by omega) l.isLt
              exact ⟨vecFmaDotInv_step2 (d := 2) (by decide) hiLt (by omega) (by omega)
                  hSinv hS0 hS1 ha0 hb0 ha1 hb1,
                vecFmaDotInv_step2 (d := 2) (by decide) hiLt (by omega) (by omega)
                  hXinv hX0 hX1 ha0 ha0 ha1 ha1,
                vecFma_step2_fin (d := 2) hEntS (by omega) (by omega) hiLt hSinv hSfin
                  hS0 hS1 ha0 hb0 ha1 hb1,
                vecFma_step2_fin (d := 2) hEntX (by omega) (by omega) hiLt hXinv hXfin
                  hX0 hX1 ha0 ha0 ha1 ha1,
                vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
        · ftactic =>
            rename_i vs hAddS hAddX
            have hiEq : i.toNat = n8 := by omega
            have hS4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) i :=
              vecFmaTreeInv_to_dotInv_nL_comp (by omega) (by omega)
                (vecFmaDotInv_halve (k := 2) hSinv hAddS)
            have hX4 : VecFmaDotInv 4 as as n4 (fun l => lane 2 r l.val) i :=
              vecFmaTreeInv_to_dotInv_nL_comp (by omega) (by omega)
                (vecFmaDotInv_halve (k := 2) hXinv hAddX)
            have hS4f := vecFma_halve_fin (k := 2) hEntS (by omega) hSinv hSfin hAddS
            have hX4f := vecFma_halve_fin (k := 2) hEntX (by omega) hXinv hXfin hAddX
            have hnn4 : VecFmaNonneg 2 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
            refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
              (fun (k, vs, vx, ()) =>
                VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) k ∧
                VecFmaDotInv 4 as as n4 (fun l => lane 2 vx l.val) k ∧
                (∀ l : Fin 4, f64IsFinite (lane 2 vs l.val) = true) ∧
                (∀ l : Fin 4, f64IsFinite (lane 2 vx l.val) = true) ∧
                VecFmaNonneg 2 vx)
              (fun (k, _, _, ()) => n4 - k.toNat)
              (fun J2 hJ2 => by
                sym => fsteps_nogrp; tactic => exact ⟨hS4, hX4, hS4f, hX4f, hnn4⟩)
              (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
            rcases hinv2 with ⟨hS2, hX2, hS2f, hX2f, hnn2⟩
            have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
            have hkMul : k.toNat = 4 * (k.toNat / 4) := by omega
            have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (n.toNat / 4) := by omega
            have hn4Bound : 4 * (n.toNat / 4) ≤ n.toNat := by omega
            sym =>
              fsteps_nogrp
              · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n4 := by omega
                    have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                      bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                    rw [hk4]; omega
                · tactic =>
                    rename_i vs' hSrel hXrel
                    have hkLt : k.toNat < n4 := by omega
                    have ha := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := k.toNat)
                      (xs := as) (by omega) l.isLt
                    have hb := fun l : Fin 4 => lane_vecF64OfList_slice (d := 2) (i := k.toNat)
                      (xs := bs) (by omega) l.isLt
                    exact ⟨vecFmaDotInv_step1 (d := 2) (by decide) hkLt (by omega) (by omega)
                        hS2 hSrel ha hb,
                      vecFmaDotInv_step1 (d := 2) (by decide) hkLt (by omega) (by omega)
                        hX2 hXrel ha ha,
                      vecFma_step1_fin (d := 2) hEntS (by omega) (by omega) hkLt hS2 hS2f
                        hSrel ha hb,
                      vecFma_step1_fin (d := 2) hEntX (by omega) (by omega) hkLt hX2 hX2f
                        hXrel ha ha,
                      vecFmaNonneg_step hnn2 hXrel⟩
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hS2 hsa01 hsa23 hsRes) (fun _ => by omega)
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hX2 hxa01 hxa23 hxRes) (fun _ => by omega)
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFma_hsum4_fin hEntS (by omega) (by omega) hS2 hS2f hsa01 hsa23 hsRes
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFma_hsum4_fin hEntX (by omega) (by omega) hX2 hX2f hxa01 hxa23 hxRes
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  exact vecFmaNonneg_hsum4 hnn2 hxa01 hxa23 hxRes

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hn1 := hEntS.1
  have hnM := hEntS.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn4_eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := n.toNat - n.toNat % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64, f64, f64, f64, f64])
        (fun (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) =>
          VecFmaDotInv 4 as bs n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i ∧
          VecFmaDotInv 4 as as n4 (fun l => lane 2 ((x0, x1), (x2, x3)) l.val) i ∧
          (∀ l : Fin 4, f64IsFinite (lane 2 ((s0, s1), (s2, s3)) l.val) = true) ∧
          (∀ l : Fin 4, f64IsFinite (lane 2 ((x0, x1), (x2, x3)) l.val) = true) ∧
          VecFmaNonneg 2 ((x0, x1), (x2, x3)))
        (fun (i, _, _, _, _, _, _, _, _, ()) => n4 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            have h0 : (fun l : Fin 4 =>
                lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) =
                fun _ => 0#64 := by
              funext ⟨l, hl⟩
              match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega
            have hf0 : ∀ l : Fin 4,
                f64IsFinite (lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) =
                  true := fun ⟨l, hl⟩ => by
              match l, hl with
              | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsFinite_zero
              | _ + 4, hl => omega
            refine ⟨h0.symm ▸ vecFmaDotInv_init (by decide) as bs n4,
              h0.symm ▸ vecFmaDotInv_init (by decide) as as n4,
              hf0, hf0, vecFmaNonneg_zeroV4_comp⟩)
        (fun J1 (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hSfin, hXfin, hnn⟩
      have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hiLt : i.toNat < n4 := by omega
            have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
              bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
            rw [hi4]; omega
        · tactic =>
            rename_i s0' hs0' s1' hs1' s2' hs2' s3' hs3' x0' hx0' x1' hx1' x2' hx2' hx3'
            have hiLt : i.toNat < n4 := by omega
            have hi3 : i.toNat + 3 < n.toNat := by omega
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs0'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs1'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs2'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs3'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx0'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx1'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx2'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx3'
            let va : Val (Ty.vec 2 f64) :=
              ((as.getD i.toNat 0#64, as.getD (i.toNat + 1) 0#64),
               (as.getD (i.toNat + 2) 0#64, as.getD (i.toNat + 3) 0#64))
            let vb : Val (Ty.vec 2 f64) :=
              ((bs.getD i.toNat 0#64, bs.getD (i.toNat + 1) 0#64),
               (bs.getD (i.toNat + 2) 0#64, bs.getD (i.toNat + 3) 0#64))
            have ha : ∀ l : Fin 4, lane 2 va l.val = as.getD (i.toNat + l.val) 0#64 := by
              rintro ⟨l, hl⟩
              match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega
            have hb : ∀ l : Fin 4, lane 2 vb l.val = bs.getD (i.toNat + l.val) 0#64 := by
              rintro ⟨l, hl⟩
              match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega
            have hSrel : vecFloatRel3 UnpackedFloat.fma 2 va vb ((s0, s1), (s2, s3))
                ((s0', s1'), (s2', s3')) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
            have hXrel : vecFloatRel3 UnpackedFloat.fma 2 va va ((x0, x1), (x2, x3))
                ((x0', x1'), (x2', r)) := ⟨⟨hx0', hx1'⟩, ⟨hx2', hx3'⟩⟩
            exact ⟨vecFmaDotInv_step1 (d := 2) (by decide) hiLt (by omega) (by omega)
                hSinv hSrel ha hb,
              vecFmaDotInv_step1 (d := 2) (by decide) hiLt (by omega) (by omega)
                hXinv hXrel ha ha,
              vecFma_step1_fin (d := 2) hEntS (by omega) (by omega) hiLt hSinv hSfin hSrel ha hb,
              vecFma_step1_fin (d := 2) hEntX (by omega) (by omega) hiLt hXinv hXfin hXrel ha ha,
              vecFmaNonneg_step hnn hXrel⟩
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact vecFmaTreeInv_to_fmaTailInv (by omega)
              (vecFmaTreeInv4_hsum hSinv hs01 hs23 hsInit) (fun _ => by omega)
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact vecFmaTreeInv_to_fmaTailInv (by omega)
              (vecFmaTreeInv4_hsum hXinv hx01 hx23 ha2Init) (fun _ => by omega)
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact vecFma_hsum4_fin hEntS (by omega) (by omega) hSinv hSfin hs01 hs23 hsInit
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact vecFma_hsum4_fin hEntX (by omega) (by omega) hXinv hXfin hx01 hx23 ha2Init
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            exact vecFmaNonneg_hsum4 hnn hx01 hx23 ha2Init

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
    rw [rat_abs_eq, ite_eq_left hnn]; rfl

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
/-- `iv_dot_and_norm_f64` satisfies `ivDotAndNormF64CompSpec` (`<= std3`). -/
public theorem iv_dot_and_norm_f64_comp_wp (Γ : Env) :
    ∀ xs m Q X, ivDotAndNormF64CompSpec xs m Q X →
      Func.wp Γ iv_dot_and_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, sPtr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨as, bs, s0, a20, R, A, B, hm, hAB, hasL, hbsL, hn1, hnM, hA0, hB0, hSAB, hSAA, hEnt, hQ⟩
  unfold Func.wp iv_dot_and_norm_f64_body
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn58 : n.toNat < 2 ^ 58 := by omega
  have hEntS : EntBounds as bs n.toNat A B := ⟨hn1, hnM, hA0, hB0, hSAB, hEnt⟩
  have hEntX : EntBounds as as n.toNat A A :=
    ⟨hn1, hnM, hA0, hA0, hSAA, fun i => ⟨(hEnt i).1, (hEnt i).2.1, (hEnt i).1, (hEnt i).2.1⟩⟩
  have hnNe0 : n ≠ 0#64 := fun h => by rw [h] at hn1; simp at hn1
  have hnLtMax : n < 2251799813685248#64 := by
    rw [BitVec.lt_def]; change n.toNat < 2 ^ 51; omega
  have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
    rw [sep_iff] at hm; rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
    exact ⟨⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Ra,
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
      ⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Rb,
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJtail : ∀ (sInit a2Init iInit : BitVec 64),
          FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
          f64IsFinite sInit = true → f64IsFinite a2Init = true →
          f64IsNonnegOrPosInfOrNaN a2Init → J (sInit, a2Init, iInit, ()) mem := by
        intro sInit a2Init iInit hTailS0 hTailX0 hs0F ha20F hnnInit
        apply hJ (sInit, a2Init, iInit, ()) mem
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [f64, f64, i64])
              (fun (s, a2, k, ()) =>
                FmaTailInv as bs n.toNat s k ∧ FmaTailInv as as n.toNat a2 k ∧
                f64IsFinite s = true ∧ f64IsFinite a2 = true ∧ f64IsNonnegOrPosInfOrNaN a2)
              (fun (_, _, k, ()) => n.toNat - k.toNat)
              (fun J2 hJ2 => by
                sym => fsteps_nogrp; tactic => exact ⟨hTailS0, hTailX0, hs0F, ha20F, hnnInit⟩)
              (fun J2 (s, a2, k, ()) hinv2 ih2 => ?_)
            rcases hinv2 with ⟨hST, hXT, hsF, ha2F, hnnA2⟩
            have hkLe := hST.1
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < n.toNat := by omega
                  rw [bv64_add1_toNat k (by omega)]; omega
              · tactic =>
                  rename_i s' hs' ha2'
                  have hkLt : k.toNat < n.toNat := by omega
                  rw [getElem_eq_getD as 0#64 (by omega) rfl,
                    getElem_eq_getD bs 0#64 (by omega) rfl] at hs'
                  rw [getElem_eq_getD as 0#64 (by omega) rfl] at ha2'
                  exact ⟨fmaTailInv_step_comp hkLt hn58 hST hs',
                    fmaTailInv_step_comp hkLt hn58 hXT ha2',
                    fmaTail_step_fin hEntS hkLt hST hsF hs',
                    fmaTail_step_fin hEntX hkLt hXT ha2F ha2',
                    f64Fma_self_nonneg_rel_comp hnnA2 ha2'⟩
              · fsteps_nogrp
                fjoin0_same False
                fsteps_nogrp
                · tactic =>
                    have hkEq : k.toNat = n.toNat := by omega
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
                    exact hQ s a2 _ (by framecalc) hsF ha2F ha2NN
                      ⟨dS, cS, hdS, hcS, hbdS⟩ ⟨dX, cX, hdX, hcX, hbdX⟩
                · tactic => exact False.elim (not_iv_is_finite_false ha2F (by assumption))
                · tactic => exact False.elim (not_iv_is_finite_false hsF (by assumption))
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h256 : (256 : BitVec 64).toNat = 256 := rfl
            have hn256 : 256 ≤ n.toNat := by omega
            fsplit_wp (iv_dot_and_norm_comp_tier1_wp hasL hbsL hEntS hEntX hn256 hRa hRb hJtail)
        · fstep
          ftactic =>
            have hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
                FmaTailInv as bs n.toNat sInit iInit → FmaTailInv as as n.toNat a2Init iInit →
                f64IsFinite sInit = true → f64IsFinite a2Init = true →
                f64IsNonnegOrPosInfOrNaN a2Init → J (sInit, a2Init, iInit, ()) mem :=
              fun sInit a2Init iInit hS hX hsF ha2F hnn =>
                hJ (sInit, a2Init, iInit, ()) mem <| by
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hS
                    · tactic => exact hX
                    · tactic => exact hsF
                    · tactic => exact ha2F
                    · tactic => exact hnn
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h128 : (128 : BitVec 64).toNat = 128 := rfl
                  have hn128 : 128 ≤ n.toNat := by omega
                  fsplit_wp
                    (iv_dot_and_norm_comp_tier2_wp hasL hbsL hEntS hEntX hn128 hRa hRb hJtail2)
              · ftactic =>
                  fsplit_wp (iv_dot_and_norm_comp_tier3_wp hasL hbsL hEntS hEntX hRa hRb hJtail2)

#assert_std3 iv_dot_and_norm_f64_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotNormComp
