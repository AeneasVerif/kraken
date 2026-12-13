/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBranchMath
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2SglTStarMath`: General `t_star` Loop-2 SGL Coordinate Accuracy

Pure zero-FrameCalc discharge (`<= std3`) for the `!uniform_unb` branches of Loop 2 in
`bwen_vsolv_update_group_sgl` (`t_star > 0.0` AND `!(t_star > 0.0)`), covering:
- Normal bisection exit (`pow2Z (-400) ≤ t_star ≤ pow2Z 480`),
- Tiny-radius mode (`t_hi < pow2Z (-398)` OR `tmHit ∈ [pow2Z (-400), pow2Z (-398))`, including
  both finite AND `+∞` overflow of `gw / t_star`!), and
- Large relative-error regime (`1 ≤ R.γ_sgl_rel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
open Float.Model

private theorem pow2Z_neg_eq3 (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) :=
  pow2Z_neg_nat_eq k hk

/-- Any non-NaN `NearestOrOverflow x z` with `0 ≤ x` is either finite or `+∞` (`0x7FF0...0`). -/
private theorem nearestOrOverflow_nonneg_fin_or_posInf {x : Rat} {z : BitVec 64}
    (hx : 0 ≤ x) (hno : NearestOrOverflow x z) (hnan : isFloatNaN .d z = false) :
    f64IsFinite z = true ∨ z = 0x7FF0000000000000#64 := by
  by_cases hf : f64IsFinite z = true
  · exact Or.inl hf
  · right
    have hexp : f64Exp z = 2047 := by
      have hnotLt : ¬(f64Exp z < 2047) := fun h => hf ((f64IsFinite_iff_exp_lt z).mpr h)
      have hlt : f64Exp z < 2048 := by
        unfold f64Exp; rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      omega
    have hmant : f64Mant z = 0 := by
      by_cases hm0 : f64Mant z = 0
      · exact hm0
      · exfalso
        have hgt : ivExpMask < (z &&& ivAbsMask) := by
          rw [BitVec.lt_def]; unfold ivAbsMask; rw [f64AbsBits_toNat]
          have hde := f64_toNat_decomp z
          have hmlt := f64Mant_lt z
          have h2047 : 2047 * 2 ^ 52 = (ivExpMask : BitVec 64).toNat := by decide
          have h63 : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
          cases hs : f64Sign z <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, hexp] at hde <;>
            omega
        rw [(f64IsNaN_iff z).mpr hgt] at hnan; cases hnan
    have hde := f64_toNat_decomp z
    cases hs : f64Sign z
    · simp only [hs, hexp, hmant, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hde
      exact BitVec.eq_of_toNat_eq (hde.trans (by decide))
    · exfalso
      simp only [hs, hexp, hmant, ↓reduceIte, Nat.add_zero] at hde
      have hzEq : z = 0xFFF0000000000000#64 := BitVec.eq_of_toNat_eq (hde.trans (by decide))
      rw [hzEq] at hno
      have hupF : f64IsFinite (ivNextUp 0xFFF0000000000000#64) = true := by decide
      have hle := le_ivNextUp_of_nearestOrOverflow hno hupF
      have hupEq : ivNextUp 0xFFF0000000000000#64 = ivMaxFinN := by decide
      rw [hupEq, f64ValRat_maxFinN] at hle
      have hpos : 0 < ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971 :=
        Rat.mul_pos (by decide) (pow2Z_pos 971)
      grind

private theorem isFloatNaN_pack_of_false {u : UnpackedFloat} (h : u.isNaN = false) :
    isFloatNaN .d (packFloat .d u) = false := by
  change isFloatNaN .d (UnpackedFloat.pack .binary64 u) = false
  cases u with
  | notANumber => cases h
  | infinity s => cases s <;> decide
  | zero s => cases s <;> decide
  | finite s m e hm =>
    unfold UnpackedFloat.pack; dsimp only
    split
    · cases s <;> decide
    · rename_i hno
      split
      · refine isFloatNaN_of_f64IsFinite_true ((f64IsFinite_iff_exp_lt _).mpr ?_)
        rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents,
          BitVec.toNat_ofNat]
        change ((e + 1023 + 52).toNat) % 2048 < 2047
        change ¬(2048 ≤ (e + 1023 + 52).toNat + 1) at hno
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine isFloatNaN_of_f64IsFinite_true ((f64IsFinite_iff_exp_lt _).mpr ?_)
        rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents]
        decide

/-- Same-numerator denominator comparison for `vsolvScalarProxStep`: if `aRef ≤ 2 * aJ`, then
`|vsolvScalarProxStep cJ aJ ...| ≤ 8 * |vsolvScalarProxStep cJ aRef ...| + 12 * eta64`. -/
private theorem vsolvScalarProxStep_abs_le_of_den_le
    {cJ aJ aRef lpJ lnJ loJ hiJ : BitVec 64} {loOpt hiOpt : Option Rat}
    (hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true) (haRefF : f64IsFinite aRef = true)
    (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloD : decodeLoBound loJ = some loOpt) (hhiD : decodeHiBound hiJ = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true)
    (haPos : 0 < f64ValRat aJ) (haRefPos : 0 < f64ValRat aRef)
    (hdenLe : f64ValRat aRef ≤ 2 * f64ValRat aJ)
    (hGoodJ : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
    (hGoodR : ProxInputsOptGood cJ aRef lpJ lnJ loJ hiJ) :
    (f64ValRat (vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ)).abs ≤
      8 * (f64ValRat (vsolvScalarProxStep cJ aRef lpJ lnJ loJ hiJ)).abs + 12 * eta64 := by
  have hdivCmp : ∀ (num : BitVec 64), f64IsFinite num = true →
      f64IsFinite (f64Div num aJ) = true → f64IsFinite (f64Div num aRef) = true →
      (optClamp loOpt hiOpt (f64ValRat (f64Div num aJ))).abs ≤
        8 * (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))).abs + 12 * eta64 := by
    intro num hnumF hqJF hqRF
    have haNe : f64ValRat aJ ≠ 0 := by grind
    have haRNe : f64ValRat aRef ≠ 0 := by grind
    have hqJMix := fdiv_mixedRnErr hnumF haF haNe hqJF
    have hqRMix := fdiv_mixedRnErr hnumF haRefF haRNe hqRF
    unfold MixedRnErr at hqJMix hqRMix
    have hqJSign : (0 ≤ f64ValRat num → 0 ≤ f64ValRat (f64Div num aJ)) ∧
        (f64ValRat num ≤ 0 → f64ValRat (f64Div num aJ) ≤ 0) := by
      have hnear := fdiv_isNearestF64 hnumF haF haNe hqJF
      have h0le := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero] at h0le
      constructor
      · intro hnn
        have hqnn : 0 ≤ f64ValRat num / f64ValRat aJ := rat_div_nonneg hnn haPos
        rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div num aJ) - _)] at h0le
        split at h0le <;> split at h0le <;> grind
      · intro hnp
        have hqnp : f64ValRat num / f64ValRat aJ ≤ 0 := by
          have := rat_div_nonneg (show 0 ≤ -f64ValRat num by grind) haPos
          have heq : (-f64ValRat num) / f64ValRat aJ = -(f64ValRat num / f64ValRat aJ) := by grind
          grind
        rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div num aJ) - _)] at h0le
        split at h0le <;> split at h0le <;> grind
    have hqRSign : (0 ≤ f64ValRat num → 0 ≤ f64ValRat (f64Div num aRef)) ∧
        (f64ValRat num ≤ 0 → f64ValRat (f64Div num aRef) ≤ 0) := by
      have hnear := fdiv_isNearestF64 hnumF haRefF haRNe hqRF
      have h0le := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero] at h0le
      constructor
      · intro hnn
        have hqnn : 0 ≤ f64ValRat num / f64ValRat aRef := rat_div_nonneg hnn haRefPos
        rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div num aRef) - _)] at h0le
        split at h0le <;> split at h0le <;> grind
      · intro hnp
        have hqnp : f64ValRat num / f64ValRat aRef ≤ 0 := by
          have := rat_div_nonneg (show 0 ≤ -f64ValRat num by grind) haRefPos
          have heq : (-f64ValRat num) / f64ValRat aRef = -(f64ValRat num / f64ValRat aRef) := by
            grind
          grind
        rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div num aRef) - _)] at h0le
        split at h0le <;> split at h0le <;> grind
    have habsD : ∀ (x d : Rat), 0 < d → (x / d).abs = x.abs / d := fun x d hd => by
      have hm := rat_abs_mul (x / d) d; have : d ≠ 0 := by grind
      rw [rat_abs_of_nn (Rat.le_of_lt hd), show x / d * d = x by grind] at hm; grind
    have hratio :
        (f64ValRat num / f64ValRat aJ).abs ≤ 2 * (f64ValRat num / f64ValRat aRef).abs := by
      rw [habsD _ _ haPos, habsD _ _ haRefPos]
      have hinv := rat_one_div_le_one_div haRefPos hdenLe
      have hm := Rat.mul_le_mul_of_nonneg_left hinv (rat_abs_nonneg (f64ValRat num))
      have he1 : (f64ValRat num).abs * (1 / (2 * f64ValRat aJ)) =
          (1 / 2) * ((f64ValRat num).abs / f64ValRat aJ) := by grind
      have he2 : (f64ValRat num).abs * (1 / f64ValRat aRef) =
          (f64ValRat num).abs / f64ValRat aRef := by grind
      rw [he1, he2] at hm; grind
    have hu4 : u64 ≤ 1 / 4 := by
      unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
      rw [pow2Z_neg_eq3 2 (by omega)] at h; grind
    by_cases hsmall : (f64ValRat num / f64ValRat aRef).abs ≤ 4 * eta64
    · have hqJAbs : (f64ValRat (f64Div num aJ)).abs ≤ 12 * eta64 := by
        have ht := rat_abs_add_le
          (f64ValRat (f64Div num aJ) - f64ValRat num / f64ValRat aJ) (f64ValRat num / f64ValRat aJ)
        rw [show f64ValRat (f64Div num aJ) - f64ValRat num / f64ValRat aJ +
              f64ValRat num / f64ValRat aJ = f64ValRat (f64Div num aJ) by grind] at ht
        have h1 : (1 + u64) * (f64ValRat num / f64ValRat aJ).abs ≤ (5 / 4) * (8 * eta64) :=
          rat_mul_le_mul_nn (by have := u64_pos; grind) (rat_abs_nonneg _) (by grind) (by grind)
        have := eta64_pos; grind
      have hne := optClamp_nonexpansive hbox (f64ValRat (f64Div num aJ)) 0
      have hz := optClamp_zero_abs_le hbox (u := f64ValRat (f64Div num aRef))
      have htri := rat_abs_add_le
        (optClamp loOpt hiOpt (f64ValRat (f64Div num aJ)) - optClamp loOpt hiOpt 0)
        (optClamp loOpt hiOpt 0)
      rw [show optClamp loOpt hiOpt (f64ValRat (f64Div num aJ)) - optClamp loOpt hiOpt 0 +
            optClamp loOpt hiOpt 0 =
          optClamp loOpt hiOpt (f64ValRat (f64Div num aJ)) by grind] at htri
      rw [show f64ValRat (f64Div num aJ) - 0 = f64ValRat (f64Div num aJ) by grind] at hne
      have := rat_abs_nonneg (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))); grind
    · have hqRGe : (1 / 2) * (f64ValRat num / f64ValRat aRef).abs ≤
          (f64ValRat (f64Div num aRef)).abs := by
        have ht := rat_abs_add_le (f64ValRat (f64Div num aRef))
          (-(f64ValRat (f64Div num aRef) - f64ValRat num / f64ValRat aRef))
        rw [show f64ValRat (f64Div num aRef) +
              -(f64ValRat (f64Div num aRef) - f64ValRat num / f64ValRat aRef) =
            f64ValRat num / f64ValRat aRef by grind, rat_abs_neg] at ht
        have h1 := Rat.mul_le_mul_of_nonneg_right hu4
          (rat_abs_nonneg (f64ValRat num / f64ValRat aRef))
        grind
      have hqJLe : (f64ValRat (f64Div num aJ)).abs ≤ 8 * (f64ValRat (f64Div num aRef)).abs := by
        have ht := rat_abs_add_le
          (f64ValRat (f64Div num aJ) - f64ValRat num / f64ValRat aJ) (f64ValRat num / f64ValRat aJ)
        rw [show f64ValRat (f64Div num aJ) - f64ValRat num / f64ValRat aJ +
              f64ValRat num / f64ValRat aJ = f64ValRat (f64Div num aJ) by grind] at ht
        have h1 := Rat.mul_le_mul_of_nonneg_right hu4
          (rat_abs_nonneg (f64ValRat num / f64ValRat aJ))
        have h2 : (f64ValRat (f64Div num aJ)).abs ≤
            (5 / 4) * (f64ValRat num / f64ValRat aJ).abs + eta64 := by have := hqJMix; grind
        have h3 : (5 / 4) * (f64ValRat num / f64ValRat aJ).abs ≤
            (5 / 2) * (f64ValRat num / f64ValRat aRef).abs := by have := hratio; grind
        have h4 : eta64 ≤ (1 / 4) * (f64ValRat num / f64ValRat aRef).abs := by grind
        have h5 : (11 / 4) * (f64ValRat num / f64ValRat aRef).abs ≤
            8 * (f64ValRat (f64Div num aRef)).abs := by
          have := rat_abs_nonneg (f64ValRat num / f64ValRat aRef); grind
        exact Rat.le_trans h2 (Rat.le_trans (by grind) h5)
      have hsc : (optClamp loOpt hiOpt (f64ValRat (f64Div num aJ))).abs ≤
          8 * (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))).abs := by
        by_cases hnn : 0 ≤ f64ValRat num
        · have hj0 := hqJSign.1 hnn; have hr0 := hqRSign.1 hnn
          rw [rat_abs_of_nn hj0, rat_abs_of_nn hr0] at hqJLe
          by_cases hle : f64ValRat (f64Div num aJ) ≤ f64ValRat (f64Div num aRef)
          · have hm := UnifiedProb.optClamp_mono_of_same_sign hbox (Or.inl ⟨hj0, hle⟩)
            have := rat_abs_nonneg (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))); grind
          · exact UnifiedProb.optClamp_abs_le_scale hbox (by decide : (1 : Rat) ≤ 8)
              (Or.inl ⟨hr0, by grind, hqJLe⟩)
        · have hnp : f64ValRat num ≤ 0 := by grind
          have hj0 := hqJSign.2 hnp; have hr0 := hqRSign.2 hnp
          rw [rat_abs_eq (f64ValRat (f64Div num aJ)),
            rat_abs_eq (f64ValRat (f64Div num aRef))] at hqJLe
          have hqJLe' : -f64ValRat (f64Div num aJ) ≤ 8 * (-f64ValRat (f64Div num aRef)) := by
            split at hqJLe <;> split at hqJLe <;> grind
          by_cases hle : f64ValRat (f64Div num aRef) ≤ f64ValRat (f64Div num aJ)
          · have hm := UnifiedProb.optClamp_mono_of_same_sign hbox (Or.inr ⟨hle, hj0⟩)
            have := rat_abs_nonneg (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))); grind
          · exact UnifiedProb.optClamp_abs_le_scale hbox (by decide : (1 : Rat) ≤ 8)
              (Or.inr ⟨by grind, by grind, hr0⟩)
      have := eta64_pos; grind
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  have haRGt0 : fcmpLeaf .gt .d aRef 0#64 = true := (fcmpLeaf_gt_zero_iff haRefF).mpr haRefPos
  unfold vsolvScalarProxStep
  simp only [haGt0, haRGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : fcmpLeaf .gt .d cJ lpJ = true
  · simp only [hgt, ↓reduceIte]
    have hgtR := (fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt
    have ⟨_, hsubF, _, hqJF⟩ := hGoodJ.2.2.2.2.2.2.2.1 hgtR
    have ⟨_, _, _, hqRF⟩ := hGoodR.2.2.2.2.2.2.2.1 hgtR
    rw [(ivClampOpt_eq_optClamp hqJF hloD hhiD hbox).2,
      (ivClampOpt_eq_optClamp hqRF hloD hhiD hbox).2]
    exact hdivCmp (f64Sub cJ lpJ) hsubF hqJF hqRF
  · have hgtF : fcmpLeaf .gt .d cJ lpJ = false := Bool.eq_false_iff.mpr hgt
    have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
    by_cases hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
    · simp only [hgtF, hlt, Bool.false_eq_true, ↓reduceIte]
      have hltR : f64ValRat cJ < -f64ValRat lnJ := by
        have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
      have ⟨_, haddF, _, hqJF⟩ := hGoodJ.2.2.2.2.2.2.2.2 hltR
      have ⟨_, _, _, hqRF⟩ := hGoodR.2.2.2.2.2.2.2.2 hltR
      rw [(ivClampOpt_eq_optClamp hqJF hloD hhiD hbox).2,
        (ivClampOpt_eq_optClamp hqRF hloD hhiD hbox).2]
      exact hdivCmp (f64Add cJ lnJ) haddF hqJF hqRF
    · have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
      simp only [hgtF, hltF, Bool.false_eq_true, ↓reduceIte]
      have := rat_abs_nonneg (f64ValRat (if fcmpLeaf .lt .d 0#64 loJ then loJ
        else if fcmpLeaf .gt .d 0#64 hiJ then hiJ else 0#64))
      have := eta64_pos; grind

/-- Tiny-radius error helper: from `SglTinyWitness ... hiVal` and `|nbVal| ≤ pow2Z (-393)`,
proves `|nbVal - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`. -/
private theorem sgl_tiny_to_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx hiVal nbVal : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520))
    (hxInfErr : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64)
    (ha0 : 0 ≤ aEx)
    (hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal)
    (hnbSmall : nbVal.abs ≤ pow2Z (-393)) :
    (nbVal - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => by
    have := R.hrhoLo c; have := R.hρMinPos; grind
  have hbPos : 0 < bEx := by grind
  have hp2 : 2 ≤ P.p := by have := P.blockSize_le_p gF; omega
  have h2T0 : 2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
    have hpGe2 : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2
    have h1 := Rat.mul_le_mul_of_nonneg_right hpGe2
      (show 0 ≤ R.M_z / R.ρMin + R.M_β by
        have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
    unfold Tier2BlockRegime.T0_sgl; grind
  have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
    Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
      ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
  have hrestNN0 : 0 ≤ R.ε_elit := R.ε_elit_nonneg
  have hT0γNN : 0 ≤ R.T0_sgl * R.γ_sgl_rel :=
    Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have hMzγNN : 0 ≤ (R.M_z / R.wMin) *
      ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt R.T0_sgl_pos)
    have h2 := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
    have h3 := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + R.M_w / R.ρMin by
      have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
    have := eta64_pos
    exact Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) (by grind)
  have hTerm4NN : 0 ≤ (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
    rat_div_nonneg (show 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
        (by grind : 0 ≤ R.M_z + R.δ_z); grind) R.hρMinPos
  by_cases hγBig : 1 ≤ R.γ_sgl_rel
  · have htri := rat_abs_add_le nbVal (-P.sglProxCoord gF Lg β j bEx)
    rw [show nbVal + -P.sglProxCoord gF Lg β j bEx = nbVal - P.sglProxCoord gF Lg β j bEx by grind,
      rat_abs_neg] at htri
    have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
      have := Rat.mul_le_mul_of_nonneg_left hγBig (Rat.le_of_lt R.T0_sgl_pos); grind
    have h393 : pow2Z (-393) ≤ pow2Z (-330) := pow2Z_le_of_le (by omega)
    have h1 : R.M_z / R.ρMin + R.M_β ≤ R.T0_sgl := by
      have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind
    unfold Tier2BlockRegime.ε_sgl; grind
  · have hγLt1 : R.γ_sgl_rel < 1 := by grind
    have h393_397 : pow2Z (-393) + pow2Z (-397) + eta64 ≤ pow2Z (-330) := by
      have h1 := pow2Z_sum_le_z (Rat.le_refl : pow2Z (-393) ≤ pow2Z (-393))
        (Rat.le_refl : pow2Z (-397) ≤ pow2Z (-397)) (k := -393) (c := -392)
        (by omega) (by omega) (by omega)
      have h2 := pow2Z_sum_le_z h1 eta64_le_pow2Z_z (k := -392) (c := -391)
        (by omega) (by omega) (by omega)
      exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, _, htmCoord, htmA⟩
    · have hxInfSmall :
          (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤ pow2Z (-397) := by
        have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
          have hp20 := dim_le_pow2Z20_z P.hp.2
          have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
            u64_le_pow2Z_z (c := -33) (by omega)
          have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
          rw [pow2Z_neg_eq3 4 (by omega)] at hb; grind
        have h1 : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ (3 / 2) * pow2Z (-398) := by
          by_cases hnn : 0 ≤ f64ValRat tHi
          · exact rat_mul_le_mul_nn
              (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
              hnn (by grind) (by grind)
          · have hneg : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ 0 := by
              have := Rat.mul_nonneg (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
                (show 0 ≤ -f64ValRat tHi by grind)
              grind
            have := pow2Z_pos (-398); grind
        have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
          have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
            rw [show (-398 : Int) = -399 + 1 by omega, pow2Z_add_one]; grind
          rw [h399]; exact pow2Z_le_of_le (by omega)
        have h397 : 2 * pow2Z (-398) = pow2Z (-397) := by rw [← pow2Z_add_one]; rfl
        grind
      have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤
          pow2Z (-397) + (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have h1 := P.sglProxCoord_abs_le_inf gF hApos hbPos β j
        have ht := rat_abs_add_le
          (P.sglProxInfCoord Lg β j - f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
          (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
        rw [show P.sglProxInfCoord Lg β j - f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) +
              f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) =
            P.sglProxInfCoord Lg β j by grind,
          show (P.sglProxInfCoord Lg β j - f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs =
              (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) - P.sglProxInfCoord Lg β j).abs
            by rw [← rat_abs_neg]; congr 1; grind] at ht
        grind
      have htri := rat_abs_add_le nbVal (-P.sglProxCoord gF Lg β j bEx)
      rw [show nbVal + -P.sglProxCoord gF Lg β j bEx =
            nbVal - P.sglProxCoord gF Lg β j bEx by grind,
        rat_abs_neg] at htri
      have h12le16 : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (by have := Rat.mul_nonneg
                (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
                (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z); grind)
          R.hρMinPos
      unfold Tier2BlockRegime.ε_sgl; grind
    · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
        Rat.le_trans (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by omega))
      have htmHitPos : 0 < f64ValRat tmHit := by have := pow2Z_pos (-400); grind
      have hHitCoord := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      have hHitErr : (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val) -
          P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
          (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have h := hHitCoord.2.2.2.2.2.2.2.2.2.2.1; rw [hLgV] at h; exact h
      have hxHitExBd : (P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
          pow2Z (-397) + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have ht := rat_abs_add_le
          (P.sglProxCoord gF Lg β j (f64ValRat tmHit) -
            f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
          (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
        rw [show P.sglProxCoord gF Lg β j (f64ValRat tmHit) -
              f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val) +
              f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val) =
            P.sglProxCoord gF Lg β j (f64ValRat tmHit) by grind,
          show (P.sglProxCoord gF Lg β j (f64ValRat tmHit) -
              f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)).abs =
            (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val) -
              P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs by
            rw [← rat_abs_neg]; congr 1; grind] at ht
        have h397 := htmCoord j hj0 hj1; grind
      have h15le16 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z); grind)
          R.hρMinPos
      by_cases hble : bEx ≤ f64ValRat tmHit
      · have hwLe := Rat.le_trans (P.sglProxCoord_mono_abs gF hLgNN hApos hbPos hble β j) hxHitExBd
        have htri := rat_abs_add_le nbVal (-P.sglProxCoord gF Lg β j bEx)
        rw [show nbVal + -P.sglProxCoord gF Lg β j bEx =
              nbVal - P.sglProxCoord gF Lg β j bEx by grind,
          rat_abs_neg] at htri
        unfold Tier2BlockRegime.ε_sgl; grind
      · have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos htmHitPos hbPos β j
        have haBd := htmA hγLt1
        have htmLeT0 : f64ValRat tmHit ≤ R.T0_sgl := by
          have hT1 : (1 : Rat) ≤ R.T0_sgl := by
            unfold Tier2BlockRegime.T0_sgl
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
              (show 0 ≤ R.M_z / R.ρMin + R.M_β by
                have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
            grind
          have h1 := pow2Z_le_of_le (show (-398 : Int) ≤ 0 by omega)
          rw [pow2Z_zero] at h1; grind
        have hbSubTm : (bEx - f64ValRat tmHit).abs ≤
            R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
          rw [rat_abs_of_nn (by grind : 0 ≤ bEx - f64ValRat tmHit)]
          have h1 : f64ValRat tmHit + P.gWeight gF / R.ρMin ≤ R.T0_sgl + R.M_w / R.ρMin := by
            have := rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos; grind
          have h2 := Rat.mul_le_mul_of_nonneg_right h1
            (rat_div_nonneg R.γ_sgl_rel_nonneg (by decide : (0 : Rat) < 2))
          have h3 : (R.T0_sgl + R.M_w / R.ρMin) * (R.γ_sgl_rel / 2) ≤
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
            have := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + R.M_w / R.ρMin by
                have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind)
              R.γ_sgl_rel_nonneg
            grind
          grind
        have hsExLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
          Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
            ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
        have hLipBd :
            (P.sglProxCoord gF Lg β j bEx - P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
            (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
          have h1 : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs /
              P.gWeight gF ≤ R.M_z / R.wMin := by
            have ha := rat_div_le_div_of_nonneg_right hsExLe hgwPos
            have hb := rat_one_div_le_one_div R.hwMinPos (R.hgwLo gF hkind hgwPos)
            have hc := Rat.mul_le_mul_of_nonneg_left hb R.M_z_nonneg
            have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
            rw [he, he] at hc; exact Rat.le_trans ha hc
          have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
            h1 hbSubTm
          have h3 : R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel ≤
              (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
            have := Rat.mul_nonneg
              (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
              (Rat.le_of_lt R.T0_sgl_pos)
            have := eta64_pos; grind
          have h4 := Rat.mul_le_mul_of_nonneg_left h3 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
          grind
        have ht1 := rat_abs_add_le (nbVal - P.sglProxCoord gF Lg β j (f64ValRat tmHit))
          (P.sglProxCoord gF Lg β j (f64ValRat tmHit) - P.sglProxCoord gF Lg β j bEx)
        rw [show nbVal - P.sglProxCoord gF Lg β j (f64ValRat tmHit) +
              (P.sglProxCoord gF Lg β j (f64ValRat tmHit) - P.sglProxCoord gF Lg β j bEx) =
            nbVal - P.sglProxCoord gF Lg β j bEx by grind,
          show (P.sglProxCoord gF Lg β j (f64ValRat tmHit) - P.sglProxCoord gF Lg β j bEx).abs =
              (P.sglProxCoord gF Lg β j bEx - P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs by
            rw [← rat_abs_neg]; congr 1; grind] at ht1
        have ht2 := rat_abs_add_le nbVal (-P.sglProxCoord gF Lg β j (f64ValRat tmHit))
        rw [show nbVal + -P.sglProxCoord gF Lg β j (f64ValRat tmHit) =
              nbVal - P.sglProxCoord gF Lg β j (f64ValRat tmHit) by grind, rat_abs_neg] at ht2
        unfold Tier2BlockRegime.ε_sgl; grind

/-- Helper for `t_star > 0` in `1 ≤ R.γ_sgl_rel` (covers both finite and `+∞` `aJ`). -/
private theorem sgl_tStar_pos_bigγ_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg bEx : Rat}
    (_hLgF : f64IsFinite LgW = true) (_hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htsF : f64IsFinite tStar = true) (htsPos : 0 < f64ValRat tStar)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hbPos : 0 < bEx) (hγBig : 1 ≤ R.γ_sgl_rel)
    (j : Fin P.p)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (_hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (_hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (ha1NN : (UnpackedFloat.add .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (pb.rhoWs.getD j.val 0#64))).isNaN = false)
    (ha1F : f64IsFinite (f64Add LgW (pb.rhoWs.getD j.val 0#64)) = true)
    (ha1Lo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat (f64Add LgW (pb.rhoWs.getD j.val 0#64))) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
      (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
    ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  have htsNe : f64ValRat tStar ≠ 0 := by grind
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => by
    have := R.hrhoLo c; have := R.hρMinPos; grind
  have hLgRhoPos : 0 < Lg + P.rho j := hApos j
  have hp2 : 2 ≤ P.p := by have := P.blockSize_le_p gF; omega
  have h2T0 : 2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
    have hpGe2 : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2
    have h1 := Rat.mul_le_mul_of_nonneg_right hpGe2
      (show 0 ≤ R.M_z / R.ρMin + R.M_β by
        have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
    unfold Tier2BlockRegime.T0_sgl; grind
  have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
    Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
      ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
  have hcl0Bd : (optClamp (P.lo j) (P.hi j) 0).abs ≤ R.M_β := by
    have h1 := optClamp_zero_abs_le (P.hbox j) (u := β j)
    rw [optClamp_eq_self (hBox j).1 (hBox j).2] at h1; exact Rat.le_trans h1 (hβBd j)
  have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
    have := Rat.mul_le_mul_of_nonneg_left hγBig (Rat.le_of_lt R.T0_sgl_pos); grind
  have hrestNN0 : 0 ≤ R.ε_elit := R.ε_elit_nonneg
  have hMzγNN : 0 ≤ (R.M_z / R.wMin) *
      ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt R.T0_sgl_pos)
    have h2 := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
    have h3 := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + R.M_w / R.ρMin by
      have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
    have := eta64_pos
    exact Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) (by grind)
  have hTerm4NN : 0 ≤ (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
    rat_div_nonneg (show 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
        (by grind : 0 ≤ R.M_z + R.δ_z); grind) R.hρMinPos
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htsF htsNe
  have hqPosOrInf : (f64IsFinite (f64Div gwW tStar) = true ∧ 0 ≤ f64ValRat (f64Div gwW tStar)) ∨
      f64Div gwW tStar = 0x7FF0000000000000#64 := by
    have h1 := nearestOrOverflow_nonneg_fin_or_posInf
      (by rw [hgwV]; exact rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) hqNO
      (isFloatNaN_pack_of_false hqNN)
    rcases h1 with hf | hpi
    · left; refine ⟨hf, ?_⟩
      have hnear := fdiv_isNearestF64 hgwF htsF htsNe hf
      have h0 := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, hgwV] at h0
      have hqp := rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos
      rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div gwW tStar) - _)] at h0
      split at h0 <;> split at h0 <;> grind
    · exact Or.inr hpi
  have ha1NN2 : 0 ≤ f64ValRat (f64Add LgW rhoJ) := by
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64) (Rat.le_of_lt hLgRhoPos)
    grind
  have haJOrInf : (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ((f64IsFinite (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = true ∧
        (1 - 2 * u64) * (Lg + P.rho j) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))) ∨
       f64Add (f64Add LgW rhoJ) (f64Div gwW tStar) = 0x7FF0000000000000#64) := by
    rcases hqPosOrInf with ⟨hqF, hqValNN⟩ | hqInf
    · have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
      refine ⟨haJNN, ?_⟩
      have h1 := nearestOrOverflow_nonneg_fin_or_posInf (by grind) haJNO
        (isFloatNaN_pack_of_false haJNN)
      rcases h1 with haJF | hpi
      · left; refine ⟨haJF, ?_⟩
        have hrel := fadd_exact_subnormal_relErr ha1F hqF haJF
        rw [rat_abs_of_nn
            (by grind : 0 ≤ f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)),
          rat_abs_le_iff] at hrel
        have ha := Rat.mul_le_mul_of_nonneg_left ha1Lo
          (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
        have hb := Rat.mul_le_mul_of_nonneg_left
          (show f64ValRat (f64Add LgW rhoJ) ≤
              f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)
            by grind) (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
        have hc : (1 - 2 * u64) * (Lg + P.rho j) ≤ (1 - u64) * ((1 - u64) * (Lg + P.rho j)) := by
          have := Rat.mul_nonneg (ratSq_nonneg u64) (Rat.le_of_lt hLgRhoPos)
          unfold ratSq at this; grind
        grind
      · exact Or.inr hpi
    · rw [hqInf]; have ⟨h1, h2⟩ := f64Add_posInf_eq ha1F; exact ⟨h1, Or.inr h2⟩
  rcases haJOrInf.2 with ⟨haJF, haJLo⟩ | haJInf
  · have h2u : 2 * u64 ≤ 1 / 4 := by
      unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
      rw [pow2Z_neg_eq3 4 (by omega)] at h; grind
    have haJPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
      have := rat_mul_pos (show 0 < 1 - 2 * u64 by grind) hLgRhoPos; grind
    have haJLoHalf : R.ρMin / 2 ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left
        (show R.ρMin ≤ Lg + P.rho j by have := R.hrhoLo j; grind)
        (by grind : 0 ≤ 1 - 2 * u64)
      have h2 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 / 2 : Rat) ≤ 1 - 2 * u64)
        (Rat.le_of_lt R.hρMinPos)
      grind
    have hdivBd : (1 + u64) * (f64ValRat zj).abs /
        f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) ≤ pow2Z 800 := by
      have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
      have hρ51 : pow2Z (-51) ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [rat_div_le_iff haJPos]
      have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 := by
        have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
          rw [pow2Z_nat_eq 1]; have := u64_le_half_z; grind
        exact pow2Z_mul_le_z (by have := u64_pos; grind) (rat_abs_nonneg _) h1u hzj403 (c := 404)
          (by omega)
      have hrhs :
          pow2Z 749 ≤ pow2Z 800 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hρ51 (Rat.le_of_lt (pow2Z_pos 800))
        rw [← pow2Z_add] at h1; exact h1
      have hlt := pow2Z_le_of_le (show (404 : Int) ≤ 749 by omega); grind
    have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
      hlpNN hlnNN (by have := P.hlamPos j; have := P.hlamNeg j; grind) haJPos haJPos
      hzjErr
      (show (f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) -
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))).abs ≤ 0 by
        rw [show f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) -
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (show (f64ValRat lpJ - P.lamPos j).abs ≤ 0 by
        rw [hlpV, show P.lamPos j - P.lamPos j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (show (f64ValRat lnJ - P.lamNeg j).abs ≤ 0 by
        rw [hlnV, show P.lamNeg j - P.lamNeg j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega))) hdivBd
    rcases hprox with ⟨hGood, hnbF, hnbSat, hnbErr0⟩
    refine ⟨hqNN, ha1NN, haJOrInf.1, Or.inl hGood, hnbF, hnbSat, ?_⟩
    let aVal := f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
    have h1m2 : (1 - 2 * u64) * R.ρMin ≤ aVal :=
      Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left (show R.ρMin ≤ Lg + P.rho j by have := R.hrhoLo j; grind)
          (by grind : 0 ≤ 1 - 2 * u64)) haJLo
    have hinv1 := rat_one_div_le_one_div (rat_mul_pos (by grind : 0 < 1 - 2 * u64) R.hρMinPos) h1m2
    have h1inv : 1 / ((1 - 2 * u64) * R.ρMin) ≤ (1 + 4 * u64) / R.ρMin := by
      have h1u : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
        have hp : 0 < 1 - 2 * u64 := by grind
        rw [rat_div_le_iff hp]
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 * u64)
          (by grind : 0 ≤ 1 - 4 * u64)
        grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1u
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) R.hρMinPos)
      have : 1 - 2 * u64 ≠ 0 := by grind
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have he1 : 1 / (1 - 2 * u64) * (1 / R.ρMin) = 1 / ((1 - 2 * u64) * R.ρMin) := by grind
      have he2 : (1 + 4 * u64) * (1 / R.ρMin) = (1 + 4 * u64) / R.ρMin := by grind
      grind
    have hclBd : (optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)).abs ≤
        (1 + 4 * u64) * (R.M_z / R.ρMin) + R.M_β := by
      have h1 := optClamp_abs_le_add_feas (P.hbox j) (hBox j)
        (u := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)
      have habsD : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal).abs =
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs / aVal := by
        have hm := rat_abs_mul
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) aVal
        have : aVal ≠ 0 := by grind
        rw [rat_abs_of_nn (Rat.le_of_lt haJPos),
          show ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal * aVal =
            ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) by grind] at hm; grind
      have hsLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
        Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
      have hq1 := rat_div_le_div_of_nonneg_right hsLe haJPos
      have hq2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinv1 h1inv) R.M_z_nonneg
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have : aVal ≠ 0 := by grind
      have he1 : R.M_z * (1 / aVal) = R.M_z / aVal := by grind
      have he2 : R.M_z * ((1 + 4 * u64) / R.ρMin) = (1 + 4 * u64) * (R.M_z / R.ρMin) := by grind
      have := hβBd j; rw [habsD] at h1; grind
    have hnbErr1 : (f64ValRat nb - optClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)).abs ≤
        (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
      have hsCLe :
          (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs ≤ R.M_z + R.δ_z :=
        Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
      have hnum : (2 + u64) * u64 *
            (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs +
          R.δ_z ≤ R.δ_z + 3 * u64 * (R.M_z + R.δ_z) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hsCLe
          (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
        have h2 := Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : 2 + u64 ≤ 3)
            (Rat.le_of_lt u64_pos))
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
        grind
      have hnumNN : 0 ≤ R.δ_z + 3 * u64 * (R.M_z + R.δ_z) := by
        have := R.δ_z_nonneg; have := R.M_z_nonneg
        have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.le_of_lt u64_pos))
          (by grind : 0 ≤ R.M_z + R.δ_z); grind
      have h1 := rat_div_le_div_of_nonneg_right hnum haJPos
      have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinv1 h1inv) hnumNN
      have h3 : (1 + 4 * u64) * (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) ≤
          R.δ_z + 10 * u64 * (R.M_z + R.δ_z) := by
        have ha := Rat.mul_le_mul_of_nonneg_left
          (by have := R.M_z_nonneg; grind : R.δ_z ≤ R.M_z + R.δ_z)
          (by have := u64_pos; grind : 0 ≤ 4 * u64)
        have hb : 4 * u64 * (3 * u64 * (R.M_z + R.δ_z)) ≤ 3 * u64 * (R.M_z + R.δ_z) := by
          have := Rat.mul_le_mul_of_nonneg_right (by grind : 4 * u64 ≤ 1)
            (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.le_of_lt u64_pos))
              (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z))
          grind
        grind
      have h4 := rat_div_le_div_of_nonneg_right h3 R.hρMinPos
      have : aVal ≠ 0 := by grind
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have hcomb : (1 + u64) * u64 *
            (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs / aVal +
          u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs / aVal +
          (R.δ_z + 0) / aVal +
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * 0 / (aVal * aVal) =
          ((2 + u64) * u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs +
            R.δ_z) / aVal := by
        grind
      have heA : (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) * (1 / aVal) =
          (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) / aVal := by grind
      have heB : (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) * ((1 + 4 * u64) / R.ρMin) =
          ((1 + 4 * u64) * (R.δ_z + 3 * u64 * (R.M_z + R.δ_z))) / R.ρMin := by grind
      dsimp only [nb, sglXFlWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ, aVal] at hnbErr0 hcomb heA heB ⊢
      grind
    have ht1 := rat_abs_add_le
      (f64ValRat nb - optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal))
      (optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) -
        P.sglProxCoord gF Lg β j bEx)
    rw [show f64ValRat nb - optClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) +
          (optClamp (P.lo j) (P.hi j)
            (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) -
            P.sglProxCoord gF Lg β j bEx) =
        f64ValRat nb - P.sglProxCoord gF Lg β j bEx by grind] at ht1
    have ht2 := rat_abs_add_le
      (optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal))
      (-P.sglProxCoord gF Lg β j bEx)
    rw [show optClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) +
          -P.sglProxCoord gF Lg β j bEx =
        optClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal) -
          P.sglProxCoord gF Lg β j bEx by grind, rat_abs_neg] at ht2
    have h4uMz : 4 * u64 * (R.M_z / R.ρMin) + (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have heq : 4 * u64 * (R.M_z / R.ρMin) + (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin =
          (R.δ_z + 14 * u64 * R.M_z + 10 * u64 * R.δ_z) / R.ρMin := by grind
      rw [heq]; refine rat_div_le_div_of_nonneg_right ?_ R.hρMinPos
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.δ_z_nonneg; grind
    have heta330 : eta64 ≤ pow2Z (-330) := by unfold eta64; exact pow2Z_le_of_le (by omega)
    unfold Tier2BlockRegime.ε_sgl; grind
  · have hp := vsolvScalarProxStep_posInf hzjF hlpF hlnF hloD hhiD (P.hbox j) hlpNN hlnNN
      (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega)))
    have hGood : ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
        lpJ lnJ loJ hiJ := by rw [haJInf]; exact hp.1
    have hnbEq2 : nb = vsolvScalarProxStep zj 0x7FF0000000000000#64 lpJ lnJ loJ hiJ := by
      dsimp only [nb]; unfold sglXFlWord; rw [haJInf]
    refine ⟨hqNN, ha1NN, haJOrInf.1, hGood, hnbEq2 ▸ hp.2.1, hnbEq2 ▸ hp.2.2.2, ?_⟩
    rw [hnbEq2, hp.2.2.1]
    have htri := rat_abs_add_le (optClamp (P.lo j) (P.hi j) 0) (-P.sglProxCoord gF Lg β j bEx)
    rw [show optClamp (P.lo j) (P.hi j) 0 + -P.sglProxCoord gF Lg β j bEx =
          optClamp (P.lo j) (P.hi j) 0 - P.sglProxCoord gF Lg β j bEx by grind, rat_abs_neg] at htri
    have h1 : R.M_β + (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
      have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; grind
    have := pow2Z_pos (-330); unfold Tier2BlockRegime.ε_sgl; grind

/-- Helper for `t_star > 0` in tiny-radius mode (covers finite AND `+∞` `aJ`). -/
private theorem sgl_tStar_pos_tiny_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx hiVal : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htsF : f64IsFinite tStar = true) (htsPos : 0 < f64ValRat tStar)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (htsLeHi : f64ValRat tStar ≤ (1 + 4 * u64) * hiVal + eta64)
    (hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (ha1NN : (UnpackedFloat.add .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (pb.rhoWs.getD j.val 0#64))).isNaN = false)
    (ha1F : f64IsFinite (f64Add LgW (pb.rhoWs.getD j.val 0#64)) = true)
    (ha1Lo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat (f64Add LgW (pb.rhoWs.getD j.val 0#64)))
    (hGoodInf : ProxInputsOptGood (sglZjWord LgW betaWs gradWs j.val)
      (f64Add LgW (pb.rhoWs.getD j.val 0#64)) (pb.lpWs.getD j.val 0#64)
      (pb.lnWs.getD j.val 0#64) (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hxInfSat : loSat (P.lo j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) ∧
      hiSat (P.hi j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520))
    (hxInfErr : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
      (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
    ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  have htsNe : f64ValRat tStar ≠ 0 := by grind
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hLgRhoPos : 0 < Lg + P.rho j := by have := R.hrhoLo j; have := R.hρMinPos; grind
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htsF htsNe
  have hqPosOrInf : (f64IsFinite (f64Div gwW tStar) = true ∧ 0 ≤ f64ValRat (f64Div gwW tStar) ∧
        (1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64 ≤ f64ValRat (f64Div gwW tStar)) ∨
      f64Div gwW tStar = 0x7FF0000000000000#64 := by
    have h1 := nearestOrOverflow_nonneg_fin_or_posInf
      (by rw [hgwV]; exact rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) hqNO
      (isFloatNaN_pack_of_false hqNN)
    rcases h1 with hf | hpi
    · left
      have hmix := fdiv_mixedRnErr hgwF htsF htsNe hf
      unfold MixedRnErr at hmix
      rw [hgwV, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos), rat_abs_le_iff] at hmix
      have hnear := fdiv_isNearestF64 hgwF htsF htsNe hf
      have h0 := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, hgwV] at h0
      have hqp := rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos
      have hnn : 0 ≤ f64ValRat (f64Div gwW tStar) := by
        rw [rat_abs_eq (0 - _), rat_abs_eq (f64ValRat (f64Div gwW tStar) - _)] at h0
        split at h0 <;> split at h0 <;> grind
      exact ⟨hf, hnn, by grind⟩
    · exact Or.inr hpi
  have ha1NN2 : 0 ≤ f64ValRat (f64Add LgW rhoJ) := by
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64) (Rat.le_of_lt hLgRhoPos)
    grind
  have haJOrInf : (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ((f64IsFinite (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = true ∧
        (1 - u64) * f64ValRat (f64Add LgW rhoJ) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) ∧
        (1 - u64) * (f64ValRat (f64Add LgW rhoJ) +
          ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64)) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))) ∨
       f64Add (f64Add LgW rhoJ) (f64Div gwW tStar) = 0x7FF0000000000000#64) := by
    rcases hqPosOrInf with ⟨hqF, hqValNN, hqLo⟩ | hqInf
    · have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
      refine ⟨haJNN, ?_⟩
      have h1 := nearestOrOverflow_nonneg_fin_or_posInf (by grind) haJNO
        (isFloatNaN_pack_of_false haJNN)
      rcases h1 with haJF | hpi
      · left
        have hrel := fadd_exact_subnormal_relErr ha1F hqF haJF
        rw [rat_abs_of_nn
            (by grind : 0 ≤ f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)),
          rat_abs_le_iff] at hrel
        have ha := Rat.mul_le_mul_of_nonneg_left
          (show f64ValRat (f64Add LgW rhoJ) ≤
              f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)
            by grind) (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
        have hb := Rat.mul_le_mul_of_nonneg_left
          (show f64ValRat (f64Add LgW rhoJ) +
              ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64) ≤
            f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar) by grind)
          (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
        exact ⟨haJF, by grind, by grind⟩
      · exact Or.inr hpi
    · rw [hqInf]; have ⟨h1, h2⟩ := f64Add_posInf_eq ha1F; exact ⟨h1, Or.inr h2⟩
  have h8 : 8 * pow2Z (-397) = pow2Z (-394) := by
    rw [show (-394 : Int) = -397 + 1 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one,
      pow2Z_add_one]; grind
  have h12e : 12 * eta64 ≤ pow2Z (-394) := by
    have h1 : (12 : Rat) ≤ pow2Z (4 : Nat) := by rw [pow2Z_nat_eq 4]; decide
    have h2 := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 12) (Rat.le_of_lt eta64_pos) h1
      eta64_le_pow2Z_z (c := -1071) (by omega)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have h393 : 2 * pow2Z (-394) = pow2Z (-393) := by rw [← pow2Z_add_one]; rfl
  rcases haJOrInf.2 with ⟨haJF, haJGeA1, haJGeQ⟩ | haJInf
  · have ha1Pos : 0 < f64ValRat (f64Add LgW rhoJ) := by
      have := rat_mul_pos (show 0 < 1 - u64 by have := u64_le_half_z; grind) hLgRhoPos; grind
    have haJPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
      have := rat_mul_pos (show 0 < 1 - u64 by have := u64_le_half_z; grind) ha1Pos; grind
    have hdivBd : (1 + u64) * (f64ValRat zj).abs /
        f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) ≤ pow2Z 800 := by
      have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
      have h2u : (1 - u64) * (1 - u64) ≥ 1 / 2 := by
        have hu4 : u64 ≤ 1 / 4 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(2 : Nat) by omega)
          rw [pow2Z_neg_eq3 2 (by omega)] at h; grind
        have := ratSq_nonneg u64; unfold ratSq at this; grind
      have hρLo : R.ρMin / 2 ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left ha1Lo
          (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
        have h2 := Rat.mul_le_mul_of_nonneg_left
          (show R.ρMin ≤ Lg + P.rho j by have := R.hrhoLo j; grind)
          (by have := u64_le_half_z; grind : 0 ≤ (1 - u64) * (1 - u64))
        have h3 := Rat.mul_le_mul_of_nonneg_right h2u (Rat.le_of_lt R.hρMinPos)
        grind
      have hρ51 : pow2Z (-51) ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      rw [rat_div_le_iff haJPos]
      have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 := by
        have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
          rw [pow2Z_nat_eq 1]; have := u64_le_half_z; grind
        exact pow2Z_mul_le_z (by have := u64_pos; grind) (rat_abs_nonneg _) h1u hzj403 (c := 404)
          (by omega)
      have hrhs :
          pow2Z 749 ≤ pow2Z 800 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hρ51 (Rat.le_of_lt (pow2Z_pos 800))
        rw [← pow2Z_add] at h1; exact h1
      have hlt := pow2Z_le_of_le (show (404 : Int) ≤ 749 by omega); grind
    have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
      hlpNN hlnNN (by have := P.hlamPos j; have := P.hlamNeg j; grind) haJPos haJPos
      (show (f64ValRat zj - f64ValRat zj).abs ≤ 0 by
        rw [show f64ValRat zj - f64ValRat zj = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (show (f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) -
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))).abs ≤ 0 by
        rw [show f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) -
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (show (f64ValRat lpJ - P.lamPos j).abs ≤ 0 by
        rw [hlpV, show P.lamPos j - P.lamPos j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (show (f64ValRat lnJ - P.lamNeg j).abs ≤ 0 by
        rw [hlnV, show P.lamNeg j - P.lamNeg j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
      (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega))) hdivBd
    rcases hprox with ⟨hGood, hnbF, hnbSat, _⟩
    refine ⟨hqNN, ha1NN, haJOrInf.1, Or.inl hGood, hnbF, hnbSat, ?_⟩
    refine sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
      hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      hxInfCoord hxInfErr ha0 hTiny ?_
    rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, hhiLeTm, htmCoord, _⟩
    · have hdenLe : f64ValRat (f64Add LgW rhoJ) ≤
          2 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have := Rat.mul_le_mul_of_nonneg_right
          (by have := u64_le_half_z; grind : (1 / 2 : Rat) ≤ 1 - u64)
          (Rat.le_of_lt ha1Pos)
        grind
      have hcmp := vsolvScalarProxStep_abs_le_of_den_le hzjF haJF ha1F hlpF hlnF hloD hhiD
        (P.hbox j) haJPos ha1Pos hdenLe hGood hGoodInf
      have hxInfSmall :
          (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤ pow2Z (-397) := by
        have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
          have hp20 := dim_le_pow2Z20_z P.hp.2
          have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
            u64_le_pow2Z_z (c := -33) (by omega)
          have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
          rw [pow2Z_neg_eq3 4 (by omega)] at hb; grind
        have h1 : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ (3 / 2) * pow2Z (-398) := by
          by_cases hnn : 0 ≤ f64ValRat tHi
          · exact rat_mul_le_mul_nn
              (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
              hnn (by grind) (by grind)
          · have hneg : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ 0 := by
              have := Rat.mul_nonneg (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
                (show 0 ≤ -f64ValRat tHi by grind)
              grind
            have := pow2Z_pos (-398); grind
        have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
          have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
            rw [show (-398 : Int) = -399 + 1 by omega, pow2Z_add_one]; grind
          rw [h399]; exact pow2Z_le_of_le (by omega)
        have h397 : 2 * pow2Z (-398) = pow2Z (-397) := by rw [← pow2Z_add_one]; rfl
        grind
      dsimp only [nb, sglXFlWord, sglXInfWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ] at hcmp hxInfSmall ⊢
      grind
    · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
        Rat.le_trans (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by omega))
      have htmHitPos : 0 < f64ValRat tmHit := by have := pow2Z_pos (-400); grind
      have hHitC := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      rcases hHitC with ⟨_, _, _, _, _, haRefF, haRefErr, hGoodRef, _, _, _, _, _⟩
      rw [hLgV] at haRefErr
      have htsLe2Tm : f64ValRat tStar ≤ (3 / 2) * f64ValRat tmHit := by
        have h4u : 4 * u64 ≤ 1 / 4 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
          rw [pow2Z_neg_eq3 4 (by omega)] at h; grind
        have h1 : (1 + 4 * u64) * hiVal ≤ (5 / 4) * f64ValRat tmHit := by
          by_cases hnn : 0 ≤ hiVal
          · exact rat_mul_le_mul_nn (by have := u64_pos; grind) hnn (by grind) hhiLeTm
          · have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
              (by grind : 0 ≤ -hiVal)
            have := htmHitPos; grind
        have heta : eta64 ≤ (1 / 4) * f64ValRat tmHit := by
          have h402 : (1 / 4 : Rat) * pow2Z (-400) = pow2Z (-402) := by
            rw [show (-400 : Int) = -402 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
          have h1' : eta64 ≤ pow2Z (-402) := by unfold eta64; exact pow2Z_le_of_le (by omega)
          have h2' := Rat.mul_le_mul_of_nonneg_left htmLo (by grind : (0 : Rat) ≤ 1 / 4); grind
        grind
      have hdenLe : f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) ≤
          2 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have hgwDiv :
            (2 / 3) * (P.gWeight gF / f64ValRat tmHit) ≤ P.gWeight gF / f64ValRat tStar := by
          have hinv := rat_one_div_le_one_div htsPos htsLe2Tm
          have hm := Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_of_lt hgwPos)
          have : f64ValRat tmHit ≠ 0 := by grind
          have : f64ValRat tStar ≠ 0 := by grind
          have he1 : P.gWeight gF * (1 / ((3 / 2) * f64ValRat tmHit)) =
              (2 / 3) * (P.gWeight gF / f64ValRat tmHit) := by grind
          have he2 : P.gWeight gF * (1 / f64ValRat tStar) = P.gWeight gF / f64ValRat tStar := by
            grind
          grind
        have h4u : 4 * u64 ≤ 1 / 100 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(9 : Nat) by omega)
          rw [pow2Z_neg_eq3 9 (by omega)] at h; grind
        have hetaSmall : eta64 ≤ (1 / 100) * (Lg + P.rho j) := by
          have hρ50 := R.hNoOverflow.2.2.2.2.2.2.1
          have h1 : eta64 ≤ pow2Z (-100) := by unfold eta64; exact pow2Z_le_of_le (by omega)
          have h2 : pow2Z (-100) ≤ (1 / 100) * pow2Z (-50) := by
            have h57 : pow2Z (-57) ≤ (1 / 100 : Rat) * pow2Z (-50) := by
              have h7 : (1 / 128 : Rat) ≤ 1 / 100 := by grind
              have h128 : pow2Z (-7) = 1 / 128 := pow2Z_neg_eq3 7 (by omega)
              have hm := Rat.mul_le_mul_of_nonneg_right (h128 ▸ h7) (Rat.le_of_lt (pow2Z_pos (-50)))
              rw [← pow2Z_add] at hm; exact hm
            exact Rat.le_trans (pow2Z_le_of_le (by omega)) h57
          have h3 := Rat.mul_le_mul_of_nonneg_left (show pow2Z (-50) ≤ Lg + P.rho j by
            have := R.hrhoLo j; grind) (by grind : (0 : Rat) ≤ 1 / 100)
          grind
        have hdTmPos : 0 < Lg + P.rho j + P.gWeight gF / f64ValRat tmHit := by
          have := rat_div_pos hgwPos htmHitPos; grind
        have haRefLe : f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) ≤
            (101 / 100) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) := by
          rw [rat_abs_le_iff] at haRefErr
          have := Rat.mul_le_mul_of_nonneg_right h4u (Rat.le_of_lt hdTmPos); grind
        have haJGe : (6 / 10) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) ≤
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
          have hinner : (65 / 100) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) ≤
              f64ValRat (f64Add LgW rhoJ) +
                ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64) := by
            have hA := Rat.mul_le_mul_of_nonneg_right (by grind : (99 / 100 : Rat) ≤ 1 - u64)
              (Rat.le_of_lt hLgRhoPos)
            have hB := Rat.mul_le_mul_of_nonneg_left hgwDiv
              (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
            have hC := Rat.mul_le_mul_of_nonneg_right (by grind : (99 / 100 : Rat) ≤ 1 - u64)
              (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2 / 3)
                (rat_div_nonneg (Rat.le_of_lt hgwPos) htmHitPos))
            grind
          have hmul := Rat.mul_le_mul_of_nonneg_left hinner
            (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
          have hmul2 := Rat.mul_le_mul_of_nonneg_right (by grind : (99 / 100 : Rat) ≤ 1 - u64)
            (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 65 / 100) (Rat.le_of_lt hdTmPos))
          grind
        grind
      have haRefPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) := by
        rw [rat_abs_le_iff] at haRefErr
        have h4u : 4 * u64 ≤ 1 / 2 := by
          unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(3 : Nat) by omega)
          rw [pow2Z_neg_eq3 3 (by omega)] at h; grind
        have hdPos : 0 < Lg + P.rho j + P.gWeight gF / f64ValRat tmHit := by
          have := rat_div_pos hgwPos htmHitPos; grind
        have := Rat.mul_le_mul_of_nonneg_right h4u (Rat.le_of_lt hdPos); grind
      have hcmp := vsolvScalarProxStep_abs_le_of_den_le hzjF haJF haRefF hlpF hlnF hloD hhiD
        (P.hbox j) haJPos haRefPos hdenLe hGood hGoodRef
      have h397 := htmCoord j hj0 hj1
      dsimp only [nb, sglXFlWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ] at hcmp h397 ⊢
      grind
  · have hp := vsolvScalarProxStep_posInf hzjF hlpF hlnF hloD hhiD (P.hbox j) hlpNN hlnNN
      (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega)))
    have hGood : ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
        lpJ lnJ loJ hiJ := by rw [haJInf]; exact hp.1
    have hnbEq2 : nb = vsolvScalarProxStep zj 0x7FF0000000000000#64 lpJ lnJ loJ hiJ := by
      dsimp only [nb]; unfold sglXFlWord; rw [haJInf]
    refine ⟨hqNN, ha1NN, haJOrInf.1, hGood, hnbEq2 ▸ hp.2.1, hnbEq2 ▸ hp.2.2.2, ?_⟩
    rw [hnbEq2, hp.2.2.1]
    refine sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
      hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      hxInfCoord hxInfErr ha0 hTiny ?_
    rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, _, htmCoord, _⟩
    · have hle := optClamp_zero_abs_le (P.hbox j)
        (u := f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
      rw [optClamp_eq_self hxInfSat.1 hxInfSat.2] at hle
      have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
        have hp20 := dim_le_pow2Z20_z P.hp.2
        have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
          u64_le_pow2Z_z (c := -33) (by omega)
        have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq3 4 (by omega)] at hb; grind
      have h1 : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ (3 / 2) * pow2Z (-398) := by
        by_cases hnn : 0 ≤ f64ValRat tHi
        · exact rat_mul_le_mul_nn
            (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
            hnn (by grind) (by grind)
        · have hneg : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ 0 := by
            have := Rat.mul_nonneg (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
              (show 0 ≤ -f64ValRat tHi by grind)
            grind
          have := pow2Z_pos (-398); grind
      have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
        have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
          rw [show (-398 : Int) = -399 + 1 by omega, pow2Z_add_one]; grind
        rw [h399]; exact pow2Z_le_of_le (by omega)
      have h397 : 2 * pow2Z (-398) = pow2Z (-397) := by rw [← pow2Z_add_one]; rfl
      have h393' := pow2Z_le_of_le (show (-397 : Int) ≤ -393 by omega); grind
    · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
        Rat.le_trans (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by omega))
      have hHitC := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      have hHitSat : loSat (P.lo j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) ∧
          hiSat (P.hi j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) :=
        hHitC.2.2.2.2.2.2.2.2.2.1
      have hle := optClamp_zero_abs_le (P.hbox j)
        (u := f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
      rw [optClamp_eq_self hHitSat.1 hHitSat.2] at hle
      have h397 := htmCoord j hj0 hj1
      have h393' := pow2Z_le_of_le (show (-397 : Int) ≤ -393 by omega); grind

/-- General `!uniform_unb` Loop-2 coordinate accuracy (`|nb - sglProxCoord| ≤ R.ε_sgl`)
covering BOTH `t_star > 0.0` AND `!(t_star > 0.0)`, and ALL 3 modes of `SglBisectRes`! -/
public theorem sgl_tStar_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hRes : SglBisectRes R gF pb LgW gwW tHi betaWs gradWs aEx bEx tStar)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520)) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := if fcmpLeaf .gt .d tStar 0#64 then
        sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
      else
        if fcmpLeaf .lt .d 0#64 loJ then loJ
        else if fcmpLeaf .gt .d 0#64 hiJ then hiJ
        else 0#64
    (fcmpLeaf .gt .d tStar 0#64 = true →
      (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ) ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  rcases hRes with ⟨htsF, htsNN, _, hMode⟩
  have hbPos : 0 < bEx := by grind
  have hxInf := sgl_xinf_pure R (hLgNN := hLgV ▸ hLgNN) (hLgLe := hLgV ▸ hLgLe)
    hLgF hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
  rcases hxInf with ⟨ha1NN, ha1F, ha1Lo, hGoodInf, _, hxInfSat, hxInfErr, _⟩
  rw [hLgV] at ha1Lo hxInfErr
  have hxInfSat' : loSat (P.lo j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) ∧
      hiSat (P.hi j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) := hxInfSat
  have hxInfErr' : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 :=
    hxInfErr
  by_cases hGt0 : fcmpLeaf .gt .d tStar 0#64 = true
  · have htsPos : 0 < f64ValRat tStar := (fcmpLeaf_gt_zero_iff htsF).mp hGt0
    have hnbEq : nb = sglXFlWord pb LgW gwW tStar betaWs gradWs j.val := by
      dsimp only [nb]; simp only [hGt0, ↓reduceIte]
    rw [hnbEq]
    rcases hMode with hγBig | ⟨htsLo, hts480, htsErr⟩ | ⟨hiVal, htsLeHi, hTiny⟩
    · have h := sgl_tStar_pos_bigγ_pure R gF hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        htsF htsPos hBox hβBd hbPos hγBig j hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV
        hlnF hlnV hloD hhiD ha1NN ha1F ha1Lo
      exact ⟨fun _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    · have hc := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htsF htsLo hts480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      rcases hc with ⟨hqNN, _, ha1NN', _, haJNN, _, _, hGood, hnbF, hnbSat, hnbErrA, _, _⟩
      rw [hLgV] at hnbErrA
      refine ⟨fun _ => ⟨hqNN, ha1NN', haJNN, Or.inl hGood⟩, hnbF, hnbSat, ?_⟩
      have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos hbPos htsPos β j
      have hsExLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
        Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
      have hLipBd :
          (P.sglProxCoord gF Lg β j (f64ValRat tStar) - P.sglProxCoord gF Lg β j bEx).abs ≤
          (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have h1 : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs /
            P.gWeight gF ≤ R.M_z / R.wMin := by
          have ha := rat_div_le_div_of_nonneg_right hsExLe hgwPos
          have hb := rat_one_div_le_one_div R.hwMinPos (R.hgwLo gF hkind hgwPos)
          have hc := Rat.mul_le_mul_of_nonneg_left hb R.M_z_nonneg
          have he : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
          rw [he, he] at hc; exact Rat.le_trans ha hc
        have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
          h1 htsErr
        grind
      have htri := rat_abs_add_le
        (f64ValRat (sglXFlWord pb LgW gwW tStar betaWs gradWs j.val) -
          P.sglProxCoord gF Lg β j (f64ValRat tStar))
        (P.sglProxCoord gF Lg β j (f64ValRat tStar) - P.sglProxCoord gF Lg β j bEx)
      rw [show f64ValRat (sglXFlWord pb LgW gwW tStar betaWs gradWs j.val) -
            P.sglProxCoord gF Lg β j (f64ValRat tStar) +
            (P.sglProxCoord gF Lg β j (f64ValRat tStar) - P.sglProxCoord gF Lg β j bEx) =
          f64ValRat (sglXFlWord pb LgW gwW tStar betaWs gradWs j.val) - P.sglProxCoord gF Lg β j bEx
        by grind] at htri
      have h15le16 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z); grind)
          R.hρMinPos
      have heta330 : eta64 ≤ pow2Z (-330) := by unfold eta64; exact pow2Z_le_of_le (by omega)
      have hrestNN0 := R.ε_elit_nonneg
      have hT0γNN := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
      unfold Tier2BlockRegime.ε_sgl
      dsimp only [sglXFlWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ] at hnbErrA htri ⊢
      grind
    · have h := sgl_tStar_pos_tiny_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        htsF htsPos hBox hβBd ha0 hab hdiff htsLeHi hTiny j hj0 hj1 hzjF hzjErr hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD ha1NN ha1F ha1Lo hGoodInf hxInfSat'
        hxInfCoord hxInfErr'
      exact ⟨fun _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · have hts0 : f64ValRat tStar = 0 := by
      by_cases hp : 0 < f64ValRat tStar
      · exact absurd ((fcmpLeaf_gt_zero_iff htsF).mpr hp) hGt0
      · grind
    have hnbEq : nb = (if fcmpLeaf .lt .d 0#64 loJ then loJ
        else if fcmpLeaf .gt .d 0#64 hiJ then hiJ else 0#64) := by
      dsimp only [nb]; simp only [hGt0, Bool.false_eq_true, ↓reduceIte]
    have ⟨hclF, hclV⟩ := ivClampOpt_eq_optClamp f64IsFinite_zero hloD hhiD (P.hbox j)
    rw [f64ValRat_zero] at hclV
    refine ⟨fun h => absurd h hGt0, hnbEq ▸ hclF,
      by rw [hnbEq, hclV]; exact optClamp_sat (P.hbox j) 0, ?_⟩
    rw [hnbEq, hclV]
    rcases hMode with hγBig | ⟨htsLo, _, _⟩ | ⟨hiVal, _, hTiny⟩
    · have hp2 : 2 ≤ P.p := by have := P.blockSize_le_p gF; omega
      have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => by
        have := R.hrhoLo c; have := R.hρMinPos; grind
      have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
        Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
      have hcl0Bd : (optClamp (P.lo j) (P.hi j) 0).abs ≤ R.M_β := by
        have h1 := optClamp_zero_abs_le (P.hbox j) (u := β j)
        rw [optClamp_eq_self (hBox j).1 (hBox j).2] at h1; exact Rat.le_trans h1 (hβBd j)
      have h2T0 : 2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
        have hpGe2 : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2
        have h1 := Rat.mul_le_mul_of_nonneg_right hpGe2
          (show 0 ≤ R.M_z / R.ρMin + R.M_β by
            have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
        unfold Tier2BlockRegime.T0_sgl; grind
      have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
        have := Rat.mul_le_mul_of_nonneg_left hγBig (Rat.le_of_lt R.T0_sgl_pos); grind
      have htri := rat_abs_add_le (optClamp (P.lo j) (P.hi j) 0) (-P.sglProxCoord gF Lg β j bEx)
      rw [show optClamp (P.lo j) (P.hi j) 0 + -P.sglProxCoord gF Lg β j bEx =
            optClamp (P.lo j) (P.hi j) 0 - P.sglProxCoord gF Lg β j bEx by grind,
        rat_abs_neg] at htri
      have h1 : R.M_β + (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
        have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; grind
      have hrest := R.ε_elit_nonneg
      have hMzγNN : 0 ≤ (R.M_z / R.wMin) *
          ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have h1 := Rat.mul_nonneg
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
          (Rat.le_of_lt R.T0_sgl_pos)
        have h2 := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
        have h3 := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + R.M_w / R.ρMin by
          have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
        have := eta64_pos
        exact Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) (by grind)
      have hTerm4NN : 0 ≤ (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_nonneg (show 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) by
          have := R.δ_z_nonneg; have := R.M_z_nonneg
          have := Rat.mul_nonneg
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
            (by grind : 0 ≤ R.M_z + R.δ_z); grind) R.hρMinPos
      have := pow2Z_pos (-330); unfold Tier2BlockRegime.ε_sgl; grind
    · exfalso; rw [hts0] at htsLo; have := pow2Z_pos (-400); grind
    · refine sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        hBox hβBd hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV
        hloD hhiD hxInfCoord hxInfErr' ha0 hTiny ?_
      rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, _, htmCoord, _⟩
      · have hle := optClamp_zero_abs_le (P.hbox j)
          (u := f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
        rw [optClamp_eq_self hxInfSat'.1 hxInfSat'.2] at hle
        have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
          have hp20 := dim_le_pow2Z20_z P.hp.2
          have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
            u64_le_pow2Z_z (c := -33) (by omega)
          have hb := pow2Z_le_of_le (show (-33 : Int) ≤ -(4 : Nat) by omega)
          rw [pow2Z_neg_eq3 4 (by omega)] at hb; grind
        have h1 : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ (3 / 2) * pow2Z (-398) := by
          by_cases hnn : 0 ≤ f64ValRat tHi
          · exact rat_mul_le_mul_nn
              (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
              hnn (by grind) (by grind)
          · have hneg : (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi ≤ 0 := by
              have := Rat.mul_nonneg (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
                have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
                (show 0 ≤ -f64ValRat tHi by grind)
              grind
            have := pow2Z_pos (-398); grind
        have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
          have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
            rw [show (-398 : Int) = -399 + 1 by omega, pow2Z_add_one]; grind
          rw [h399]; exact pow2Z_le_of_le (by omega)
        have h397 : 2 * pow2Z (-398) = pow2Z (-397) := by rw [← pow2Z_add_one]; rfl
        have h393 := pow2Z_le_of_le (show (-397 : Int) ≤ -393 by omega); grind
      · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
          Rat.le_trans (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by omega))
        have hHitC := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
          hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
          hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
        have hHitSat :
            loSat (P.lo j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) ∧
            hiSat (P.hi j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) :=
          hHitC.2.2.2.2.2.2.2.2.2.1
        have hle := optClamp_zero_abs_le (P.hbox j)
          (u := f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
        rw [optClamp_eq_self hHitSat.1 hHitSat.2] at hle
        have h397 := htmCoord j hj0 hj1
        have h393 := pow2Z_le_of_le (show (-397 : Int) ≤ -393 by omega); grind

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath
