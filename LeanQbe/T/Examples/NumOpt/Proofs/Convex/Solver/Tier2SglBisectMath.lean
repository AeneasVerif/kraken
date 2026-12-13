/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2SglBisectMath`: Pure SGL Loop-1, Bisection & Loop-2 Accuracy Kit

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside `sym =>` by `Tier2SglRate`:
1. Loop-1 coordinatewise `zj = Lg * β_j + gj`, `sj = soft(zj)`, `x_inf = prox(zj, Lg + rho_j)`,
   and `t_hi = f64Sqrt t_hi_sq` bounds (`sgl_zj_sj_pure`, `sgl_xinf_pure`, `sgl_tHi_bounds_pure`).
2. Bisection evaluation & 52-step loop invariants (`sgl_bisect_coord_pure`, `SglBisectInv`,
   `sgl_bisect_init_pure`, `sgl_bisect_step_pure`, `sgl_bisect_exit_pure`).
3. Loop-2 coordinatewise accuracy `|nb_j - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl` across all 4
   branches (`sgl_unb_coord_err_pure`, `sgl_zeroBox_coord_err_pure`, `sgl_tStar_coord_err_pure`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open Float.Model

/-! ## 1. Loop-1 Coordinatewise `zj`, `sj`, `x_inf` & `t_hi` Bounds -/

private theorem pow2Z_neg_eq' (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) :=
  pow2Z_neg_nat_eq k hk

/-- Pure IEEE-754 soft-threshold expression matching C0 `if (zj > lp) zj - lp else if (zj < -ln)
zj + ln else 0.0`. -/
@[expose] public def sglSoftFl (zj lpJ lnJ : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .gt .d zj lpJ then f64Sub zj lpJ
  else if fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) then f64Add zj lnJ
  else 0#64

/-- Discharges `zj = Lg * β_j + gj` and `sj = sglSoftFl zj lpJ lnJ` for a coordinate `j`. -/
public theorem sgl_zj_sj_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {LgW βJ gj lpJ lnJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hβF : f64IsFinite βJ = true) (hβV : f64ValRat βJ = β j)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hgjF : f64IsFinite gj = true)
    (hgjErr : (f64ValRat gj - P.corr β j).abs ≤ R.δ_dot + R.δ_drift)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j) :
    let Lg := f64ValRat LgW
    let p1 := f64Mul LgW βJ
    let zj := f64Add p1 gj
    let sj := sglSoftFl zj lpJ lnJ
    let zEx := Lg * β j + P.corr β j
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) zEx
    (UnpackedFloat.mul .binary64 (unpackFloat .d LgW) (unpackFloat .d βJ)).isNaN = false ∧
    f64IsFinite p1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d p1) (unpackFloat .d gj)).isNaN = false ∧
    f64IsFinite zj = true ∧
    (f64ValRat zj - zEx).abs ≤ R.δ_z ∧
    (f64ValRat zj).abs ≤ R.M_z + R.δ_z ∧
    (f64ValRat zj).abs ≤ pow2Z 403 ∧
    (f64ValRat lpJ < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpJ)).isNaN = false) ∧
    (f64ValRat zj < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnJ)).isNaN = false) ∧
    f64IsFinite sj = true ∧
    (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)).abs ≤
      u64 * (R.M_z + R.δ_z) ∧
    (f64ValRat sj - sEx).abs ≤ R.δ_z + u64 * (R.M_z + R.δ_z) ∧
    (f64ValRat sj).abs ≤ (1 + u64) * (R.M_z + R.δ_z) ∧
    (f64ValRat sj).abs ≤ pow2Z 460 := by
  intro Lg p1 zj sj zEx sEx
  have hpow := tier2_pow2_bounds R
  have ⟨_, _, hMβb, _, _, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
  have hzExBd : zEx.abs ≤ R.M_z := by
    have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
    rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j
    unfold Tier2BlockRegime.M_z Tier2BlockRegime.M_r; dsimp only [zEx]; grind
  have ⟨hp1NN, hp1NO⟩ := fmul_nearestOrOverflow hLgF hβF
  have hp1F : f64IsFinite p1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hp1NO ?_
    rw [rat_abs_mul, rat_abs_of_nn hLgNN, hβV]
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := pow2Z_mul_le_z (Rat.le_of_lt R.hLmaxPos) R.hMβ hLmaxb hMβb (c := 400) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans h1 h2) (by omega)
  have hp1Mix := fmul_mixedRnErr hLgF hβF hp1F
  unfold MixedRnErr at hp1Mix
  rw [rat_abs_mul, rat_abs_of_nn hLgNN, hβV] at hp1Mix
  have hp1Err : (f64ValRat p1 - Lg * β j).abs ≤ u64 * R.L_max * R.M_β + eta64 := by
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt u64_pos)
    dsimp only [Lg] at h2 ⊢; grind
  have hzSumErr : (f64ValRat p1 + f64ValRat gj - zEx).abs ≤
      R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64 := by
    have htri := rat_abs_add_le (f64ValRat p1 - Lg * β j) (f64ValRat gj - P.corr β j)
    rw [show f64ValRat p1 - Lg * β j + (f64ValRat gj - P.corr β j) =
        f64ValRat p1 + f64ValRat gj - zEx by dsimp only [zEx]; grind] at htri
    grind
  have hzSumAbs : (f64ValRat p1 + f64ValRat gj).abs ≤
      R.M_z + (R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64) := by
    have htri := rat_abs_add_le (f64ValRat p1 + f64ValRat gj - zEx) zEx
    rw [show f64ValRat p1 + f64ValRat gj - zEx + zEx = f64ValRat p1 + f64ValRat gj by grind] at htri
    grind
  have ⟨hzjNN, hzjNO⟩ := fadd_nearestOrOverflow hp1F hgjF
  have hzjF : f64IsFinite zj = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hzjNO ?_
    have h1 := R.δ_z_nonneg
    have hle : (f64ValRat p1 + f64ValRat gj).abs ≤ R.M_z + R.δ_z := by
      unfold Tier2BlockRegime.δ_z
      have hu1 : 0 ≤ u64 * (R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64) :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.δ_dot_nonneg; have := R.δ_drift_nonneg
              have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                (Rat.le_of_lt R.hLmaxPos)) R.hMβ
              have := eta64_pos; grind)
      have hu2 : 0 ≤ u64 * R.M_z := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_z_nonneg
      grind
    have h403 := pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (k := 402) (c := 403) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hle h403) (by omega)
  have hzjRel := fadd_exact_subnormal_relErr hp1F hgjF hzjF
  have hzjErr : (f64ValRat zj - zEx).abs ≤ R.δ_z := by
    have htri := rat_abs_add_le (f64ValRat zj - (f64ValRat p1 + f64ValRat gj))
      (f64ValRat p1 + f64ValRat gj - zEx)
    rw [show f64ValRat zj - (f64ValRat p1 + f64ValRat gj) +
        (f64ValRat p1 + f64ValRat gj - zEx) = f64ValRat zj - zEx by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hzSumAbs (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_z; grind
  have hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z := by
    have htri := rat_abs_add_le (f64ValRat zj - zEx) zEx
    rw [show f64ValRat zj - zEx + zEx = f64ValRat zj by grind] at htri; grind
  have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
    pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (k := 402) (c := 403) (by omega) (by omega) (by omega)
  have hzj403 : (f64ValRat zj).abs ≤ pow2Z 403 := Rat.le_trans hzjAbs h403
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hBrP : f64ValRat lpJ < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub zj lpJ) = true := by
    intro hlt
    have ⟨hnn, hno⟩ := fsub_nearestOrOverflow hzjF hlpF
    have habs : (f64ValRat zj - f64ValRat lpJ).abs ≤ (f64ValRat zj).abs := by
      rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat zj - f64ValRat lpJ),
        rat_abs_of_nn (by grind : 0 ≤ f64ValRat zj)]; grind
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans habs hzj403) (by omega))⟩
  have hBrN : f64ValRat zj < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add zj lnJ) = true := by
    intro hlt
    have ⟨hnn, hno⟩ := fadd_nearestOrOverflow hzjF hlnF
    have habs : (f64ValRat zj + f64ValRat lnJ).abs ≤ (f64ValRat zj).abs := by
      rw [rat_abs_eq (f64ValRat zj + f64ValRat lnJ), rat_abs_eq (f64ValRat zj)]
      simp only [show ¬(0 ≤ f64ValRat zj + f64ValRat lnJ) by grind,
        show ¬(0 ≤ f64ValRat zj) by grind, ↓reduceIte]; grind
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans habs hzj403) (by omega))⟩
  have hsjInfo : f64IsFinite sj = true ∧
      (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)).abs ≤
        u64 * (R.M_z + R.δ_z) := by
    dsimp only [sj]; unfold sglSoftFl
    by_cases hgt : fcmpLeaf .gt .d zj lpJ = true
    · simp only [hgt, ↓reduceIte]
      have hgtR : f64ValRat lpJ < f64ValRat zj := (fcmpLeaf_eq_rat_gt hzjF hlpF).mp hgt
      have hsubF := (hBrP hgtR).2
      have hrel := fsub_exact_subnormal_relErr hzjF hlpF hsubF
      have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) =
          f64ValRat zj - f64ValRat lpJ := by
        unfold ratSoftAsym; rw [← hlpV]; simp only [hgtR, ↓reduceIte]
      have habs : (f64ValRat zj - f64ValRat lpJ).abs ≤ R.M_z + R.δ_z := by
        rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat zj - f64ValRat lpJ)]
        rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat zj)] at hzjAbs; grind
      refine ⟨hsubF, ?_⟩
      rw [hsEq]; exact Rat.le_trans hrel (Rat.mul_le_mul_of_nonneg_left habs (Rat.le_of_lt u64_pos))
    · have hgtF : fcmpLeaf .gt .d zj lpJ = false := Bool.eq_false_iff.mpr hgt
      have hngtR : ¬(P.lamPos j < f64ValRat zj) := fun h =>
        hgt ((fcmpLeaf_eq_rat_gt hzjF hlpF).mpr (by rw [hlpV]; exact h))
      have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
      by_cases hlt : fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) = true
      · simp only [hgtF, hlt, Bool.false_eq_true, ↓reduceIte]
        have hltR : f64ValRat zj < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hzjF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
        have haddF := (hBrN hltR).2
        have hrel := fadd_exact_subnormal_relErr hzjF hlnF haddF
        have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) =
            f64ValRat zj + f64ValRat lnJ := by
          unfold ratSoftAsym; rw [← hlnV]; simp only [hngtR, hltR, ↓reduceIte]
        have habs : (f64ValRat zj + f64ValRat lnJ).abs ≤ R.M_z + R.δ_z := by
          rw [rat_abs_eq (f64ValRat zj + f64ValRat lnJ)]
          simp only [show ¬(0 ≤ f64ValRat zj + f64ValRat lnJ) by grind, ↓reduceIte]
          rw [rat_abs_eq (f64ValRat zj)] at hzjAbs
          simp only [show ¬(0 ≤ f64ValRat zj) by grind, ↓reduceIte] at hzjAbs; grind
        refine ⟨haddF, ?_⟩
        rw [hsEq]
        exact Rat.le_trans hrel (Rat.mul_le_mul_of_nonneg_left habs (Rat.le_of_lt u64_pos))
      · have hltF : fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
        have hnltR : ¬(f64ValRat zj < -P.lamNeg j) := fun h => by
          have h1 : f64ValRat zj < f64ValRat (lnJ ^^^ ivSignMask) := by
            rw [ivSignMask, f64ValRat_neg, hlnV]; exact h
          exact hlt ((fcmpLeaf_eq_rat_lt hzjF hnegF).mpr h1)
        simp only [hgtF, hltF, Bool.false_eq_true, ↓reduceIte]
        have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) = 0 := by
          unfold ratSoftAsym; simp only [hngtR, hnltR, ↓reduceIte]
        refine ⟨f64IsFinite_zero, ?_⟩
        rw [f64ValRat_zero, hsEq, show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
        exact Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind)
  have hsLip : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) - sEx).abs ≤ R.δ_z := by
    have h1 := ratSoftAsym_lipschitz3 (by have := P.hlamPos j; have := P.hlamNeg j; grind)
      (by have := P.hlamPos j; have := P.hlamNeg j; grind)
      (x1 := f64ValRat zj) (x2 := zEx)
      (lp1 := P.lamPos j) (ln1 := P.lamNeg j) (lp2 := P.lamPos j) (ln2 := P.lamNeg j)
    rw [show P.lamPos j - P.lamPos j = 0 by grind, show P.lamNeg j - P.lamNeg j = 0 by grind,
      show (0 : Rat).abs = 0 by decide] at h1
    dsimp only [sEx]; grind
  have hsjErr : (f64ValRat sj - sEx).abs ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := by
    have htri := rat_abs_add_le
      (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj))
      (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) - sEx)
    rw [show f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) +
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) - sEx) = f64ValRat sj - sEx by grind]
      at htri
    grind
  have hsjAbs : (f64ValRat sj).abs ≤ (1 + u64) * (R.M_z + R.δ_z) := by
    have htri := rat_abs_add_le
      (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj))
      (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj))
    rw [show f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) +
        ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) = f64ValRat sj by grind] at htri
    have hsc := Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzjAbs
    grind
  have hsj460 : (f64ValRat sj).abs ≤ pow2Z 460 := by
    have h1 := rat_mul_le_mul_nn (by have := u64_pos; grind : 0 ≤ 1 + u64)
      (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind)
      (by have := u64_le_half_z; grind : 1 + u64 ≤ 2) h403
    have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
    have hlt := pow2Z_le_of_le (show (404 : Int) ≤ 460 by omega); grind
  exact ⟨hp1NN, hp1F, hzjNN, hzjF, hzjErr, hzjAbs, hzj403,
    fun h => (hBrP h).1, fun h => (hBrN h).1, hsjInfo.1, hsjInfo.2, hsjErr, hsjAbs, hsj460⟩

/-- Discharges `x_inf = scalar_prox_step(zj, Lg + rho_j, ...)` in SGL Loop 1. -/
public theorem sgl_xinf_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {LgW zj rhoJ lpJ lnJ loJ hiJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hzjF : f64IsFinite zj = true)
    (hzjErr : (f64ValRat zj - (f64ValRat LgW * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j)
    (hloD : decodeLoBound loJ = some (P.lo j)) (hhiD : decodeHiBound hiJ = some (P.hi j)) :
    let Lg := f64ValRat LgW
    let aInf := f64Add LgW rhoJ
    let xInf := vsolvScalarProxStep zj aInf lpJ lnJ loJ hiJ
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite aInf = true ∧
    (1 - u64) * (Lg + P.rho j) ≤ f64ValRat aInf ∧
    ProxInputsOptGood zj aInf lpJ lnJ loJ hiJ ∧
    f64IsFinite xInf = true ∧
    (loSat (P.lo j) (f64ValRat xInf) ∧ hiSat (P.hi j) (f64ValRat xInf)) ∧
    (f64ValRat xInf - P.sglProxInfCoord Lg β j).abs ≤
      (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 ∧
    (f64ValRat xInf).abs ≤ pow2Z 460 := by
  intro Lg aInf xInf
  have hpow := tier2_pow2_bounds R
  have ⟨_, _, hMβb, _, hMρb, _, hρMinb, _, hLmaxb, _⟩ := R.hNoOverflow
  have hdPos : 0 < Lg + P.rho j := by have := R.hrhoLo j; have := R.hρMinPos; grind
  have ⟨haNN, haNO⟩ := fadd_nearestOrOverflow hLgF hrhoF
  have haF : f64IsFinite aInf = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haNO ?_
    rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hdPos)]
    have hle : Lg + P.rho j ≤ R.L_max + R.M_ρ := by have := R.hrhoHi j; grind
    have hsum := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hle hsum) (by omega)
  have haRel := fadd_exact_subnormal_relErr hLgF hrhoF haF
  rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hdPos)] at haRel
  have haLo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat aInf := by
    rw [rat_abs_le_iff] at haRel; grind
  have haLoHalf : R.ρMin / 2 ≤ f64ValRat aInf := by
    have h1 : (1 - u64) * R.ρMin ≤ (1 - u64) * (Lg + P.rho j) :=
      Rat.mul_le_mul_of_nonneg_left (by have := R.hrhoLo j; grind)
        (by have := u64_le_half_z; grind)
    have h2 : (1 / 2 : Rat) * R.ρMin ≤ (1 - u64) * R.ρMin :=
      Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind) (Rat.le_of_lt R.hρMinPos)
    grind
  have haPos : 0 < f64ValRat aInf := by have := R.hρMinPos; grind
  have hdivBd : (1 + u64) * (f64ValRat zj).abs / f64ValRat aInf ≤ pow2Z 800 := by
    have hρ51 : pow2Z (-51) ≤ f64ValRat aInf := by
      have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    rw [rat_div_le_iff haPos]
    have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 := by
      have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
        rw [pow2Z_nat_eq 1]; have := u64_le_half_z; grind
      exact pow2Z_mul_le_z (by have := u64_pos; grind) (rat_abs_nonneg _) h1u hzj403 (c := 404)
        (by omega)
    have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat aInf := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hρ51 (Rat.le_of_lt (pow2Z_pos 800))
      rw [← pow2Z_add] at h1; exact h1
    have hlt := pow2Z_le_of_le (show (404 : Int) ≤ 749 by omega); grind
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hprox := vsolvScalarProxStep_opt_err hzjF haF hlpF hlnF hloD hhiD (P.hbox j)
    hlpNN hlnNN (by have := P.hlamPos j; have := P.hlamNeg j; grind) haPos hdPos
    hzjErr haRel
    (show (f64ValRat lpJ - P.lamPos j).abs ≤ 0 by
      rw [hlpV, show P.lamPos j - P.lamPos j = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
    (show (f64ValRat lnJ - P.lamNeg j).abs ≤ 0 by
      rw [hlnV, show P.lamNeg j - P.lamNeg j = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
    (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega))) hdivBd
  rcases hprox with ⟨hGood, hxF, hxSat, hxErr0⟩
  have hzExBd : (Lg * β j + P.corr β j).abs ≤ R.M_z := by
    have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
    rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j
    unfold Tier2BlockRegime.M_z Tier2BlockRegime.M_r; grind
  have hxErr : (f64ValRat xInf - P.sglProxInfCoord Lg β j).abs ≤
      (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
    let sC := ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hsCLe : sC.abs ≤ R.M_z + R.δ_z :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
    have hsExLe : sEx.abs ≤ R.M_z + R.δ_z := by
      have h1 := Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzExBd
      have := R.δ_z_nonneg; grind
    have hcancel : sEx.abs * (u64 * (Lg + P.rho j)) / (f64ValRat aInf * (Lg + P.rho j)) =
        u64 * sEx.abs / f64ValRat aInf := by
      have h1 : f64ValRat aInf ≠ 0 := by grind
      have h2 : Lg + P.rho j ≠ 0 := by grind
      grind
    have hnum : (1 + u64) * u64 * sC.abs / f64ValRat aInf + u64 * sC.abs / f64ValRat aInf +
        (R.δ_z + 0) / f64ValRat aInf +
        sEx.abs * (u64 * (Lg + P.rho j)) / (f64ValRat aInf * (Lg + P.rho j)) ≤
        (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) / f64ValRat aInf := by
      rw [hcancel]
      have haNe : f64ValRat aInf ≠ 0 := by grind
      have hcomb : (1 + u64) * u64 * sC.abs / f64ValRat aInf + u64 * sC.abs / f64ValRat aInf +
          (R.δ_z + 0) / f64ValRat aInf + u64 * sEx.abs / f64ValRat aInf =
          (R.δ_z + (2 + u64) * u64 * sC.abs + u64 * sEx.abs) / f64ValRat aInf := by grind
      rw [hcomb]
      refine rat_div_le_div_of_nonneg_right ?_ haPos
      have h1 := Rat.mul_le_mul_of_nonneg_left hsCLe
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
      have h2 := Rat.mul_le_mul_of_nonneg_left hsExLe (Rat.le_of_lt u64_pos)
      have h3 : (3 + u64) * u64 * (R.M_z + R.δ_z) ≤ 4 * u64 * (R.M_z + R.δ_z) :=
        Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : 3 + u64 ≤ 4)
            (Rat.le_of_lt u64_pos))
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind)
      grind
    have h1mu : (1 - u64) * R.ρMin ≤ f64ValRat aInf :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by have := R.hrhoLo j; grind)
        (by have := u64_le_half_z; grind)) haLo
    have hdenPos : 0 < (1 - u64) * R.ρMin :=
      rat_mul_pos (by have := u64_le_half_z; grind) R.hρMinPos
    have hinv := rat_one_div_le_one_div hdenPos h1mu
    have h1inv : 1 / ((1 - u64) * R.ρMin) ≤ (1 + 2 * u64) / R.ρMin := by
      have h1u : 1 / (1 - u64) ≤ 1 + 2 * u64 := by
        have hp : 0 < 1 - u64 := by have := u64_le_half_z; grind
        rw [rat_div_le_iff hp]
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := u64_le_half_z; grind : 0 ≤ 1 - 2 * u64)
        grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1u
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) R.hρMinPos)
      have hne1 : 1 - u64 ≠ 0 := by have := u64_le_half_z; grind
      have hne2 : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have he1 : 1 / (1 - u64) * (1 / R.ρMin) = 1 / ((1 - u64) * R.ρMin) := by grind
      have he2 : (1 + 2 * u64) * (1 / R.ρMin) = (1 + 2 * u64) / R.ρMin := by grind
      grind
    have hnumNN : 0 ≤ R.δ_z + 4 * u64 * (R.M_z + R.δ_z) := by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
        (by grind : 0 ≤ R.M_z + R.δ_z); grind
    have hstep1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinv h1inv) hnumNN
    have heA : (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) * (1 / f64ValRat aInf) =
        (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) / f64ValRat aInf := by grind
    have heB : (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) * ((1 + 2 * u64) / R.ρMin) =
        ((1 + 2 * u64) * (R.δ_z + 4 * u64 * (R.M_z + R.δ_z))) / R.ρMin := by grind
    rw [heA, heB] at hstep1
    have hstep2 : (1 + 2 * u64) * (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) ≤
        R.δ_z + 12 * u64 * (R.M_z + R.δ_z) := by
      have h1 : 2 * u64 * R.δ_z ≤ 2 * u64 * (R.M_z + R.δ_z) :=
        Rat.mul_le_mul_of_nonneg_left (by have := R.M_z_nonneg; grind)
          (by have := u64_pos; grind)
      have h2 : 2 * u64 * (4 * u64 * (R.M_z + R.δ_z)) ≤ 4 * u64 * (R.M_z + R.δ_z) := by
        have ha : 2 * u64 ≤ 1 := by have := u64_le_half_z; grind
        have hb := Rat.mul_le_mul_of_nonneg_right ha
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
            (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z))
        grind
      have h3 : 0 ≤ u64 * (R.M_z + R.δ_z) :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind)
      grind
    have hstep3 := rat_div_le_div_of_nonneg_right hstep2 R.hρMinPos
    dsimp only [sC, sEx] at hxErr0 hnum; unfold UnifiedProb.sglProxInfCoord
    rw [hlpV, hlnV] at hxErr0 hnum; grind
  have hx460 : (f64ValRat xInf).abs ≤ pow2Z 460 := by
    have h0eff : 0 < P.effNg := by
      unfold UnifiedProb.effNg; by_cases h : (P.ng == 0) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hne : P.ng ≠ 0 := fun h0 => by rw [h0] at h; exact h rfl
        omega
    have hinf := (sgl_T0_top_ok R ⟨0, h0eff⟩ hLgNN hLgLe hBox hβBd).2.1 j
    have htri := rat_abs_add_le
      (f64ValRat xInf - P.sglProxInfCoord Lg β j) (P.sglProxInfCoord Lg β j)
    rw [show f64ValRat xInf - P.sglProxInfCoord Lg β j + P.sglProxInfCoord Lg β j = f64ValRat xInf
      by grind] at htri
    have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
      pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (k := 402) (c := 403) (by omega) (by omega) (by omega)
    have hnum : R.M_z + R.δ_z + 12 * u64 * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
      have h12u : 12 * u64 ≤ 1 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq' 4 (by omega)] at h; grind
      have hm := Rat.mul_le_mul_of_nonneg_right h12u
        (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
      have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
      grind
    have hdiv : (R.M_z + R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤ pow2Z 454 := by
      rw [rat_div_le_iff R.hρMinPos]
      have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt (pow2Z_pos 454))
      rw [← pow2Z_add] at h1; exact Rat.le_trans hnum h1
    have hsum1 : R.M_z / R.ρMin + (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin =
        (R.M_z + R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    have hrest : R.M_β + eta64 ≤ pow2Z 454 := by
      have h1 := pow2Z_sum_le_z hMβb eta64_le_pow2Z_z (k := 100) (c := 101)
        (by omega) (by omega) (by omega)
      exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
    have h455 : 2 * pow2Z 454 = pow2Z 455 := by rw [← pow2Z_add_one]; rfl
    have h460 := pow2Z_le_of_le (show (455 : Int) ≤ 460 by omega); grind
  exact ⟨haNN, haF, haLo, hGood, hxF, hxSat, hxErr, hx460⟩

/-- Bounds `t_hi = f64Sqrt t_hi_sq` after Loop 1 (`2 ≤ g1 - g0 ≤ P.p`, `0 < gw`). -/
public theorem sgl_tHi_bounds_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {tHiSq : BitVec 64} {xInfVec : Fin P.p → BitVec 64}
    (htHiSqF : f64IsFinite tHiSq = true) (htHiSqNN : 0 ≤ f64ValRat tHiSq)
    (htHiSqLe : f64ValRat tHiSq ≤ pow2Z 1020)
    (hxErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xInfVec j) - P.sglProxInfCoord Lg β j).abs ≤
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64)
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xInfVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat tHiSq)
    (hHi : f64ValRat tHiSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xInfVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let tHi := f64Sqrt tHiSq
    f64IsFinite tHi = true ∧ 0 ≤ f64ValRat tHi ∧ f64ValRat tHi ≤ pow2Z 480 ∧
    (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xInfVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520)) ∧
    (R.γ_sgl_rel < 1 →
      f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ∧
      aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) := by
  intro tHi
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := by omega
  have hpM := P.hp.2
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  let eInf := (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64
  have heInfNN : 0 ≤ eInf := by
    have := R.δ_z_nonneg; have := R.M_z_nonneg; have := eta64_pos
    have h12 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12) (Rat.le_of_lt u64_pos))
      (by grind : 0 ≤ R.M_z + R.δ_z)
    have := rat_div_nonneg (by grind : 0 ≤ R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) R.hρMinPos
    dsimp only [eInf]; grind
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p htHiSqF htHiSqNN htHiSqLe heInfNN
    (u := fun j => P.sglProxInfCoord Lg β j) (v := fun j => f64ValRat (xInfVec j))
    hxErr hLo hHi
  rcases hsq with ⟨htHiF, htHiNN, hUp, hDn⟩
  -- Coordinatewise bound on `xInfVec j`: `sgl_sqrt_sumSq_bounds` with `u = v = xInfVec`, `e = 0`!
  have hsqSelf := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p htHiSqF htHiSqNN htHiSqLe
    (by decide : (0 : Rat) ≤ 0)
    (u := fun j => f64ValRat (xInfVec j)) (v := fun j => f64ValRat (xInfVec j))
    (fun j _ _ => by rw [show f64ValRat (xInfVec j) - f64ValRat (xInfVec j) = 0 by grind,
      rat_abs_of_nn (by decide)]; exact Rat.le_refl) hLo hHi
  have hxCoord : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xInfVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520) := by
    intro j h0 h1
    have hle : ratSq (f64ValRat (xInfVec j)).abs ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (f64ValRat (xInfVec k))) := by
      rw [rat_abs_sq]; unfold rangeSum
      have h := finSum_le_of_nonneg_single (f := fun k : Fin P.p =>
          if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then ratSq (f64ValRat (xInfVec k)) else 0)
        (fun k => by split; exact ratSq_nonneg _; decide) j
      simpa [h0, h1] using h
    have hbd := (hsqSelf.2.2.2 _ (rat_abs_nonneg _) hle).1
    dsimp only [tHi]; grind
  -- `U0 = P.p * (M_z / ρMin + M_β) = T0_sgl - 1` upper-bounds `∑ sglProxInfCoord^2`:
  let U0 := (P.p : Rat) * (R.M_z / R.ρMin + R.M_β)
  have hU0nn : 0 ≤ U0 := Rat.mul_nonneg Rat.natCast_nonneg
    (by have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
  have hU0sq : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) ≤
      ratSq U0 := by
    have hinf := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) ≤
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) := by
      rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
      have hnn : 0 ≤ R.M_z / R.ρMin + R.M_β := by
        have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind
      rw [rat_abs_of_nn hnn]
      exact hinf j
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := P.p)); unfold ratSq; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hszP2 (ratSq_nonneg (R.M_z / R.ρMin + R.M_β))
    have heq : ratSq (P.p : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) = ratSq U0 := by
      dsimp only [U0]; unfold ratSq; grind
    grind
  have htHiUp0 := (hUp U0 hU0nn hU0sq).1
  -- Bound `sz * eInf` against `(R.M_w / R.ρMin) * (R.γ_sgl_rel / 3)`:
  have hwMinLeMw : R.wMin ≤ R.M_w := Rat.le_trans (R.hgwLo gF hkind hgwPos) (R.hgwHi gF)
  have hinvMw : 1 / R.ρMin ≤ (R.M_w / R.ρMin) / R.wMin := by
    have h1 := rat_div_le_div_of_nonneg_right hwMinLeMw R.hwMinPos
    have hne : R.wMin ≠ 0 := by have := R.hwMinPos; grind
    have h1eq : R.wMin / R.wMin = 1 := by grind
    rw [h1eq] at h1
    have hm := Rat.mul_le_mul_of_nonneg_right h1
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) R.hρMinPos)
    have hneρ : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
    have he2 : R.M_w / R.wMin * (1 / R.ρMin) = (R.M_w / R.ρMin) / R.wMin := by grind
    grind
  have hszEInf : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel + (P.p : Rat) * eta64 := by
    have hnum : R.δ_z + 12 * u64 * (R.M_z + R.δ_z) ≤
        R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
      have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
        (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
      have h2 := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
        (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      grind
    have hA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin) ≤
        (P.p : Rat) * ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) / R.ρMin) :=
      rat_mul_le_mul_nn Rat.natCast_nonneg
        (rat_div_nonneg (show 0 ≤ R.δ_z + 12 * u64 * (R.M_z + R.δ_z) by
          have := R.δ_z_nonneg; have := R.M_z_nonneg
          have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12)
            (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
          grind) R.hρMinPos)
        hszLeP (rat_div_le_div_of_nonneg_right hnum R.hρMinPos)
    have hB : (P.p : Rat) *
          ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) / R.ρMin) ≤
        (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
      have hXnn : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
        have := R.δ_z_nonneg; have := R.M_z_nonneg
        have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
          (by grind : 0 ≤ R.M_z + R.δ_z)
        have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
          (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
        grind
      have hm := Rat.mul_le_mul_of_nonneg_left hinvMw
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hXnn)
      have hneρ : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have hnew : R.wMin ≠ 0 := by have := R.hwMinPos; grind
      have heL : (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
          (1 / R.ρMin) =
          (P.p : Rat) * ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) /
            R.ρMin) := by
        grind
      have heR : (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
          ((R.M_w / R.ρMin) / R.wMin) =
          (1 / 4) * (R.M_w / R.ρMin) *
            ((4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) /
              R.wMin) := by grind
      rw [heL, heR] at hm
      have htail : 0 ≤ (1 / 4) * (R.M_w / R.ρMin) * (16 * (P.p : Rat) * u64) :=
        Rat.mul_nonneg
          (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (rat_div_nonneg R.hMw R.hρMinPos))
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos))
      unfold Tier2BlockRegime.γ_sgl_rel; grind
    have hE := Rat.mul_le_mul_of_nonneg_right hszLeP (Rat.le_of_lt eta64_pos)
    dsimp only [eInf]; grind
  have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 100 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
      u64_le_pow2Z_z (c := -33) (by omega)
    have h2 := pow2Z_le_of_le (show (-33 : Int) ≤ -(9 : Nat) by omega)
    rw [pow2Z_neg_eq' 9 (by omega)] at h2; grind
  have htHi480 : f64ValRat tHi ≤ pow2Z 480 := by
    have hpow := tier2_pow2_bounds R
    have ⟨_, _, _, _, _, _, hρMinb, _, _, _⟩ := R.hNoOverflow
    have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
      pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (k := 402) (c := 403) (by omega) (by omega) (by omega)
    have heInf455 : eInf ≤ pow2Z 455 := by
      have h12u : 12 * u64 ≤ 1 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
        rw [pow2Z_neg_eq' 4 (by omega)] at h; grind
      have hnum : R.δ_z + 12 * u64 * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
        have hm := Rat.mul_le_mul_of_nonneg_right h12u
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
        have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
        have := R.M_z_nonneg; grind
      have hdiv : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤ pow2Z 454 := by
        rw [rat_div_le_iff R.hρMinPos]
        have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt (pow2Z_pos 454))
        rw [← pow2Z_add] at h1; exact Rat.le_trans hnum h1
      have hsum := pow2Z_sum_le_z hdiv eta64_le_pow2Z_z (k := 454) (c := 455)
        (by omega) (by omega) (by omega)
      dsimp only [eInf]; grind
    have hszE475 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf ≤ pow2Z 475 := by
      have hp20 := dim_le_pow2Z20_z hpM
      exact pow2Z_mul_le_z Rat.natCast_nonneg heInfNN (Rat.le_trans hszLeP hp20) heInf455
        (c := 475) (by omega)
    have hU0474 : U0 ≤ pow2Z 474 := by
      have := hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Tier2BlockRegime.T0_sgl at this; dsimp only [U0]; grind
    have hsum476 := pow2Z_sum_le_z hU0474 hszE475 (k := 475) (c := 476)
      (by omega) (by omega) (by omega)
    have hmul : (1 + 4 * (P.p : Rat) * u64) * (U0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf) ≤
        2 * pow2Z 476 :=
      rat_mul_le_mul_nn
        (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
        (show 0 ≤ U0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heInfNN; grind)
        (by grind) hsum476
    have h477 : 2 * pow2Z 476 = pow2Z 477 := by rw [← pow2Z_add_one]; rfl
    have h520 : pow2Z (-520) ≤ pow2Z 477 := pow2Z_le_of_le (by omega)
    have h478 : 2 * pow2Z 477 = pow2Z 478 := by rw [← pow2Z_add_one]; rfl
    have h480 := pow2Z_le_of_le (show (478 : Int) ≤ 480 by omega)
    dsimp only [tHi]; grind
  refine ⟨htHiF, htHiNN, htHi480, hxCoord, fun _ => ?_⟩
  have hpe520 : 2 * ((P.p : Rat) * eta64) + pow2Z (-520) ≤ 1 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos) hp20
      eta64_le_pow2Z_z (c := -1055) (by omega)
    have h2 : 2 * ((P.p : Rat) * eta64) ≤ pow2Z (-1054) :=
      pow2Z_two_mul_le_z h1 (c := -1054) (by omega)
    have h3 := pow2Z_sum_le_z h2 (Rat.le_refl : pow2Z (-520) ≤ pow2Z (-520)) (k := -520) (c := -519)
      (by omega) (by omega) (by omega)
    have h4 := pow2Z_le_of_le (show (-519 : Int) ≤ 0 by omega); rw [pow2Z_zero] at h4; grind
  constructor
  · have hT0 : R.T0_sgl = U0 + 1 := rfl
    have h1 : (1 + 4 * (P.p : Rat) * u64) * U0 ≤ (101 / 100) * U0 :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hU0nn
    have h2 : (1 + 4 * (P.p : Rat) * u64) * (((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf) ≤
        2 * ((1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel + (P.p : Rat) * eta64) :=
      rat_mul_le_mul_nn
        (show 0 ≤ 1 + 4 * (P.p : Rat) * u64 by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
        (Rat.mul_nonneg Rat.natCast_nonneg heInfNN) (by grind) hszEInf
    dsimp only [tHi]; grind
  · by_cases haZ : aEx = 0
    · rw [haZ]
      have h1 := Rat.mul_nonneg
        (by have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind :
          0 ≤ (1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) R.γ_sgl_rel_nonneg
      grind
    · have haPos : 0 < aEx := by grind
      by_cases htBig : R.T0_sgl ≤ f64ValRat tHi
      · -- Use `hApos` + `sglProxCoord_abs_le_inf` to bound `aEx ≤ U0 < R.T0_sgl ≤ tHi`!
        have haInf : ratSq aEx ≤
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) := by
          have h1 := Rat.le_of_lt (haOk haPos)
          have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j => by
            have := R.hrhoLo j; have := R.hρMinPos; grind
          have h2 : P.sglProxNormSq gF Lg β aEx ≤
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) :=
            rangeSum_le fun j _ _ =>
              rat_sq_le_sq_of_abs_le (P.sglProxCoord_abs_le_inf gF hApos haPos β j)
          exact Rat.le_trans h1 h2
        have haLeU0 : aEx ≤ U0 := rat_le_of_sq_le ha0 hU0nn (Rat.le_trans haInf hU0sq)
        have hT0 : R.T0_sgl = U0 + 1 := rfl
        have h1 := Rat.mul_nonneg
          (by have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind :
            0 ≤ (1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) R.γ_sgl_rel_nonneg
        grind
      · have haInf : ratSq aEx ≤
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) := by
          have h1 := Rat.le_of_lt (haOk haPos)
          have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j => by
            have := R.hrhoLo j; have := R.hρMinPos; grind
          have h2 : P.sglProxNormSq gF Lg β aEx ≤
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) :=
            rangeSum_le fun j _ _ =>
              rat_sq_le_sq_of_abs_le (P.sglProxCoord_abs_le_inf gF hApos haPos β j)
          exact Rat.le_trans h1 h2
        have hdn := (hDn aEx ha0 haInf).1
        have h4puT : 4 * (P.p : Rat) * u64 * f64ValRat tHi ≤ 4 * (P.p : Rat) * u64 * R.T0_sgl :=
          Rat.mul_le_mul_of_nonneg_left (by grind)
            (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos))
        have hpeT : (P.p : Rat) * eta64 + pow2Z (-520) ≤ 4 * (P.p : Rat) * u64 * R.T0_sgl := by
          have hp20 := dim_le_pow2Z20_z hpM
          have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos) hp20
            eta64_le_pow2Z_z (c := -1055) (by omega)
          have h2 := pow2Z_sum_le_z h1 (Rat.le_refl : pow2Z (-520) ≤ pow2Z (-520)) (k := -520)
            (c := -519) (by omega) (by omega) (by omega)
          have h3 : pow2Z (-519) ≤ u64 := by unfold u64; exact pow2Z_le_of_le (by omega)
          have hT1 : (1 : Rat) ≤ R.T0_sgl := by unfold Tier2BlockRegime.T0_sgl; grind
          have hp1 : (1 : Rat) ≤ 4 * (P.p : Rat) := by
            have : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2; grind
          have h4 := rat_mul_le_mul_nn (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt u64_pos) hp1
            (Rat.le_refl : u64 ≤ u64)
          have h5 := rat_mul_le_mul_nn (Rat.le_of_lt u64_pos) (by decide : (0 : Rat) ≤ 1)
            (by grind : u64 ≤ 4 * (P.p : Rat) * u64) hT1
          grind
        have h8pu : 8 * (P.p : Rat) * u64 ≤ (1 / 2) * R.γ_sgl_rel := by
          unfold Tier2BlockRegime.γ_sgl_rel
          have h1 : 0 ≤ (4 * (P.p : Rat) *
              (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin := by
            have := R.δ_z_nonneg; have := R.M_z_nonneg
            have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
              (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
            have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
              (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
            exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
              (by grind)) R.hwMinPos
          grind
        have h8T := Rat.mul_le_mul_of_nonneg_right h8pu (Rat.le_of_lt R.T0_sgl_pos)
        have hMwNN : 0 ≤ (R.M_w / R.ρMin) * R.γ_sgl_rel :=
          Rat.mul_nonneg (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg
        dsimp only [tHi] at hdn h4puT ⊢; grind

/-! ## 2. Bisection Coordinate Evaluation (`tm ≥ 2^-400`), Loop Step, & Exit Theorems -/

/-- Discharges a single coordinate `xj_v = scalar_prox_step(zj, Lg + rho_j + gw / tm, ...)`
inside `bwen_vsolv_sgl_bisect_t` or Loop 2 when `pow2Z (-400) ≤ tm ≤ pow2Z 480`. -/
public theorem sgl_bisect_coord_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {LgW gwW tmW zj rhoJ lpJ lnJ loJ hiJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htmF : f64IsFinite tmW = true)
    (htmLo : pow2Z (-400) ≤ f64ValRat tmW) (htmHi : f64ValRat tmW ≤ pow2Z 480)
    (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hzjF : f64IsFinite zj = true)
    (hzjErr : (f64ValRat zj - (f64ValRat LgW * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j)
    (hloD : decodeLoBound loJ = some (P.lo j)) (hhiD : decodeHiBound hiJ = some (P.hi j)) :
    let Lg := f64ValRat LgW
    let tm := f64ValRat tmW
    let q := f64Div gwW tmW
    let a1 := f64Add LgW rhoJ
    let aJ := f64Add a1 q
    let xFl := vsolvScalarProxStep zj aJ lpJ lnJ loJ hiJ
    let dEx := Lg + P.rho j + P.gWeight gF / tm
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tmW)).isNaN = false ∧
    f64IsFinite q = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite a1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d q)).isNaN = false ∧
    f64IsFinite aJ = true ∧
    (f64ValRat aJ - dEx).abs ≤ 4 * u64 * dEx ∧
    ProxInputsOptGood zj aJ lpJ lnJ loJ hiJ ∧
    f64IsFinite xFl = true ∧
    (loSat (P.lo j) (f64ValRat xFl) ∧ hiSat (P.hi j) (f64ValRat xFl)) ∧
    (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 ∧
    (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64 ∧
    (f64ValRat xFl).abs ≤ pow2Z 460 := by
  intro Lg tm q a1 aJ xFl dEx
  have hpow := tier2_pow2_bounds R
  have ⟨_, _, hMβb, _, hMρb, hMwb, hρMinb, hwMinb, hLmaxb, _⟩ := R.hNoOverflow
  have htmPos : 0 < tm := by have := pow2Z_pos (-400); grind
  have htmNe : tm ≠ 0 := by grind
  have hgwLo := R.hgwLo gF hkind hgwPos
  have hgwHi := R.hgwHi gF
  have hqValLo : pow2Z (-530) ≤ P.gWeight gF / tm := by
    rw [rat_le_div_iff htmPos]
    have h1 := Rat.mul_le_mul_of_nonneg_left htmHi (Rat.le_of_lt (pow2Z_pos (-530)))
    rw [← pow2Z_add] at h1; exact Rat.le_trans h1 (Rat.le_trans hwMinb hgwLo)
  have hqValHi : P.gWeight gF / tm ≤ pow2Z 500 := by
    rw [rat_div_le_iff htmPos]
    have h1 := Rat.mul_le_mul_of_nonneg_left htmLo (Rat.le_of_lt (pow2Z_pos 500))
    rw [← pow2Z_add] at h1; exact Rat.le_trans (Rat.le_trans hgwHi hMwb) h1
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htmF htmNe
  have hqF : f64IsFinite q = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hqNO ?_
    rw [hgwV, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hgwPos) htmPos)]
    exact pow2Z_le_lt_maxFinP_z hqValHi (by omega)
  have hqMix := fdiv_mixedRnErr hgwF htmF htmNe hqF
  unfold MixedRnErr at hqMix
  rw [hgwV, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hgwPos) htmPos)] at hqMix
  have hetaLeUq : eta64 ≤ u64 * (P.gWeight gF / tm) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hqValLo (Rat.le_of_lt u64_pos)
    have h2 : u64 * pow2Z (-530) = pow2Z (-583) := by unfold u64; rw [← pow2Z_add]; rfl
    have h3 : eta64 ≤ pow2Z (-583) := by unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have hqErr : (f64ValRat q - P.gWeight gF / tm).abs ≤ 2 * u64 * (P.gWeight gF / tm) := by grind
  have hqValNN : 0 ≤ f64ValRat q := by
    rw [rat_abs_le_iff] at hqErr
    have h1 := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - 2 * u64)
      (rat_div_nonneg (Rat.le_of_lt hgwPos) htmPos)
    grind
  have hLgRhoPos : 0 < Lg + P.rho j := by have := R.hrhoLo j; have := R.hρMinPos; grind
  have ⟨ha1NN, ha1NO⟩ := fadd_nearestOrOverflow hLgF hrhoF
  have ha1F : f64IsFinite a1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt ha1NO ?_
    rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hLgRhoPos)]
    have hle : Lg + P.rho j ≤ R.L_max + R.M_ρ := by have := R.hrhoHi j; grind
    have hsum := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hle hsum) (by omega)
  have ha1Rel := fadd_exact_subnormal_relErr hLgF hrhoF ha1F
  rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hLgRhoPos)] at ha1Rel
  have ha1NN2 : 0 ≤ f64ValRat a1 := by
    rw [rat_abs_le_iff] at ha1Rel
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64) (Rat.le_of_lt hLgRhoPos)
    grind
  have hdPos : 0 < dEx := by
    have := rat_div_pos hgwPos htmPos; dsimp only [dEx]; grind
  have haSumErr : (f64ValRat a1 + f64ValRat q - dEx).abs ≤ 2 * u64 * dEx := by
    have htri := rat_abs_add_le (f64ValRat a1 - (Lg + P.rho j)) (f64ValRat q - P.gWeight gF / tm)
    rw [show f64ValRat a1 - (Lg + P.rho j) + (f64ValRat q - P.gWeight gF / tm) =
        f64ValRat a1 + f64ValRat q - dEx by dsimp only [dEx]; grind] at htri
    have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt hLgRhoPos)
    dsimp only [dEx]; grind
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat a1 + f64ValRat q)]
    have hle1 : dEx ≤ pow2Z 501 := by
      have h1 : Lg + P.rho j ≤ pow2Z 301 := by
        have hle : Lg + P.rho j ≤ R.L_max + R.M_ρ := by have := R.hrhoHi j; grind
        have hsum := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301)
          (by omega) (by omega) (by omega)
        grind
      exact pow2Z_sum_le_z h1 hqValHi (k := 500) (c := 501) (by omega) (by omega) (by omega)
    rw [rat_abs_le_iff] at haSumErr
    have hle2 : f64ValRat a1 + f64ValRat q ≤ 2 * dEx := by
      have h1 : 2 * u64 ≤ 1 := by have := u64_le_half_z; grind
      have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hdPos); grind
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hle2 (pow2Z_two_mul_le_z hle1 (c := 502) (by omega)))
      (by omega)
  have haJRel := fadd_exact_subnormal_relErr ha1F hqF haJF
  rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat a1 + f64ValRat q)] at haJRel
  have haJErr : (f64ValRat aJ - dEx).abs ≤ 4 * u64 * dEx := by
    have htri := rat_abs_add_le (f64ValRat aJ - (f64ValRat a1 + f64ValRat q))
      (f64ValRat a1 + f64ValRat q - dEx)
    rw [show f64ValRat aJ - (f64ValRat a1 + f64ValRat q) + (f64ValRat a1 + f64ValRat q - dEx) =
        f64ValRat aJ - dEx by grind] at htri
    have haSumLe := (rat_abs_le_iff.mp haSumErr).2
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (by grind : f64ValRat a1 + f64ValRat q ≤ (1 + 2 * u64) * dEx) (Rat.le_of_lt u64_pos)
    have h2 : (1 + 2 * u64) * u64 ≤ 2 * u64 :=
      Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : 1 + 2 * u64 ≤ 2)
        (Rat.le_of_lt u64_pos)
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hdPos)
    have h4 : 0 ≤ u64 * dEx := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt hdPos)
    grind
  have h4u14 : 4 * u64 ≤ 1 / 4 := by
    unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
    rw [pow2Z_neg_eq' 4 (by omega)] at h; grind
  have haJLo : (1 - 4 * u64) * dEx ≤ f64ValRat aJ := by rw [rat_abs_le_iff] at haJErr; grind
  have haJPos : 0 < f64ValRat aJ := by
    have := rat_mul_pos (show 0 < 1 - 4 * u64 by grind) hdPos; grind
  have hdivBd : (1 + u64) * (f64ValRat zj).abs / f64ValRat aJ ≤ pow2Z 800 := by
    have hρLo : R.ρMin / 2 ≤ f64ValRat aJ := by
      have h1 : R.ρMin ≤ dEx := by
        have := R.hrhoLo j; have := rat_div_pos hgwPos htmPos; dsimp only [dEx]; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 1 - 4 * u64)
      have h3 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 / 2 : Rat) ≤ 1 - 4 * u64)
        (Rat.le_of_lt R.hρMinPos)
      grind
    have hρ51 : pow2Z (-51) ≤ f64ValRat aJ := by
      have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    rw [rat_div_le_iff haJPos]
    have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 := by
      have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
        rw [pow2Z_nat_eq 1]; have := u64_le_half_z; grind
      exact pow2Z_mul_le_z (by have := u64_pos; grind) (rat_abs_nonneg _) h1u hzj403 (c := 404)
        (by omega)
    have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat aJ := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hρ51 (Rat.le_of_lt (pow2Z_pos 800))
      rw [← pow2Z_add] at h1; exact h1
    have hlt := pow2Z_le_of_le (show (404 : Int) ≤ 749 by omega); grind
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
    hlpNN hlnNN (by have := P.hlamPos j; have := P.hlamNeg j; grind) haJPos hdPos
    hzjErr haJErr
    (show (f64ValRat lpJ - P.lamPos j).abs ≤ 0 by
      rw [hlpV, show P.lamPos j - P.lamPos j = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
    (show (f64ValRat lnJ - P.lamNeg j).abs ≤ 0 by
      rw [hlnV, show P.lamNeg j - P.lamNeg j = 0 by grind,
        rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl)
    (Rat.le_trans hzj403 (pow2Z_le_of_le (by omega))) hdivBd
  rcases hprox with ⟨hGood, hxF, hxSat, hxErr0⟩
  have hzExBd : (Lg * β j + P.corr β j).abs ≤ R.M_z := by
    have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
    rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j
    unfold Tier2BlockRegime.M_z Tier2BlockRegime.M_r; grind
  have hxErrD : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / dEx + eta64 := by
    let sC := ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hsCLe : sC.abs ≤ R.M_z + R.δ_z :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
    have hsExLe : sEx.abs ≤ R.M_z + R.δ_z := by
      have h1 := Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzExBd
      have := R.δ_z_nonneg; grind
    have hcancel : sEx.abs * (4 * u64 * dEx) / (f64ValRat aJ * dEx) =
        4 * u64 * sEx.abs / f64ValRat aJ := by
      have : f64ValRat aJ ≠ 0 := by grind
      have : dEx ≠ 0 := by grind
      grind
    have hnum : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        (R.δ_z + 0) / f64ValRat aJ + sEx.abs * (4 * u64 * dEx) / (f64ValRat aJ * dEx) ≤
        (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) / f64ValRat aJ := by
      rw [hcancel]
      have haNe : f64ValRat aJ ≠ 0 := by grind
      have hcomb : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
          (R.δ_z + 0) / f64ValRat aJ + 4 * u64 * sEx.abs / f64ValRat aJ =
          (R.δ_z + (2 + u64) * u64 * sC.abs + 4 * u64 * sEx.abs) / f64ValRat aJ := by grind
      rw [hcomb]; refine rat_div_le_div_of_nonneg_right ?_ haJPos
      have h1 := Rat.mul_le_mul_of_nonneg_left hsCLe
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
      have h2 := Rat.mul_le_mul_of_nonneg_left hsExLe
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
      have h3 : (6 + u64) * u64 * (R.M_z + R.δ_z) ≤ (65 / 10) * u64 * (R.M_z + R.δ_z) :=
        Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind : 6 + u64 ≤ 65 / 10)
            (Rat.le_of_lt u64_pos))
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind)
      grind
    have hdenPos : 0 < (1 - 4 * u64) * dEx := rat_mul_pos (by grind) hdPos
    have hinv := rat_one_div_le_one_div hdenPos haJLo
    have h1inv : 1 / ((1 - 4 * u64) * dEx) ≤ (1 + 8 * u64) / dEx := by
      have h1u : 1 / (1 - 4 * u64) ≤ 1 + 8 * u64 := by
        have hp : 0 < 1 - 4 * u64 := by grind
        rw [rat_div_le_iff hp]
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (by grind : 0 ≤ 1 - 8 * u64)
        grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1u
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hdPos)
      have : 1 - 4 * u64 ≠ 0 := by grind
      have : dEx ≠ 0 := by grind
      have he1 : 1 / (1 - 4 * u64) * (1 / dEx) = 1 / ((1 - 4 * u64) * dEx) := by grind
      have he2 : (1 + 8 * u64) * (1 / dEx) = (1 + 8 * u64) / dEx := by grind
      grind
    have hnumNN : 0 ≤ R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z) := by
      have := R.δ_z_nonneg; have := R.M_z_nonneg
      have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 65 / 10)
        (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
      grind
    have hstep1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinv h1inv) hnumNN
    have heA : (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) * (1 / f64ValRat aJ) =
        (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) / f64ValRat aJ := by grind
    have heB : (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) * ((1 + 8 * u64) / dEx) =
        ((1 + 8 * u64) * (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z))) / dEx := by grind
    rw [heA, heB] at hstep1
    have hstep2 : (1 + 8 * u64) * (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) ≤
        R.δ_z + 15 * u64 * (R.M_z + R.δ_z) := by
      have h52u : 52 * u64 ≤ 1 / 2 := by
        unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(7 : Nat) by omega)
        rw [pow2Z_neg_eq' 7 (by omega)] at h; grind
      have h1 := Rat.mul_le_mul_of_nonneg_left
        (by have := R.M_z_nonneg; grind : R.δ_z ≤ R.M_z + R.δ_z)
        (by have := u64_pos; grind : 0 ≤ 8 * u64)
      have h2 := Rat.mul_le_mul_of_nonneg_right h52u
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z))
      grind
    have hstep3 := rat_div_le_div_of_nonneg_right hstep2 hdPos
    dsimp only [sC, sEx] at hxErr0 hnum; unfold UnifiedProb.sglProxCoord
    rw [hlpV, hlnV] at hxErr0 hnum; grind
  have hNum15NN : 0 ≤ R.δ_z + 15 * u64 * (R.M_z + R.δ_z) := by
    have := R.δ_z_nonneg; have := R.M_z_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 15) (Rat.le_of_lt u64_pos))
      (by grind : 0 ≤ R.M_z + R.δ_z)
    grind
  have hxErrA : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
    have hdGe : R.ρMin ≤ dEx := by
      have := R.hrhoLo j; have := rat_div_pos hgwPos htmPos; dsimp only [dEx]; grind
    have hinv := rat_one_div_le_one_div R.hρMinPos hdGe
    have hm := Rat.mul_le_mul_of_nonneg_left hinv hNum15NN
    have he : ∀ x y : Rat, x * (1 / y) = x / y := fun _ _ => by grind
    rw [he, he] at hm; grind
  have hxErrB : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64 := by
    have hdGe : R.wMin / tm ≤ dEx := by
      have h1 := rat_div_le_div_of_nonneg_right hgwLo htmPos
      have := R.hrhoLo j; have := R.hρMinPos; dsimp only [dEx]; grind
    have hinv := rat_one_div_le_one_div (rat_div_pos R.hwMinPos htmPos) hdGe
    have hm := Rat.mul_le_mul_of_nonneg_left hinv hNum15NN
    have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
    have : dEx ≠ 0 := by grind
    have he1 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) * (1 / dEx) =
        (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / dEx := by grind
    have he2 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) * (1 / (R.wMin / tm)) =
        tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) := by grind
    rw [he1, he2] at hm; grind
  have hx460 : (f64ValRat xFl).abs ≤ pow2Z 460 := by
    have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => by
      have := R.hrhoLo c; have := R.hρMinPos; grind
    have hinf := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j
    have hcoordLe := Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos htmPos β j) hinf
    have htri := rat_abs_add_le (f64ValRat xFl - P.sglProxCoord gF Lg β j tm)
      (P.sglProxCoord gF Lg β j tm)
    rw [show f64ValRat xFl - P.sglProxCoord gF Lg β j tm + P.sglProxCoord gF Lg β j tm =
        f64ValRat xFl by grind] at htri
    have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
      pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (k := 402) (c := 403) (by omega) (by omega) (by omega)
    have h15u : 15 * u64 ≤ 1 := by
      unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -(4 : Nat) by omega)
      rw [pow2Z_neg_eq' 4 (by omega)] at h; grind
    have hnum : R.M_z + R.δ_z + 15 * u64 * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h15u
        (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
      have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
      grind
    have hdiv : (R.M_z + R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤ pow2Z 454 := by
      rw [rat_div_le_iff R.hρMinPos]
      have h1 := Rat.mul_le_mul_of_nonneg_left hρMinb (Rat.le_of_lt (pow2Z_pos 454))
      rw [← pow2Z_add] at h1; exact Rat.le_trans hnum h1
    have hsum1 : R.M_z / R.ρMin + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin =
        (R.M_z + R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    have hrest : R.M_β + eta64 ≤ pow2Z 454 := by
      have h1 := pow2Z_sum_le_z hMβb eta64_le_pow2Z_z (k := 100) (c := 101)
        (by omega) (by omega) (by omega)
      exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
    have h455 : 2 * pow2Z 454 = pow2Z 455 := by rw [← pow2Z_add_one]; rfl
    have h460 := pow2Z_le_of_le (show (455 : Int) ≤ 460 by omega); grind
  exact ⟨hqNN, hqF, ha1NN, ha1F, haJNN, haJF, haJErr, hGood, hxF, hxSat, hxErrA, hxErrB, hx460⟩

set_option maxHeartbeats 400000 in
/-- Pure sublinearity inversion for `tm ≥ pow2Z (-400)`: converts `f64Sqrt(x2) > tm` vs
`f64Sqrt(x2) ≤ tm` into exact bracket bounds on `(aEx, bEx)`! -/
public theorem sgl_bisect_sublinear_invert {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (_hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hbT0 : bEx ≤ R.T0_sgl)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {tmW x2 : BitVec 64} {xFlVec : Fin P.p → BitVec 64}
    (htmLo : pow2Z (-400) ≤ f64ValRat tmW)
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hx2Le : f64ValRat x2 ≤ pow2Z 1020)
    (hxErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xFlVec j) - P.sglProxCoord gF Lg β j (f64ValRat tmW)).abs ≤
        f64ValRat tmW * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64)
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xFlVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat x2)
    (hHi : f64ValRat x2 ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xFlVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let tm := f64ValRat tmW
    let rt := f64Sqrt x2
    f64IsFinite rt = true ∧ 0 ≤ f64ValRat rt ∧
    (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xFlVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt + pow2Z (-520)) ∧
    (R.γ_sgl_rel < 1 →
      (tm < f64ValRat rt →
        tm ≤ bEx + (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) ∧
      (f64ValRat rt ≤ tm →
        aEx ≤ tm + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ∧
        (tm < pow2Z (-398) →
          aEx ≤ tm + (tm + P.gWeight gF / R.ρMin) * (R.γ_sgl_rel / 2)))) := by
  intro tm rt
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := by omega
  have hpM := P.hp.2
  have htmPos : 0 < tm := by have := pow2Z_pos (-400); grind
  have htm450 : pow2Z (-450) ≤ tm := Rat.le_trans (pow2Z_le_of_le (by omega)) htmLo
  let eRel := (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin
  have heRelNN : 0 ≤ eRel := by
    have := R.δ_z_nonneg; have := R.M_z_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 15) (Rat.le_of_lt u64_pos))
      (by grind : 0 ≤ R.M_z + R.δ_z)
    exact rat_div_nonneg (by grind) R.hwMinPos
  let eB := tm * eRel + eta64
  have heBnn : 0 ≤ eB := by
    have := Rat.mul_nonneg (Rat.le_of_lt htmPos) heRelNN; have := eta64_pos; dsimp only [eB]; grind
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hx2F hx2NN hx2Le heBnn
    (u := fun j => P.sglProxCoord gF Lg β j tm) (v := fun j => f64ValRat (xFlVec j))
    hxErr hLo hHi
  rcases hsq with ⟨hrtF, hrtNN, hUp, hDn⟩
  have hsqSelf := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hx2F hx2NN hx2Le
    (by decide : (0 : Rat) ≤ 0)
    (u := fun j => f64ValRat (xFlVec j)) (v := fun j => f64ValRat (xFlVec j))
    (fun j _ _ => by rw [show f64ValRat (xFlVec j) - f64ValRat (xFlVec j) = 0 by grind,
      rat_abs_of_nn (a := (0 : Rat)) (by decide)]; exact Rat.le_refl) hLo hHi
  have hxCoord : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xFlVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt + pow2Z (-520) := by
    intro j h0 h1
    have hle : ratSq (f64ValRat (xFlVec j)).abs ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (f64ValRat (xFlVec k))) := by
      rw [rat_abs_sq]; unfold rangeSum
      have h := finSum_le_of_nonneg_single (f := fun k : Fin P.p =>
          if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then ratSq (f64ValRat (xFlVec k)) else 0)
        (fun k => by split; exact ratSq_nonneg _; decide) j
      simpa [h0, h1] using h
    have hbd := (hsqSelf.2.2.2 _ (rat_abs_nonneg _) hle).1
    dsimp only [rt]; grind
  refine ⟨hrtF, hrtNN, hxCoord, fun hγLt1 => ?_⟩
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  let γH := R.γ_sgl_rel / 2
  have hγHnn : 0 ≤ γH := rat_div_nonneg R.γ_sgl_rel_nonneg (by decide)
  have hγHlt : γH < 1 / 2 := by dsimp only [γH]; grind
  -- Key relative evaluation bound: `sz * eB ≤ ((1/4) * R.γ_sgl_rel - 4 * P.p * u64) * tm`?
  -- Tightly: `sz * eB ≤ (γH - 7 * P.p * u64) * tm`!
  have hszEbLe : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
      ((1 / 4) * ((4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) +
        (P.p : Rat) * u64) * tm := by
    have hetaTm : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ (P.p : Rat) * u64 * tm := by
      have h1 : eta64 ≤ u64 * pow2Z (-400) := by
        unfold eta64 u64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by omega)
      have h2 := Rat.mul_le_mul_of_nonneg_left htmLo (Rat.le_of_lt u64_pos)
      have h3 := rat_mul_le_mul_nn Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
        hszLeP (Rat.le_trans h1 h2)
      grind
    have hA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (tm * eRel) ≤
        ((1 / 4) * ((4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin)) * tm := by
      have hnum : R.δ_z + 15 * u64 * (R.M_z + R.δ_z) ≤
          R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.M_z_nonneg; have := R.δ_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
        have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
          (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
        grind
      have h1 := rat_mul_le_mul_nn Rat.natCast_nonneg heRelNN hszLeP
        (rat_div_le_div_of_nonneg_right hnum R.hwMinPos)
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt htmPos)
      have : R.wMin ≠ 0 := by have := R.hwMinPos; grind
      have heq : (P.p : Rat) * ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) /
          R.wMin) = (1 / 4) * ((4 * (P.p : Rat) *
            (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) := by grind
      grind
    dsimp only [eB]; grind
  have hpu6 : 6 * (P.p : Rat) * u64 ≤ 1 / 10 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos) hp20
      u64_le_pow2Z_z (c := -33) (by omega)
    have h2 := pow2Z_le_of_le (show (-33 : Int) ≤ -(7 : Nat) by omega)
    rw [pow2Z_neg_eq' 7 (by omega)] at h2; grind
  have hALe : ∀ j : Fin P.p, R.ρMin ≤ Lg + P.rho j := fun j => by have := R.hrhoLo j; grind
  constructor
  · -- Branch 1: `tm < f64ValRat rt` -> `tm ≤ bEx + (T0 + (1/2) M_w / ρMin) * γ`
    intro hGt
    have h1mγ : 1 / 2 < 1 - γH := by grind
    have hNormGt : ratSq ((1 - γH) * tm) < P.sglProxNormSq gF Lg β tm := by
      by_cases hle : P.sglProxNormSq gF Lg β tm ≤ ratSq ((1 - γH) * tm)
      · exfalso
        have hU0 : 0 ≤ (1 - γH) * tm := Rat.mul_nonneg (by grind) (Rat.le_of_lt htmPos)
        have hUbig : pow2Z (-450) ≤ (1 - γH) * tm + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB := by
          have h1 : (1 / 2) * pow2Z (-400) ≤ (1 - γH) * tm :=
            rat_mul_le_mul_nn (by grind : (0 : Rat) ≤ 1 / 2)
              (Rat.le_of_lt (pow2Z_pos (-400))) (by grind) htmLo
          have h2 : pow2Z (-450) ≤ (1 / 2) * pow2Z (-400) := by
            have h401 : (1 / 2 : Rat) * pow2Z (-400) = pow2Z (-401) := by
              rw [show (-400 : Int) = -401 + 1 by omega, pow2Z_add_one]; grind
            rw [h401]; exact pow2Z_le_of_le (by omega)
          have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) heBnn; grind
        have hrtLe := (hUp ((1 - γH) * tm) hU0 hle).2 hUbig
        let A := (4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin
        have hAnn : 0 ≤ A := by
          have := R.δ_z_nonneg; have := R.M_z_nonneg
          have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
            (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
          have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
            (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
          exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
            (by grind)) R.hwMinPos
        have hszEbA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
            ((1 / 4) * A + (P.p : Rat) * u64) * tm := hszEbLe
        have hγEq : γH = A / 2 + 8 * (P.p : Rat) * u64 := by
          change R.γ_sgl_rel / 2 = A / 2 + 8 * (P.p : Rat) * u64
          unfold Tier2BlockRegime.γ_sgl_rel
          change (A + 16 * (P.p : Rat) * u64) / 2 = A / 2 + 8 * (P.p : Rat) * u64; grind
        generalize hAeq : A = Aop at hAnn hszEbA hγEq
        clear hAeq A hszEbLe
        have hsumLe : (1 - γH) * tm + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
            (1 - Aop / 4 - 7 * (P.p : Rat) * u64) * tm := by
          rw [hγEq]
          have h1 : (1 - (Aop / 2 + 8 * (P.p : Rat) * u64)) * tm +
              ((1 / 4) * Aop + (P.p : Rat) * u64) * tm =
              (1 - Aop / 4 - 7 * (P.p : Rat) * u64) * tm := by grind
          have h2 : (1 - (Aop / 2 + 8 * (P.p : Rat) * u64)) * tm +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
              (1 - (Aop / 2 + 8 * (P.p : Rat) * u64)) * tm +
              ((1 / 4) * Aop + (P.p : Rat) * u64) * tm := by
            have := hszEbA; grind
          exact h1 ▸ h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hsumLe
          (show 0 ≤ 1 + 6 * (P.p : Rat) * u64 by
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind)
        have hcoeff : (1 + 6 * (P.p : Rat) * u64) * (1 - Aop / 4 - 7 * (P.p : Rat) * u64) ≤ 1 := by
          have hpuNN : 0 ≤ (P.p : Rat) * u64 :=
            Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
          have h1 : 0 ≤ (6 * (P.p : Rat) * u64) * (Aop / 4 + 7 * (P.p : Rat) * u64) :=
            Rat.mul_nonneg (by grind) (by grind)
          grind
        have hmul2 := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt htmPos)
        have hprodEq : (1 + 6 * (P.p : Rat) * u64) * ((1 - Aop / 4 - 7 * (P.p : Rat) * u64) * tm) =
            ((1 + 6 * (P.p : Rat) * u64) * (1 - Aop / 4 - 7 * (P.p : Rat) * u64)) * tm := by grind
        have hrtLt : f64ValRat (f64Sqrt x2) ≤ tm :=
          Rat.le_trans hrtLe (Rat.le_trans hmul (hprodEq ▸ Rat.le_trans hmul2 (by grind)))
        exact absurd hGt (by dsimp only [rt]; grind)
      · grind
    -- Step 1: `tm < 2 * R.T0_sgl` because `sglProxNormSq tm ≤ ratSq R.T0_sgl`!
    have hTopT0 : P.sglProxNormSq gF Lg β tm ≤ ratSq R.T0_sgl := by
      have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => by
        have := R.hrhoLo c; have := R.hρMinPos; grind
      have hinf := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1
      have h1 : P.sglProxNormSq gF Lg β tm ≤
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) := by
        unfold UnifiedProb.sglProxNormSq; rw [← P.rangeSum_const_eq_size gF]
        refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
        have hnn : 0 ≤ R.M_z / R.ρMin + R.M_β := by
          have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind
        rw [rat_abs_of_nn hnn]
        exact Rat.le_trans (P.sglProxCoord_abs_le_inf gF hApos htmPos β j) (hinf j)
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := P.p))
        unfold ratSq; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hszP2 (ratSq_nonneg (R.M_z / R.ρMin + R.M_β))
      have heq : ratSq (P.p : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) =
          ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) := by unfold ratSq; grind
      have h2 : ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) ≤ ratSq R.T0_sgl := by
        refine rat_sq_le_sq_of_abs_le ?_
        have hnn : 0 ≤ (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) :=
          Rat.mul_nonneg Rat.natCast_nonneg
            (by have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind)
        rw [rat_abs_of_nn hnn, rat_abs_of_nn (Rat.le_of_lt R.T0_sgl_pos)]
        unfold Tier2BlockRegime.T0_sgl; grind
      grind
    have htm2T0 : tm ≤ 2 * R.T0_sgl := by
      have hle := rat_le_of_sq_le (Rat.mul_nonneg (by grind : 0 ≤ 1 - γH) (Rat.le_of_lt htmPos))
        (Rat.le_of_lt R.T0_sgl_pos) (Rat.le_trans (Rat.le_of_lt hNormGt) hTopT0)
      have hhalf := Rat.mul_le_mul_of_nonneg_right (show (1 / 2 : Rat) ≤ 1 - γH by grind)
        (Rat.le_of_lt htmPos)
      grind
    -- Step 2: If `tm ≤ bEx`, done; else apply `sglProxNormSq_sublinear` at `(bEx, tm)`!
    by_cases hleB : tm ≤ bEx
    · have hnn := Rat.mul_nonneg (show 0 ≤ R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) by
        have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
      grind
    · have hbPos : 0 < bEx := by grind
      have hsub := P.sglProxNormSq_sublinear gF R.hρMinPos hALe hbPos (by grind : bEx ≤ tm) β
      let κ := (tm / bEx) * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF))
      have hden1 : 0 < R.ρMin * bEx + P.gWeight gF := by
        have := rat_mul_pos R.hρMinPos hbPos; grind
      have hden2 : 0 < R.ρMin * tm + P.gWeight gF := by
        have := rat_mul_pos R.hρMinPos htmPos; grind
      have hκb : κ * bEx = tm * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF)) := by
        have : bEx ≠ 0 := by grind
        dsimp only [κ]; grind
      have hκbNN : 0 ≤ κ * bEx := by
        rw [hκb]; exact Rat.mul_nonneg (Rat.le_of_lt htmPos)
          (rat_div_nonneg (Rat.le_of_lt hden1) hden2)
      have hsqLe : P.sglProxNormSq gF Lg β tm ≤ ratSq (κ * bEx) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hbOk (ratSq_nonneg κ)
        have heq : ratSq κ * ratSq bEx = ratSq (κ * bEx) := by unfold ratSq; grind
        dsimp only [κ] at hsub h1 heq ⊢; grind
      have hleK := rat_le_of_sq_le (Rat.mul_nonneg (by grind : 0 ≤ 1 - γH) (Rat.le_of_lt htmPos))
        hκbNN (Rat.le_trans (Rat.le_of_lt hNormGt) hsqLe)
      rw [hκb] at hleK
      have hdivTm := rat_div_le_div_of_nonneg_right hleK htmPos
      have htmNe : tm ≠ 0 := by grind
      have hL1 : (1 - γH) * tm / tm = 1 - γH := by grind
      have hR1 : tm * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF)) / tm =
          (R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF) := by grind
      rw [hL1, hR1] at hdivTm
      have hmulD := Rat.mul_le_mul_of_nonneg_right hdivTm (Rat.le_of_lt hden2)
      have hne2 : R.ρMin * tm + P.gWeight gF ≠ 0 := by grind
      have hR2 : (R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF) *
          (R.ρMin * tm + P.gWeight gF) = R.ρMin * bEx + P.gWeight gF := by grind
      rw [hR2] at hmulD
      have hdiff1 : R.ρMin * (tm - bEx) ≤ γH * (R.ρMin * tm + P.gWeight gF) := by grind
      have hdivρ := rat_div_le_div_of_nonneg_right hdiff1 R.hρMinPos
      have hρNe : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      have hL3 : R.ρMin * (tm - bEx) / R.ρMin = tm - bEx := by grind
      have hR3 : γH * (R.ρMin * tm + P.gWeight gF) / R.ρMin =
          (tm + P.gWeight gF / R.ρMin) * γH := by grind
      rw [hL3, hR3] at hdivρ
      have hbd1 : tm + P.gWeight gF / R.ρMin ≤ 2 * R.T0_sgl + R.M_w / R.ρMin := by
        have := rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos; grind
      have hbd2 := Rat.mul_le_mul_of_nonneg_right hbd1 hγHnn
      dsimp only [γH] at hbd2 hdivρ; grind
  · -- Branch 2: `f64ValRat rt ≤ tm` -> `aEx ≤ tm + (tm + gw / ρMin) * γH`!
    intro hLe
    have hNormLe : P.sglProxNormSq gF Lg β tm ≤ ratSq ((1 + γH) * tm) := by
      by_cases hgt : ratSq ((1 + γH) * tm) < P.sglProxNormSq gF Lg β tm
      · exfalso
        have hL0 : 0 ≤ (1 + γH) * tm := Rat.mul_nonneg (by grind) (Rat.le_of_lt htmPos)
        have hrtBd := (hDn ((1 + γH) * tm) hL0 (Rat.le_of_lt hgt)).1
        -- Also need `pow2Z (-520) ≤ (P.p : Rat) * u64 * tm`:
        have h520 : pow2Z (-520) ≤ (P.p : Rat) * u64 * tm := by
          have h1 : pow2Z (-520) ≤ u64 * pow2Z (-400) := by
            unfold u64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by omega)
          have h2 := Rat.mul_le_mul_of_nonneg_left htmLo (Rat.le_of_lt u64_pos)
          have h3 := Rat.mul_le_mul_of_nonneg_right
            (show (1 : Rat) ≤ (P.p : Rat) from Rat.natCast_le_natCast.mpr P.hp.1)
            (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt htmPos))
          grind
        have h4pu : (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt ≤ (1 + 4 * (P.p : Rat) * u64) * tm :=
          Rat.mul_le_mul_of_nonneg_left hLe
            (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
                grind)
        let A := (4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin
        have hAnn : 0 ≤ A := by
          have := R.δ_z_nonneg; have := R.M_z_nonneg
          have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
            (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ R.M_z + R.δ_z)
          have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
            (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
          exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
            (by grind)) R.hwMinPos
        have hszEbA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
            ((1 / 4) * A + (P.p : Rat) * u64) * tm := hszEbLe
        have hγEq : γH = A / 2 + 8 * (P.p : Rat) * u64 := by
          change R.γ_sgl_rel / 2 = A / 2 + 8 * (P.p : Rat) * u64
          unfold Tier2BlockRegime.γ_sgl_rel
          change (A + 16 * (P.p : Rat) * u64) / 2 = A / 2 + 8 * (P.p : Rat) * u64; grind
        generalize hAeq : A = Aop at hAnn hszEbA hγEq
        clear hAeq A hszEbLe
        have hstrict : (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm <
            (1 + γH) * tm := by
          rw [hγEq]
          have hpuPos : 0 < (P.p : Rat) * u64 :=
            rat_mul_pos (Rat.natCast_pos.mpr P.hp.1) u64_pos
          exact Rat.mul_lt_mul_of_pos_right (by grind) htmPos
        have hrtSum : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt x2) +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB + pow2Z (-520) ≤
            (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm := by
          have h1 : (1 + 4 * (P.p : Rat) * u64) * tm + ((1 / 4) * Aop + (P.p : Rat) * u64) * tm +
              (P.p : Rat) * u64 * tm =
              (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm := by grind
          have h4pu' : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt x2) ≤
              (1 + 4 * (P.p : Rat) * u64) * tm := h4pu
          have := hszEbA; have := h520; grind
        have hcontra := Rat.le_trans hrtBd hrtSum
        exact absurd hstrict (by grind)
      · grind
    have hMainInv : aEx ≤ tm + (tm + P.gWeight gF / R.ρMin) * γH := by
      by_cases hgt : tm + (tm + P.gWeight gF / R.ρMin) * γH < aEx
      · exfalso
        have htmLtA : tm < aEx := by
          have h1 := Rat.mul_nonneg (show 0 ≤ tm + P.gWeight gF / R.ρMin by
            have := rat_div_nonneg (Rat.le_of_lt hgwPos) R.hρMinPos; grind) hγHnn
          grind
        have haPos : 0 < aEx := by grind
        have haSqGt := haOk haPos
        have hsub := P.sglProxNormSq_sublinear gF R.hρMinPos hALe htmPos (Rat.le_of_lt htmLtA) β
        let κ := (aEx / tm) * ((R.ρMin * tm + P.gWeight gF) / (R.ρMin * aEx + P.gWeight gF))
        have hden1 : 0 < R.ρMin * tm + P.gWeight gF := by
          have := rat_mul_pos R.hρMinPos htmPos; grind
        have hden2 : 0 < R.ρMin * aEx + P.gWeight gF := by
          have := rat_mul_pos R.hρMinPos haPos; grind
        have hprodEq : κ * ((1 + γH) * tm) =
            aEx * (((1 + γH) * (R.ρMin * tm + P.gWeight gF)) / (R.ρMin * aEx + P.gWeight gF)) := by
          have : tm ≠ 0 := by grind
          dsimp only [κ]; grind
        have hnumLt : (1 + γH) * (R.ρMin * tm + P.gWeight gF) < R.ρMin * aEx + P.gWeight gF := by
          have hmul := Rat.mul_lt_mul_of_pos_left hgt R.hρMinPos
          have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
          have heq : R.ρMin * (tm + (tm + P.gWeight gF / R.ρMin) * γH) =
              (1 + γH) * (R.ρMin * tm + P.gWeight gF) - P.gWeight gF := by grind
          grind
        have hfracLe :
            ((1 + γH) * (R.ρMin * tm + P.gWeight gF)) / (R.ρMin * aEx + P.gWeight gF) ≤ 1 := by
          rw [rat_div_le_iff hden2]; grind
        have hκLeA : κ * ((1 + γH) * tm) ≤ aEx := by
          rw [hprodEq]
          have hm := Rat.mul_le_mul_of_nonneg_left hfracLe (Rat.le_of_lt haPos); grind
        have hκNN : 0 ≤ κ * ((1 + γH) * tm) := by
          rw [hprodEq]
          exact Rat.mul_nonneg (Rat.le_of_lt haPos)
            (rat_div_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hden1)) hden2)
        have hsqLe : P.sglProxNormSq gF Lg β aEx ≤ ratSq aEx := by
          have h1 := Rat.mul_le_mul_of_nonneg_left hNormLe (ratSq_nonneg κ)
          have heq : ratSq κ * ratSq ((1 + γH) * tm) = ratSq (κ * ((1 + γH) * tm)) := by
            unfold ratSq; grind
          have h2 := rat_sq_le_sq_of_abs_le (a := κ * ((1 + γH) * tm)) (b := aEx)
            (by rw [rat_abs_of_nn hκNN, rat_abs_of_nn (Rat.le_of_lt haPos)]; exact hκLeA)
          have hsub' : P.sglProxNormSq gF Lg β aEx ≤ ratSq κ * P.sglProxNormSq gF Lg β tm := hsub
          exact Rat.le_trans hsub' (Rat.le_trans h1 (heq ▸ h2))
        exact absurd haSqGt (Rat.not_lt.mpr hsqLe)
      · exact Rat.not_lt.mp hgt
    refine ⟨?_, fun _ => hMainInv⟩
    by_cases htmBig : R.T0_sgl ≤ tm
    · have hnn : 0 ≤ ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel :=
        Rat.mul_nonneg (show 0 ≤ (1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) by
          have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind) R.γ_sgl_rel_nonneg
      have haT0 : aEx ≤ R.T0_sgl := Rat.le_trans (Rat.le_of_lt hab) hbT0
      exact Rat.le_trans haT0 (Rat.le_trans htmBig (by have := hnn; grind))
    · have hbd1 : tm + P.gWeight gF / R.ρMin ≤ R.T0_sgl + R.M_w / R.ρMin := by
        have := rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos; grind
      have hbd2 := Rat.mul_le_mul_of_nonneg_right hbd1 hγHnn
      have h3 : (R.T0_sgl + R.M_w / R.ρMin) * γH =
          ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
        change (R.T0_sgl + R.M_w / R.ρMin) * (R.γ_sgl_rel / 2) = _
        grind
      exact Rat.le_trans hMainInv (by rw [← h3]; have := hbd2; grind)

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
