/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2ElitistMath`: Pure IEEE-754 Discharge Kit for Elitist / BWEN Blocks

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside `sym =>` by `Tier2ElitistRate`:
1. `sgDriftBound R sz k` & Loop-1 `s_g = ∑ |β_j|` accuracy (`elitist_loop1_step_pure`).
2. `elitist_s_other_pure` & `elitist_sg_update_pure` for `s_other = max(0, s_g - |old_b|)` and
   `s_g' = s_other + |new_b|`.
3. `elitist_coord_step_pure`: discharges `a_j`, `c_j`, `add_l1`, `lam_pos + add_l1`,
   `lam_neg + add_l1`, `ProxInputsOptGood`, `vsolvScalarProxStep` accuracy `≤ R.ε_elit ≤ R.ε_blk`,
   exact sublevel headroom preservation, quadratic descent, subgradient inequality, and
   `diff`/`axpy` drift propagation!
4. `elitist_loop2_finish_pure`: closes the completed Loop-2 invariant into `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open Float.Model

/-! ## 1. `s_g` Drift Bounds & Loop-1 L1 Sum Discharge -/

/-- Linear drift envelope for `s_g` across `k` coordinate updates in a block of size `sz`. -/
@[expose] public def sgDriftBound {P : UnifiedProb} (R : Tier2BlockRegime P)
    (sz k : Nat) : Rat :=
  (2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k : Rat)) * u64 * R.M_β +
  (2 * (sz : Rat) + 4 * (k : Rat)) * eta64

public theorem sgDriftBound_nonneg {P : UnifiedProb} (R : Tier2BlockRegime P) (sz k : Nat) :
    0 ≤ sgDriftBound R sz k := by
  unfold sgDriftBound
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg
    (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) (Rat.natCast_nonneg (a := sz))
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) (Rat.natCast_nonneg (a := k))
        grind : 0 ≤ 2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k : Rat))
    (Rat.le_of_lt u64_pos)) R.hMβ
  have h2 := Rat.mul_nonneg
    (by have := Rat.natCast_nonneg (a := sz); have := Rat.natCast_nonneg (a := k); grind :
      0 ≤ 2 * (sz : Rat) + 4 * (k : Rat)) (Rat.le_of_lt eta64_pos)
  grind

public theorem sgDriftBound_mono {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz k1 k2 : Nat} (hk : k1 ≤ k2) :
    sgDriftBound R sz k1 ≤ sgDriftBound R sz k2 := by
  unfold sgDriftBound
  have hkR : (k1 : Rat) ≤ (k2 : Rat) := Rat.natCast_le_natCast.mpr hk
  have h1 := Rat.mul_le_mul_of_nonneg_left hkR
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12) (Rat.natCast_nonneg (a := sz)))
  have h2 := Rat.mul_le_mul_of_nonneg_right (show
      2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k1 : Rat) ≤
      2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k2 : Rat) by grind)
    (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMβ)
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (show 2 * (sz : Rat) + 4 * (k1 : Rat) ≤ 2 * (sz : Rat) + 4 * (k2 : Rat) by grind)
    (Rat.le_of_lt eta64_pos)
  grind

public theorem sgDriftBound_le_δ_sg {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz k : Nat} (hsz : sz ≤ P.p) (hk : k ≤ sz) :
    sgDriftBound R sz k ≤ R.δ_sg := by
  unfold sgDriftBound Tier2BlockRegime.δ_sg
  have hszP : (sz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hsz
  have hkP : (k : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_trans hk hsz)
  have h1 := rat_mul_le_mul_nn (Rat.natCast_nonneg (a := sz)) (Rat.natCast_nonneg (a := sz))
    hszP hszP
  have h2 := rat_mul_le_mul_nn (Rat.natCast_nonneg (a := sz)) (Rat.natCast_nonneg (a := k))
    hszP hkP
  have hppNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p))
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (by grind :
      2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k : Rat) ≤
      16 * (P.p : Rat) * (P.p : Rat))
    (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMβ)
  have h4 := Rat.mul_le_mul_of_nonneg_right
    (show 2 * (sz : Rat) + 4 * (k : Rat) ≤ 8 * (P.p : Rat) by grind)
    (Rat.le_of_lt eta64_pos)
  grind

/-- One step of Elitist Loop 1 (`s_g = s_g + iv_abs(beta[j])`). -/
public theorem elitist_loop1_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {g0 j k : Nat} {β : RVec P.p} {sG bJ : BitVec 64}
    (hk : k < P.p) (hj : j < P.p) (hgk : g0 + k = j)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsGF : f64IsFinite sG = true) (_hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - rangeSum g0 j (fun c => (β c).abs)).abs ≤
      (ratPow (1 + u64) k - 1) * ((k : Rat) * R.M_β))
    (hbJF : f64IsFinite bJ = true) (hbJV : f64ValRat bJ = β ⟨j, hj⟩) :
    let abJ := bJ &&& 0x7FFFFFFFFFFFFFFF#64
    let sG' := f64Add sG abJ
    (UnpackedFloat.add .binary64 (unpackFloat .d sG) (unpackFloat .d abJ)).isNaN = false ∧
    f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
    (f64ValRat sG' - rangeSum g0 (j + 1) (fun c => (β c).abs)).abs ≤
      (ratPow (1 + u64) (k + 1) - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by
  intro abJ sG'
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have habF : f64IsFinite abJ = true := f64IsFinite_abs_word hbJF
  have habV : f64ValRat abJ = (β ⟨j, hj⟩).abs := by rw [f64ValRat_abs_word, hbJV]
  have habNN : 0 ≤ f64ValRat abJ := by rw [habV]; exact rat_abs_nonneg _
  have habBd : f64ValRat abJ ≤ R.M_β := by rw [habV]; exact hβBd ⟨j, hj⟩
  have hsumRange : rangeSum g0 j (fun c => (β c).abs) ≤ (k : Rat) * R.M_β := by
    have h1 : rangeSum g0 j (fun c => (β c).abs) ≤
        rangeSum g0 j (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => hβBd c
    have h2 : rangeSum g0 j (fun _ : Fin P.p => R.M_β) = ((j - g0 : Nat) : Rat) * R.M_β := by
      unfold rangeSum
      have hcnt : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0) =
          ((j - g0 : Nat) : Rat) := by
        have aux : ∀ d : Nat, g0 + d ≤ P.p →
            finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < g0 + d then (1 : Rat) else 0) =
              (d : Rat) := by
          intro d; induction d with
          | zero =>
            intro _
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]; rfl
          | succ d ih =>
            intro hd
            have hc : finSum (fun c : Fin P.p =>
                if g0 ≤ c.val ∧ c.val < g0 + (d + 1) then (1 : Rat) else 0) =
              finSum (fun c : Fin P.p =>
                (if g0 ≤ c.val ∧ c.val < g0 + d then (1 : Rat) else 0) +
                (if c = ⟨g0 + d, by omega⟩ then (1 : Rat) else 0)) :=
              finSum_congr fun c => by
                by_cases he : c = ⟨g0 + d, by omega⟩
                · subst he
                  have ha : g0 ≤ g0 + d ∧ g0 + d < g0 + (d + 1) := by omega
                  simp only [ha, ↓reduceIte]; grind
                · have hne : c.val ≠ g0 + d := fun h => he (Fin.ext h)
                  by_cases hr : g0 ≤ c.val ∧ c.val < g0 + d
                  · have hr' : g0 ≤ c.val ∧ c.val < g0 + (d + 1) := ⟨hr.1, by omega⟩
                    simp only [hr, hr', he, ↓reduceIte]; grind
                  · have hr' : ¬(g0 ≤ c.val ∧ c.val < g0 + (d + 1)) := by omega
                    simp only [hr, hr', he, ↓reduceIte]; grind
            rw [hc, finSum_add, finSum_ite_eq, ih (by omega),
              show ((d + 1 : Nat) : Rat) = (d : Rat) + 1 by simp [Rat.natCast_add]]
        have h := aux (j - g0) (by omega)
        rwa [show g0 + (j - g0) = j by omega] at h
      have hmul : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then R.M_β else 0) =
          R.M_β * finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0) := by
        have h := finSum_mul_left R.M_β
          (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0)
        rw [← h]; exact finSum_congr fun c => by split <;> grind
      rw [hmul, hcnt]; grind
    rw [h2, show j - g0 = k by omega] at h1; exact h1
  have hsumNN : 0 ≤ rangeSum g0 j (fun c => (β c).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg _
  have hk21 : k ≤ 2 ^ 21 := by have := P.hp.2; unfold bwenMaxDim at this; omega
  have hpow2 : ratPow (1 + u64) k ≤ 2 := ratPow_one_add_u64_le_two hk21
  have hpow1 : 1 ≤ ratPow (1 + u64) k := by
    have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le k)
    rwa [ratPow_zero] at this
  have hsGLe : f64ValRat sG ≤ ratPow (1 + u64) k * ((k : Rat) * R.M_β) := by
    rw [rat_abs_le_iff] at hsGErr; grind
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow hsGF habF
  have hsG'F : f64IsFinite sG' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat sG + f64ValRat abJ)]
    have hk20 : (k : Rat) ≤ pow2Z 20 :=
      Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)) hp20
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k)) R.hMβ hk20 hMβb (c := 120) (by omega)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpow2
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) R.hMβ)
    have h3 := pow2Z_two_mul_le_z h1 (c := 121) (by omega)
    have h4 := pow2Z_sum_le_z (Rat.le_trans hsGLe (Rat.le_trans h2 h3)) (Rat.le_trans habBd hMβb)
      (k := 121) (c := 122) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z h4 (by omega)
  have hrel := fadd_exact_subnormal_relErr hsGF habF hsG'F
  have hsG'NN : 0 ≤ f64ValRat sG' := by
    rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat sG + f64ValRat abJ), rat_abs_le_iff] at hrel
    have := Rat.mul_le_mul_of_nonneg_right u64_le_half_z
      (by grind : 0 ≤ f64ValRat sG + f64ValRat abJ)
    grind
  have hstepSum : rangeSum g0 (j + 1) (fun c => (β c).abs) =
      rangeSum g0 j (fun c => (β c).abs) + f64ValRat abJ := by
    rw [habV]; unfold rangeSum
    have hc : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j + 1 then (β c).abs else 0) =
        finSum (fun c : Fin P.p =>
          (if g0 ≤ c.val ∧ c.val < j then (β c).abs else 0) +
          (if c = ⟨j, hj⟩ then (β ⟨j, hj⟩).abs else 0)) :=
      finSum_congr fun c => by
        by_cases he : c = ⟨j, hj⟩
        · subst he
          have ha : g0 ≤ j ∧ j < j + 1 := by omega
          simp only [ha, ↓reduceIte]; grind
        · have hne : c.val ≠ j := fun h => he (Fin.ext h)
          by_cases hr : g0 ≤ c.val ∧ c.val < j
          · have hr' : g0 ≤ c.val ∧ c.val < j + 1 := ⟨hr.1, by omega⟩
            simp only [hr, hr', he, ↓reduceIte]; grind
          · have hr' : ¬(g0 ≤ c.val ∧ c.val < j + 1) := by omega
            simp only [hr, hr', he, ↓reduceIte]; grind
    rw [hc, finSum_add, finSum_ite_eq]
  refine ⟨haddNN, hsG'F, hsG'NN, ?_⟩
  rw [hstepSum]
  have htri := rat_abs_add_le (f64ValRat sG' - (f64ValRat sG + f64ValRat abJ))
    (f64ValRat sG - rangeSum g0 j (fun c => (β c).abs))
  rw [show f64ValRat sG' - (f64ValRat sG + f64ValRat abJ) +
      (f64ValRat sG - rangeSum g0 j (fun c => (β c).abs)) =
      f64ValRat sG' - (rangeSum g0 j (fun c => (β c).abs) + f64ValRat abJ) by grind] at htri
  rw [rat_abs_of_nn (by grind : 0 ≤ f64ValRat sG + f64ValRat abJ)] at hrel
  have hsumBound : f64ValRat sG + f64ValRat abJ ≤
      ratPow (1 + u64) k * (((k + 1 : Nat) : Rat) * R.M_β) := by
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]
    have h1 := Rat.mul_le_mul_of_nonneg_right hpow1 R.hMβ
    grind
  have huBound := Rat.mul_le_mul_of_nonneg_left hsumBound (Rat.le_of_lt u64_pos)
  have hprev : (ratPow (1 + u64) k - 1) * ((k : Rat) * R.M_β) ≤
      (ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]
    exact Rat.mul_le_mul_of_nonneg_left (by have := R.hMβ; grind) (by grind)
  rw [ratPow_succ]
  have heq : ((1 + u64) * ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) =
      u64 * (ratPow (1 + u64) k * (((k + 1 : Nat) : Rat) * R.M_β)) +
      (ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by grind
  rw [heq]; grind

public theorem elitist_loop1_to_sgDrift {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz : Nat} (hsz : sz ≤ P.p) :
    (ratPow (1 + u64) sz - 1) * ((sz : Rat) * R.M_β) ≤ sgDriftBound R sz 0 := by
  have hsz21 : sz ≤ 2 ^ 21 := by have := P.hp.2; unfold bwenMaxDim at this; omega
  have hgam := ratPow_one_add_u64_sub_one_le hsz21
  have hm := Rat.mul_le_mul_of_nonneg_right hgam
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) R.hMβ)
  unfold sgDriftBound
  have h2 := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := sz); grind :
    0 ≤ 2 * (sz : Rat) + 4 * ((0 : Nat) : Rat)) (Rat.le_of_lt eta64_pos)
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [h0] at h2 ⊢; grind

/-! ## 2. Per-Coordinate `s_other`, `a_j`, `c_j`, `lam`, Prox, Descent & `s_g` Update -/

private theorem blockL1_eq_other_add (P : UnifiedProb) (gF : Fin P.effNg) (β : RVec P.p)
    {jF : Fin P.p} (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) :
    P.blockL1 gF β = P.elitistOtherL1 gF β jF + (β jF).abs := by
  unfold UnifiedProb.blockL1 UnifiedProb.elitistOtherL1 rangeSum
  have hc : finSum (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) =
      finSum (fun c : Fin P.p =>
        (if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (if c = jF then 0 else (β c).abs) else 0) +
        (if c = jF then (β jF).abs else 0)) :=
    finSum_congr fun c => by
      by_cases he : c = jF
      · subst he; simp only [hj0, hj1, and_self, ↓reduceIte]; grind
      · simp only [he, ↓reduceIte]; grind
  rw [hc, finSum_add, finSum_ite_eq]

public theorem elitist_s_other_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {β : RVec P.p} {jF : Fin P.p} {k : Nat} {sG oldB : BitVec 64}
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) (hk : k < P.g1 gF - P.g0 gF)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsGF : f64IsFinite sG = true) (_hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - P.blockL1 gF β).abs ≤ sgDriftBound R (P.g1 gF - P.g0 gF) k)
    (holdF : f64IsFinite oldB = true) (holdV : f64ValRat oldB = β jF) :
    let abOld := oldB &&& 0x7FFFFFFFFFFFFFFF#64
    let raw := f64Sub sG abOld
    let sOther := if fcmpLeaf .lt .d raw 0#64 then 0#64 else raw
    let sz := P.g1 gF - P.g0 gF
    (UnpackedFloat.sub .binary64 (unpackFloat .d sG) (unpackFloat .d abOld)).isNaN = false ∧
    f64IsFinite raw = true ∧
    f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
    (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ∧
    (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg := by
  intro abOld raw sOther sz
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have hszLe : sz ≤ P.p := P.blockSize_le_p gF
  have hszPos : 1 ≤ sz := by dsimp only [sz]; omega
  have habF : f64IsFinite abOld = true := f64IsFinite_abs_word holdF
  have habV : f64ValRat abOld = (β jF).abs := by rw [f64ValRat_abs_word, holdV]
  have hblkId : P.blockL1 gF β - (β jF).abs = P.elitistOtherL1 gF β jF := by
    have := blockL1_eq_other_add P gF β hj0 hj1; grind
  have hothNN : 0 ≤ P.elitistOtherL1 gF β jF :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hothLe : P.elitistOtherL1 gF β jF ≤ (sz : Rat) * R.M_β := by
    have h1 : P.elitistOtherL1 gF β jF ≤ P.blockL1 gF β := by
      have := rat_abs_nonneg (β jF); grind
    have h2 : P.blockL1 gF β ≤ (sz : Rat) * R.M_β := by
      have h3 : P.blockL1 gF β ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
        rangeSum_le fun c _ _ => hβBd c
      rwa [P.rangeSum_const_eq_size gF] at h3
    exact Rat.le_trans h1 h2
  have hδsgLe : sgDriftBound R sz k ≤ R.δ_sg := sgDriftBound_le_δ_sg R hszLe (Nat.le_of_lt hk)
  have hdiffAbs : (f64ValRat sG - f64ValRat abOld).abs ≤ (sz : Rat) * R.M_β + R.δ_sg := by
    have heq : f64ValRat sG - f64ValRat abOld =
        (f64ValRat sG - P.blockL1 gF β) + P.elitistOtherL1 gF β jF := by rw [habV]; grind
    rw [heq]
    have htri := rat_abs_add_le (f64ValRat sG - P.blockL1 gF β) (P.elitistOtherL1 gF β jF)
    rw [rat_abs_of_nn hothNN] at htri; grind
  have ⟨hsubNN, hsubNO⟩ := fsub_nearestOrOverflow hsGF habF
  have hrawF : f64IsFinite raw = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsubNO ?_
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := sz)) R.hMβ
      (Rat.le_trans (Rat.natCast_le_natCast.mpr hszLe) hp20) hMβb (c := 120) (by omega)
    have h2 := pow2Z_sum_le_z h1 hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hdiffAbs h2) (by omega)
  have hrel := fsub_exact_subnormal_relErr hsGF habF hrawF
  have huδ : u64 * R.δ_sg ≤ (sz : Rat) * u64 * R.M_β + eta64 := by
    unfold Tier2BlockRegime.δ_sg
    have h16p2u : 16 * (P.p : Rat) * (P.p : Rat) * u64 ≤ 1 := by
      have h16 : (16 : Rat) = pow2Z 4 := (pow2Z_nat_eq 4).symm
      have hp2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p))
        hp20 hp20 (c := 40) (by omega)
      have ha : 16 * (P.p : Rat) * (P.p : Rat) ≤ pow2Z 44 := by
        have h := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 16)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p)))
          (by rw [h16]; exact Rat.le_refl) hp2 (c := 44) (by omega)
        grind
      have hb := pow2Z_mul_le_z
        (by have := Rat.natCast_nonneg (a := P.p); have := Rat.mul_nonneg this this; grind)
        (Rat.le_of_lt u64_pos) ha u64_le_pow2Z_z (c := -9) (by omega)
      exact Rat.le_trans hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
    have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 := by
      have h8 : (8 : Rat) = pow2Z 3 := (pow2Z_nat_eq 3).symm
      have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 8) (Rat.natCast_nonneg (a := P.p))
        (by rw [h8]; exact Rat.le_refl) hp20 (c := 23) (by omega)
      have hb := pow2Z_mul_le_z (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt u64_pos) ha u64_le_pow2Z_z (c := -30) (by omega)
      exact Rat.le_trans hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
    have hsz1 : (1 : Rat) ≤ (sz : Rat) := Rat.natCast_le_natCast.mpr hszPos
    have hm1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h16p2u hsz1)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMβ)
    have hm2 := Rat.mul_le_mul_of_nonneg_right h8pu (Rat.le_of_lt eta64_pos)
    grind
  have hrawErr : (f64ValRat raw - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 := by
    have htri := rat_abs_add_le (f64ValRat raw - (f64ValRat sG - f64ValRat abOld))
      (f64ValRat sG - P.blockL1 gF β)
    rw [show f64ValRat raw - (f64ValRat sG - f64ValRat abOld) + (f64ValRat sG - P.blockL1 gF β) =
        f64ValRat raw - P.elitistOtherL1 gF β jF by rw [habV]; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hdiffAbs (Rat.le_of_lt u64_pos)
    grind
  have hsOF : f64IsFinite sOther = true := by
    dsimp only [sOther]; split
    · exact f64IsFinite_zero
    · exact hrawF
  have hsONN : 0 ≤ f64ValRat sOther := by
    dsimp only [sOther]
    by_cases hlt : fcmpLeaf .lt .d raw 0#64 = true
    · simp only [hlt, ↓reduceIte, f64ValRat_zero]; decide
    · simp only [hlt]
      by_cases hneg : f64ValRat raw < 0
      · exact absurd ((fcmpLeaf_lt_zero_iff hrawF).mpr hneg) hlt
      · grind
  have hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 := by
    dsimp only [sOther]
    by_cases hlt : fcmpLeaf .lt .d raw 0#64 = true
    · simp only [hlt, ↓reduceIte, f64ValRat_zero]
      have hrawNeg : f64ValRat raw < 0 := (fcmpLeaf_lt_zero_iff hrawF).mp hlt
      have h1 : (0 - P.elitistOtherL1 gF β jF).abs ≤
          (f64ValRat raw - P.elitistOtherL1 gF β jF).abs := by
        rw [rat_abs_eq, rat_abs_eq]
        by_cases h0 : P.elitistOtherL1 gF β jF = 0
        · simp [h0]; split <;> grind
        · simp only [show ¬(0 ≤ 0 - P.elitistOtherL1 gF β jF) by grind,
            show ¬(0 ≤ f64ValRat raw - P.elitistOtherL1 gF β jF) by grind, ↓reduceIte]; grind
      exact Rat.le_trans h1 hrawErr
    · simp only [hlt]; exact hrawErr
  have hsOδ : sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ≤ R.δ_sg := by
    have h1 : sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ≤
        sgDriftBound R sz (k + 1) := by
      unfold sgDriftBound
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) (Rat.le_of_lt u64_pos))
        R.hMβ
      have := eta64_pos; grind
    exact Rat.le_trans h1 (sgDriftBound_le_δ_sg R hszLe hk)
  exact ⟨hsubNN, hrawF, hsOF, hsONN, hsOErr, Rat.le_trans hsOErr hsOδ⟩

public theorem elitist_sg_update_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {β : RVec P.p} {jF : Fin P.p} {k : Nat} {sOther newB : BitVec 64}
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) (hk : k < P.g1 gF - P.g0 gF)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R (P.g1 gF - P.g0 gF) k + 2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * R.M_β +
      eta64)
    (hsOδ : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg)
    (hnewF : f64IsFinite newB = true) (hnewBd : (f64ValRat newB).abs ≤ R.M_β) :
    let abNew := newB &&& 0x7FFFFFFFFFFFFFFF#64
    let sG' := f64Add sOther abNew
    let β' := setCoord β jF (f64ValRat newB)
    (UnpackedFloat.add .binary64 (unpackFloat .d sOther) (unpackFloat .d abNew)).isNaN = false ∧
    f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
    (f64ValRat sG' - P.blockL1 gF β').abs ≤ sgDriftBound R (P.g1 gF - P.g0 gF) (k + 1) := by
  intro abNew sG' β'
  let sz := P.g1 gF - P.g0 gF
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have hszLe : sz ≤ P.p := P.blockSize_le_p gF
  have hszPos : 1 ≤ sz := by dsimp only [sz]; omega
  have habF : f64IsFinite abNew = true := f64IsFinite_abs_word hnewF
  have habV : f64ValRat abNew = (f64ValRat newB).abs := f64ValRat_abs_word newB
  have hothEq : P.elitistOtherL1 gF β' jF = P.elitistOtherL1 gF β jF := by
    unfold UnifiedProb.elitistOtherL1
    exact rangeSum_congr fun c _ _ => by
      by_cases hcj : c = jF
      · simp [hcj]
      · simp [hcj, β', setCoord]
  have hblk' : P.blockL1 gF β' = P.elitistOtherL1 gF β jF + (f64ValRat newB).abs := by
    have h1 := blockL1_eq_other_add P gF β' hj0 hj1
    rw [hothEq, show β' jF = f64ValRat newB by dsimp only [β']; unfold setCoord; simp] at h1
    exact h1
  have hblk'Le : P.blockL1 gF β' ≤ (sz : Rat) * R.M_β := by
    have hβ'Bd : ∀ c : Fin P.p, (β' c).abs ≤ R.M_β := fun c => by
      dsimp only [β']; unfold setCoord; split
      · exact hnewBd
      · exact hβBd c
    have h3 : P.blockL1 gF β' ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => hβ'Bd c
    rwa [P.rangeSum_const_eq_size gF] at h3
  have hsumNN : 0 ≤ f64ValRat sOther + f64ValRat abNew := by
    rw [habV]; have := rat_abs_nonneg (f64ValRat newB); grind
  have hsumLe : f64ValRat sOther + f64ValRat abNew ≤ (sz : Rat) * R.M_β + R.δ_sg := by
    rw [habV]; rw [rat_abs_le_iff] at hsOδ; grind
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow hsOF habF
  have hsG'F : f64IsFinite sG' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn hsumNN]
    have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := sz)) R.hMβ
      (Rat.le_trans (Rat.natCast_le_natCast.mpr hszLe) hp20) hMβb (c := 120) (by omega)
    have h2 := pow2Z_sum_le_z h1 hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hsumLe h2) (by omega)
  have hrel := fadd_exact_subnormal_relErr hsOF habF hsG'F
  rw [rat_abs_of_nn hsumNN] at hrel
  have hsG'NN : 0 ≤ f64ValRat sG' := by
    rw [rat_abs_le_iff] at hrel
    have := Rat.mul_le_mul_of_nonneg_right u64_le_half_z hsumNN; grind
  have huδ : u64 * R.δ_sg ≤ (sz : Rat) * u64 * R.M_β + eta64 := by
    unfold Tier2BlockRegime.δ_sg
    have h16 : (16 : Rat) = pow2Z 4 := (pow2Z_nat_eq 4).symm
    have h8 : (8 : Rat) = pow2Z 3 := (pow2Z_nat_eq 3).symm
    have hp2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p))
      hp20 hp20 (c := 40) (by omega)
    have h16p2u : 16 * (P.p : Rat) * (P.p : Rat) * u64 ≤ 1 := by
      have ha : 16 * (P.p : Rat) * (P.p : Rat) ≤ pow2Z 44 := by
        have h := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 16)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.natCast_nonneg (a := P.p)))
          (by rw [h16]; exact Rat.le_refl) hp2 (c := 44) (by omega)
        grind
      have hb := pow2Z_mul_le_z
        (by have := Rat.natCast_nonneg (a := P.p); have := Rat.mul_nonneg this this; grind)
        (Rat.le_of_lt u64_pos) ha u64_le_pow2Z_z (c := -9) (by omega)
      exact Rat.le_trans hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
    have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 := by
      have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 8) (Rat.natCast_nonneg (a := P.p))
        (by rw [h8]; exact Rat.le_refl) hp20 (c := 23) (by omega)
      have hb := pow2Z_mul_le_z (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := P.p)))
        (Rat.le_of_lt u64_pos) ha u64_le_pow2Z_z (c := -30) (by omega)
      exact Rat.le_trans hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
    have hsz1 : (1 : Rat) ≤ (sz : Rat) := Rat.natCast_le_natCast.mpr hszPos
    have hm1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h16p2u hsz1)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMβ)
    have hm2 := Rat.mul_le_mul_of_nonneg_right h8pu (Rat.le_of_lt eta64_pos)
    grind
  refine ⟨haddNN, hsG'F, hsG'NN, ?_⟩
  have htri := rat_abs_add_le (f64ValRat sG' - (f64ValRat sOther + f64ValRat abNew))
    (f64ValRat sOther - P.elitistOtherL1 gF β jF)
  rw [show f64ValRat sG' - (f64ValRat sOther + f64ValRat abNew) +
      (f64ValRat sOther - P.elitistOtherL1 gF β jF) =
      f64ValRat sG' - P.blockL1 gF β' by rw [hblk', habV]; grind] at htri
  have hm := Rat.mul_le_mul_of_nonneg_left hsumLe (Rat.le_of_lt u64_pos)
  unfold sgDriftBound at hsOErr ⊢
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have hszNN := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) (Rat.le_of_lt u64_pos)) R.hMβ
  have heta := eta64_pos; dsimp only [sz] at *; grind

private theorem elitist_coord_inputs_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg)
    {cn2Ws betaWs rWs : List (BitVec 64)}
    {effGw sOther rhoJ lpJ lnJ dotJ : BitVec 64} (jF : Fin P.p)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R jF.val)
    (heffF : f64IsFinite effGw = true) (heffV : f64ValRat effGw = P.elitistEffWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : 0 < P.elitistEffWeight gF →
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaWs.getD c.val 0#64)) jF).abs ≤ R.δ_sg)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho jF)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos jF)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg jF)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD jF.val 0#64
    let lj2 := cn2Ws.getD jF.val 0#64
    let a1 := f64Add lj2 rhoJ
    let aJ := f64Add a1 effGw
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let addL1 := f64Mul effGw sOther
    let lpEff := f64Add lpJ addL1
    let lnEff := f64Add lnJ addL1
    let gEx : Rat := P.corr β jF + P.colSq jF * β jF
    let othEx : Rat := P.elitistOtherL1 gF β jF
    ((UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
     f64IsFinite a1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d effGw)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
     f64IsFinite lj2b = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d effGw) (unpackFloat .d sOther)).isNaN = false ∧
     f64IsFinite addL1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d addL1)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d addL1)).isNaN = false) ∧
    (f64IsFinite aJ = true ∧ R.ρMin / 2 ≤ f64ValRat aJ ∧
      (f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF)).abs ≤ R.δ_a_elit) ∧
    (f64IsFinite cJ = true ∧ gEx.abs ≤ R.M_g ∧ (f64ValRat cJ - gEx).abs ≤ R.δ_c ∧
      (f64ValRat cJ).abs ≤ R.M_g + R.δ_c) ∧
    (f64IsFinite lpEff = true ∧ 0 ≤ f64ValRat lpEff ∧
      (f64ValRat lpEff - (P.lamPos jF + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit) ∧
    (f64IsFinite lnEff = true ∧ 0 ≤ f64ValRat lnEff ∧
      (f64ValRat lnEff - (P.lamNeg jF + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit) := by
  intro β oldB lj2 a1 aJ lj2b cJ addL1 lpEff lnEff gEx othEx
  have ⟨hMXb, hMyb, hMβb, hMlamb, hMρb, hMwb, hρMinb, _, hLmaxb, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hn20 := dim_le_pow2Z20_z P.hn.2; have hp20 := dim_le_pow2Z20_z P.hp.2
  have hgwNN : 0 ≤ P.elitistEffWeight gF := P.elitistEffWeight_nonneg gF
  have hgwLe : P.elitistEffWeight gF ≤ R.M_w := by
    unfold UnifiedProb.elitistEffWeight
    split
    · exact R.hMw
    · exact R.hgwHi gF
  have hcolLe : P.colSq jF ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.hMX]; exact R.hX i jF
  have ⟨hlj2F, hlj2NN, hlj2Err0⟩ := hcn2.2 jF
  have hlj2Err : (f64ValRat lj2 - P.colSq jF).abs ≤ R.δ_col := by
    unfold Tier2BlockRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
        (Rat.le_of_lt u64_pos))
    dsimp only [lj2]; grind
  -- 1. `a1 = lj2 + rho`, `aJ = a1 + eff_gw`
  have hρjLo := R.hrhoLo jF; have hρjHi := R.hrhoHi jF
  have hdEx : P.colSq jF + P.rho jF + P.elitistEffWeight gF ≤ R.c_max := by
    unfold Tier2BlockRegime.c_max; grind
  have ⟨ha1NN, ha1NO⟩ := fadd_nearestOrOverflow hlj2F hrhoF
  have ha1SumLe : f64ValRat lj2 + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; rw [rat_abs_le_iff] at hlj2Err; grind
  have ha1SumNN : 0 ≤ f64ValRat lj2 + f64ValRat rhoJ := by
    rw [hrhoV]; have := R.hρMinPos; grind
  have ha1F : f64IsFinite a1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt ha1NO ?_
    rw [rat_abs_of_nn ha1SumNN]
    have hsum := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans ha1SumLe hsum) (by omega)
  have ha1Rel := fadd_exact_subnormal_relErr hlj2F hrhoF ha1F
  rw [rat_abs_of_nn ha1SumNN] at ha1Rel
  have ha1Lo : (1 - u64) * R.ρMin ≤ f64ValRat a1 := by
    rw [rat_abs_le_iff] at ha1Rel
    have h1 : R.ρMin ≤ f64ValRat lj2 + f64ValRat rhoJ := by rw [hrhoV]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
    grind
  have ha1Err : (f64ValRat a1 - (P.colSq jF + P.rho jF)).abs ≤
      (1 + u64) * R.δ_col + u64 * R.c_max := by
    have htri := rat_abs_add_le (f64ValRat a1 - (f64ValRat lj2 + f64ValRat rhoJ))
      (f64ValRat lj2 - P.colSq jF)
    rw [show f64ValRat a1 - (f64ValRat lj2 + f64ValRat rhoJ) + (f64ValRat lj2 - P.colSq jF) =
        f64ValRat a1 - (P.colSq jF + P.rho jF) by rw [hrhoV]; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left ha1SumLe (Rat.le_of_lt u64_pos)
    grind
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F heffF
  have ha1NN2 : 0 ≤ f64ValRat a1 := by
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64) (Rat.le_of_lt R.hρMinPos)
    grind
  have haJSumNN : 0 ≤ f64ValRat a1 + f64ValRat effGw := by rw [heffV]; grind
  have haJSumLe : f64ValRat a1 + f64ValRat effGw ≤ R.c_max + R.δ_col +
      ((1 + u64) * R.δ_col + u64 * R.c_max) := by
    rw [heffV]; rw [rat_abs_le_iff] at ha1Err; have := R.δ_col_nonneg; grind
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn haJSumNN]
    have h1 := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by omega) (by omega) (by omega)
    have h2 : (1 + u64) * R.δ_col + u64 * R.c_max ≤ pow2Z 223 := by
      have ha := Rat.mul_le_mul_of_nonneg_right (show 1 + u64 ≤ 2 by have := u64_le_half_z; grind)
        R.δ_col_nonneg
      have hb : u64 * R.c_max ≤ R.c_max := by
        have := Rat.mul_le_mul_of_nonneg_right u64_le_half_z R.c_max_nonneg
        have := R.c_max_nonneg; grind
      have hc := pow2Z_two_mul_le_z hpow.2.2.2.2.2.2.1 (c := 191) (by omega)
      have hd := pow2Z_sum_le_z (Rat.le_trans ha hc) (Rat.le_trans hb hpow.2.2.2.1)
        (k := 222) (c := 223) (by omega) (by omega) (by omega)
      grind
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans haJSumLe (pow2Z_sum_le_z h1 h2 (k := 223) (c := 224) (by omega) (by omega)
        (by omega))) (by omega)
  have haJRel := fadd_exact_subnormal_relErr ha1F heffF haJF
  rw [rat_abs_of_nn haJSumNN] at haJRel
  have haJLo : R.ρMin / 2 ≤ f64ValRat aJ := by
    rw [rat_abs_le_iff] at haJRel
    have h1 : (1 - u64) * R.ρMin ≤ f64ValRat a1 + f64ValRat effGw := by rw [heffV]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
    have hu14 : u64 ≤ 1 / 4 := by
      unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -2 by omega)
      have hq : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat_eq 2 (by omega)
      rw [hq] at h; exact h
    have h3 : (1 / 2 : Rat) ≤ (1 - u64) * (1 - u64) := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt R.hρMinPos)
    grind
  have haJPos : 0 < f64ValRat aJ := by have := R.hρMinPos; grind
  have haJErr : (f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF)).abs ≤
      R.δ_a_elit := by
    have htri := rat_abs_add_le (f64ValRat aJ - (f64ValRat a1 + f64ValRat effGw))
      (f64ValRat a1 - (P.colSq jF + P.rho jF))
    rw [show f64ValRat aJ - (f64ValRat a1 + f64ValRat effGw) +
        (f64ValRat a1 - (P.colSq jF + P.rho jF)) =
        f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF) by rw [heffV]; grind] at htri
    have haJSumLe2 : f64ValRat a1 + f64ValRat effGw ≤
        R.c_max + ((1 + u64) * R.δ_col + u64 * R.c_max) := by
      rw [heffV]; rw [rat_abs_le_iff] at ha1Err; grind
    have hm := Rat.mul_le_mul_of_nonneg_left haJSumLe2 (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_a_elit
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.δ_col_nonneg; grind
  -- 2. `lj2b = lj2 * oldB`, `cJ = dotJ + lj2b`
  have holdF : f64IsFinite oldB = true := hβFin jF
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd jF
  have ⟨hlj2bNN, hlj2bNO⟩ := fmul_nearestOrOverflow hlj2F holdF
  have hlj2Le : f64ValRat lj2 ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_le_iff] at hlj2Err; grind
  have hlj2bF : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO ?_
    rw [rat_abs_mul, rat_abs_of_nn hlj2NN]
    have hMX2 := pow2Z_mul_le_z R.hMX R.hMX hMXb hMXb (c := 200) (by omega)
    have hnMX2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X) hn20 hMX2
      (c := 220) (by omega)
    have h1 := pow2Z_sum_le_z hnMX2 hpow.2.2.2.2.2.2.1 (k := 220) (c := 221)
      (by omega) (by omega) (by omega)
    have h2 := pow2Z_mul_le_z hlj2NN (rat_abs_nonneg _) (Rat.le_trans hlj2Le h1)
      (Rat.le_trans holdBd hMβb) (c := 321) (by omega)
    exact pow2Z_le_lt_maxFinP_z h2 (by omega)
  have hlj2bMix := fmul_mixedRnErr hlj2F holdF hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hdiagErr : (f64ValRat lj2b - P.colSq jF * β jF).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB)
      ((f64ValRat lj2 - P.colSq jF) * β jF)
    rw [show f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB + (f64ValRat lj2 - P.colSq jF) * β jF =
        f64ValRat lj2b - P.colSq jF * β jF by dsimp only [β, oldB]; grind] at htri
    rw [rat_abs_mul] at htri hlj2bMix
    rw [rat_abs_of_nn hlj2NN] at hlj2bMix
    have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd jF)
    have h2 := rat_mul_le_mul_nn hlj2NN (rat_abs_nonneg _) hlj2Le holdBd
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_diag; grind
  have hdotInfo := tier2_dot_precond_corr R (j := jF) (Nat.le_of_lt jF.isLt) hβBd hrDrift
  have hdotDrift : (f64ValRat dotJ - P.corr β jF).abs ≤ R.δ_dot + R.δ_drift := by
    have htri := rat_abs_add_le
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)))
      (dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β jF)
    rw [show f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) +
        (dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β jF) =
        f64ValRat dotJ - P.corr β jF by grind] at htri
    have h1 := hdotInfo.2.2.1; have h2 := hdotInfo.2.2.2
    have h3 : (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        R.δ_dot := Rat.le_trans hdotErr h2
    grind
  have hgExAbs : gEx.abs ≤ R.M_g := by
    have htri := rat_abs_add_le (P.corr β jF) (P.colSq jF * β jF)
    have hcorrAbs : (P.corr β jF).abs ≤ (P.n : Rat) * R.M_X * R.M_r := by
      unfold UnifiedProb.corr UnifiedProb.col dot
      have h1 := finSum_abs_le_z (fun i : Fin P.n => P.X i jF * P.res β i)
      have h2 : finSum (fun i : Fin P.n => (P.X i jF * P.res β i).abs) ≤
          finSum (fun _ : Fin P.n => R.M_X * R.M_r) :=
        finSum_le fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _)
            (R.hX i jF) (tier2_res_abs_le R hβBd i).2
      rw [finSum_const] at h2; grind
    have hcolAbs : (P.colSq jF * β jF).abs ≤ (P.n : Rat) * ratSq R.M_X * R.M_β := by
      have hcolNN : 0 ≤ P.colSq jF := normSq_nonneg (P.col jF)
      rw [rat_abs_mul, rat_abs_of_nn hcolNN]
      exact rat_mul_le_mul_nn hcolNN (rat_abs_nonneg _) hcolLe (hβBd jF)
    unfold Tier2BlockRegime.M_g; dsimp only [gEx]; grind
  have hsumCErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - P.corr β jF) (f64ValRat lj2b - P.colSq jF * β jF)
    rw [show f64ValRat dotJ - P.corr β jF + (f64ValRat lj2b - P.colSq jF * β jF) =
        f64ValRat dotJ + f64ValRat lj2b - gEx by dsimp only [gEx]; grind] at htri
    grind
  have hsumCAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ + f64ValRat lj2b - gEx) gEx
    rw [show f64ValRat dotJ + f64ValRat lj2b - gEx + gEx = f64ValRat dotJ + f64ValRat lj2b by
      grind] at htri
    grind
  have ⟨hcJNN, hcJNO⟩ := fadd_nearestOrOverflow hdotF hlj2bF
  have hcJF : f64IsFinite cJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hcJNO ?_
    have h1 := pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.1 (k := 344) (c := 345)
      (by omega) (by omega) (by omega)
    have h2 := pow2Z_sum_le_z hpow.2.2.2.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.1 (k := 314) (c := 315)
      (by omega) (by omega) (by omega)
    have h3 := pow2Z_sum_le_z h1 h2 (k := 345) (c := 346) (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (a := 346) (by grind) (by omega)
  have hcJRel := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hcJErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b))
      (f64ValRat dotJ + f64ValRat lj2b - gEx)
    rw [show f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b) +
        (f64ValRat dotJ + f64ValRat lj2b - gEx) = f64ValRat cJ - gEx by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hsumCAbs (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_c; grind
  have hcJAbs : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - gEx) gEx
    rw [show f64ValRat cJ - gEx + gEx = f64ValRat cJ by grind] at htri; grind
  -- 3. `addL1 = effGw * sOther`, `lpEff = lp + addL1`, `lnEff = ln + addL1`
  have hothNN : 0 ≤ othEx :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hothLe : othEx ≤ (P.p : Rat) * R.M_β := by
    have h1 : othEx ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => by
        split
        · exact R.hMβ
        · exact hβBd c
    rw [P.rangeSum_const_eq_size gF] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)) R.hMβ
    exact Rat.le_trans h1 h2
  have ⟨haddL1NN, haddL1NO⟩ := fmul_nearestOrOverflow heffF hsOF
  have hsOAbs : f64ValRat sOther ≤ (P.p : Rat) * R.M_β + R.δ_sg ∨ P.elitistEffWeight gF = 0 := by
    by_cases hpos : 0 < P.elitistEffWeight gF
    · left; have h1 := hsOErr hpos; rw [rat_abs_le_iff] at h1; grind
    · right; grind
  have hprodL1 : f64ValRat effGw * f64ValRat sOther ≤ R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) := by
    rw [heffV]
    rcases hsOAbs with hle | h0
    · exact rat_mul_le_mul_nn hgwNN hsONN hgwLe hle
    · rw [h0]
      have := Rat.mul_nonneg R.hMw
        (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
            have := R.δ_sg_nonneg; grind : 0 ≤ (P.p : Rat) * R.M_β + R.δ_sg)
      grind
  have hprodL1NN : 0 ≤ f64ValRat effGw * f64ValRat sOther := by
    rw [heffV]; exact Rat.mul_nonneg hgwNN hsONN
  have haddL1F : f64IsFinite addL1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddL1NO ?_
    rw [rat_abs_of_nn hprodL1NN]
    have hpMb := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) R.hMβ hp20 hMβb
      (c := 120) (by omega)
    have h1 := pow2Z_sum_le_z hpMb hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by omega) (by omega) (by omega)
    have h2 := pow2Z_mul_le_z R.hMw
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
          have := R.δ_sg_nonneg; grind) hMwb h1 (c := 221) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hprodL1 h2) (by omega)
  have haddL1Mix := fmul_mixedRnErr heffF hsOF haddL1F
  unfold MixedRnErr at haddL1Mix
  rw [rat_abs_of_nn hprodL1NN] at haddL1Mix
  have haddL1NN2 : 0 ≤ f64ValRat addL1 := by
    by_cases h0 : P.elitistEffWeight gF = 0
    · have he0 : f64ValRat effGw = 0 := heffV.trans h0
      have hnear := fmul_isNearestF64 heffF hsOF haddL1F
      rw [he0, show (0 : Rat) * f64ValRat sOther = 0 by grind] at hnear
      have hle := hnear.2 0#64 f64IsFinite_zero
      have h00 : ((0 : Rat) - 0).abs = 0 := by
        rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
      rw [f64ValRat_zero, h00] at hle
      have hnn := rat_abs_nonneg (f64ValRat addL1 - 0)
      have hz : (f64ValRat addL1 - 0).abs = 0 := by dsimp only [addL1] at hnn ⊢; grind
      rw [rat_abs_eq] at hz; split at hz <;> grind
    · -- `effGw * sOther ≥ 0` implies `f64Mul effGw sOther ≥ 0` by nearest-float monotonicity
      have hnear := fmul_isNearestF64 heffF hsOF haddL1F
      have hle := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero] at hle
      by_cases hneg : f64ValRat addL1 < 0
      · exfalso
        have h1 : (f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther).abs =
            f64ValRat effGw * f64ValRat sOther - f64ValRat addL1 := by
          rw [rat_abs_eq]; simp only [show ¬(0 ≤ f64ValRat addL1 -
            f64ValRat effGw * f64ValRat sOther) by grind, ↓reduceIte]; grind
        have h2 : (0 - f64ValRat effGw * f64ValRat sOther).abs =
            f64ValRat effGw * f64ValRat sOther := by
          by_cases hz : f64ValRat effGw * f64ValRat sOther = 0
          · rw [hz, show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
          · rw [rat_abs_eq]
            simp only [show ¬(0 ≤ 0 - f64ValRat effGw * f64ValRat sOther) by grind, ↓reduceIte]
            grind
        dsimp only [addL1] at h1; rw [h1, h2] at hle; grind
      · grind
  have haddL1Err : (f64ValRat addL1 - P.elitistEffWeight gF * othEx).abs ≤
      R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
    have htri := rat_abs_add_le (f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther)
      (P.elitistEffWeight gF * (f64ValRat sOther - othEx))
    rw [show f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther +
        P.elitistEffWeight gF * (f64ValRat sOther - othEx) =
        f64ValRat addL1 - P.elitistEffWeight gF * othEx by rw [heffV]; grind] at htri
    have h2 : (P.elitistEffWeight gF * (f64ValRat sOther - othEx)).abs ≤ R.M_w * R.δ_sg := by
      by_cases hpos : 0 < P.elitistEffWeight gF
      · rw [rat_abs_mul, rat_abs_of_nn hgwNN]
        exact rat_mul_le_mul_nn hgwNN (rat_abs_nonneg _) hgwLe (hsOErr hpos)
      · have h0 : P.elitistEffWeight gF = 0 := by grind
        rw [h0, show (0 : Rat) * (f64ValRat sOther - othEx) = 0 by grind, rat_abs_of_nn (by decide)]
        exact Rat.mul_nonneg R.hMw R.δ_sg_nonneg
    have h3 := Rat.mul_le_mul_of_nonneg_left hprodL1 (Rat.le_of_lt u64_pos)
    grind
  have hlpNN : 0 ≤ f64ValRat lpJ := hlpV ▸ P.hlamPos jF
  have hlnNN : 0 ≤ f64ValRat lnJ := hlnV ▸ P.hlamNeg jF
  have hlamAdd : ∀ (lamJ : BitVec 64) (lamEx : Rat),
      f64IsFinite lamJ = true → f64ValRat lamJ = lamEx → 0 ≤ lamEx → lamEx ≤ R.M_lam →
      let lamEff := f64Add lamJ addL1
      (UnpackedFloat.add .binary64 (unpackFloat .d lamJ) (unpackFloat .d addL1)).isNaN = false ∧
      f64IsFinite lamEff = true ∧ 0 ≤ f64ValRat lamEff ∧
      (f64ValRat lamEff - (lamEx + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit := by
    intro lamJ lamEx hlamF hlamV hlamNN hlamHi lamEff
    have ⟨hn, hno⟩ := fadd_nearestOrOverflow hlamF haddL1F
    have hsumNN : 0 ≤ f64ValRat lamJ + f64ValRat addL1 := by rw [hlamV]; grind
    have haddErr : (f64ValRat lamJ + f64ValRat addL1 -
        (lamEx + P.elitistEffWeight gF * othEx)).abs ≤
        R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
      rw [show f64ValRat lamJ + f64ValRat addL1 - (lamEx + P.elitistEffWeight gF * othEx) =
          f64ValRat addL1 - P.elitistEffWeight gF * othEx by rw [hlamV]; grind]
      exact haddL1Err
    have hexLe : lamEx + P.elitistEffWeight gF * othEx ≤
        R.M_lam + R.M_w * (P.p : Rat) * R.M_β := by
      have hm := rat_mul_le_mul_nn hgwNN hothNN hgwLe hothLe; grind
    have hsumLe : f64ValRat lamJ + f64ValRat addL1 ≤
        (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) +
        (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) := by
      rw [rat_abs_le_iff] at haddErr; grind
    have hF : f64IsFinite lamEff = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
      rw [rat_abs_of_nn hsumNN]
      have hpMb := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.p)) R.hMβ hp20 hMβb
        (c := 120) (by omega)
      have h1 : R.M_w * (P.p : Rat) * R.M_β ≤ pow2Z 220 := by
        have : R.M_w * (P.p : Rat) * R.M_β = R.M_w * ((P.p : Rat) * R.M_β) := by grind
        rw [this]; exact pow2Z_mul_le_z R.hMw
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ) hMwb hpMb (c := 220) (by omega)
      have h2 := pow2Z_sum_le_z hMlamb h1 (k := 220) (c := 221) (by omega) (by omega) (by omega)
      have h3 : R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 ≤
          R.δ_lam_elit := by
        unfold Tier2BlockRegime.δ_lam_elit
        have ha : 0 ≤ R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
          have h1a := Rat.mul_nonneg R.hMw R.δ_sg_nonneg
          have h2a : 0 ≤ (P.p : Rat) * R.M_β + R.δ_sg := by
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
            have := R.δ_sg_nonneg; grind
          have h3a := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMw) h2a
          have h4a := eta64_pos; grind
        have hb := Rat.mul_nonneg (Rat.le_of_lt u64_pos) ha
        have hc := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.hMlam
              have := Rat.mul_nonneg (Rat.mul_nonneg R.hMw (Rat.natCast_nonneg (a := P.p))) R.hMβ
              grind : 0 ≤ R.M_lam + R.M_w * (P.p : Rat) * R.M_β)
        grind
      have h4 := pow2Z_sum_le_z h2 (Rat.le_trans h3 hpow.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (k := 221) (c := 222) (by omega) (by omega) (by omega)
      exact pow2Z_le_lt_maxFinP_z (Rat.le_trans hsumLe h4) (by omega)
    have hrel := fadd_exact_subnormal_relErr hlamF haddL1F hF
    rw [rat_abs_of_nn hsumNN] at hrel
    have hNN : 0 ≤ f64ValRat lamEff := by
      rw [rat_abs_le_iff] at hrel
      have := Rat.mul_le_mul_of_nonneg_right u64_le_half_z hsumNN; grind
    have hErr : (f64ValRat lamEff - (lamEx + P.elitistEffWeight gF * othEx)).abs ≤
        R.δ_lam_elit := by
      have htri := rat_abs_add_le (f64ValRat lamEff - (f64ValRat lamJ + f64ValRat addL1))
        (f64ValRat lamJ + f64ValRat addL1 - (lamEx + P.elitistEffWeight gF * othEx))
      rw [show f64ValRat lamEff - (f64ValRat lamJ + f64ValRat addL1) +
          (f64ValRat lamJ + f64ValRat addL1 - (lamEx + P.elitistEffWeight gF * othEx)) =
          f64ValRat lamEff - (lamEx + P.elitistEffWeight gF * othEx) by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hsumLe (Rat.le_of_lt u64_pos)
      unfold Tier2BlockRegime.δ_lam_elit; grind
    exact ⟨hn, hF, hNN, hErr⟩
  have ⟨hlpEffNN, hlpEffF, hlpEffNNv, hlpEffErr⟩ :=
    hlamAdd lpJ (P.lamPos jF) hlpF hlpV (P.hlamPos jF) (R.hlam jF).1
  have ⟨hlnEffNN, hlnEffF, hlnEffNNv, hlnEffErr⟩ :=
    hlamAdd lnJ (P.lamNeg jF) hlnF hlnV (P.hlamNeg jF) (R.hlam jF).2
  exact ⟨⟨ha1NN, ha1F, haJNN, hlj2bNN, hlj2bF, hcJNN, haddL1NN, haddL1F, hlpEffNN, hlnEffNN⟩,
    ⟨haJF, haJLo, haJErr⟩, ⟨hcJF, hgExAbs, hcJErr, hcJAbs⟩,
    ⟨hlpEffF, hlpEffNNv, hlpEffErr⟩, ⟨hlnEffF, hlnEffNNv, hlnEffErr⟩⟩

/-- Master single-coordinate Elitist/BWEN IEEE-754 + optimization discharge (`<= std3`). -/
public theorem elitist_coord_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hkind : P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0)
    {cn2Ws betaWs rWs : List (BitVec 64)} {s : Fin P.effNg → Rat}
    {effGw sOther rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    {xCol : Fin P.n → BitVec 64} (jF : Fin P.p)
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hrFin : ∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R jF.val)
    (hHead : Tier2Headroom R (P.g1 gF - jF.val) 1
      (fun c => f64ValRat (betaWs.getD c.val 0#64)) s)
    (heffF : f64IsFinite effGw = true) (heffV : f64ValRat effGw = P.elitistEffWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : 0 < P.elitistEffWeight gF →
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaWs.getD c.val 0#64)) jF).abs ≤ R.δ_sg)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho jF)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos jF)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg jF)
    (hloD : decodeLoBound loJ = some (P.lo jF)) (hhiD : decodeHiBound hiJ = some (P.hi jF))
    (hxCol : ∀ i : Fin P.n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = P.X i jF)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD jF.val 0#64
    let lj2 := cn2Ws.getD jF.val 0#64
    let a1 := f64Add lj2 rhoJ
    let aJ := f64Add a1 effGw
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let addL1 := f64Mul effGw sOther
    let lpEff := f64Add lpJ addL1
    let lnEff := f64Add lnJ addL1
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let diff := f64Sub newB oldB
    let tJ := P.elitistCoordTarget gF β jF
    let β' := setCoord β jF (f64ValRat newB)
    ((UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
     f64IsFinite a1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d effGw)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
     f64IsFinite lj2b = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d effGw) (unpackFloat .d sOther)).isNaN = false ∧
     f64IsFinite addL1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d addL1)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d addL1)).isNaN = false) ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧
    (tJ.abs ≤ R.M_β ∧ loSat (P.lo jF) tJ ∧ hiSat (P.hi jF) tJ ∧
      (f64ValRat newB - tJ).abs ≤ R.ε_blk) ∧
    (∃ s' : Fin P.effNg → Rat,
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
      Tier2Headroom R (P.g1 gF - (jF.val + 1)) 1 β' s' ∧
      P.unifiedObj β' s' ≤ P.unifiedObj β s + R.E_step_blk ∧
      ratSq (f64ValRat newB - β jF) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
        (4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) ∧
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
     f64IsFinite diff = true ∧
     (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB) ∧
     ∀ i : Fin P.n,
       if f64ValRat diff = 0 then
         f64IsFinite (rWs.getD i.val 0#64) = true ∧
         (f64ValRat (rWs.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound R (jF.val + 1)
       else
         f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) = true ∧
         (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
           P.res β' i).abs ≤ tier2DriftBound R (jF.val + 1)) := by
  intro β oldB lj2 a1 aJ lj2b cJ addL1 lpEff lnEff newB diff tJ β'
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  have ⟨hOps, ⟨haJF, haJLo, haJErr⟩, ⟨hcJF, hgExAbs, hcJErr, hcJAbs⟩,
      ⟨hlpEffF, hlpEffNNv, hlpEffErr⟩, ⟨hlnEffF, hlnEffNNv, hlnEffErr⟩⟩ :=
    elitist_coord_inputs_pure R gF jF hcn2 hβFin hβBd hrDrift heffF heffV hsOF hsONN hsOErr
      hrhoF hrhoV hlpF hlpV hlnF hlnV hdotF hdotErr
  let gEx : Rat := P.corr β jF + P.colSq jF * β jF
  let othEx : Rat := P.elitistOtherL1 gF β jF
  have hgwNN : 0 ≤ P.elitistEffWeight gF := P.elitistEffWeight_nonneg gF
  have hothNN : 0 ≤ othEx :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hρMinb : pow2Z (-50) ≤ R.ρMin := R.hNoOverflow.2.2.2.2.2.2.1
  have hpow := tier2_pow2_bounds R
  have haJPos : 0 < f64ValRat aJ := by have := R.hρMinPos; grind
  have hρjLo := R.hrhoLo jF
  have holdF : f64IsFinite oldB = true := hβFin jF
  -- 4. Scalar proximal step via `vsolvScalarProxStep_opt_err`
  have hcBd420 : (f64ValRat cJ).abs ≤ pow2Z 420 :=
    Rat.le_trans hcJAbs (pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.1
      (k := 344) (c := 420) (by omega) (by omega) (by omega))
  have hdivBd800 : (1 + u64) * (f64ValRat cJ).abs / f64ValRat aJ ≤ pow2Z 800 := by
    rw [rat_div_le_iff haJPos]
    have h1 := Rat.mul_le_mul_of_nonneg_right (show 1 + u64 ≤ 2 by have := u64_le_half_z; grind)
      (rat_abs_nonneg (f64ValRat cJ))
    have h2 := pow2Z_two_mul_le_z hcBd420 (c := 421) (by omega)
    have hρ2 : pow2Z (-51) ≤ f64ValRat aJ := by
      have h := Rat.mul_le_mul_of_nonneg_right hρMinb (by grind : (0 : Rat) ≤ 1 / 2)
      have heq : pow2Z (-50) * (1 / 2) = pow2Z (-51) := by
        rw [← pow2Z_neg_one, ← pow2Z_add]; rfl
      grind
    have h3 := Rat.mul_le_mul_of_nonneg_left hρ2 (Rat.le_of_lt (pow2Z_pos 800))
    rw [← pow2Z_add] at h3
    have h4 : pow2Z 421 ≤ pow2Z (800 + -51) := pow2Z_le_of_le (by omega)
    grind
  have hdExPos : 0 < P.colSq jF + P.rho jF + P.elitistEffWeight gF := by
    have hcolNN : 0 ≤ P.colSq jF := normSq_nonneg (P.col jF)
    have := R.hρMinPos; grind
  have hlam2NN : 0 ≤ (P.lamPos jF + P.elitistEffWeight gF * othEx) +
      (P.lamNeg jF + P.elitistEffWeight gF * othEx) := by
    have := P.hlamPos jF; have := P.hlamNeg jF
    have := Rat.mul_nonneg hgwNN hothNN; grind
  have ⟨hProxGood, hnewF, hnewBox, hproxErr⟩ := vsolvScalarProxStep_opt_err
    hcJF haJF hlpEffF hlnEffF hloD hhiD (P.hbox jF) hlpEffNNv hlnEffNNv hlam2NN
    haJPos hdExPos hcJErr haJErr hlpEffErr hlnEffErr hcBd420 hdivBd800
  have htJDef : optClamp (P.lo jF) (P.hi jF)
      (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
        (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx /
        (P.colSq jF + P.rho jF + P.elitistEffWeight gF)) = tJ := by
    unfold tJ UnifiedProb.elitistCoordTarget
    dsimp only [gEx, othEx]; congr 2; grind
  rw [htJDef] at hproxErr
  have hnewErrElit : (f64ValRat newB - tJ).abs ≤ R.ε_elit := by
    have hsCAbs : (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs ≤
        R.M_g + R.δ_c :=
      Rat.le_trans (ratSoftAsym_abs_le hlpEffNNv hlnEffNNv) hcJAbs
    have hsExAbs : (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
        (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx).abs ≤ R.M_g :=
      Rat.le_trans (ratSoftAsym_abs_le
        (by have := P.hlamPos jF; have := Rat.mul_nonneg hgwNN hothNN; grind)
        (by have := P.hlamNeg jF; have := Rat.mul_nonneg hgwNN hothNN; grind)) hgExAbs
    have hρ2Pos : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
    have hnum1 : (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
        (R.δ_c + R.δ_lam_elit) ≤
        (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hsCAbs
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
      have hlw := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (by have := R.hMlam; have := R.hMw; grind : 0 ≤ R.M_lam + R.M_w)
      grind
    have hinv1 := rat_one_div_le_one_div hρ2Pos haJLo
    have h1a : ((1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
        (R.δ_c + R.δ_lam_elit)) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
          (R.ρMin / 2) := by
      have hnn : 0 ≤ (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
            (f64ValRat cJ)).abs +
          u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
          (R.δ_c + R.δ_lam_elit) := by
        have hsNN := rat_abs_nonneg (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ))
        have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
          (Rat.le_of_lt u64_pos)) hsNN
        have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hsNN
        have := R.δ_c_nonneg; have := R.δ_lam_elit_nonneg; grind
      have h1 := rat_div_le_div_of_nonneg_right hnum1 haJPos
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv1
        (Rat.le_trans hnn hnum1)
      have heq1 : ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w)) * (1 / f64ValRat aJ) =
          ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w)) / f64ValRat aJ := by grind
      have heq2 : ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w)) * (1 / (R.ρMin / 2)) =
          ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w)) / (R.ρMin / 2) := by grind
      rw [heq1, heq2] at h2; exact Rat.le_trans h1 h2
    have hprodDen : (R.ρMin / 2) * R.ρMin ≤ f64ValRat aJ *
        (P.colSq jF + P.rho jF + P.elitistEffWeight gF) :=
      rat_mul_le_mul_nn (Rat.le_of_lt hρ2Pos) (Rat.le_of_lt R.hρMinPos) haJLo
        (by have hcolNN : 0 ≤ P.colSq jF := normSq_nonneg (P.col jF); grind)
    have hinv2 := rat_one_div_le_one_div (rat_mul_pos hρ2Pos R.hρMinPos) hprodDen
    have h2a : (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
          (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx).abs * R.δ_a_elit /
          (f64ValRat aJ * (P.colSq jF + P.rho jF + P.elitistEffWeight gF)) ≤
        R.M_g * R.δ_a_elit / ((R.ρMin / 2) * R.ρMin) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hsExAbs R.δ_a_elit_nonneg
      have h1 := rat_div_le_div_of_nonneg_right hm1 (rat_mul_pos haJPos hdExPos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv2
        (Rat.mul_nonneg R.M_g_nonneg R.δ_a_elit_nonneg)
      have heq1 : R.M_g * R.δ_a_elit *
          (1 / (f64ValRat aJ * (P.colSq jF + P.rho jF + P.elitistEffWeight gF))) =
          R.M_g * R.δ_a_elit /
            (f64ValRat aJ * (P.colSq jF + P.rho jF + P.elitistEffWeight gF)) := by
        grind
      have heq2 : R.M_g * R.δ_a_elit * (1 / ((R.ρMin / 2) * R.ρMin)) =
          R.M_g * R.δ_a_elit / ((R.ρMin / 2) * R.ρMin) := by grind
      rw [heq1, heq2] at h2; exact Rat.le_trans h1 h2
    have hsplit : (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs / f64ValRat aJ +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs / f64ValRat aJ +
        (R.δ_c + R.δ_lam_elit) / f64ValRat aJ =
        ((1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
         u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
         (R.δ_c + R.δ_lam_elit)) / f64ValRat aJ := by grind
    unfold Tier2BlockRegime.ε_elit; grind
  have hElitLeBlk : R.ε_elit ≤ R.ε_blk := by
    unfold Tier2BlockRegime.ε_blk Tier2BlockRegime.ε_sgl
    have h2b : 0 ≤ R.T0_sgl + R.M_w / R.ρMin := by
      have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind
    have h2a : 0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
        (Rat.le_of_lt R.T0_sgl_pos)
      have := eta64_pos; have := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
      have := Rat.mul_nonneg h2b R.γ_sgl_rel_nonneg; grind
    have h2 := Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) h2a
    have h3 := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
    have h4a : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) := by
      have := R.δ_z_nonneg
      have := Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
        (by have := R.M_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
      grind
    have h4 := rat_div_nonneg h4a R.hρMinPos
    have := pow2Z_pos (-330); grind
  have hnewErrBlk : (f64ValRat newB - tJ).abs ≤ R.ε_blk := Rat.le_trans hnewErrElit hElitLeBlk
  -- 5. Exact 1D optimality, sublevel headroom, and quadratic descent!
  have htJBox : loSat (P.lo jF) tJ ∧ hiSat (P.hi jF) tJ := optClamp_sat (P.hbox jF) _
  let βt := setCoord β jF tJ
  have hquad := P.elitist_coord_quadratic_excess gF hkind β s hj0 hj1 hdExPos (hHead.1 jF)
  have hsetId : setCoord β jF (β jF) = β := by
    funext c; unfold setCoord; split
    · next h => subst h; rfl
    · rfl
  rw [hsetId] at hquad
  have hquadρ : P.unifiedObj β s - P.unifiedObj βt s ≥ (R.ρMin / 2) * ratSq (β jF - tJ) := by
    have hcolNN : 0 ≤ P.colSq jF := normSq_nonneg (P.col jF)
    have hm := Rat.mul_le_mul_of_nonneg_right
      (show R.ρMin / 2 ≤ (P.colSq jF + P.rho jF + P.elitistEffWeight gF) / 2 by grind)
      (ratSq_nonneg (β jF - tJ))
    dsimp only [βt, tJ] at hquad ⊢; grind
  have hObjtLe : P.unifiedObj βt s ≤ P.unifiedObj β s := by
    have := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β jF - tJ))
    grind
  have hnbT := normBounds_update_nonSgl P gF hkind hHead.2.1
    (β' := βt) (sg' := P.blockL1 gF βt) (fun c hc => by
      dsimp only [βt]; unfold setCoord
      have hne : c ≠ jF := fun h => by subst h; exact hc ⟨hj0, hj1⟩
      simp only [hne, ↓reduceIte]; rfl)
    (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF βt)
  have hHeadT : Tier2Headroom R (P.g1 gF - jF.val) 1 βt
      (fun g' => if g' = gF then P.blockL1 gF βt else s g') := by
    refine ⟨fun c => ?_, hnbT.1, ?_⟩
    · dsimp only [βt]; unfold setCoord; split
      · next h => subst h; exact htJBox
      · exact hHead.1 c
    · rw [hnbT.2]; have := hHead.2.2; grind
  have htJAbs : tJ.abs ≤ R.M_β := by
    have h := tier2Headroom_abs_le hHeadT jF
    dsimp only [βt] at h; unfold setCoord at h; simpa using h
  have hlip := P.elitist_coord_obj_lipschitz_excess gF hkind
    R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw R.ε_blk_nonneg
    R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) hβBd s hj0 hj1 htJAbs hnewErrBlk
  have hLipLeStep : ((P.n : Rat) * ratSq R.M_X + R.M_ρ + R.M_w) / 2 * ratSq R.ε_blk +
      ((P.n : Rat) * R.M_X * (R.M_y + (P.p : Rat) * R.M_X * R.M_β) + R.M_lam + R.M_ρ * R.M_β +
        R.M_w * (P.p : Rat) * R.M_β) * R.ε_blk ≤ R.E_step_blk := by
    unfold Tier2BlockRegime.E_step_blk Tier2BlockRegime.G_1 Tier2BlockRegime.M_r
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X)
    have hLge : (P.n : Rat) * ratSq R.M_X ≤ R.L_max := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hp1 hnn
      have h2 := R.hLmaxGe
      have := Rat.natCast_nonneg (a := P.p); grind
    have hwge : R.M_w ≤ (P.p : Rat) * R.M_w := by
      have := Rat.mul_le_mul_of_nonneg_right hp1 R.hMw; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (show ((P.n : Rat) * ratSq R.M_X + R.M_ρ + R.M_w) / 2 ≤
        (R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) / 2 by grind) (ratSq_nonneg R.ε_blk)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (show (P.n : Rat) * R.M_X * (R.M_y + (P.p : Rat) * R.M_X * R.M_β) + R.M_lam +
          R.M_ρ * R.M_β + R.M_w * (P.p : Rat) * R.M_β ≤
        (P.n : Rat) * R.M_X * (R.M_y + (P.p : Rat) * R.M_X * R.M_β) + R.M_lam +
          R.M_ρ * R.M_β + R.M_w * ((P.p : Rat) * R.M_β + 1) by have := R.hMw; grind)
      R.ε_blk_nonneg
    grind
  have hObjDiff : P.unifiedObj β' s - P.unifiedObj βt s ≤ R.E_step_blk :=
    Rat.le_trans hlip hLipLeStep
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then P.blockL1 gF β' else s g'
  have hnb' := normBounds_update_nonSgl P gF hkind hHead.2.1
    (β' := β') (sg' := P.blockL1 gF β') (fun c hc => by
      dsimp only [β']; unfold setCoord
      have hne : c ≠ jF := fun h => by subst h; exact hc ⟨hj0, hj1⟩
      simp only [hne, ↓reduceIte]; rfl)
    (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF β')
  have hObj'Eq : P.unifiedObj β' s' = P.unifiedObj β' s := hnb'.2
  have hHead' : Tier2Headroom R (P.g1 gF - (jF.val + 1)) 1 β' s' := by
    refine ⟨fun c => ?_, hnb'.1, ?_⟩
    · dsimp only [β']; unfold setCoord; split
      · next h => subst h; exact hnewBox
      · exact hHead.1 c
    · rw [hObj'Eq]
      have hcast : ((P.g1 gF - jF.val : Nat) : Rat) =
          ((P.g1 gF - (jF.val + 1) : Nat) : Rat) + 1 := by
        rw [show P.g1 gF - jF.val = (P.g1 gF - (jF.val + 1)) + 1 by omega]
        simp [Rat.natCast_add]
      have hH := hHead.2.2; rw [hcast] at hH; grind
  have hnewBd : (f64ValRat newB).abs ≤ R.M_β := by
    have h := tier2Headroom_abs_le hHead' jF
    dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdesc : ratSq (f64ValRat newB - β jF) ≤
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
      (4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk := by
    have h1 : (R.ρMin / 2) * ratSq (β jF - tJ) ≤
        P.unifiedObj β s - P.unifiedObj β' s' + R.E_step_blk := by
      rw [hObj'Eq]; grind
    have h4ρ : 0 < 4 / R.ρMin := rat_div_pos (by decide) R.hρMinPos
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h4ρ)
    have hcancel : (4 / R.ρMin) * ((R.ρMin / 2) * ratSq (β jF - tJ)) = 2 * ratSq (β jF - tJ) := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    rw [hcancel] at h2
    have hsq1 : ratSq (f64ValRat newB - β jF) ≤
        2 * ratSq (f64ValRat newB - tJ) + 2 * ratSq (tJ - β jF) := by
      have h := rat_sq_add_le_two_mul (f64ValRat newB - tJ) (tJ - β jF)
      rwa [show f64ValRat newB - tJ + (tJ - β jF) = f64ValRat newB - β jF by grind] at h
    have hsq2 : ratSq (f64ValRat newB - tJ) ≤ ratSq R.ε_blk :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.ε_blk_nonneg]; exact hnewErrBlk)
    have hsym : ratSq (tJ - β jF) = ratSq (β jF - tJ) := by unfold ratSq; grind
    rw [hsym] at hsq1; grind
  have hax := tier2_axpy_drift_step R jF hβBd holdF rfl hnewF hnewBd hrFin hrDrift hxCol
  refine ⟨hOps,
    hProxGood, hnewF, ⟨htJAbs, htJBox.1, htJBox.2, hnewErrBlk⟩,
    ⟨s', fun g' hg' => by simp [s', hg'], hHead', by rw [hObj'Eq]; grind, hdesc⟩, hax⟩

/-! ## 3. Closing Loop 2 into `Tier2GroupStepOk` -/

/-- Bridges the completed Elitist Loop 2 state (`j = g1`) directly into `Tier2GroupStepOk`. -/
public theorem elitist_loop2_finish_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg)
    (hkind : P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0)
    {βInit βEnd wBlk : RVec P.p} {sInit sEnd : Fin P.effNg → Rat}
    {hat : Fin P.p → RVec P.p}
    (hsInit : P.NormBounds βInit sInit)
    (hLoc : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → βEnd c = βInit c)
    (hHeadEnd : Tier2Headroom R 0 1 βEnd sEnd)
    (hsEndEq : ∀ g' : Fin P.effNg, g' ≠ gF → sEnd g' = sInit g')
    (hwProps : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
      (βEnd c - wBlk c).abs ≤ R.ε_blk)
    (hHatAgree : ∀ (j c : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (c.val < j.val → hat j c = βEnd c) ∧
      (c = j → hat j c = wBlk j) ∧
      (j.val < c.val → hat j c = βInit c))
    (hHatSub : ∀ (j : Fin P.p) (z : Rat), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (wBlk j) +
        P.elitistEffWeight gF * P.blockL1 gF (hat j) * (z.abs - (wBlk j).abs) ≥
      P.corr (hat j) j * (z - wBlk j) + (P.rho j / 2) * ratSq (z - wBlk j))
    (hObjEnd : P.unifiedObj βEnd sEnd ≤
      P.unifiedObj βInit sInit + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk)
    (hDescEnd : P.blockNormSq gF (vecSub βEnd βInit) ≤
      (4 / R.ρMin) * (P.unifiedObj βInit sInit - P.unifiedObj βEnd sEnd) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk)) :
    ∃ (s' : Fin P.effNg → Rat) (sw_g : Rat),
      P.NormBounds βEnd s' ∧
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = sInit g') ∧
      (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
        (βEnd c - wBlk c).abs ≤ R.ε_blk) ∧
      (P.gKind gF = .groupSgl →
        s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (βEnd j - wBlk j).abs)) ∧
      P.unifiedObj βEnd s' ≤
        P.unifiedObj βInit sInit + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
      P.blockNormSq gF (vecSub βEnd βInit) ≤
        (4 / R.ρMin) * (P.unifiedObj βInit sInit - P.unifiedObj βEnd s') +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
        (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
      ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        (∀ c : Fin P.p, c.val < P.g0 gF → βInit c = βFinal c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → βInit c = β0 c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          βFinal c = βEnd c ∧ w c = wBlk c) →
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        let D_cyc := normSq (vecSub βFinal β0)
        let Δ2 := normSq (vecSub βFinal w)
        let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
        P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
          -(1 / (2 * R.ρMin)) *
            (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
             4 * ratSq R.L_max *
               (P.blockNormSq gF (vecSub βEnd βInit) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
  let sw_g : Rat := P.blockL1 gF wBlk
  have hswNN : 0 ≤ sw_g := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
  have hswBd : P.blockNormSq gF wBlk ≤ ratSq sw_g := P.blockNormSq_le_blockL1_sq gF wBlk
  let sg' : Rat := sw_g + P.blockL1 gF (vecSub βEnd wBlk)
  have hsg'NN : 0 ≤ sg' := by
    have h1 : 0 ≤ P.blockL1 gF (vecSub βEnd wBlk) :=
      rangeSum_nonneg (fun _ _ _ => rat_abs_nonneg _)
    dsimp only [sg']; grind
  have hsg'Bd : P.blockNormSq gF βEnd ≤ ratSq sg' := by
    have hswAll : P.NormBounds wBlk (fun g' => if g' = gF then sw_g else P.blockL1 g' wBlk) := by
      intro g'; by_cases he : g' = gF
      · subst he; simp only [↓reduceIte]; exact ⟨hswNN, hswBd⟩
      · simp only [he, ↓reduceIte]
        exact ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, P.blockNormSq_le_blockL1_sq g' wBlk⟩
    have hadd := P.normBounds_add_l1 hswAll βEnd gF
    simp only [↓reduceIte] at hadd; exact hadd.2
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sg' else sInit g'
  have hnb' := normBounds_update_nonSgl P gF hkind hsInit hLoc hsg'NN hsg'Bd
  have hObjEq : P.unifiedObj βEnd s' = P.unifiedObj βEnd sEnd := by
    have h1 := normBounds_update_nonSgl P gF hkind hHeadEnd.2.1
      (β' := βEnd) (fun _ _ => rfl) hsg'NN hsg'Bd
    have hsEq : (fun g' => if g' = gF then sg' else sEnd g') = s' := by
      funext g'; dsimp only [s']; by_cases he : g' = gF
      · simp [he]
      · simp [he, hsEndEq g' he]
    rw [← hsEq]; exact h1.2
  have hslackNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hslack4 : 0 ≤ (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos) hslackNN
  refine ⟨s', sw_g, hnb'.1, fun g' hg' => by simp [s', hg'], ⟨hswNN, hswBd⟩, hwProps,
    fun _ => by
      dsimp only [s', sg']; simp only [↓reduceIte]; unfold UnifiedProb.blockL1 vecSub; grind,
    by rw [hObjEq]; grind, by rw [hObjEq]; grind, ?_⟩
  intro β0 βFinal w βstar sStar hPre hPost hBlk hstar _
  have hgwLe : P.elitistEffWeight gF ≤ R.M_w := by
    unfold UnifiedProb.elitistEffWeight
    split
    · exact R.hMw
    · exact R.hgwHi gF
  have hHatDist : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      normSq (vecSub βFinal (hat j)) ≤ ratSq (βFinal j - w j) + normSq (vecSub βFinal β0) := by
    intro j hj0 hj1
    unfold normSq
    have hsplit : finSum (fun c : Fin P.p => ratSq (vecSub βFinal (hat j) c)) =
        finSum (fun c : Fin P.p =>
          (if c = j then ratSq (βFinal j - w j) else 0) +
          (if c = j then 0 else ratSq (vecSub βFinal (hat j) c))) :=
      finSum_congr fun c => by
        by_cases hc : c = j
        · subst hc
          have h1 := (hHatAgree c c hj0 hj1).2.1 rfl
          have h2 := (hBlk c hj0 hj1).2
          simp only [↓reduceIte, vecSub, h1, h2]; grind
        · simp only [hc, ↓reduceIte]; grind
    rw [hsplit, finSum_add, finSum_ite_eq]
    have hrest : finSum (fun c : Fin P.p =>
          if c = j then 0 else ratSq (vecSub βFinal (hat j) c)) ≤
        finSum (fun c : Fin P.p => ratSq (vecSub βFinal β0 c)) := by
      refine finSum_le fun c => ?_
      by_cases hc : c = j
      · simp only [hc, ↓reduceIte]; exact ratSq_nonneg _
      · simp only [hc, ↓reduceIte]
        have hne : c.val ≠ j.val := fun h => hc (Fin.ext h)
        by_cases hlt : c.val < j.val
        · have h1 := (hHatAgree j c hj0 hj1).1 hlt
          have h2 : βEnd c = βFinal c := by
            by_cases hc0 : c.val < P.g0 gF
            · rw [hLoc c (by omega), hPre c hc0]
            · exact ((hBlk c (by omega) (by omega)).1).symm
          unfold vecSub; rw [h1, h2, show βFinal c - βFinal c = 0 by grind]
          have : ratSq (0 : Rat) = 0 := by unfold ratSq; grind
          rw [this]; exact ratSq_nonneg _
        · have hgt : j.val < c.val := by omega
          have h1 := (hHatAgree j c hj0 hj1).2.2 hgt
          have h2 := hPost c (by omega)
          unfold vecSub; rw [h1, h2]; exact Rat.le_refl
    grind
  have hSubW : ∀ (j : Fin P.p) (z : Rat), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (w j) +
        P.elitistEffWeight gF * P.blockL1 gF (hat j) * (z.abs - (w j).abs) ≥
      P.corr (hat j) j * (z - w j) + (P.rho j / 2) * ratSq (z - w j) := by
    intro j z hj0 hj1 hz
    rw [(hBlk j hj0 hj1).2]; exact hHatSub j z hj0 hj1 hz
  have hlow := P.elitist_block_subgrad_lower gF hkind R.hρMinPos R.hrhoLo R.hLip hgwLe
    (sw_g := sw_g) (sStar := sStar) hat hHatDist hSubW hstar
  have hlocNN : 0 ≤ (1 / (2 * R.ρMin)) * (4 * ratSq R.L_max *
      (P.blockNormSq gF (vecSub βEnd βInit) + 2 * P.blockNormSq gF (vecSub βFinal w))) := by
    have h1 := rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
      (by have := R.hρMinPos; grind : 0 < 2 * R.ρMin)
    have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg R.L_max)
    have h3 : 0 ≤ P.blockNormSq gF (vecSub βEnd βInit) +
        2 * P.blockNormSq gF (vecSub βFinal w) := by
      have := rangeSum_nonneg (g0 := P.g0 gF) (g1 := P.g1 gF)
        (f := fun j => ratSq (vecSub βEnd βInit j)) (fun _ _ _ => ratSq_nonneg _)
      have := rangeSum_nonneg (g0 := P.g0 gF) (g1 := P.g1 gF)
        (f := fun j => ratSq (vecSub βFinal w j)) (fun _ _ _ => ratSq_nonneg _)
      unfold UnifiedProb.blockNormSq; grind
    exact Rat.mul_nonneg h1 (Rat.mul_nonneg h2 h3)
  grind

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath
