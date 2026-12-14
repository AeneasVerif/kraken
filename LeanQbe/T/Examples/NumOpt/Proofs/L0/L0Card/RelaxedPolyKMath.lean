/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedCoordMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedPolyKMath`: Support-`K` (`ρ > 0`) Leaf Contraction & Closure Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) support-`K` (`ρ > 0`) leaf
convergence & closure theory composing `CR-1`'s `l0LeafECycK`, `l0LeafPrimalFpErrK`,
`bwen_leaf_primal_subopt_to_dual_gap_K`, and `bwen_leaf_dualObj_sub_le_of_res_err_K`:
1. `l0_card_polyK_cycle_contraction` (`q = bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)`).
2. `l0_card_polyK_early_stop_dual_gap` (ZERO `p` early-stop `2e-13` KKT dual-gap bound).
3. `l0CardPolyKFpFloor` (ZERO `p` when `exactCard = false`!), `l0CardPolyKIterBound`, and
   `l0_card_polyK_leaf_gap_closes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-- Support-`K` early-stop (`max_delta < 1e-13`) KKT dual-gap bound at `ρ > 0` (ZERO `p`!). -/
def l0CardStopGapK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq M_X * (l0CardStopDeltaEff + εc)
  let M_corr := (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β
  let L_pen := M_lam + M_ρ * M_β + M_corr
  (K : Rat) * (ratSq Δv / (2 * ρMin) + L_pen * εc)

/-- Support-`K` combined non-decaying leaf error floor base (`ρ > 0`; `exactCard = false` is
100% `p`-FREE!). -/
def l0CardPolyKBase {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 : Rat) (exactCard : Bool) : Rat :=
  (1 + 4 * u64) *
    (l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      (if exactCard then l0CardNudgeErr Rg else 0)) +
  4 * eta64

/-- **Tightened Support-`K` Leaf Error Floor (`l0CardPolyKFpFloor`, `ρ > 0`):**
When `exactCard = false` (`.atMost K`), depends ONLY on `(n, K)` — **ZERO ambient `p`**! -/
def l0CardPolyKFpFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 : Rat) (exactCard : Bool) : Rat :=
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  if exactCard then max (2 * base) (l0CardNudgeMinTol Rg) else base

/-- **Tightened Support-`K` Leaf Sweep Budget (`l0CardPolyKIterBound`, `ρ > 0`):**
Uses support-`K` contraction `bwenCycleRatioC K ρMin (l0LeafLipK n K M_X)` — **ZERO ambient `p`**!
  -/
def l0CardPolyKIterBound {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 tol : Rat) (exactCard : Bool) : Nat :=
  let L_K := l0LeafLipK n K Rg.M_X
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  let avail := if exactCard then tol / 2 - base else tol - base
  let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin)
  max 1 (bwenCodeIterBound K Rg.ρMin L_K 0 (l0LeafH0K n Rg.M_y) (avail / scale))

end

public section

private theorem l0LeafCcdDualFloorK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ ρMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hρPos : 0 < ρMin) : 0 ≤ l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0LeafCcdDualFloorK l0LeafECycK l0LeafCMax l0LeafLipK
  have hcMax : 0 ≤ (n : Rat) * ratSq M_X + M_ρ := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_X); grind
  have hε := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hρPos
  let ec := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  let cMax := (n : Rat) * ratSq M_X + M_ρ
  let L_K := (n : Rat) * (K : Rat) * ratSq M_X
  let g1 := (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β
  let eStep := (cMax / 2) * ratSq ec + g1 * ec
  let ePath := (K : Rat) * ((4 / ρMin) * eStep + 2 * ratSq ec)
  let eW :=
    ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq ec + (K : Rat) * g1 * ec
  change 0 ≤ (4 * (K : Rat) * cMax / ρMin) *
    (((eW + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq ec)) /
      (1 + bwenCycleRatioC K ρMin L_K)) / (1 - bwenCycleFactorQ K ρMin L_K))
  have h1c : 0 < 1 + bwenCycleRatioC K ρMin L_K := by
    have hsqL : 0 ≤ ratSq L_K := ratSq_nonneg L_K
    have hden : 0 < ratSq ρMin := by unfold ratSq; exact rat_mul_pos hρPos hρPos
    unfold bwenCycleRatioC
    have := rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind :
      0 ≤ 4 * (K : Rat)) hsqL) hden; grind
  have h1mq : 0 < 1 - bwenCycleFactorQ K ρMin L_K := by
    unfold bwenCycleFactorQ
    have hne : 1 + bwenCycleRatioC K ρMin L_K ≠ 0 := by grind
    rw [show 1 - bwenCycleRatioC K ρMin L_K / (1 + bwenCycleRatioC K ρMin L_K) =
      1 / (1 + bwenCycleRatioC K ρMin L_K) by grind]
    exact rat_div_pos (by decide) h1c
  have hG1 : 0 ≤ g1 := by
    dsimp only [g1]
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX) (l0LeafMrK_nonneg K hMy
        hMX hMβ)
    have := Rat.mul_nonneg hMρ hMβ; grind
  have heStep : 0 ≤ eStep := by
    dsimp only [eStep]
    have := Rat.mul_nonneg (rat_div_nonneg hcMax (by decide : (0 : Rat) < 2)) (ratSq_nonneg ec)
    have := Rat.mul_nonneg hG1 hε; grind
  have hePath : 0 ≤ ePath := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
    have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) heStep
    have := ratSq_nonneg ec; grind)
  have heW : 0 ≤ eW := by
    dsimp only [eW]
    have hkn : 0 ≤ (n : Rat) * (K : Rat) * ratSq M_X + M_ρ := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
        (Rat.natCast_nonneg (a := K))) (ratSq_nonneg M_X); grind
    have := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hkn)
      (by decide : (0 : Rat) < 2)) (ratSq_nonneg ec)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hG1) hε; grind
  have hEC : 0 ≤ (eW + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq ec)) /
      (1 + bwenCycleRatioC K ρMin L_K) := by
    refine rat_div_nonneg ?_ h1c
    have h4k : 0 ≤ 4 * (K : Rat) * ratSq ec :=
      Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 *
        (K : Rat)) (ratSq_nonneg ec)
    have := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (ratSq_nonneg L_K)) hρPos) (by grind : 0 ≤ ePath + 4 * (K : Rat) * ratSq ec)
    grind
  exact Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg
    (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 * (K : Rat)) hcMax) hρPos)
    (rat_div_nonneg hEC h1mq)

private theorem l0CardStopGapK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ ρMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hρPos : 0 < ρMin) : 0 ≤ l0CardStopGapK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0CardStopGapK
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq M_X * (l0CardStopDeltaEff + εc)
  let L_pen := M_lam + M_ρ * M_β + (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β
  change 0 ≤ (K : Rat) * (ratSq Δv / (2 * ρMin) + L_pen * εc)
  have hε : 0 ≤ εc :=
    l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hρPos
  have h1 : 0 ≤ ratSq Δv / (2 * ρMin) := rat_div_nonneg (ratSq_nonneg Δv) (by grind : 0 < 2 * ρMin)
  have hL : 0 ≤ L_pen := by
    dsimp only [L_pen]
    have := Rat.mul_nonneg hMρ hMβ
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX)
      (l0LeafMrK_nonneg K hMy hMX hMβ); grind
  have h2 := Rat.mul_nonneg hL hε
  exact Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by grind)

private theorem polyK_approxCycle_final_at_step {p : Nat} {steps pre suf : List (ApproxStep p)}
    {st : ApproxStep p} (β0 : RVec p)
    (hnodup : (steps.map ApproxStep.coord).Nodup)
    (hsp : steps = pre ++ st :: suf) (hacc : st.accepted = true) :
    approxCycle steps β0 st.coord = st.value := by
  have hnotS : st.coord ∉ suf.map ApproxStep.coord := by
    rw [hsp, List.map_append, List.map_cons] at hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  rw [hsp, approxCycle_append]
  have hstep : approxCycle (st :: suf) (approxCycle pre β0) =
      approxCycle suf (setCoord (approxCycle pre β0) st.coord st.value) := by
    dsimp only [approxCycle]; unfold applyApproxStep; rw [hacc]; simp only [↓reduceIte]
  rw [hstep, approxCycle_apply_of_not_mem hnotS]
  unfold setCoord; simp only [↓reduceIte]

private theorem polyK_corr_setCoord {n p : Nat} (B : BwenProblem n p) (β : RVec p)
    (j : Fin p) (v : Rat) :
    B.corr (setCoord β j v) j = B.corr β j + B.colSq j * (β j - v) := by
  unfold BwenProblem.corr BwenProblem.colSq normSq dot BwenProblem.col BwenProblem.res vecSub
    BwenProblem.matVec
  have hstep : ∀ i : Fin n, B.y i - finSum (fun k => B.X i k * setCoord β j v k) =
      (B.y i - finSum (fun k => B.X i k * β k)) + B.X i j * (β j - v) := fun i => by
    have hsub : finSum (fun k => B.X i k * setCoord β j v k) - finSum (fun k => B.X i k * β k) =
        B.X i j * (v - β j) := by
      rw [← finSum_sub, finSum_congr (g := fun k => if k = j then B.X i j * (v - β j) else 0)
        fun k => by unfold setCoord; by_cases h : k = j; subst h; simp; grind; simp [h]; grind,
        finSum_ite_eq]
    grind
  rw [finSum_congr
    (g := fun i => B.X i j * (B.y i - finSum fun k => B.X i k * β k) +
      B.X i j * (B.X i j * (β j - v))) (fun i => by rw [hstep i]; grind), finSum_add]
  have h2 : finSum (fun i : Fin n => B.X i j * (B.X i j * (β j - v))) =
      finSum (fun i : Fin n => ratSq (B.X i j)) * (β j - v) := by
    rw [finSum_congr (g := fun i => (β j - v) * ratSq (B.X i j))
      fun i => by unfold ratSq; grind, finSum_mul_left]; grind
  rw [h2]

private theorem polyK_stop_coord_gap {n p : Nat} (B : BwenProblem n p)
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (j : Fin p)
    {β β_j : RVec p} {εc Δv M_corr : Rat}
    (hβ : B.BoxFeas β) (hεc : 0 ≤ εc)
    (hclose : (β j - B.coordTarget β_j j).abs ≤ εc)
    (hcorr : (B.corr β j - (B.corr β_j j + B.colSq j * (β_j j - B.coordTarget β_j j))).abs ≤ Δv)
    (hcorrBd : (B.corr β j).abs ≤ M_corr) :
    B.penCoord j (β j) + B.conjCoord j (B.corr β j) - β j * B.corr β j ≤
      ratSq Δv / (2 * R.ρMin) + (R.M_lam + R.M_ρ * R.M_β + M_corr) * εc := by
  let t := B.coordTarget β_j j
  let w' := B.corr β_j j + B.colSq j * (β_j j - t)
  have ht : B.lo j ≤ t ∧ t ≤ B.hi j := B.coordTarget_boxFeas β_j j
  obtain ⟨z, hz, hcj⟩ := B.conjCoord_attained j (B.corr β j)
  have hpenZ := B.penCoord_ge_of_coordTarget β_j j hz
  have hρd := Rat.mul_le_mul_of_nonneg_right
    (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg (z - t))
  have hmax : B.corr β j * z - B.penCoord j z ≤
      B.corr β j * t - B.penCoord j t + ratSq Δv / (2 * R.ρMin) := by
    let δ := B.corr β j - w'
    let d := z - t
    have hyoung : δ * d - (R.ρMin / 2) * ratSq d ≤ ratSq δ / (2 * R.ρMin) := by
      have hsq := rat_div_nonneg (ratSq_nonneg (δ - R.ρMin * d)) (by grind : 0 < 2 * R.ρMin)
      have hne : R.ρMin ≠ 0 := by grind
      have halg : ratSq (δ - R.ρMin * d) / (2 * R.ρMin) =
          ratSq δ / (2 * R.ρMin) - δ * d + (R.ρMin / 2) * ratSq d := by unfold ratSq; grind
      grind
    have hΔNN : 0 ≤ Δv := Rat.le_trans (rat_abs_nonneg _) hcorr
    have hsqLe : ratSq δ ≤ ratSq Δv := rat_sq_le_sq_of_abs_le (a := δ) (b := Δv)
      (by rw [rat_abs_eq Δv]; simp only [hΔNN, ↓reduceIte]; exact hcorr)
    have hdivLe := rat_div_le_div_of_nonneg_right hsqLe (by grind : 0 < 2 * R.ρMin)
    have hpenZ' : B.penCoord j z - B.penCoord j t ≥ w' * (z - t) + (B.rho j / 2) * ratSq (z -
      t) := by
      dsimp only [w', t]; rw [← polyK_corr_setCoord B β_j j t]; exact hpenZ
    dsimp only [δ, d] at hyoung hsqLe hdivLe ⊢; grind
  have hpenDiff : B.penCoord j (β j) - B.penCoord j t ≤
      (R.M_lam + R.M_ρ * R.M_β) * εc := by
    have htAbs : t.abs ≤ R.M_β := by
      have ⟨h1, h2⟩ := R.hbox j; rw [rat_abs_le_iff] at h1 h2 ⊢; grind
    have hβAbs := R.boxFeas_abs_le hβ j
    have hpen1 := card_penCoord_diff_le B R j hβAbs htAbs
    have hpos : ratPosPart (β j) - ratPosPart t ≤ εc := by
      have h1 : ratPosPart (β j) - ratPosPart t ≤ (β j - t).abs := by
        unfold ratPosPart; rw [rat_abs_eq (β j - t)]; split <;> split <;> split <;> grind
      grind
    have hneg : ratNegPart (β j) - ratNegPart t ≤ εc := by
      have h1 : ratNegPart (β j) - ratNegPart t ≤ (β j - t).abs := by
        unfold ratNegPart; rw [rat_abs_eq (β j - t)]; split <;> split <;> split <;> grind
      grind
    have hl1 : B.lamPos j * (ratPosPart (β j) - ratPosPart t) +
        B.lamNeg j * (ratNegPart (β j) - ratNegPart t) ≤ R.M_lam * εc := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (R.hlam j).1 hεc
      have h2 := Rat.mul_le_mul_of_nonneg_right (R.hlam j).2 hεc
      by_cases hu0 : 0 ≤ β j
      · have hnu : ratNegPart (β j) = 0 := by
          unfold ratNegPart; by_cases h : β j ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
        have hnv : 0 ≤ ratNegPart t := by
          unfold ratNegPart; by_cases h : t ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
        have := Rat.mul_le_mul_of_nonneg_left hpos (R.hlamNN j).1
        have := Rat.mul_nonneg (R.hlamNN j).2 hnv; rw [hnu]; grind
      · have hpu : ratPosPart (β j) = 0 := by unfold ratPosPart; simp only [hu0, ↓reduceIte]
        have hpv : 0 ≤ ratPosPart t := by
          unfold ratPosPart; by_cases h : 0 ≤ t <;> simp only [h, ↓reduceIte] <;> grind
        have := Rat.mul_le_mul_of_nonneg_left hneg (R.hlamNN j).2
        have := Rat.mul_nonneg (R.hlamNN j).1 hpv; rw [hpu]; grind
    have hq : (B.rho j / 2) * (ratSq (β j) - ratSq t) ≤ R.M_ρ * R.M_β * εc := by
      have hsq : ratSq (β j) - ratSq t = (β j + t) * (β j - t) := by unfold ratSq; grind
      have hsum : (β j + t).abs ≤ 2 * R.M_β := by
        have := rat_abs_add_le (β j) t; grind
      have hprod : (β j + t) * (β j - t) ≤ 2 * R.M_β * εc := by
        have ha := rat_le_abs ((β j + t) * (β j - t)); rw [rat_abs_mul] at ha
        have hb := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hsum hclose; grind
      have h1 := Rat.mul_le_mul_of_nonneg_left (show ratSq (β j) - ratSq t ≤ 2 * R.M_β * εc by
        rw [hsq]; exact hprod) (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
      have h2 := Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right (R.hrhoHi j) (by decide : (0 : Rat) < 2))
        (by have := Rat.mul_nonneg R.hMβ hεc; grind : 0 ≤ 2 * R.M_β * εc)
      grind
    unfold BwenProblem.penCoord; grind
  have hcorrDiff : B.corr β j * (t - β j) ≤ M_corr * εc := by
    have ha := rat_le_abs (B.corr β j * (t - β j)); rw [rat_abs_mul] at ha
    have hsym : (t - β j).abs = (β j - t).abs := by
      rw [show t - β j = -(β j - t) by grind, rat_abs_neg]
    rw [hsym] at ha
    have hb := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorrBd hclose; grind
  rw [hcj]; grind

private theorem l0LeafECycK_eq_epsK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) :
    let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
    let cMax := l0LeafCMax n M_X M_ρ
    let L_K := l0LeafLipK n K M_X
    let MrK := l0LeafMrK K M_y M_X M_β
    let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
    let eStep := (cMax / 2) * ratSq εc + G1 * εc
    let ePath := (K : Rat) * ((4 / ρMin) * eStep + 2 * ratSq εc)
    let c := bwenCycleRatioC K ρMin L_K
    (((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
      (K : Rat) * G1 * εc + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq εc)) /
      (1 + c) = l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0LeafECycK l0CardEpsCoordK; rfl

private theorem polyK_rat_add_mul_div (c x y d : Rat) (_hd : d ≠ 0) :
    (c * x + y) / d = (c / d) * x + y / d := by grind

private theorem polyK_tele_actualStepSq_le {n p K : Nat} (B_a : BwenProblem n p)
    (a : Fin p → NodeState) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)} {cCoef stepErr : Rat}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true) (hstepNN : 0 ≤ stepErr)
    (hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
      steps = pre ++ st :: suf →
      let βcur := approxCycle pre β0
      let βnxt := setCoord βcur st.coord st.value
      ratSq (st.value - βcur st.coord) ≤
        cCoef * (B_a.obj βcur - B_a.obj βnxt) +
          (if a st.coord == .fixed1 then stepErr else 0)) :
    actualStepSq steps β0 ≤
      cCoef * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) + (K : Rat) * stepErr := by
  have htele : ∀ (xs pre0 : List (ApproxStep p)), steps = pre0 ++ xs →
      actualStepSq xs (approxCycle pre0 β0) ≤
        cCoef * (B_a.obj (approxCycle pre0 β0) -
          B_a.obj (approxCycle xs (approxCycle pre0 β0))) +
        ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) * stepErr := by
    intro xs; induction xs with
    | nil => intro _ _; simp [actualStepSq, approxCycle]; grind
    | cons st tl ih =>
      intro pre0 hsp
      have hstAcc := hacc st (by rw [hsp]; simp)
      have h1 := hstepBound pre0 st tl hsp; dsimp only at h1
      have hih := ih (pre0 ++ [st]) (by rw [hsp]; simp)
      have hcyc : approxCycle (pre0 ++ [st]) β0 =
        setCoord (approxCycle pre0 β0) st.coord st.value := by
        rw [approxCycle_append]; dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]
        simp only [↓reduceIte]
      rw [hcyc] at hih
      have hactCons : actualStepSq (st :: tl) (approxCycle pre0 β0) =
          ratSq (st.value - approxCycle pre0 β0 st.coord) +
            actualStepSq tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
        dsimp only [actualStepSq]; unfold applyApproxStep; rw [hstAcc]
        simp only [↓reduceIte, setCoord]
      have hcycCons : approxCycle (st :: tl) (approxCycle pre0 β0) =
          approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
        dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]; simp only [↓reduceIte]
      rw [hactCons, hcycCons, List.filter_cons]
      have hstepAdd : ∀ x y z u v w : Rat, x ≤ y + z → u ≤ v + w →
          x + u ≤ (y + v) + (z + w) := fun _ _ _ _ _ _ h1 h2 => by grind
      have hcomb := hstepAdd _ _ _ _ _ _ h1 hih
      have hteleR : cCoef * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
          cCoef * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
            B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value))) =
          cCoef * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value))) := by
        have hmulAdd : ∀ k a b c : Rat, k * (a - b) + k * (b - c) = k * (a - c) :=
          fun _ _ _ _ => by grind
        exact hmulAdd _ _ _ _
      rw [hteleR] at hcomb
      cases hfi : a st.coord == .fixed1
      · simp only [hfi, Bool.false_eq_true, ↓reduceIte, Rat.zero_add] at hcomb ⊢; exact hcomb
      · simp only [hfi, ↓reduceIte, List.length_cons, Rat.natCast_add] at hcomb ⊢
        have hadd1 : ∀ (m : Nat) (s : Rat), s + (m : Rat) * s = ((m : Rat) + 1) * s :=
          fun _ _ => by grind
        rw [hadd1] at hcomb; exact hcomb
  have hfull := htele steps [] (by simp); simp only [approxCycle] at hfull
  have hfiltLe : (steps.filter (fun s => a s.coord == .fixed1)).length ≤ K := by
    have hmap : ∀ (l : List (ApproxStep p)),
        (l.filter (fun s => a s.coord == .fixed1)).length =
        ((l.map ApproxStep.coord).filter (fun j => a j == .fixed1)).length := by
      intro l; induction l with
      | nil => rfl
      | cons s tl ih =>
        simp only [List.filter_cons, List.map_cons]
        cases a s.coord == .fixed1 <;> simp [ih]
    rw [hmap steps, hcoords]
    have hfc : ((List.finRange p).filter (fun j => a j == .fixed1)).length =
      nodeFixed1Count a := by
      unfold nodeFixed1Count finCount
      have hgen : ∀ (l : List (Fin p)) (acc : Nat),
          l.foldl (fun c j => if (a j == .fixed1) = true then c + 1 else c) acc =
            acc + (l.filter (fun j => a j == .fixed1)).length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.filter_cons]
          cases a x == .fixed1 with
          | true => simp only [↓reduceIte, List.length_cons]; rw [ih]; omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      simpa using (hgen (List.finRange p) 0).symm
    rw [hfc]; exact hcard
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hfiltLe) hstepNN
  grind

/-- **Support-`K` (`ρ > 0`) Cycle Contraction (`<= std3`):** Composes `CR-1`'s `l0LeafECycK` and
`bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)` (ZERO ambient `p`!). -/
theorem l0_card_polyK_cycle_contraction {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) :
    let B_a := leafBwenProb P a
    let q := bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X)
    B_a.BoxFeas (approxCycle steps β0) ∧
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        q * (B_a.obj β0 - B_a.obj γ) +
          l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
  intro B_a q
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hρPos
  have hfinBox := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  refine ⟨hfinBox, fun γ hγ => ?_⟩
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hcov : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j := fun j => by
    have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
    obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
    obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
    exact ⟨pre, st, suf, hsp, hstEq⟩
  let before : Fin p → RVec p := fun j => approxCycle (Classical.choose (hcov j)) β0
  let w : RVec p := fun j => B_a.coordTarget (before j) j
  have hwBox : B_a.BoxFeas w := fun j => B_a.coordTarget_boxFeas (before j) j
  have hBeforeSpec : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j => by
    let pre := Classical.choose (hcov j)
    obtain ⟨st, suf, hsp, hcj⟩ := Classical.choose_spec (hcov j)
    exact ⟨pre, st, suf, hsp, hcj, rfl⟩
  have hfinSubW : ∀ j : Fin p, a j = .fixed1 → (approxCycle steps β0 j - w j).abs ≤ εc :=
    fun j _ => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hval := polyK_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
    rw [hcj] at hval
    have herr := hstepErr pre st suf hsp; rw [hcj, ← hbj, ← hval] at herr; exact herr
  have hEw := leaf_obj_sub_of_supported Rg a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  have hΔ2 : normSq (vecSub (approxCycle steps β0) w) ≤ (K : Rat) * ratSq εc := by
    unfold normSq vecSub
    have hs := finSum_le (f := fun j => ratSq (approxCycle steps β0 j - w j))
      (g := fun j => if a j == .fixed1 then ratSq εc else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h1 :=
            leafBoxFeas_supportedOn P a hleaf hfinBox j (by unfold leafSupportMask; rw [ha]; rfl)
          have h2 :=
            leafBoxFeas_supportedOn P a hleaf hwBox j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h1, h2]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
            reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact rat_sq_le_sq_of_abs_le (a := approxCycle steps β0 j - w j) (b := εc)
            (by rw [rat_abs_eq εc]; simp only [hεcNN, ↓reduceIte]; exact hfinSubW j ha)
    rw [finSum_ite_bool_const] at hs
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (ratSq_nonneg εc)
    grind
  let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
  let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let G1 := (n : Rat) * Rg.M_X * MrK + Rg.M_lam + Rg.M_ρ * Rg.M_β
  let eStep := (cMax / 2) * ratSq εc + G1 * εc
  let ePath := (K : Rat) * ((4 / Rg.ρMin) * eStep + 2 * ratSq εc)
  have hPath : actualStepSq steps β0 ≤ (4 / Rg.ρMin) * (B_a.obj β0 -
    B_a.obj (approxCycle steps β0)) +
      ePath := by
    have hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
        steps = pre ++ st :: suf →
        let βcur := approxCycle pre β0
        let βnxt := setCoord βcur st.coord st.value
        ratSq (st.value - βcur st.coord) ≤
          (4 / Rg.ρMin) * (B_a.obj βcur - B_a.obj βnxt) +
            (if a st.coord == .fixed1 then (4 / Rg.ρMin) * eStep + 2 * ratSq εc else 0) := by
      intro pre st suf hsp βcur βnxt
      have hcurBox : B_a.BoxFeas βcur := leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
      cases ha : a st.coord with
      | undec => exact absurd ha (hleaf st.coord)
      | fixed0 =>
        have h0c := leafBoxFeas_supportedOn P a hleaf hcurBox st.coord
          (by unfold leafSupportMask; rw [ha]; rfl)
        have hboxS := hstepBox st (by rw [hsp]; simp)
        dsimp only [B_a, leafBwenProb] at hboxS; simp only [ha, ↓reduceIte] at hboxS
        have hv0 : st.value = 0 := by grind
        have hbnxtEq : βnxt = βcur := funext fun k => by
          dsimp only [βnxt]; unfold setCoord; by_cases hkc : k = st.coord
          · subst hkc; simp [hv0, h0c]
          · simp [hkc]
        rw [hv0, h0c, hbnxtEq]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
          reduceCtorEq, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        let tVal := B_a.coordTarget βcur st.coord
        let βt := setCoord βcur st.coord tVal
        have htBox : B_a.BoxFeas βt :=
          B_a.setCoord_boxFeas hcurBox st.coord (B_a.coordTarget_boxFeas βcur st.coord)
        have hnBox : B_a.BoxFeas βnxt :=
          B_a.setCoord_boxFeas hcurBox st.coord (hstepBox st (by rw [hsp]; simp))
        have herr := hstepErr pre st suf hsp
        have hgain := B_a.coordGain_ge_half_quad hcurBox st.coord
        have hcurvGe : Rg.ρMin ≤ B_a.curv st.coord := by
          have hlo := Rg.hrhoLo st.coord; have hnn := normSq_nonneg (B_a.col st.coord)
          unfold BwenProblem.curv BwenProblem.colSq
          have hrEq : B_a.rho st.coord = P.toBwenProblem.rho st.coord := rfl; rw [hrEq]; grind
        have hq1 : (Rg.ρMin / 2) * ratSq (tVal - βcur st.coord) ≤ B_a.obj βcur - B_a.obj βt := by
          have h1 := Rat.mul_le_mul_of_nonneg_right
            (rat_div_le_div_of_nonneg_right hcurvGe (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (tVal - βcur st.coord))
          unfold BwenProblem.coordGain at hgain; dsimp only [βt, tVal]; grind
        have hdiffObj : B_a.obj βnxt - B_a.obj βt ≤ eStep := by
          have hexp := B_a.obj_sub_expansion βnxt βt
          have hmv : normSq (vecSub (B_a.matVec βnxt) (B_a.matVec βt)) =
              B_a.colSq st.coord * ratSq (st.value - tVal) := by
            have h1 : ∀ i : Fin n, B_a.matVec βnxt i - B_a.matVec βt i =
                B_a.X i st.coord * (st.value - tVal) := fun i => by
              unfold BwenProblem.matVec; rw [← finSum_sub]
              rw [finSum_congr (g := fun k => if k = st.coord then B_a.X i st.coord * (st.value -
                tVal) else 0)
                fun k => by
                  dsimp only [βnxt, βt]; unfold setCoord
                  by_cases h : k = st.coord
                  · subst h; simp only [↓reduceIte]; grind
                  · simp only [h, ↓reduceIte]; grind,
                finSum_ite_eq]
            unfold normSq vecSub BwenProblem.colSq BwenProblem.col
            have hcolEq : finSum (fun i : Fin n => ratSq (B_a.matVec βnxt i - B_a.matVec βt i)) =
                finSum (fun i : Fin n => ratSq (st.value - tVal) * ratSq (B_a.X i st.coord)) :=
              finSum_congr fun i => by
                rw [h1 i]
                have h2 : ratSq (B_a.X i st.coord * (st.value - tVal)) =
                    ratSq (st.value - tVal) * ratSq (B_a.X i st.coord) := by unfold ratSq; grind
                exact h2
            rw [hcolEq, finSum_mul_left, Rat.mul_comm]; rfl
          have hcolLe : B_a.colSq st.coord ≤ (n : Rat) * ratSq Rg.M_X := by
            unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
            exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := B_a.X i st.coord) (b := Rg.M_X)
              (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i st.coord)
          have htSupp : supportCount βt ≤ K := by
            refine Nat.le_trans (finCount_le fun k hk => ?_) hcard
            cases hak : a k with
            | fixed1 => rfl
            | undec => exact absurd hak (hleaf k)
            | fixed0 =>
              have h0 :=
                leafBoxFeas_supportedOn P a hleaf htBox k (by unfold leafSupportMask; rw [hak]; rfl)
              simp [h0] at hk
          have hcorr : (B_a.corr βt st.coord).abs ≤ (n : Rat) * Rg.M_X * MrK := by
            unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le_l1 _) ?_
            unfold l1Norm
            have hc : (n : Rat) * Rg.M_X * MrK = (n : Rat) * (Rg.M_X * MrK) := by grind
            rw [hc, ← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i st.coord)
                (leaf_res_abs_le_MrK (leafRegimeOf P Rg a) htBox htSupp i)
          have hpenSum : finSum (fun k => B_a.penCoord k (βnxt k) - B_a.penCoord k (βt k)) =
              B_a.penCoord st.coord st.value - B_a.penCoord st.coord tVal := by
            rw [finSum_congr (g := fun k => if k = st.coord then B_a.penCoord st.coord st.value -
              B_a.penCoord st.coord tVal else 0) fun k => by
                dsimp only [βnxt, βt]; unfold setCoord
                by_cases h : k = st.coord
                · subst h; simp only [↓reduceIte]
                · simp only [h, ↓reduceIte, Rat.sub_self],
              finSum_ite_eq]
          have hcorrSum : finSum (fun k => B_a.corr βt k * (βnxt k - βt k)) =
              B_a.corr βt st.coord * (st.value - tVal) := by
            rw [finSum_congr (g := fun k => if k = st.coord then B_a.corr βt st.coord * (st.value
              - tVal) else 0)
              fun k => by
                dsimp only [βnxt, βt]; unfold setCoord
                by_cases h : k = st.coord
                · subst h; simp only [↓reduceIte]
                · simp only [h, ↓reduceIte, Rat.sub_self, Rat.mul_zero],
              finSum_ite_eq]
          have hpenD := card_penCoord_diff_le B_a (leafRegimeOf P Rg a) st.coord
            ((leafRegimeOf P Rg a).boxFeas_abs_le hnBox st.coord)
            ((leafRegimeOf P Rg a).boxFeas_abs_le htBox st.coord)
          dsimp only [leafRegimeOf, βnxt, βt] at hpenD; simp only [setCoord, ↓reduceIte] at hpenD
          have hsqE := rat_sq_le_sq_of_abs_le (a := st.value - tVal) (b := εc)
            (by rw [rat_abs_eq εc]; simp only [hεcNN, ↓reduceIte]; exact herr)
          have h1' := rat_mul_le_mul (normSq_nonneg _) (ratSq_nonneg _) hcolLe hsqE
          have h1h := Rat.mul_le_mul_of_nonneg_left h1' (by grind : (0 : Rat) ≤ 1 / 2)
          have h2' :=
            Rat.mul_le_mul_of_nonneg_left hsqE (rat_div_nonneg Rg.hMρ (by decide : (0 : Rat) < 2))
          have h3' := Rat.mul_le_mul_of_nonneg_left herr (by
            have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ
            grind : 0 ≤ Rg.M_lam + Rg.M_ρ * Rg.M_β)
          have h4' : -(B_a.corr βt st.coord * (st.value - tVal)) ≤ (n : Rat) * Rg.M_X * MrK *
            εc := by
            have ha' := rat_neg_le_abs (B_a.corr βt st.coord * (st.value - tVal))
            rw [rat_abs_mul] at ha'
            have hb' := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorr herr; grind
          have hpen2 : B_a.penCoord st.coord st.value - B_a.penCoord st.coord tVal ≤
              (Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc + (Rg.M_ρ / 2) * ratSq εc := by grind
          rw [hmv, hpenSum, hcorrSum] at hexp
          have hsplit : (cMax / 2) * ratSq εc =
              (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (Rg.M_ρ / 2) * ratSq εc := by
            dsimp only [cMax]; unfold l0LeafCMax; grind
          have hgsplit : G1 * εc =
              (n : Rat) * Rg.M_X * MrK * εc + (Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc := by
            dsimp only [G1]; grind
          have hsumAll : ∀ a b c a' b' c' : Rat, a ≤ a' → -b ≤ b' → c ≤ c' →
              a - b + c ≤ a' + b' + c' := fun _ _ _ _ _ _ ha hb hc => by grind
          have hcomb := hsumAll _ _ _ _ _ _ h1h h4' hpen2
          dsimp only [eStep]; rw [hexp, hsplit, hgsplit]
          have hre : (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (n : Rat) * Rg.M_X * MrK *
            εc +
              ((Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc + (Rg.M_ρ / 2) * ratSq εc) =
              (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (Rg.M_ρ / 2) * ratSq εc +
              ((n : Rat) * Rg.M_X * MrK * εc + (Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc) := by grind
          rw [← hre]; exact hcomb
        have htri := rat_sq_add_le_two_mul (st.value - tVal) (tVal - βcur st.coord)
        rw [show st.value - tVal + (tVal - βcur st.coord) = st.value -
          βcur st.coord by grind] at htri
        have hsqE := rat_sq_le_sq_of_abs_le (a := st.value - tVal) (b := εc)
          (by rw [rat_abs_eq εc]; simp only [hεcNN, ↓reduceIte]; exact herr)
        have hmul4 := Rat.mul_le_mul_of_nonneg_left (by grind :
          (Rg.ρMin / 2) * ratSq (tVal - βcur st.coord) ≤ (B_a.obj βcur - B_a.obj βnxt) + eStep)
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos)
        have hne : Rg.ρMin ≠ 0 := by grind
        rw [show (4 / Rg.ρMin) * ((Rg.ρMin / 2) * ratSq (tVal - βcur st.coord)) =
          2 * ratSq (tVal - βcur st.coord) by grind] at hmul4
        grind
    have hstepNN : 0 ≤ (4 / Rg.ρMin) * eStep + 2 * ratSq εc := by
      have hcNN : 0 ≤ cMax := by
        dsimp only [cMax]; unfold l0LeafCMax
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X); have := Rg.hMρ
        grind
      have hgNN : 0 ≤ G1 := by
        dsimp only [G1]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
          (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
        have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind
      have heNN : 0 ≤ eStep := by
        dsimp only [eStep]
        have := Rat.mul_nonneg (rat_div_nonneg hcNN (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
        have := Rat.mul_nonneg hgNN hεcNN; grind
      have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) heNN
      have := ratSq_nonneg εc; grind
    exact polyK_tele_actualStepSq_le B_a a hcard hcoords hacc hstepNN hstepBound
  let S := leafSupportMask a
  let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
  have hvg : B_a.obj w - B_a.obj γ ≤
      (1 / (2 * Rg.ρMin)) * finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j)
        else 0) := by
    have hγS := leafBoxFeas_supportedOn P a hleaf hγ
    have hwS := leafBoxFeas_supportedOn P a hleaf hwBox
    have hexp := B_a.obj_sub_expansion γ w
    have hfitNN : 0 ≤ (1 / 2) * normSq (vecSub (B_a.matVec γ) (B_a.matVec w)) :=
      Rat.mul_nonneg (by grind) (normSq_nonneg _)
    have hsum_ge : finSum (fun j => B_a.penCoord j (γ j) - B_a.penCoord j (w j) -
        B_a.corr w j * (γ j - w j)) ≥
        -(1 / (2 * Rg.ρMin)) * finSum (fun j => if S j then ratSq (B_a.corr (hat j) j -
          B_a.corr w j)
          else 0) := by
      rw [← finSum_mul_left]; refine finSum_le fun j => ?_
      cases hSj : S j with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hγS j hSj, hwS j hSj]; grind
      | true =>
        simp only [↓reduceIte]; have hpen := B_a.penCoord_ge_of_coordTarget (before j) j (hγ j)
        have hρd := Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (Rg.hrhoLo j) (by decide : (0 : Rat) <
            2)) (ratSq_nonneg (γ j - w j))
        let r := B_a.corr (hat j) j - B_a.corr w j; let d := γ j - w j
        have hyoung : -(1 / (2 * Rg.ρMin)) * ratSq r ≤ r * d + (Rg.ρMin / 2) * ratSq d := by
          have hdiv := rat_div_nonneg (ratSq_nonneg (r + Rg.ρMin * d)) (by grind : 0 < 2 * Rg.ρMin)
          have hne : Rg.ρMin ≠ 0 := by grind
          have halg : ratSq (r + Rg.ρMin * d) / (2 * Rg.ρMin) =
              (1 / (2 * Rg.ρMin)) * ratSq r + r * d + (Rg.ρMin / 2) * ratSq d := by
                unfold ratSq; grind
          grind
        have hrhoEq : B_a.rho j = P.toBwenProblem.rho j := rfl
        rw [← hrhoEq] at hρd
        have hpen' : B_a.penCoord j (γ j) - B_a.penCoord j (w j) ≥
            B_a.corr (hat j) j * (γ j - w j) + (B_a.rho j / 2) * ratSq (γ j - w j) := by
          dsimp only [w, hat]; exact hpen
        dsimp only [r, d] at hyoung; grind
    rw [finSum_sub] at hsum_ge; grind
  have hLmax : ∀ j : Fin p, S j = true → P.colSq j ≤ (n : Rat) * ratSq Rg.M_X := fun j _ => by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i j)
  have hcorr_bd : ∀ j : Fin p, S j = true →
      ratSq (B_a.corr (hat j) j - B_a.corr w j) ≤
        (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
          (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) :=
            fun j hj => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hpreBox : B_a.BoxFeas (before j) := by
      rw [hbj]; exact leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
    have hhatS : SupportedOn S (hat j) :=
      leafBoxFeas_supportedOn P a hleaf (B_a.setCoord_boxFeas hpreBox j (B_a.coordTarget_boxFeas
        (before j) j))
    have hwS := leafBoxFeas_supportedOn P a hleaf hwBox
    have htri : normSq (vecSub (hat j) w) ≤
        2 * normSq (vecSub (approxCycle steps β0) (hat j)) + 2 *
          normSq (vecSub (approxCycle steps β0) w) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq :=
        rat_sq_add_le_two_mul (hat j k - approxCycle steps β0 k) (approxCycle steps β0 k - w k)
      rw [show hat j k - approxCycle steps β0 k + (approxCycle steps β0 k - w k) = hat j k -
        w k by grind,
        show ratSq (hat j k - approxCycle steps β0 k) = ratSq (approxCycle steps β0 k - hat j k) by
          unfold ratSq; grind] at hsq
      exact hsq
    have hfh : normSq (vecSub (approxCycle steps β0) (hat j)) ≤
        ratSq (approxCycle steps β0 j - w j) + actualStepSq steps β0 := by
      have hraw := BwenProblem.normSq_final_sub_hat_le hnodup β0 hsp (w j)
      dsimp only at hraw; rw [hcj] at hraw
      rwa [show hat j = setCoord (approxCycle pre β0) j (w j) by dsimp only [hat]; rw [hbj]]
    have hsingle : ratSq (approxCycle steps β0 j - w j) ≤
      normSq (vecSub (approxCycle steps β0) w) :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg _) j
    have hLnn : 0 ≤ (n : Rat) * ratSq Rg.M_X :=
      Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg Rg.M_X)
    exact Rat.le_trans (rsc_corr_diff_sq_le P hcard hLnn hLmax hhatS hwS hj)
      (Rat.mul_le_mul_of_nonneg_left (by grind)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg _)))
  have hsum_bd : finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      (K : Rat) * ((K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0)) := by
    have h1 := finSum_le
      (f := fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0)
      (g := fun j => if S j then (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) else 0)
      fun j => by cases hSj : S j with | true => simp [hcorr_bd j hSj] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount S ≤ K))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg _))
        (by have := normSq_nonneg (vecSub (approxCycle steps β0) w)
            have := actualStepSq_nonneg steps β0; grind)))
  have hLipRel : (K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) ≤
      (K : Rat) * ratSq (l0LeafLipK n K Rg.M_X) := by
    unfold l0LeafLipK
    have hsqE : ratSq ((n : Rat) * (K : Rat) * ratSq Rg.M_X) =
        (K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) := by unfold ratSq; grind
    rw [hsqE]
    cases K with
    | zero => simp
    | succ k' =>
      have h1 : (1 : Rat) ≤ ((k' + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos k')
      have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k' + 1))
        (Rat.natCast_nonneg (a := k' + 1))) (ratSq_nonneg ((n : Rat) * ratSq Rg.M_X))
      have hm := Rat.mul_le_mul_of_nonneg_right h1 hnn; grind
  let L_K := l0LeafLipK n K Rg.M_X
  let c := bwenCycleRatioC K Rg.ρMin L_K
  have hvg2 : B_a.obj w - B_a.obj γ ≤
      ((K : Rat) * ratSq L_K / Rg.ρMin) * (actualStepSq steps β0 + 2 *
        normSq (vecSub (approxCycle steps β0) w)) := by
    have hm :=
      Rat.mul_le_mul_of_nonneg_left hsum_bd (rat_div_nonneg (by decide : (0 : Rat) ≤
        1) (by grind : 0 < 2 * Rg.ρMin))
    have hne : Rg.ρMin ≠ 0 := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right hLipRel hρPos)
      (by have := actualStepSq_nonneg steps β0; have := normSq_nonneg (vecSub (approxCycle steps
        β0) w); grind :
        0 ≤ actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w))
    rw [show (1 / (2 * Rg.ρMin)) * ((K : Rat) * ((K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0))) =
        ((K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) / Rg.ρMin) *
          (actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w)) by grind] at hm
    grind
  have hpath_mul := Rat.mul_le_mul_of_nonneg_left
    (show actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w) ≤
      (4 / Rg.ρMin) * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) + (ePath + 4 * ((K : Rat) *
        ratSq εc)) by
        have := normSq_nonneg (vecSub (approxCycle steps β0) w); grind)
    (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg L_K)) hρPos)
  have hce : ((K : Rat) * ratSq L_K / Rg.ρMin) * (4 / Rg.ρMin) = c := by
    have : Rg.ρMin ≠ 0 := by grind
    dsimp only [c]; unfold bwenCycleRatioC ratSq; grind
  have hcNN : 0 ≤ c := by
    dsimp only [c]; unfold bwenCycleRatioC
    exact rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind)
      (ratSq_nonneg L_K))
      (rat_mul_pos hρPos hρPos)
  have hne : Rg.ρMin ≠ 0 := by grind
  have hne1 : 1 + c ≠ 0 := by grind
  rw [show ((K : Rat) * ratSq L_K / Rg.ρMin) * ((4 / Rg.ρMin) * (B_a.obj β0 -
    B_a.obj (approxCycle steps β0)) +
      (ePath + 4 * ((K : Rat) * ratSq εc))) =
      c * ((B_a.obj β0 - B_a.obj γ) - (B_a.obj (approxCycle steps β0) - B_a.obj γ)) +
      ((K : Rat) * ratSq L_K / Rg.ρMin) * (ePath + 4 * ((K : Rat) * ratSq εc)) by rw [← hce]; grind]
    at hpath_mul
  let numE := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc + ((K : Rat) * ratSq L_K / Rg.ρMin) * (ePath + 4 * ((K : Rat) * ratSq εc))
  have hdiv := rat_div_le_div_of_nonneg_right
    (by dsimp only [numE]; grind : (1 + c) * (B_a.obj (approxCycle steps β0) - B_a.obj γ) ≤
      c * (B_a.obj β0 - B_a.obj γ) + numE)
    (by grind : 0 < 1 + c)
  have hEcycEq : numE / (1 + c) = l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
    have h4 : 4 * ((K : Rat) * ratSq εc) = 4 * (K : Rat) * ratSq εc := by grind
    dsimp only [numE]; rw [h4]
    exact l0LeafECycK_eq_epsK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hdivL : (1 + c) * (B_a.obj (approxCycle steps β0) - B_a.obj γ) / (1 + c) =
      B_a.obj (approxCycle steps β0) - B_a.obj γ := by grind
  have hdivR : (c * (B_a.obj β0 - B_a.obj γ) + numE) / (1 + c) =
      q * (B_a.obj β0 - B_a.obj γ) +
        l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
    have hqDef : q = c / (1 + c) := rfl
    rw [← hEcycEq, hqDef]
    exact polyK_rat_add_mul_div c (B_a.obj β0 - B_a.obj γ) numE (1 + c) hne1
  rw [hdivL, hdivR] at hdiv
  exact hdiv

/-- **Support-`K` Early-Stop (`max_delta < 1e-13`) Dual-Gap Bound at `ρ > 0` (`<= std3`):** -/
theorem l0_card_polyK_early_stop_dual_gap {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let B_a := leafBwenProb P a
    let β' := approxCycle steps β0
    B_a.obj β' - B_a.dualObj (B_a.res β') ≤
      l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
  intro B_a β'
  let R_a := leafRegimeOf P Rg a
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hρPos
  have hδNN : (0 : Rat) ≤ l0CardStopDeltaEff := by unfold l0CardStopDeltaEff; grind
  have hβ'Box : B_a.BoxFeas β' := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  have hβ'Supp : supportCount β' ≤ K := by
    refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
    cases ha : a j with
    | fixed1 => rfl
    | undec => exact absurd ha (hleaf j)
    | fixed0 =>
      have h0 :=
        leafBoxFeas_supportedOn P a hleaf hβ'Box j (by unfold leafSupportMask; rw [ha]; rfl)
      simp [h0] at hj
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hdec := B_a.dualGap_decomposition β' (B_a.res β')
  have hres0 : normSq (vecSub (B_a.res β') (B_a.res β')) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc)
  let M_corr := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let L_pen := Rg.M_lam + Rg.M_ρ * Rg.M_β + M_corr
  have hterm : ∀ j : Fin p, B_a.penCoord j (β' j) + B_a.conjCoord j (B_a.corr β' j) -
      β' j * B_a.corr β' j ≤ if a j == .fixed1 then ratSq Δv / (2 * Rg.ρMin) + L_pen * εc else 0 :=
    fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have h0 :=
          leafBoxFeas_supportedOn P a hleaf hβ'Box j (by unfold leafSupportMask; rw [ha]; rfl)
        have hlo0 : B_a.lo j = 0 := by dsimp only [B_a, leafBwenProb]; simp [ha]
        have hhi0 : B_a.hi j = 0 := by dsimp only [B_a, leafBwenProb]; simp [ha]
        have hcj0 : B_a.conjCoord j (B_a.corr β' j) = 0 := by
          obtain ⟨z, hz, hv⟩ := B_a.conjCoord_attained j (B_a.corr β' j)
          rw [hlo0, hhi0] at hz; rw [hv, show z = 0 by grind]
          unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; simp; grind
        change _ ≤ if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
        simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [h0, hcj0]; unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; simp; grind
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
        obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
        obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
        let βj := approxCycle pre β0
        let z := B_a.coordTarget βj j
        have hβjBox := leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
          hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
        have hβ'j : β' j = st.value := by
          have h1 := polyK_approxCycle_final_at_step β0 hnodup hsp (hacc st hstMem)
          rwa [hstEq] at h1
        have hclose : (β' j - z).abs ≤ εc := by
          rw [hβ'j]; have h1 := hstepErr pre st suf hsp; rwa [hstEq] at h1
        have hmoveAll : ∀ k : Fin p, (β' k - βj k).abs ≤
            if a k == .fixed1 then l0CardStopDeltaEff else 0 := fun k => by
          cases hak : a k with
          | undec => exact absurd hak (hleaf k)
          | fixed0 =>
            have h01 :=
              leafBoxFeas_supportedOn P a hleaf hβ'Box k (by unfold leafSupportMask; rw [hak]; rfl)
            have h02 :=
              leafBoxFeas_supportedOn P a hleaf hβjBox k (by unfold leafSupportMask; rw [hak]; rfl)
            dsimp only [βj] at h02 ⊢
            rw [h01, h02, show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]
            simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
          | fixed1 =>
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hmemS : k ∈ suf.map ApproxStep.coord
            · obtain ⟨s', hs'M, hs'Eq⟩ := List.mem_map.mp hmemS
              obtain ⟨s1, s2, hspS⟩ := List.append_of_mem hs'M
              have hpreK : approxCycle (pre ++ st :: s1) β0 k = βj k := by
                have hnotP : k ∉ (st :: s1).map ApproxStep.coord := by
                  have hnd := hnodup
                  rw [hsp, hspS, List.map_append, List.map_cons, List.map_append,
                    List.map_cons] at hnd
                  have hnd2 := List.nodup_append.mp hnd
                  have hnd3 : ((st.coord :: s1.map ApproxStep.coord) ++
                      (s'.coord :: s2.map ApproxStep.coord)).Nodup := by
                    simpa [List.cons_append] using hnd2.2.1
                  have hnd4 := List.nodup_append.mp hnd3
                  intro hinc; rw [List.map_cons] at hinc
                  exact hnd4.2.2 k hinc s'.coord (by simp) hs'Eq.symm
                rw [approxCycle_append]; exact approxCycle_apply_of_not_mem hnotP
              have hspAll : steps = (pre ++ st :: s1) ++ s' :: s2 := by
                rw [hsp, hspS, List.append_assoc]; rfl
              have hvalK := polyK_approxCycle_final_at_step β0 hnodup hspAll
                (hacc s' (by rw [hspAll]; simp))
              have hmv := hstepMove (pre ++ st :: s1) s' s2 hspAll
              rw [hs'Eq] at hvalK hmv; rw [hpreK] at hmv; dsimp only [β']; rw [hvalK]; exact hmv
            · by_cases hkj : k = j
              · subst hkj; rw [hβ'j]; have := hstepMove pre st suf hsp; rwa [hstEq] at this
              · have hnotS : k ∉ (st :: suf).map ApproxStep.coord := by
                  intro hm; simp only [List.map_cons, List.mem_cons] at hm
                  rcases hm with h1 | h2
                  · exact hkj (h1.trans hstEq)
                  · exact hmemS h2
                have hEq := approxCycle_apply_of_not_mem (β := βj) hnotS
                have hβ'Eq : β' k = βj k := by
                  dsimp only [β']; rw [hsp, approxCycle_append]; exact hEq
                rw [hβ'Eq, show βj k - βj k = 0 by grind, show (0 : Rat).abs = 0 by decide]
                exact hδNN
        have hcorr : (B_a.corr β' j - B_a.corr (setCoord βj j z) j).abs ≤ Δv := by
          have hdiff : B_a.corr β' j - B_a.corr (setCoord βj j z) j =
              -finSum (fun k : Fin p => dot (B_a.col j) (B_a.col k) *
                (β' k - setCoord βj j z k)) := by
            unfold BwenProblem.corr dot BwenProblem.col BwenProblem.res vecSub BwenProblem.matVec
            rw [← finSum_sub]
            have h1 : finSum (fun i : Fin n => B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k *
              β' k) -
                B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k * setCoord βj j z k)) =
                finSum (fun i : Fin n => (-1 : Rat) * finSum (fun k : Fin p =>
                  B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k))) :=
              finSum_congr fun i => by
                have hlin : B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k * β' k) -
                    B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k * setCoord βj j z k) =
                    -(B_a.X i j * ((finSum fun k => B_a.X i k * β' k) -
                      (finSum fun k => B_a.X i k * setCoord βj j z k))) := by grind
                rw [hlin, ← finSum_sub]
                have hf1 : finSum (fun k => B_a.X i k * β' k - B_a.X i k * setCoord βj j z k) =
                    finSum (fun k => B_a.X i k * (β' k - setCoord βj j z k)) :=
                  finSum_congr fun _ => by grind
                rw [hf1, ← finSum_mul_left]
                have hf2 : finSum (fun k => B_a.X i j * (B_a.X i k * (β' k - setCoord βj j z k))) =
                    finSum (fun k => B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k)) :=
                  finSum_congr fun _ => by grind
                rw [hf2]; grind
            rw [h1, finSum_mul_left, finSum_swap]
            have h2 : finSum (fun k : Fin p => finSum (fun i : Fin n => B_a.X i j * B_a.X i k *
                (β' k - setCoord βj j z k))) =
                finSum (fun k : Fin p => finSum (fun i : Fin n => B_a.X i j * B_a.X i k) *
                  (β' k - setCoord βj j z k)) :=
              finSum_congr fun k => by
                rw [show (fun i => B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k)) =
                  (fun i => (β' k - setCoord βj j z k) * (B_a.X i j *
                    B_a.X i k)) from funext fun _ => by grind,
                  finSum_mul_left]; grind
            rw [h2]; grind
          rw [hdiff, rat_abs_neg]
          refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
          have hdotBd : ∀ k : Fin p, (dot (B_a.col j) (B_a.col k)).abs ≤ (n : Rat) *
            ratSq Rg.M_X := fun k => by
            unfold dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
            rw [← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]; unfold ratSq
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j) (Rg.hX i k)
          have hsum := finSum_le
            (f := fun k => (dot (B_a.col j) (B_a.col k) * (β' k - setCoord βj j z k)).abs)
            (g := fun k => if a k == .fixed1 then (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff +
              εc) else 0)
            fun k => by
              by_cases hkj : k = j
              · subst hkj; simp only [ha, beq_self_eq_true, ↓reduceIte, setCoord, rat_abs_mul]
                exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k) (by grind)
              · cases hak : a k with
                | undec => exact absurd hak (hleaf k)
                | fixed0 =>
                  have h01 := leafBoxFeas_supportedOn P a hleaf hβ'Box k
                    (by unfold leafSupportMask; rw [hak]; rfl)
                  have h02 := leafBoxFeas_supportedOn P a hleaf hβjBox k
                    (by unfold leafSupportMask; rw [hak]; rfl)
                  dsimp only [βj] at h02 ⊢
                  rw [show setCoord (approxCycle pre β0) j z k = approxCycle pre β0 k by
                    unfold setCoord; simp only [hkj, ↓reduceIte], h01, h02, Rat.sub_self,
                    Rat.mul_zero, show (0 : Rat).abs = 0 by decide]
                  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
                | fixed1 =>
                  simp only [beq_self_eq_true, ↓reduceIte, setCoord, hkj, rat_abs_mul]
                  have hm := hmoveAll k; simp only [hak, beq_self_eq_true, ↓reduceIte] at hm
                  exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k) (by grind)
          rw [finSum_ite_bool_const] at hsum
          have hfacNN : 0 ≤ (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc) :=
            Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg Rg.M_X)) (by grind)
          have hKle1 : (finCount (fun k => a k == .fixed1) : Rat) ≤ ((K + 1 : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr (Nat.le_trans hcard (Nat.le_succ K))
          have hm := Rat.mul_le_mul_of_nonneg_right hKle1 hfacNN
          dsimp only [Δv]; grind
        have hcorr' : (B_a.corr β' j - (B_a.corr βj j + B_a.colSq j * (βj j - z))).abs ≤ Δv := by
          rw [← polyK_corr_setCoord B_a βj j z]; exact hcorr
        have hcorrBd : (B_a.corr β' j).abs ≤ M_corr := by
          unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le_l1 _) ?_
          unfold l1Norm
          have hc : M_corr = (n : Rat) * (Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) := by
            dsimp only [M_corr]; grind
          rw [hc, ← finSum_const (n := n)]
          exact finSum_le fun i => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
              (leaf_res_abs_le_MrK R_a hβ'Box hβ'Supp i)
        exact polyK_stop_coord_gap B_a R_a hρPos j hβ'Box hεcNN hclose hcorr' hcorrBd
  have hsum := finSum_le hterm; rw [finSum_ite_bool_const] at hsum
  have htermNN : 0 ≤ ratSq Δv / (2 * Rg.ρMin) + L_pen * εc := by
    have h1 := rat_div_nonneg (ratSq_nonneg Δv) (by grind : 0 < 2 * Rg.ρMin)
    have hLpenNN : 0 ≤ L_pen := by
      dsimp only [L_pen, M_corr]; have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
        (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ); grind
    have h2 := Rat.mul_nonneg hLpenNN hεcNN
    grind
  have hK := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) htermNN
  rw [hres0] at hdec; unfold BwenProblem.dualGap at hdec
  have hcorrEq : ∀ j : Fin p, B_a.xtVec (B_a.res β') j = B_a.corr β' j := fun _ => rfl
  simp only [hcorrEq] at hdec
  have hsub : finSum (fun j : Fin p => B_a.penCoord j (β' j) + B_a.conjCoord j (B_a.corr β' j) -
      B_a.corr β' j * β' j) =
      finSum (fun j : Fin p => B_a.penCoord j (β' j) + B_a.conjCoord j (B_a.corr β' j) -
        β' j * B_a.corr β' j) := finSum_congr fun j => by grind
  unfold l0CardStopGapK; dsimp only [Δv, M_corr, L_pen, εc] at hsum hK ⊢; grind

/-- **Support-`K` (`ρ > 0`) Leaf Gap Closure (`<= std3`):** Closes `f64_sub_hi(U_1, D_lo) ≤ tol` at
every complete leaf (`nodeFixed1Count a ≤ K`, `0 ≤ K ≤ p`, BOTH `.atMost K` AND `.exact K`)! -/
theorem l0_card_polyK_leaf_gap_closes {n p K K_sweeps : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) {exactCard : Bool}
    {β_ccd β' : RVec p} {θ' : RVec n} {P_hi U1 D_lo gap_hi tol : Rat}
    (hβccd : (leafBwenProb P a).BoxFeas β_ccd) (hβ' : (leafBwenProb P a).BoxFeas β')
    (hθErr : ∀ i : Fin n, (θ' i - (leafBwenProb P a).res β_ccd i).abs ≤
      l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β)
    (hCcd : (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          ratPow (bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X)) K_sweeps *
            l0LeafH0K n Rg.M_y +
          l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin /
            (1 - bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X))) ∨
      (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).dualObj ((leafBwenProb P a).res β_ccd) ≤
        l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)
    (hNudge : (leafBwenProb P a).obj β' - (leafBwenProb P a).obj β_ccd ≤
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0))
    (hPHi : P_hi ≤ P.primalL0Obj β' +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (hU1Le : U1 ≤ P_hi)
    (hDLo : P.nodeDualObj a θ' -
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
    (hGap : (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64))
    (hFloor : l0CardPolyKFpFloor Rg K M_lam0 exactCard < tol)
    (hSweeps : l0CardPolyKIterBound Rg K M_lam0 tol exactCard ≤ K_sweeps) :
    gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  have h1 := l0LeafCcdDualFloorK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hρPos
  have h2 := l0CardStopGapK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hρPos
  have h3 : 0 ≤ l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β := by
    unfold l0LeafDualThetaErrK
    exact Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind)
      (l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)) (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
  have h4 := l0LeafPrimalFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
  have h5 := l0CardDualFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
  have h6 : 0 ≤ (if exactCard then l0CardNudgeErr Rg else 0) := by
    cases exactCard
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    · simp only [↓reduceIte]; exact CompleteSpecs.l0CardNudgeErr_nonneg Rg
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have h4eBase : 4 * eta64 ≤ base := by
    dsimp only [base]; unfold l0CardPolyKBase
    have :=
      Rat.mul_nonneg (Rat.le_of_lt h1uPos) (by grind : 0 ≤
        l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      (if exactCard then l0CardNudgeErr Rg else 0)); grind
  have hbNN : 0 ≤ base := by have := eta64_pos; grind
  have hbaseLt : base < tol ∧ (exactCard = true → 2 * base < tol) := by
    unfold l0CardPolyKFpFloor at hFloor
    cases exactCard
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFloor
      exact ⟨hFloor, fun h => nomatch h⟩
    · simp only [↓reduceIte] at hFloor
      have h2b : 2 * base ≤ max (2 * base) (l0CardNudgeMinTol Rg) := by
        change _ ≤ if 2 * base ≤ l0CardNudgeMinTol Rg then l0CardNudgeMinTol Rg else 2 * base
        split <;> grind
      exact ⟨by grind, fun _ => by grind⟩
  by_cases hle : U1 ≤ D_lo
  · have hg := hGap.1 hle; grind
  have hg := hGap.2 (by grind)
  have hcurvLe : ∀ j : Fin p, a j = .fixed1 → P.curv j ≤ l0LeafCMax n Rg.M_X Rg.M_ρ := fun j _ => by
    unfold BwenProblem.curv BwenProblem.colSq normSq BwenProblem.col l0LeafCMax
    have hcs : finSum (fun i : Fin n => ratSq (P.X i j)) ≤ (n : Rat) * ratSq Rg.M_X := by
      rw [← finSum_const (n := n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
        (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i j)
    have := Rg.hrhoHi j; grind
  have hcMaxPos : 0 < l0LeafCMax n Rg.M_X Rg.M_ρ := by
    unfold l0LeafCMax
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X)
    have := Rg.hrhoLo ⟨0, Rg.hDims.2.2.1⟩; have := Rg.hrhoHi ⟨0, Rg.hDims.2.2.1⟩; grind
  have hMrHatLe : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ≤
      l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β := by
    unfold l0LeafMrHatK l0LeafDeltaR0K l0LeafDeltaRMaxK
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt u64_pos))
      (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos); grind
  have hLip := bwen_leaf_dualObj_sub_le_of_res_err_K (MrHatK := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    P a hleaf hcard Rg.hMX Rg.hMy Rg.hMβ (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    Rg.hX Rg.hy Rg.hbox hβccd hMrHatLe hθErr
  have hL0Gap := (l0_leaf_complete_of_bwen_subproblem P a hleaf β' θ' (B_a.obj β' - B_a.dualObj θ')
    hβ' Rat.le_refl).2.2
  have hCcdGap : (1 + 4 * u64) * (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) ≤
      (if exactCard then tol / 2 - base else tol - base) +
        (1 + 4 * u64) * (l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
          l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) := by
    rcases hCcd with hSub | hStop
    · have hDG := bwen_leaf_primal_subopt_to_dual_gap_K P a hleaf hcard Rg.hlamNN hρPos
        (fun j _ => Rg.hrhoLo j) hcurvLe (Rat.le_of_lt hcMaxPos) hβccd hSub
      by_cases hK0 : K = 0
      · subst hK0
        have h0 : (4 * ((0 : Nat) : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin) = 0 := by grind
        rw [h0] at hDG
        have h0a : 0 ≤ (if exactCard then tol / 2 - base else tol - base) := by
          cases exactCard <;> simp <;> grind
        have h12 : 0 ≤ (1 + 4 * u64) *
          (l0LeafCcdDualFloorK n 0 Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            l0CardStopGapK n 0 Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) :=
          Rat.mul_nonneg (Rat.le_of_lt h1uPos) (by grind)
        have := Rat.mul_le_mul_of_nonneg_left hDG (Rat.le_of_lt h1uPos)
        dsimp only [B_a] at this ⊢; grind
      · have hKpos : 1 ≤ K := by omega
        let L_K := l0LeafLipK n K Rg.M_X
        let avail := if exactCard then tol / 2 - base else tol - base
        let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin)
        have hscalePos : 0 < scale := rat_mul_pos h1uPos
          (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) (Rat.natCast_pos.mpr hKpos))
            hcMaxPos) hρPos)
        have havailPos : 0 < avail := by dsimp only [avail]; cases exactCard <;> simp <;> grind
        have hH0nn : 0 ≤ l0LeafH0K n Rg.M_y := Rat.mul_nonneg
          (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
            (Rat.natCast_nonneg (a := n))) (ratSq_nonneg Rg.M_y)
        have h0div : (0 : Rat) / (1 - bwenCycleFactorQ K Rg.ρMin L_K) = 0 := by grind
        have hhit := bwenCodeIterBound_hit (p := K) (ρMin := Rg.ρMin) (L := L_K) (E_cyc := 0)
          (H0 := l0LeafH0K n Rg.M_y) (tol := avail / scale) hρPos hH0nn
          (by rw [h0div]; exact rat_div_pos havailPos hscalePos) (Nat.le_trans (Nat.le_max_right 1
            _) hSweeps)
        rw [h0div] at hhit
        have hmul := Rat.mul_le_mul_of_nonneg_left
          (by grind : ratPow (bwenCycleFactorQ K Rg.ρMin L_K) K_sweeps * l0LeafH0K n Rg.M_y ≤
            avail / scale)
          (Rat.le_of_lt hscalePos)
        have hne : scale ≠ 0 := by grind
        rw [show scale * (avail / scale) = avail by grind] at hmul
        have hDGm := Rat.mul_le_mul_of_nonneg_left hDG (Rat.le_of_lt h1uPos)
        have hStopNN := Rat.mul_nonneg (Rat.le_of_lt h1uPos) h2
        unfold l0LeafCcdDualFloorK; dsimp only [B_a, scale, L_K] at hDGm hmul ⊢; grind
    · have h1m := Rat.mul_le_mul_of_nonneg_left hStop (Rat.le_of_lt h1uPos)
      have h0a : 0 ≤ (if exactCard then tol / 2 - base else tol - base) := by
        cases exactCard <;> simp <;> grind
      have := Rat.mul_nonneg (Rat.le_of_lt h1uPos) h1
      dsimp only [B_a] at h1m ⊢; grind
  have hDiff : U1 - D_lo ≤ (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) +
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0) +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    unfold l0LeafDualThetaErrK; dsimp only [B_a] at hLip hL0Gap hNudge ⊢; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hDiff (Rat.le_of_lt h1uPos)
  have h38 : (1 + 4 * u64) * ((3 / 8) * tol) ≤ tol / 2 := by
    have hu4 : 4 * u64 ≤ 1 / 3 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ (3 / 8) * tol); grind
  cases exactCard
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm hCcdGap hbaseLt ⊢
    dsimp only [base] at hCcdGap hbaseLt; unfold l0CardPolyKBase at hCcdGap hbaseLt
    simp only [Bool.false_eq_true, ↓reduceIte] at hCcdGap hbaseLt; grind
  · simp only [↓reduceIte] at hm hCcdGap hbaseLt ⊢
    dsimp only [base] at hCcdGap hbaseLt; unfold l0CardPolyKBase at hCcdGap hbaseLt
    simp only [↓reduceIte] at hCcdGap hbaseLt; grind

#assert_std3 l0_card_polyK_cycle_contraction
#assert_std3 l0_card_polyK_early_stop_dual_gap
#assert_std3 l0_card_polyK_leaf_gap_closes

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath
