/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedCoordMath
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenDuality
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedRscMath`: Pure-BSS (`ρ = 0`) RSC Leaf Convergence & Closure Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) theory for **Pure BSS
(`∀ j, P.rho j = 0`)** complete leaves under `RestrictedStrongConvex P K μK`:
1. `l0_card_rsc_cycle_contraction`: composes `CR-1`'s `l0_rsc_ccd_cycle_contraction` (`q_rsc =
   rscCycleFactorQ K μK (n * M_X²)`, ZERO `1 / ρMin`, ZERO `βstar` existence!).
2. `l0_card_rsc_early_stop_subopt`: composes `CR-1`'s `l0_rsc_virtual_target_gap_le` +
   `rsc_corr_diff_sq_le` for the `max_delta < 1e-13` early-stop exit at `ρ = 0`.
3. `l0_rsc_dualGap_of_forall_subopt`: exact rational Frank-Wolfe primal-to-dual-gap bound
   (`B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * D_S * F_S / η) * eps + η / 2`, ZERO `βstar`!).
4. `l0CardRscIterBound` (directly invoking `CR-1`'s logarithmic `rscLogIterBound`) and
   `l0_card_rsc_leaf_gap_closes` (composing `CR-1`'s `l0_rsc_ccd_log_iters_hit` +
   `bwen_leaf_dualObj_sub_le_of_res_err_K`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-! ## 1. Pure-BSS (`ρ = 0`) RSC Definitions (Floor, Contraction, & Logarithmic Sweep Bound) -/

/-- Support-`K` column-norm squared upper bound `L_max = n * M_X²`. -/
def l0CardRscLMax (n : Nat) (M_X : Rat) : Rat := (n : Rat) * ratSq M_X

/-- Support-`K` box-diameter squared bound `4 * K * M_β² ≥ B_a.boxDiamSq`. -/
def l0CardRscDMax (K : Nat) (M_β : Rat) : Rat := 4 * (K : Rat) * ratSq M_β

/-- Support-`K` Frobenius squared bound `n * K * M_X² ≥ F_S`. -/
def l0CardRscFMax (n K : Nat) (M_X : Rat) : Rat := (n : Rat) * (K : Rat) * ratSq M_X

/-- Per-cycle IEEE-754 rounding floor for Pure-BSS (`ρ = 0`) RSC CD (ZERO `p`, ZERO `ρMin`). -/
def l0CardRscECyc (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  let cMax := l0LeafCMax n M_X M_ρ
  let L_max := l0CardRscLMax n M_X
  let MrK := l0LeafMrK K M_y M_X M_β
  let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
  let eStep := (cMax / 2) * ratSq εc + G1 * εc
  let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
  let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc
  (eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (ePath + 4 * (K : Rat) * ratSq εc)) /
    (1 + rscCycleRatioC K μK L_max)

/-- Pure-BSS (`ρ = 0`) early-stop (`max_delta < 1e-13`) primal suboptimality bound (ZERO `p`). -/
def l0CardRscStopSubopt (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ μK
  let L_max := l0CardRscLMax n M_X
  let MrK := l0LeafMrK K M_y M_X M_β
  let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
  let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc
  eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
    ((K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) * ratSq εc)

/-- Combined non-decaying Pure-BSS primal floor (`E_cyc / (1 - q_rsc) + stopSubopt`). -/
def l0CardRscPrimalFloor (n K : Nat) (M_X M_y M_β M_lam M_ρ μK : Rat) : Rat :=
  l0CardRscECyc n K M_X M_y M_β M_lam M_ρ μK /
      (1 - rscCycleFactorQ K μK (l0CardRscLMax n M_X)) +
    l0CardRscStopSubopt n K M_X M_y M_β M_lam M_ρ μK

/-- Linear tolerance floor for Pure-BSS (`ρ = 0`) RSC leaf closure (`exactCard = false` is
100% `p`-FREE!). -/
def l0CardRscLinearFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK M_lam0 : Rat) (exactCard : Bool) : Rat :=
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  let eFp := l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
    l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
    l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
    (if exactCard then l0CardNudgeErr Rg else 0)
  (1 + 4 * u64) * (2 * pf + eFp) + 4 * eta64

/-- Quadratic tolerance floor `Q` (`8 * Q < tol²`, i.e., `√(8 * Q) < tol`, ~`10⁻¹¹` in binary64)
for Pure-BSS (`ρ = 0`) RSC leaf closure (100% `p`-FREE!). -/
def l0CardRscQuadFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK : Rat) : Rat :=
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  (1 + 4 * u64) * 16 * DF * pf

/-- Pure-BSS (`ρ = 0`) RSC tolerance condition: `0 < tol`, `8 * linearFloor < tol`,
`8 * quadFloor < tol²` (and `l0CardNudgeMinTol < tol` when `exactCard = true`). -/
def L0CardRscTolOk {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK M_lam0 tol : Rat) (exactCard : Bool) : Prop :=
  0 < tol ∧
  8 * l0CardRscLinearFloor Rg K μK M_lam0 exactCard < tol ∧
  8 * l0CardRscQuadFloor Rg K μK < ratSq tol ∧
  (exactCard = true → l0CardNudgeMinTol Rg < tol)

/-- **Logarithmic `O(c_rsc * log₂(H0 / tol))` Pure-BSS (`ρ = 0`) RSC Leaf Sweep Budget:**
Directly invokes `CR-1`'s `rscLogIterBound`! -/
def l0CardRscIterBound {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (μK tol : Rat) : Nat :=
  let L_max := l0CardRscLMax n Rg.M_X
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  let epsTarget := (tol / 8) / ((1 + 4 * u64) * (2 + 16 * DF / tol))
  max 1 (rscLogIterBound K μK L_max (l0LeafH0K n Rg.M_y) epsTarget)

end

public section

/-! ## 2. Pure-BSS (`ρ = 0`) RSC Cycle Contraction & Early-Stop Suboptimality -/

private theorem rsc_approxCycle_final_at_step {p : Nat} {steps pre suf : List (ApproxStep p)}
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

/-- **Pure-BSS (`ρ = 0`) RSC Cycle Contraction (`<= std3`):** Composes `CR-1`'s
`l0_rsc_ccd_cycle_contraction` directly — works even when `∀ j, P.rho j = 0`, ZERO `βstar`! -/
theorem l0_card_rsc_cycle_contraction {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK) :
    let B_a := leafBwenProb P a
    let q := rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X)
    B_a.BoxFeas (approxCycle steps β0) ∧
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        q * (B_a.obj β0 - B_a.obj γ) +
          l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK := by
  intro B_a q
  have hμPos : 0 < μK := hrsc.1
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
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
    have hval := rsc_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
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
  let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
  have hPath : actualStepSq steps β0 ≤ (4 / μK) * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) +
      ePath := by
    have hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
        steps = pre ++ st :: suf →
        let βcur := approxCycle pre β0
        let βnxt := setCoord βcur st.coord st.value
        ratSq (st.value - βcur st.coord) ≤
          (4 / μK) * (B_a.obj βcur - B_a.obj βnxt) +
            (if a st.coord == .fixed1 then (4 / μK) * eStep + 2 * ratSq εc else 0) := by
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
        have hcurvGe : μK ≤ B_a.curv st.coord :=
          (rsc_colSq_ge_mu hrsc (S := leafSupportMask a) hcard
            (by unfold leafSupportMask; rw [ha]; rfl)).2
        have hq1 : (μK / 2) * ratSq (tVal - βcur st.coord) ≤ B_a.obj βcur - B_a.obj βt := by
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
          (μK / 2) * ratSq (tVal - βcur st.coord) ≤ (B_a.obj βcur - B_a.obj βnxt) + eStep)
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμPos)
        have hne : μK ≠ 0 := by grind
        rw [show (4 / μK) * ((μK / 2) * ratSq (tVal - βcur st.coord)) =
          2 * ratSq (tVal - βcur st.coord) by grind] at hmul4
        grind
    have htele : ∀ (xs : List (ApproxStep p)) (pre0 : List (ApproxStep p)),
        steps = pre0 ++ xs →
        actualStepSq xs (approxCycle pre0 β0) ≤
          (4 / μK) * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (approxCycle xs (approxCycle pre0 β0))) +
          ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) * ((4 / μK) * eStep + 2 *
            ratSq εc) := by
      intro xs; induction xs with
      | nil => intro pre0 _; simp [actualStepSq, approxCycle]; grind
      | cons st tl ih =>
        intro pre0 hsp
        have hstAcc : st.accepted = true := hacc st (by rw [hsp]; simp)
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
        have hteleR : (4 / μK) * (B_a.obj (approxCycle pre0 β0) -
              B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
            (4 / μK) * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
              B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value))) =
            (4 / μK) * (B_a.obj (approxCycle pre0 β0) -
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
    have hstepNN : 0 ≤ (4 / μK) * eStep + 2 * ratSq εc := by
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
      have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμPos) heNN
      have := ratSq_nonneg εc; grind
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hfiltLe) hstepNN
    dsimp only [ePath]; grind
  -- Compose `CR-1`'s `l0_rsc_ccd_cycle_contraction` directly!
  have hLnn : 0 ≤ l0CardRscLMax n Rg.M_X := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg Rg.M_X)
  have hLbd : ∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ l0CardRscLMax n Rg.M_X := by
    intro j _; unfold l0CardRscLMax BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i j)
  have hbeforeS : ∀ j : Fin p, leafSupportMask a j = true →
    SupportedOn (leafSupportMask a) (before j) := by
    intro j _
    obtain ⟨pre, st, suf, hsp, _, hbj⟩ := hBeforeSpec j
    rw [hbj]
    exact leafBoxFeas_supportedOn P a hleaf (leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
      hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs)))
  have hRaw := l0_rsc_ccd_cycle_contraction P hrsc hLnn a hleaf hcard hLbd hnodup hγ before
    hbeforeS (fun j _ => by
      obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j; exact ⟨pre, suf, st, hsp, hcj, hbj⟩)
    hEw hPath
  have hΔ2Le : ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
      (ePath + 4 * normSq (vecSub (approxCycle steps β0) w)) ≤
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) * (ePath + 4 * ((K : Rat) *
        ratSq εc)) :=
    Rat.mul_le_mul_of_nonneg_left (by grind)
      (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
        (Rat.natCast_nonneg (a := K)))
        (ratSq_nonneg _)) hμPos)
  have h1cPos : 0 < 1 + rscCycleRatioC K μK (l0CardRscLMax n Rg.M_X) := by
    have hsqL : 0 ≤ ratSq (l0CardRscLMax n Rg.M_X) := ratSq_nonneg _
    have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
    unfold rscCycleRatioC
    have := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 * (K : Rat))
      (Rat.natCast_nonneg (a := K))) hsqL) hden; grind
  have hdiv := rat_div_le_div_of_nonneg_right (by grind :
    ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc + (K : Rat) * G1
      * εc +
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
        (ePath + 4 * normSq (vecSub (approxCycle steps β0) w)) ≤
    ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc + (K : Rat) * G1
      * εc +
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
        (ePath + 4 * ((K : Rat) * ratSq εc))) h1cPos
  unfold l0CardRscECyc; dsimp only [B_a, q, ePath, eStep, cMax, G1, MrK, εc] at hRaw hdiv ⊢; grind

/-- **Pure-BSS (`ρ = 0`) RSC Early-Stop (`max_delta < 1e-13`) Primal Suboptimality (`<= std3`):** -/
theorem l0_card_rsc_early_stop_subopt {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let B_a := leafBwenProb P a
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        l0CardRscStopSubopt n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK := by
  intro B_a γ hγ
  have hμPos : 0 < μK := hrsc.1
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
  have hδNN : (0 : Rat) ≤ l0CardStopDeltaEff := by unfold l0CardStopDeltaEff; grind
  have hfinBox := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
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
    have hval := rsc_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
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
  have hActSq : actualStepSq steps β0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff := by
    have htele : ∀ (xs pre0 : List (ApproxStep p)), steps = pre0 ++ xs →
        actualStepSq xs (approxCycle pre0 β0) ≤
          ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) * ratSq l0CardStopDeltaEff :=
            by
      intro xs; induction xs with
      | nil => intro _ _; simp [actualStepSq]
      | cons st tl ih =>
        intro pre0 hsp
        have hstAcc := hacc st (by rw [hsp]; simp)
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
        rw [hactCons, List.filter_cons]
        cases ha : a st.coord with
        | undec => exact absurd ha (hleaf st.coord)
        | fixed0 =>
          have hcurBox := leaf_approxCycle_boxFeas pre0 hβ0 (fun s hs _ =>
            hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
          have h0c := leafBoxFeas_supportedOn P a hleaf hcurBox st.coord
            (by unfold leafSupportMask; rw [ha]; rfl)
          have hboxS := hstepBox st (by rw [hsp]; simp)
          dsimp only [B_a, leafBwenProb] at hboxS; simp only [ha, ↓reduceIte] at hboxS
          have hv0 : st.value = 0 := by grind
          have hbnEq : setCoord (approxCycle pre0 β0) st.coord st.value = approxCycle pre0 β0 :=
            funext fun k => by
              unfold setCoord; by_cases h : k = st.coord
              · subst h; simp only [↓reduceIte, hv0, h0c]
              · simp only [h, ↓reduceIte]
          rw [hbnEq] at hih ⊢
          rw [hv0, h0c]; simp only [Rat.sub_self, ratSq, Rat.mul_zero, Rat.zero_add,
            beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hih
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Rat.natCast_add]
          have hmv := hstepMove pre0 st tl hsp
          have hsq := rat_sq_le_sq_of_abs_le (a := st.value - approxCycle pre0 β0 st.coord)
            (b := l0CardStopDeltaEff)
            (by rw [rat_abs_eq l0CardStopDeltaEff]; simp only [hδNN, ↓reduceIte]; exact hmv)
          grind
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
    have :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hfiltLe) (ratSq_nonneg
        l0CardStopDeltaEff)
    grind
  -- Compose `CR-1`'s `l0_rsc_virtual_target_gap_le` + `rsc_corr_diff_sq_le`!
  let S := leafSupportMask a
  let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
  have hvg := l0_rsc_virtual_target_gap_le P hrsc a hleaf hcard before hγ
  have hLnn : 0 ≤ l0CardRscLMax n Rg.M_X := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg Rg.M_X)
  have hLbd : ∀ j : Fin p, S j = true → P.colSq j ≤ l0CardRscLMax n Rg.M_X := fun j _ => by
    unfold l0CardRscLMax BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i j)
  have hcorr_bd : ∀ j : Fin p, S j = true →
      ratSq (B_a.corr (hat j) j - B_a.corr w j) ≤
        (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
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
    exact Rat.le_trans (rsc_corr_diff_sq_le P hcard hLnn hLbd hhatS hwS hj)
      (Rat.mul_le_mul_of_nonneg_left (by grind)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg _)))
  have hsum_bd : finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      (K : Rat) * ((K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0)) := by
    have h1 := finSum_le
      (f := fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0)
      (g := fun j => if S j then (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) else 0)
      fun j => by cases hSj : S j with | true => simp [hcorr_bd j hSj] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount S ≤ K))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg _))
        (by have := normSq_nonneg (vecSub (approxCycle steps β0) w)
            have := actualStepSq_nonneg steps β0; grind)))
  have hm1 := Rat.mul_le_mul_of_nonneg_left hsum_bd
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by grind : 0 < 2 * μK))
  have hne : μK ≠ 0 := by grind
  rw [show (1 / (2 * μK)) * ((K : Rat) * ((K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) *
      (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0))) =
      ((K : Rat) * (K : Rat) * ratSq (l0CardRscLMax n Rg.M_X) / μK) *
        (actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w)) by grind] at hm1
  have hm2 := Rat.mul_le_mul_of_nonneg_left (by grind :
      actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w) ≤
      (K : Rat) * ratSq l0CardStopDeltaEff + 2 * ((K : Rat) * ratSq εc))
    (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (Rat.natCast_nonneg (a := K))) (ratSq_nonneg (l0CardRscLMax n Rg.M_X))) hμPos)
  unfold l0CardRscStopSubopt; dsimp only [B_a, S, w, hat, εc] at hvg hEw hm1 hm2 ⊢; grind

/-! ## 3. Exact Rational Frank-Wolfe Primal-to-Dual-Gap Bound (ZERO `βstar` Existence!) -/

/-- **Zero-`βstar` Frank-Wolfe Primal-to-Dual-Gap Bound (`<= std3`):**
For ANY `β ∈ BoxFeas B_a` with `∀ γ, B_a.BoxFeas γ → B_a.obj β - B_a.obj γ ≤ eps`, and ANY `0 < η`,
`B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * B_a.boxDiamSq * F_S / η) * eps + η / 2`! -/
theorem l0_rsc_dualGap_of_forall_subopt {n p : Nat} (P : L0BwenProb n p)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) {eps η : Rat} (hη : 0 < η)
    (hsub : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj γ ≤ eps) :
    let B_a := leafBwenProb P a
    let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
    B_a.obj β - B_a.dualObj (B_a.res β) ≤ (2 + 2 * B_a.boxDiamSq * F_S / η) * eps + η / 2 := by
  intro B_a F_S
  have hepsNN : 0 ≤ eps := by have := hsub β hβ; grind
  let G := B_a.obj β - B_a.dualObj (B_a.res β)
  have hGnn : 0 ≤ G := by
    have := B_a.bwen_weak_duality hβ (B_a.res β); dsimp only [G]; grind
  -- Attain `conjCoord` at each coordinate `j` to form the Frank-Wolfe vertex `z ∈ BoxFeas B_a`!
  have hzEx : ∀ j : Fin p, ∃ zj : Rat, (B_a.lo j ≤ zj ∧ zj ≤ B_a.hi j) ∧
      B_a.conjCoord j (B_a.corr β j) = B_a.corr β j * zj - B_a.penCoord j zj :=
    fun j => B_a.conjCoord_attained j (B_a.corr β j)
  let z : RVec p := fun j => Classical.choose (hzEx j)
  have hzSpec := fun j => Classical.choose_spec (hzEx j)
  have hzFeas : B_a.BoxFeas z := fun j => (hzSpec j).1
  have hGeq : G = finSum (fun j : Fin p =>
      B_a.penCoord j (β j) - B_a.penCoord j (z j) + B_a.corr β j * (z j - β j)) := by
    have hdec := B_a.dualGap_decomposition β (B_a.res β)
    have hres0 : normSq (vecSub (B_a.res β) (B_a.res β)) = 0 := by
      unfold normSq vecSub ratSq
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
    rw [hres0] at hdec; unfold BwenProblem.dualGap at hdec
    dsimp only [G]; rw [hdec, show (1 / 2 : Rat) * 0 = 0 by grind, Rat.zero_add]
    refine finSum_congr fun j => ?_
    have hzj := (hzSpec j).2
    have hcorrEq : B_a.xtVec (B_a.res β) j = B_a.corr β j := rfl
    rw [hcorrEq, hzj]; grind
  have hMvBd : normSq (vecSub (B_a.matVec z) (B_a.matVec β)) ≤ F_S * B_a.boxDiamSq := by
    have hsubD : ∀ j : Fin p, ratSq (z j - β j) ≤ ratSq (B_a.hi j - B_a.lo j) := fun j => by
      have ⟨h1, h2⟩ := hzFeas j; have ⟨h3, h4⟩ := hβ j
      have hab : (z j - β j).abs ≤ B_a.hi j - B_a.lo j := by rw [rat_abs_le_iff]; grind
      have hhlNN : 0 ≤ B_a.hi j - B_a.lo j := by grind
      exact rat_sq_le_sq_of_abs_le (a := z j - β j) (b := B_a.hi j - B_a.lo j)
        (by rw [rat_abs_eq (B_a.hi j - B_a.lo j)]; simp only [hhlNN, ↓reduceIte]; exact hab)
    have hnsD : normSq (vecSub z β) ≤ B_a.boxDiamSq := finSum_le hsubD
    have hrow : ∀ i : Fin n, ratSq (B_a.matVec z i - B_a.matVec β i) ≤
        finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0) *
          normSq (vecSub z β) :=
      fun i => by
        let rowS : RVec p := fun j => if a j = .fixed1 then P.X i j else 0
        have heq : B_a.matVec z i - B_a.matVec β i = dot rowS (vecSub z β) := by
          unfold BwenProblem.matVec dot vecSub; rw [← finSum_sub]; refine finSum_congr fun j => ?_
          dsimp only [rowS]; cases ha : a j with
          | undec => exact absurd ha (hleaf j)
          | fixed1 => simp only [↓reduceIte]; change P.X i j * z j - P.X i j * β j = _; grind
          | fixed0 =>
            have h01 :=
              leafBoxFeas_supportedOn P a hleaf hzFeas j (by unfold leafSupportMask; rw [ha]; rfl)
            have h02 :=
              leafBoxFeas_supportedOn P a hleaf hβ j (by unfold leafSupportMask; rw [ha]; rfl)
            simp only [reduceCtorEq, ↓reduceIte, h01, h02, Rat.mul_zero, Rat.sub_self]
        have hns : normSq rowS = finSum (fun j : Fin p => if a j =
          .fixed1 then ratSq (P.X i j) else 0) := by
          unfold normSq; exact finSum_congr fun j => by dsimp only [rowS]; split <;> simp [ratSq]
        rw [heq, ← hns]; exact cauchy_schwarz_sq rowS (vecSub z β)
    have hswap : finSum (fun i : Fin n =>
        finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0) *
          normSq (vecSub z β)) =
        F_S * normSq (vecSub z β) := by
      rw [show finSum (fun i : Fin n => finSum (fun j : Fin p =>
          if a j = .fixed1 then ratSq (P.X i j) else 0) * normSq (vecSub z β)) =
          normSq (vecSub z β) * finSum (fun i : Fin n =>
            finSum (fun j : Fin p => if a j = .fixed1 then ratSq (P.X i j) else 0)) by
        rw [← finSum_mul_left]; exact finSum_congr fun _ => by grind, finSum_swap]
      rw [finSum_congr (g := fun j : Fin p => if a j = .fixed1 then P.colSq j else 0) fun j => by
        by_cases h1 : a j = .fixed1
        · simp [h1, BwenProblem.colSq, normSq, BwenProblem.col]
        · simp [h1, finSum_zero]]; dsimp only [F_S]; grind
    have hFSnn : 0 ≤ F_S := finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg]
    have h1 : normSq (vecSub (B_a.matVec z) (B_a.matVec β)) ≤ F_S * normSq (vecSub z β) := by
      change finSum (fun i => ratSq (B_a.matVec z i - B_a.matVec β i)) ≤ _; rw [← hswap]
      exact finSum_le hrow
    have h2 := Rat.mul_le_mul_of_nonneg_left hnsD hFSnn; grind
  -- For any `t ∈ [0, 1]`, `t * G - (t² / 2) * (F_S * B_a.boxDiamSq) ≤ eps`!
  let M := B_a.boxDiamSq * F_S
  have hMnn : 0 ≤ M := Rat.mul_nonneg B_a.boxDiamSq_nonneg (finSum_nonneg fun j => by
    by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg])
  have hFW : ∀ t : Rat, 0 ≤ t → t ≤ 1 → t * G - (ratSq t / 2) * M ≤ eps := fun t ht0 ht1 => by
    let γt : RVec p := fun j => (1 - t) * β j + t * z j
    have hγt : B_a.BoxFeas γt := fun j => by
      have ⟨h1, h2⟩ := hβ j; have ⟨h3, h4⟩ := hzFeas j
      have h1mt : 0 ≤ 1 - t := by grind
      have ha1 := Rat.mul_le_mul_of_nonneg_left h1 h1mt
      have ha2 := Rat.mul_le_mul_of_nonneg_left h3 ht0
      have hb1 := Rat.mul_le_mul_of_nonneg_left h2 h1mt
      have hb2 := Rat.mul_le_mul_of_nonneg_left h4 ht0
      dsimp only [γt]; grind
    have hexp := B_a.obj_sub_expansion γt β
    have hdiffMv : normSq (vecSub (B_a.matVec γt) (B_a.matVec β)) =
        ratSq t * normSq (vecSub (B_a.matVec z) (B_a.matVec β)) := by
      have h1 : ∀ i : Fin n, B_a.matVec γt i - B_a.matVec β i = t * (B_a.matVec z i -
        B_a.matVec β i) :=
        fun i => by
          unfold BwenProblem.matVec; rw [← finSum_sub, ← finSum_sub, ← finSum_mul_left]
          exact finSum_congr fun j => by dsimp only [γt]; grind
      unfold normSq vecSub; rw [← finSum_mul_left]
      exact finSum_congr fun i => by rw [h1 i]; unfold ratSq; grind
    have hpenC : finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) ≤
        t * finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) := by
      rw [← finSum_mul_left]; refine finSum_le fun j => ?_
      have hc := bwen_penCoord_convex B_a hlamNN j (β j) (z j) t ht0 ht1
      dsimp only [γt]; grind
    have hcorrT : finSum (fun j => B_a.corr β j * (γt j - β j)) =
        t * finSum (fun j => B_a.corr β j * (z j - β j)) := by
      rw [← finSum_mul_left]; exact finSum_congr fun j => by dsimp only [γt]; grind
    have hlin : finSum (fun j => B_a.penCoord j (γt j) - B_a.penCoord j (β j)) -
        finSum (fun j => B_a.corr β j * (γt j - β j)) ≤ -t * G := by
      have hnegSum : -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) =
          finSum (fun j => B_a.penCoord j (β j) - B_a.penCoord j (z j)) := by
        rw [show -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) =
          (-1 : Rat) * finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) by grind,
          ← finSum_mul_left]
        exact finSum_congr fun _ => by grind
      rw [hGeq, hcorrT, show finSum (fun j => B_a.penCoord j (β j) - B_a.penCoord j (z j) +
          B_a.corr β j * (z j - β j)) =
          -finSum (fun j => B_a.penCoord j (z j) - B_a.penCoord j (β j)) +
            finSum (fun j => B_a.corr β j * (z j - β j)) by rw [hnegSum, finSum_add]]
      grind
    have hsubT := hsub γt hγt
    have hmvT :=
      Rat.mul_le_mul_of_nonneg_left hMvBd (rat_div_nonneg (ratSq_nonneg t) (by decide : (0 : Rat)
        < 2))
    rw [hdiffMv] at hexp; dsimp only [M] at hmvT ⊢; grind
  -- Optimize `t ∈ [0, 1]`!
  by_cases hM0 : M = 0
  · have h1 := hFW 1 (by decide) Rat.le_refl
    have hM0' : 2 * B_a.boxDiamSq * F_S = 0 := by dsimp only [M] at hM0; grind
    rw [hM0] at h1; rw [hM0']; grind
  · have hMpos : 0 < M := by grind
    by_cases hle : G ≤ M
    · have ht0 : 0 ≤ G / M := rat_div_nonneg hGnn hMpos
      have ht1 : G / M ≤ 1 := (rat_div_le_iff hMpos).mpr (by grind)
      have h1 := hFW (G / M) ht0 ht1
      have hneM : M ≠ 0 := by grind
      have hsq : G / M * G - ratSq (G / M) / 2 * M = ratSq G / (2 * M) := by unfold ratSq; grind
      rw [hsq] at h1
      have hGsq : ratSq G ≤ 2 * M * eps := by
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 2 * M)
        rw [show 2 * M * (ratSq G / (2 * M)) = ratSq G by grind] at hm; grind
      have hyoung : G ≤ ratSq G / (2 * η) + η / 2 := by
        have hsq' := rat_div_nonneg (ratSq_nonneg (G - η)) (by grind : 0 < 2 * η)
        have hneη : η ≠ 0 := by grind
        have halg : ratSq (G - η) / (2 * η) = ratSq G / (2 * η) - G + η / 2 := by
          unfold ratSq; grind
        grind
      have hdiv := rat_div_le_div_of_nonneg_right hGsq (by grind : 0 < 2 * η)
      have hneη : η ≠ 0 := by grind
      rw [show 2 * M * eps / (2 * η) = (M / η) * eps by grind] at hdiv
      have hMη : 0 ≤ (M / η) * eps := Rat.mul_nonneg (rat_div_nonneg hMnn hη) hepsNN
      dsimp only [M] at hdiv hMη ⊢; grind
    · have h1 := hFW 1 (by decide) Rat.le_refl
      have hsq1 : ratSq (1 : Rat) = 1 := by unfold ratSq; grind
      rw [hsq1] at h1
      have hMη : 0 ≤ (2 * M / η) * eps := Rat.mul_nonneg (rat_div_nonneg (by grind) hη) hepsNN
      dsimp only [M] at hMη ⊢; grind

/-! ## 4. Pure-BSS (`ρ = 0`) RSC Logarithmic Leaf Gap Closure (`<= std3`) -/

/-- **Pure-BSS (`ρ = 0`) RSC Leaf Gap Closure (`<= std3`):**
Composes `CR-1`'s `l0_rsc_ccd_log_iters_hit` + `bwen_leaf_dualObj_sub_le_of_res_err_K` +
`l0_rsc_dualGap_of_forall_subopt` to prove `f64_sub_hi(U_1, D_lo) ≤ tol` at EVERY complete leaf
(`nodeFixed1Count a ≤ K`) EVEN WHEN `∀ j, P.rho j = 0`, using ONLY `O(c_rsc * log₂(H0 / tol))`
sweeps and ZERO `βstar` existence hypothesis! -/
theorem l0_card_rsc_leaf_gap_closes {n p K K_sweeps : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) {exactCard : Bool}
    {β_ccd β' : RVec p} {θ' : RVec n} {P_hi U1 D_lo gap_hi tol : Rat}
    (hβccd : (leafBwenProb P a).BoxFeas β_ccd) (hβ' : (leafBwenProb P a).BoxFeas β')
    (hθErr : ∀ i : Fin n, (θ' i - (leafBwenProb P a).res β_ccd i).abs ≤
      l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β)
    (hCcd : (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          ratPow (rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X)) K_sweeps *
            l0LeafH0K n Rg.M_y +
          l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK /
            (1 - rscCycleFactorQ K μK (l0CardRscLMax n Rg.M_X))) ∨
      (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          l0CardRscStopSubopt n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK))
    (hNudge : (leafBwenProb P a).obj β' - (leafBwenProb P a).obj β_ccd ≤
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0))
    (hPHi : P_hi ≤ P.primalL0Obj β' +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (hU1Le : U1 ≤ P_hi)
    (hDLo : P.nodeDualObj a θ' -
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
    (hGap : (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64))
    (hTolOk : L0CardRscTolOk Rg K μK M_lam0 tol exactCard)
    (hSweeps : l0CardRscIterBound Rg K μK tol ≤ K_sweeps) :
    gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  have hμPos : 0 < μK := hrsc.1
  have ⟨htolPos, hLinLt, hQuadLt, _⟩ := hTolOk
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have h4eLe : 4 * eta64 ≤ l0CardRscLinearFloor Rg K μK M_lam0 exactCard := by
    unfold l0CardRscLinearFloor l0CardRscPrimalFloor l0CardRscECyc l0CardRscStopSubopt
    let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
    let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
    let L_max := l0CardRscLMax n Rg.M_X
    let G1 := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + Rg.M_lam + Rg.M_ρ * Rg.M_β
    let eStep := (cMax / 2) * ratSq εc + G1 * εc
    let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
    let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
      (K : Rat) * G1 * εc
    let eCyc := (eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
      (ePath + 4 * (K : Rat) * ratSq εc)) / (1 + rscCycleRatioC K μK L_max)
    let stopSub := eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
      ((K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) * ratSq εc)
    let pf := eCyc / (1 - rscCycleFactorQ K μK L_max) + stopSub
    let eFp := l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      (if exactCard then l0CardNudgeErr Rg else 0)
    change 4 * eta64 ≤ (1 + 4 * u64) * (2 * pf + eFp) + 4 * eta64
    have hε : 0 ≤ εc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := Rg.M_lam)
      Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
    have hq := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμPos
    have h1c : 0 < 1 + rscCycleRatioC K μK L_max := by
      have hsqL : 0 ≤ ratSq L_max := ratSq_nonneg L_max
      have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
      unfold rscCycleRatioC
      have := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 * (K : Rat))
        (Rat.natCast_nonneg (a := K))) hsqL) hden; grind
    have hcMax : 0 ≤ cMax := by
      dsimp only [cMax]; unfold l0LeafCMax
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X)
      have := Rg.hMρ; grind
    have hG1 : 0 ≤ G1 := by
      dsimp only [G1]
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
        (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
      have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind
    have heStep : 0 ≤ eStep := by
      dsimp only [eStep]
      have := Rat.mul_nonneg (rat_div_nonneg hcMax (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
      have := Rat.mul_nonneg hG1 hε; grind
    have heW : 0 ≤ eW := by
      dsimp only [eW]
      have hkn : 0 ≤ (n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ := by
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
          (Rat.natCast_nonneg (a := K))) (ratSq_nonneg Rg.M_X); have := Rg.hMρ; grind
      have := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hkn)
        (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hG1) hε; grind
    have hePath : 0 ≤ ePath := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
      have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμPos) heStep
      have := ratSq_nonneg εc; grind)
    have hK2L : 0 ≤ (K : Rat) * (K : Rat) * ratSq L_max / μK :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
        (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hμPos
    have hEcycNN : 0 ≤ eCyc := by
      dsimp only [eCyc]; refine rat_div_nonneg ?_ h1c
      have h4k : 0 ≤ 4 * (K : Rat) * ratSq εc :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 *
          (K : Rat)) (ratSq_nonneg εc)
      have := Rat.mul_nonneg hK2L (by grind : 0 ≤ ePath + 4 * (K : Rat) * ratSq εc); grind
    have hStopNN : 0 ≤ stopSub := by
      dsimp only [stopSub]
      have h2k : 0 ≤ 2 * (K : Rat) * ratSq εc :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 2 *
          (K : Rat)) (ratSq_nonneg εc)
      have hkd : 0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg l0CardStopDeltaEff)
      have :=
        Rat.mul_nonneg hK2L (by grind : 0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) *
          ratSq εc)
      grind
    have hpfNN : 0 ≤ pf := by
      have := rat_div_nonneg hEcycNN (by grind : 0 < 1 - rscCycleFactorQ K μK L_max)
      dsimp only [pf]; grind
    have hthNN : 0 ≤ l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β := by
      unfold l0LeafDualThetaErrK
      exact Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind)
        (l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)) (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    have hprNN := l0LeafPrimalFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
    have hduNN := l0CardDualFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
    have hnuNN : 0 ≤ (if exactCard then l0CardNudgeErr Rg else 0) := by
      cases exactCard
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · simp only [↓reduceIte]; exact CompleteSpecs.l0CardNudgeErr_nonneg Rg
    have heFpNN : 0 ≤ eFp := by dsimp only [eFp]; grind
    have := Rat.mul_nonneg (Rat.le_of_lt h1uPos) (by grind : 0 ≤ 2 * pf + eFp); grind
  by_cases hle : U1 ≤ D_lo
  · have hg := hGap.1 hle; have := eta64_pos; grind
  have hg := hGap.2 (by grind)
  -- Bound `D_S ≤ l0CardRscDMax K Rg.M_β` and `F_S ≤ l0CardRscFMax n K Rg.M_X`:
  have hDLe : B_a.boxDiamSq ≤ l0CardRscDMax K Rg.M_β := by
    unfold BwenProblem.boxDiamSq l0CardRscDMax
    have hs := finSum_le (f := fun j : Fin p => ratSq (B_a.hi j - B_a.lo j))
      (g := fun j : Fin p => if a j == .fixed1 then 4 * ratSq Rg.M_β else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          change ratSq (B_a.hi j - B_a.lo j) ≤
            if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
          simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          dsimp only [B_a, leafBwenProb]
          simp only [ha, ↓reduceIte, Rat.sub_self, ratSq, Rat.mul_zero]
          exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have ⟨hloA, hhiA⟩ := Rg.hbox j; rw [rat_abs_le_iff] at hloA hhiA
          have h1 : (B_a.hi j - B_a.lo j).abs ≤ 2 * Rg.M_β := by
            dsimp only [B_a, leafBwenProb]; simp only [ha, reduceCtorEq, ↓reduceIte]
            rw [rat_abs_le_iff]; grind
          have h2MβNN : 0 ≤ 2 * Rg.M_β := by have := Rg.hMβ; grind
          have hsq := rat_sq_le_sq_of_abs_le (a := B_a.hi j - B_a.lo j) (b := 2 * Rg.M_β)
            (by rw [rat_abs_eq (2 * Rg.M_β)]; simp only [h2MβNN, ↓reduceIte]; exact h1)
          have : ratSq (2 * Rg.M_β) = 4 * ratSq Rg.M_β := by unfold ratSq; grind
          grind
    rw [finSum_ite_bool_const] at hs
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (by have := ratSq_nonneg Rg.M_β; grind : 0 ≤ 4 * ratSq Rg.M_β)
    grind
  let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
  have hFLe : F_S ≤ l0CardRscFMax n K Rg.M_X := by
    dsimp only [F_S]; unfold l0CardRscFMax
    have hs := finSum_le (f := fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
      (g := fun j : Fin p => if a j == .fixed1 then (n : Rat) * ratSq Rg.M_X else 0) fun j => by
        cases ha : a j with
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
          exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
            (by rw [rat_abs_eq Rg.M_X]; simp only [Rg.hMX, ↓reduceIte]; exact Rg.hX i j)
        | fixed0 => simp only [reduceCtorEq, ↓reduceIte, beq_iff_eq]; exact Rat.le_refl
        | undec => simp only [reduceCtorEq, ↓reduceIte, beq_iff_eq]; exact Rat.le_refl
    rw [finSum_ite_bool_const] at hs
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X))
    grind
  let DF := l0CardRscDMax K Rg.M_β * l0CardRscFMax n K Rg.M_X
  have hDFnn : 0 ≤ DF := Rat.mul_nonneg
    (by
      unfold l0CardRscDMax
      exact Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind) (ratSq_nonneg Rg.M_β))
    (by
      unfold l0CardRscFMax
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
        (ratSq_nonneg Rg.M_X))
  have hDFLe : B_a.boxDiamSq * F_S ≤ DF :=
    rat_mul_le_mul B_a.boxDiamSq_nonneg (finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg]) hDLe hFLe
  -- Compose `CR-1`'s `l0_rsc_ccd_log_iters_hit` for the geometric sweep term!
  let L_max := l0CardRscLMax n Rg.M_X
  let A_rsc := 2 + 16 * DF / tol
  have hApos : 0 < A_rsc := by
    dsimp only [A_rsc]; have := rat_div_nonneg (by grind : 0 ≤ 16 * DF) htolPos; grind
  let epsTarget := (tol / 8) / ((1 + 4 * u64) * A_rsc)
  have hH0nn : 0 ≤ l0LeafH0K n Rg.M_y := Rat.mul_nonneg
    (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (Rat.natCast_nonneg (a := n))) (ratSq_nonneg Rg.M_y)
  have hHit := l0_rsc_ccd_log_iters_hit (K := K) (T := K_sweeps) (L_max := L_max)
    (H0 := l0LeafH0K n Rg.M_y) (eps := epsTarget) hμPos hH0nn
    (rat_div_pos (by grind) (rat_mul_pos h1uPos hApos)) (Nat.le_trans (Nat.le_max_right 1 _)
      hSweeps)
  -- Unified primal suboptimality bound `≤ epsTarget + l0CardRscPrimalFloor` (both branches!):
  let pf := l0CardRscPrimalFloor n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
  have hSubAll : ∀ γ : RVec p, B_a.BoxFeas γ → B_a.obj β_ccd - B_a.obj γ ≤ epsTarget + pf := by
    intro γ hγ
    have hEpsNN : 0 ≤ epsTarget := Rat.le_of_lt (rat_div_pos (by grind) (rat_mul_pos h1uPos hApos))
    have hq := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμPos
    have hStopNN : 0 ≤ l0CardRscStopSubopt n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK := by
      unfold l0CardRscStopSubopt
      let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
      let G1 := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + Rg.M_lam + Rg.M_ρ * Rg.M_β
      let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
        (K : Rat) * G1 * εc
      change 0 ≤ eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
        ((K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) * ratSq εc)
      have hε : 0 ≤ εc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := Rg.M_lam)
        Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
      have hG1 : 0 ≤ G1 := by
        dsimp only [G1]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
          (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
        have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind
      have heW : 0 ≤ eW := by
        dsimp only [eW]
        have hkn : 0 ≤ (n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ := by
          have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (Rat.natCast_nonneg (a := K))) (ratSq_nonneg Rg.M_X); have := Rg.hMρ; grind
        have := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hkn)
          (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hG1) hε; grind
      have hkd : 0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg l0CardStopDeltaEff)
      have h2k : 0 ≤ 2 * (K : Rat) * ratSq εc :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 2 *
          (K : Rat)) (ratSq_nonneg εc)
      have h3 := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (Rat.natCast_nonneg (a := K)) (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hμPos)
        (by grind : 0 ≤ (K : Rat) * ratSq l0CardStopDeltaEff + 2 * (K : Rat) * ratSq εc)
      grind
    have hEcycDivNN : 0 ≤ l0CardRscECyc n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK /
        (1 - rscCycleFactorQ K μK L_max) := by
      refine rat_div_nonneg ?_ (by grind)
      unfold l0CardRscECyc
      let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK
      let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
      let G1 := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + Rg.M_lam + Rg.M_ρ * Rg.M_β
      let eStep := (cMax / 2) * ratSq εc + G1 * εc
      let ePath := (K : Rat) * ((4 / μK) * eStep + 2 * ratSq εc)
      let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
        (K : Rat) * G1 * εc
      change 0 ≤ (eW + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
        (ePath + 4 * (K : Rat) * ratSq εc)) / (1 + rscCycleRatioC K μK L_max)
      have hε : 0 ≤ εc := l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := Rg.M_lam)
        Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hμPos
      have h1c : 0 < 1 + rscCycleRatioC K μK L_max := by
        have hsqL : 0 ≤ ratSq L_max := ratSq_nonneg L_max
        have hden : 0 < ratSq μK := by unfold ratSq; exact rat_mul_pos hμPos hμPos
        unfold rscCycleRatioC
        have := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 * (K : Rat))
          (Rat.natCast_nonneg (a := K))) hsqL) hden; grind
      have hcMax : 0 ≤ cMax := by
        dsimp only [cMax]; unfold l0LeafCMax
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg Rg.M_X)
        have := Rg.hMρ; grind
      have hG1 : 0 ≤ G1 := by
        dsimp only [G1]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMX)
          (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
        have := Rg.hMlam; have := Rat.mul_nonneg Rg.hMρ Rg.hMβ; grind
      have heStep : 0 ≤ eStep := by
        dsimp only [eStep]
        have := Rat.mul_nonneg (rat_div_nonneg hcMax (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
        have := Rat.mul_nonneg hG1 hε; grind
      have hePath : 0 ≤ ePath := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (by
        have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμPos) heStep
        have := ratSq_nonneg εc; grind)
      have heW : 0 ≤ eW := by
        dsimp only [eW]
        have hkn : 0 ≤ (n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ := by
          have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (Rat.natCast_nonneg (a := K))) (ratSq_nonneg Rg.M_X); have := Rg.hMρ; grind
        have := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hkn)
          (by decide : (0 : Rat) < 2)) (ratSq_nonneg εc)
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hG1) hε; grind
      refine rat_div_nonneg ?_ h1c
      have h4k : 0 ≤ 4 * (K : Rat) * ratSq εc :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 4 *
          (K : Rat)) (ratSq_nonneg εc)
      have h3 := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (Rat.natCast_nonneg (a := K)) (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hμPos)
        (by grind : 0 ≤ ePath + 4 * (K : Rat) * ratSq εc)
      grind
    rcases hCcd with hGeom | hStop
    · have := hGeom γ hγ; dsimp only [pf]; unfold l0CardRscPrimalFloor
      dsimp only [L_max] at hHit hEcycDivNN; grind
    · have := hStop γ hγ; dsimp only [pf]; unfold l0CardRscPrimalFloor
      dsimp only [L_max] at hEcycDivNN; grind
  -- Apply Frank-Wolfe dual-gap bound with `η = tol / 8`!
  have hFW :=
    l0_rsc_dualGap_of_forall_subopt P Rg.hlamNN a hleaf hβccd (by grind : 0 < tol / 8) hSubAll
  have hneTol : tol ≠ 0 := by grind
  have hA_le : 2 + 2 * B_a.boxDiamSq * F_S / (tol / 8) ≤ A_rsc := by
    have h1 := rat_div_le_div_of_nonneg_right (by grind : 2 * B_a.boxDiamSq * F_S ≤ 2 * DF)
      (by grind : 0 < tol / 8)
    rw [show 2 * DF / (tol / 8) = 16 * DF / tol by grind] at h1
    dsimp only [A_rsc, F_S] at h1 ⊢; grind
  have hEpsPfNN : 0 ≤ epsTarget + pf := by have := hSubAll β_ccd hβccd; grind
  have hDG : B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ A_rsc * (epsTarget + pf) + tol / 16 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hA_le hEpsPfNN
    dsimp only [B_a, F_S] at hFW hm ⊢; grind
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
  have hDiff : U1 - D_lo ≤ A_rsc * (epsTarget + pf) + tol / 16 +
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0) +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    unfold l0LeafDualThetaErrK; dsimp only [B_a] at hDG hLip hL0Gap hNudge ⊢; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hDiff (Rat.le_of_lt h1uPos)
  have hEpsTerm : (1 + 4 * u64) * (A_rsc * epsTarget) = tol / 8 := by
    dsimp only [epsTarget]; have hneA : (1 + 4 * u64) * A_rsc ≠ 0 := by
      have := rat_mul_pos h1uPos hApos; grind
    grind
  have hQuadTerm : (1 + 4 * u64) * ((16 * DF / tol) * pf) < tol / 8 := by
    have hltNum : (1 + 4 * u64) * 16 * DF * pf < (tol / 8) * tol := by
      unfold l0CardRscQuadFloor ratSq at hQuadLt; dsimp only [DF, pf]; grind
    have hinvPos : 0 < 1 / tol := rat_div_pos (by decide) htolPos
    have hmul := Rat.mul_lt_mul_of_pos_right hltNum hinvPos
    rw [show (1 + 4 * u64) * 16 * DF * pf * (1 / tol) = (1 + 4 * u64) * ((16 * DF / tol) *
      pf) by grind,
      show (tol / 8) * tol * (1 / tol) = tol / 8 by grind] at hmul
    exact hmul
  have hu4 : 4 * u64 ≤ 1 / 3 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h16 : (1 + 4 * u64) * (tol / 16) ≤ tol / 8 := by
    have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ tol / 16); grind
  have h38 : (1 + 4 * u64) * ((3 / 8) * tol) ≤ tol / 2 := by
    have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ (3 / 8) * tol); grind
  have hlinSplit : (1 + 4 * u64) * (A_rsc * (epsTarget + pf)) =
      (1 + 4 * u64) * (A_rsc * epsTarget) + (1 + 4 * u64) * (2 * pf) +
      (1 + 4 * u64) * ((16 * DF / tol) * pf) := by dsimp only [A_rsc]; grind
  unfold l0CardRscLinearFloor at hLinLt
  cases exactCard
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm hLinLt ⊢
    dsimp only [pf] at hLinLt hlinSplit; grind
  · simp only [↓reduceIte] at hm hLinLt ⊢
    dsimp only [pf] at hLinLt hlinSplit; grind

#assert_std3 l0_card_rsc_cycle_contraction
#assert_std3 l0_card_rsc_early_stop_subopt
#assert_std3 l0_rsc_dualGap_of_forall_subopt
#assert_std3 l0_card_rsc_leaf_gap_closes

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath
