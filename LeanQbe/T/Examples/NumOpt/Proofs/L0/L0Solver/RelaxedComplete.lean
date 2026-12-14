/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.RelaxedComplete`: Relaxed `ℓ₀` Completeness & Coercive Lifts (`<= std3`)

Pure (`<= std3`, zero FrameCalc, zero `maxHeartbeats`, zero `sorry`) mathematical bridge powering
all three relaxed completeness regimes of `bwen_l0_verified_solver`:
1. **`ρ = 0` Finite-Box `O(1/K)` Regime**: `leaf_ccd_cycle_rho0_step`, `l0_leaf_gap_closes_rho0_box`
   via `DualGapTermination.dualGap_le_of_primal_err_box` / `l0_rsc_leaf_dual_gap_closes`.
2. **`ρ = 0` Pure BSS RSC (`RestrictedStrongConvex P K μK`) `O(log(1/tol))` Regime & Support-`K`
   FP Floor (`l0LeafFpFloorK`)**: `leaf_ccd_cycle_rsc_step`, `leaf_ccd_rsc_geom_step`,
   `l0_leaf_gap_closes_rsc`, `l0LeafFpFloorK_eq_l0LeafFpFloor`.
3. **Empty-Support Leaf Dual Step & `node_dual_lower` Tightness Math** (`ρ = 0` safe):
   `l0_empty_leaf_dual_final_step`, `l0_node_dual_lam0_step`, `l0_node_dual_final_bounds`.
4. **Coercive Unbounded-Box (`[-∞, +∞]^p`) Archimedean Lift (`l0_coercive_unbounded_opt_R`)**:
   lifts finite sublevel-box optimality (`L2`, `L1` at `ρ = 0`, or `RSC` at `ρ = 0`) to global
   unconstrained optimality over ALL `β' : Fin p → R` in ANY `[ArchimedeanField R]`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath

public section

/-! ## 1. Nonnegativity & Basic Monotonicity of Relaxed Error Constants -/

theorem l0LeafEpsCoordCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEpsCoordCMin R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
    unfold l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 24 * (p : Rat)) huNN) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 12 * (p : Rat)) heNN; grind
  have hddNN : 0 ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by grind : 0 ≤ 2 * (n : Rat)) hnNN) huNN) R.hMX) (l0LeafMrHat_nonneg R)
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) heNN; grind
  have hdrNN : 0 ≤ l0LeafDeltaDrift R := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) R.δ_col_nonneg) R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg huNN hnNN)
      (ratSq_nonneg R.M_X)) R.hMβ; grind
  have hdcNN : 0 ≤ l0LeafDeltaC R := by
    unfold l0LeafDeltaC
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u64)
      (by grind : 0 ≤ l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag)
    have h2 := Rat.mul_nonneg huNN R.M_g_nonneg; grind
  unfold l0LeafEpsCoordCMin
  have hc4 : 0 < R.cMin / 4 := rat_div_pos R.hcMinPos (by decide)
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 + u64) huNN)
    (by have := R.M_g_nonneg; grind : 0 ≤ R.M_g + l0LeafDeltaC R)
  have h2 := rat_div_nonneg (by grind : 0 ≤ (2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) +
    l0LeafDeltaC R) hc4
  have h3 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_nonneg)
    (rat_mul_pos hc4 R.hcMinPos)
  grind

theorem l0LeafEStepCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEStepCMin R := by
  unfold l0LeafEStepCMin
  have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
    (ratSq_nonneg (l0LeafEpsCoordCMin R))
  have h2 := Rat.mul_nonneg R.G_1_nonneg (l0LeafEpsCoordCMin_nonneg R)
  grind

theorem l0LeafDelta2CMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafDelta2CMin R :=
  Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)

theorem l0LeafEwCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEwCMin R := by
  unfold l0LeafEwCMin
  have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := p))) (ratSq_nonneg R.M_X)
    have := R.hMρ; grind
  have h2 := Rat.mul_nonneg
    (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h1) (by decide : (0 : Rat) < 2))
    (ratSq_nonneg (l0LeafEpsCoordCMin R))
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.G_1_nonneg)
    (l0LeafEpsCoordCMin_nonneg R)
  grind

theorem l0LeafEPathRsc_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {μK : Rat} (hμ : 0 < μK) : 0 ≤ l0LeafEPathRsc R μK := by
  unfold l0LeafEPathRsc
  have h1 := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμ)
    (l0LeafEStepCMin_nonneg R)
  have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (l0LeafEpsCoordCMin R))
  exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)

theorem l0LeafECycRsc_nonneg {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {μK L_max : Rat} (hμ : 0 < μK) : 0 ≤ l0LeafECycRsc R K μK L_max := by
  unfold l0LeafECycRsc rscCycleRatioC
  have hcNN : 0 ≤ 4 * (K : Rat) * (K : Rat) * ratSq L_max / ratSq μK :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind)
      (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) (rat_mul_pos hμ hμ)
  have hcoef : 0 ≤ (K : Rat) * (K : Rat) * ratSq L_max / μK :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hμ
  have hsum : 0 ≤ l0LeafEPathRsc R μK + 4 * l0LeafDelta2CMin R := by
    have := l0LeafEPathRsc_nonneg R hμ; have := l0LeafDelta2CMin_nonneg R; grind
  have hnum : 0 ≤ l0LeafEwCMin R +
      ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
        (l0LeafEPathRsc R μK + 4 * l0LeafDelta2CMin R) := by
    have := Rat.mul_nonneg hcoef hsum; have := l0LeafEwCMin_nonneg R; grind
  exact rat_div_nonneg hnum (by grind)

theorem l0EmptyLeafDualFpErr_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0EmptyLeafDualFpErr R := by
  unfold l0EmptyLeafDualFpErr
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_base := M_df + dualFitErr
  let baseErr := dualFitErr + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr
  change 0 ≤ baseErr + 4 * u64 * M_D + 4 * eta64
  have h4uNN : 0 ≤ 4 * u64 := by have := u64_pos; grind
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMyt : 0 ≤ M_yt :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMy) (l0LeafMrHat_nonneg R)
  have hMtt : 0 ≤ M_tt := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg _)
  have hytE : 0 ≤ ytErr := Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMyt; grind)
  have httE : 0 ≤ ttErr := Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMtt; grind)
  have hhtE : 0 ≤ halfTtErr := by
    have := Rat.mul_nonneg h4uNN (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
    dsimp only [halfTtErr]; grind
  have hMdf : 0 ≤ M_df := by dsimp only [M_df]; grind
  have hdfE : 0 ≤ dualFitErr := by
    have := Rat.mul_nonneg h4uNN hMdf; dsimp only [dualFitErr]; grind
  have hMb : 0 ≤ M_base := by dsimp only [M_base]; grind
  have hbE : 0 ≤ baseErr := by
    have := Rat.mul_nonneg h4uNN hMb; dsimp only [baseErr]; grind
  have hMD : 0 ≤ M_D := by dsimp only [M_D]; grind
  have := Rat.mul_nonneg h4uNN hMD; grind

theorem l0NodeDualFpErr_ge_empty {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl : 0 ≤ M_lam0) :
    l0EmptyLeafDualFpErr R ≤ l0NodeDualFpErr R M_lam0 := by
  unfold l0NodeDualFpErr
  have hE := R.E_dual_lo_nonneg
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have h32p : (0 : Rat) ≤ 32 * ((p : Rat) + 1) := by grind
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg h32p (Rat.le_of_lt u64_pos)) (Rat.mul_nonneg hpNN hMl)
  have h2 := Rat.mul_nonneg h32p (Rat.le_of_lt eta64_pos)
  grind

theorem l0LeafPrimalFpErr_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl : 0 ≤ M_lam0) : 0 ≤ l0LeafPrimalFpErr R M_lam0 := by
  unfold l0LeafPrimalFpErr l0LeafPrimalResErr l0LeafCoordPenMax
  let Δr := (p : Rat) * (20 * u64 * R.M_r + 20 * eta64)
  let r2Max := ratSq (R.M_r + Δr)
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := R.M_lam * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β + M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (p : Rat) * M_pen1 + halfFitErr + penSumErr
  change 0 ≤ halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have h4uNN : 0 ≤ 4 * u64 := by grind
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hΔr : 0 ≤ Δr :=
    Rat.mul_nonneg hpNN (by have := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) R.M_r_nonneg; grind)
  have hr2 : 0 ≤ r2Max := ratSq_nonneg _
  have hrow : 0 ≤ fitRowErr := by
    have := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔr
    have := ratSq_nonneg Δr; have := Rat.mul_nonneg h4uNN hr2; dsimp only [fitRowErr]; grind
  have hfs : 0 ≤ fitSumErr := by
    have h1 := Rat.mul_nonneg hnNN hrow
    have h8u : 0 ≤ 8 * u64 := by grind
    have h2a := Rat.mul_nonneg h8u (Rat.mul_nonneg hnNN hr2)
    have h2 := Rat.mul_nonneg hnNN (by grind : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
    dsimp only [fitSumErr]; grind
  have hMfit : 0 ≤ M_fit := by
    have := Rat.mul_nonneg hnNN hr2; dsimp only [M_fit]; grind
  have hhf : 0 ≤ halfFitErr := by
    have := Rat.mul_nonneg h4uNN (by grind : 0 ≤ (1 / 2) * M_fit); dsimp only [halfFitErr]; grind
  have hMpen : 0 ≤ M_pen1 := by
    have := Rat.mul_nonneg R.hMlam R.hMβ
    have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); dsimp only [M_pen1]; grind
  have hpce : 0 ≤ penCoordErr := by
    have := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMpen
    have := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ) heNN
    dsimp only [penCoordErr]; grind
  have hpse : 0 ≤ penSumErr :=
    Rat.mul_nonneg hpNN (by
      have := Rat.mul_nonneg (by grind : 0 ≤ 16 * u64) (Rat.mul_nonneg hpNN hMpen); grind)
  have hMtot : 0 ≤ M_tot := by
    have := Rat.mul_nonneg hpNN hMpen; dsimp only [M_tot]; grind
  have := Rat.mul_nonneg h4uNN hMtot; grind

theorem l0_leaf_mrHat_of_res_err {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {a : Fin P.p → NodeState} {β : RVec P.p} {θ : RVec P.n}
    (hβ : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β i).abs ≤
        l0LeafDeltaR0 Rg) :
    (∀ i : Fin P.n, (θ i).abs ≤ Rg.M_rHat) ∧ (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) := by
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hres : ∀ i : Fin P.n, (B_a.res β i).abs ≤ Rg.M_r := fun i =>
    (regime_res_abs_le_Mr R_a hβ i).2
  have hδLe1 : l0LeafDeltaR0 Rg ≤ Rg.δ_rMax := by
    unfold l0LeafDeltaR0 BwenBoxRegime.δ_rMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    grind
  have hδLe2 : l0LeafDeltaR0 Rg ≤ l0LeafDeltaRMax Rg := by
    unfold l0LeafDeltaR0 l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    grind
  constructor <;> intro i
  · have ht := rat_abs_add_le (θ i - B_a.res β i) (B_a.res β i)
    rw [show θ i - B_a.res β i + B_a.res β i = θ i by grind] at ht
    have h1 := hθErr i; have h2 := hres i; unfold BwenBoxRegime.M_rHat; grind
  · have ht := rat_abs_add_le (θ i - B_a.res β i) (B_a.res β i)
    rw [show θ i - B_a.res β i + B_a.res β i = θ i by grind] at ht
    have h1 := hθErr i; have h2 := hres i; unfold l0LeafMrHat; grind

/-! ## 2. Leaf CCD Cycle Progress for `ρ = 0` Finite-Box (`O(1/K)`) & Pure BSS RSC (`O(log)`) -/

private theorem leaf_cycle_common {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoordCMin R) :
    let β' := approxCycle steps β0
    let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
    let w : RVec p := fun j => B.coordTarget (before j) j
    steps.length = p ∧ (steps.map ApproxStep.coord).Nodup ∧ B.BoxFeas β' ∧
    (∀ j : Fin p, B.BoxFeas (before j)) ∧
    (∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0) ∧
    normSq (vecSub β' w) ≤ l0LeafDelta2CMin R ∧
    B.obj β' - B.obj w ≤ l0LeafEwCMin R ∧
    (∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord
        (B.coordTarget (approxCycle pre β0) st.coord)) ≤ l0LeafEStepCMin R) := by
  intro β' before w
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(by omega) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(by omega)).coord = j := fun j => by
    have hj : j.val < steps.length := by omega
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(by omega),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hbeforeBox : ∀ j : Fin p, B.BoxFeas (before j) := fun j =>
    leaf_approxCycle_boxFeas (steps.take j.val) hβ0
      (fun s hs _ => hstepBox s (List.mem_of_mem_take hs))
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0LeafEpsCoordCMin_nonneg R
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0LeafEpsCoordCMin R := fun j => by
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val
    let st := steps[j.val]'(by omega)
    let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem (by omega))
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]
      unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0LeafDelta2CMin R := by
    unfold normSq vecSub l0LeafDelta2CMin
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (l0LeafEpsCoordCMin R)]; simp [hepsNN, hfinal_sub_w j]
  have hEw : B.obj β' - B.obj w ≤ l0LeafEwCMin R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord
        (B.coordTarget (approxCycle pre β0) st.coord)) ≤ l0LeafEStepCMin R := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  exact ⟨hlen, hnodup, hfinalBox, hbeforeBox, hbefore, hΔ2, hEw, hstepObj⟩

/-- **Full-Cycle Leaf Reciprocal Step at `ρ = 0` (`<= std3`):**
Works uniformly for EVERY leaf `a` (including degenerate/empty leaves with `B_a.boxDiamSq = 0`!). -/
theorem leaf_ccd_cycle_rho0_step {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 βstar : RVec p} (hβ0 : (leafBwenProb Pl0 a).BoxFeas β0)
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hstepBox : ∀ st ∈ steps,
      (leafBwenProb Pl0 a).lo st.coord ≤ st.value ∧ st.value ≤ (leafBwenProb Pl0 a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb Pl0 a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0LeafEpsCoordCMin (leafRegimeOf Pl0 Rg a))
    (_hDboxPos : 0 < Rg.D_box2) (hLpos : 0 < Rg.L) :
    let B_a := leafBwenProb Pl0 a
    let β' := approxCycle steps β0
    let h0 := B_a.obj β0 - B_a.obj βstar
    let h1 := B_a.obj β' - B_a.obj βstar
    B_a.BoxFeas β' ∧
    (l0LeafEwCMin Rg < h1 →
      h1 ≤ h0 - Rg.a_ccd * ratSq (h1 - l0LeafEwCMin Rg) + l0LeafEFloorRho0 Rg) := by
  intro B_a β' h0 h1
  let R_a := leafRegimeOf Pl0 Rg a
  obtain ⟨hlen, hnodup, hfinalBox, _, hbefore, hΔ2, hEw, hstepObj⟩ :=
    leaf_cycle_common R_a hcoords hacc hβ0 hstepBox hstepErr
  refine ⟨hfinalBox, fun hgt => ?_⟩
  have hD_le : finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) ≤ Rg.D_box2 := by
    unfold BwenBoxRegime.D_box2; refine finSum_le fun j => ?_
    dsimp only [B_a, leafBwenProb]; by_cases h0a : a j = .fixed0
    · simp only [h0a, ↓reduceIte]; rw [show (0 : Rat) - 0 = 0 by grind]
      rw [show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
      exact ratSq_nonneg (Pl0.hi j - Pl0.lo j)
    · simp only [h0a, ↓reduceIte]; exact Rat.le_refl
  by_cases hDa0 : finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) = 0
  · exfalso
    have heq : β' = βstar := funext fun j => by
      have hsq0 : ratSq (B_a.hi j - B_a.lo j) = 0 := by
        have h1 := finSum_le_of_nonneg_single (fun k => ratSq_nonneg (B_a.hi k - B_a.lo k)) j
        have h2 := ratSq_nonneg (B_a.hi j - B_a.lo j); grind
      have hhl : B_a.hi j = B_a.lo j := by have := (ratSq_eq_zero_iff _).mp hsq0; grind
      have hb1 := hfinalBox j; have hb2 := hstar j; grind
    have h1z : h1 = 0 := by dsimp only [h1]; rw [heq]; grind
    have hEwNN := l0LeafEwCMin_nonneg Rg; grind
  · have hDaPos : 0 < finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) := by
      have := finSum_nonneg (n := p) (fun j => ratSq_nonneg (B_a.hi j - B_a.lo j)); grind
    have hPath : actualStepSq steps β0 ≤
        (4 / R_a.cMin) * (B_a.obj β0 - B_a.obj β') + l0LeafEPathCMin R_a := by
      have hp := B_a.actualStepSq_le_of_step_slack R_a.hcMinPos R_a.hcurvLo
        (l0LeafEStepCMin_nonneg R_a) steps β0 hβ0
        (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
      rwa [hlen] at hp
    have hrec := (B_a.perturbed_ccd_cycle_reciprocal R_a.hcMinPos hLpos R_a.hLip hnodup hstar
      hDaPos (fun j => approxCycle (steps.take j.val) β0) hbefore hEw hPath).1 hgt
    have haLe : Rg.a_ccd ≤
        R_a.cMin / (8 * (p : Rat) * ratSq R_a.L *
          finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j))) := by
      unfold BwenBoxRegime.a_ccd
      have h8pL : 0 < 8 * (p : Rat) * ratSq Rg.L := by
        have hpPos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by have := Rg.hDims; omega)
        exact rat_mul_pos (rat_mul_pos (by decide) hpPos) (rat_mul_pos hLpos hLpos)
      have hdenLe : 8 * (p : Rat) * ratSq Rg.L *
          finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) ≤
          8 * (p : Rat) * ratSq Rg.L * Rg.D_box2 :=
        Rat.mul_le_mul_of_nonneg_left hD_le (Rat.le_of_lt h8pL)
      have hinv := rat_one_div_le_one_div (rat_mul_pos h8pL hDaPos) hdenLe
      have hm := Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_of_lt Rg.hcMinPos)
      have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
      rw [he1, he1] at hm; exact hm
    have hflLe : (R_a.cMin / 4) *
        (l0LeafEPathCMin R_a + 2 * normSq (vecSub β'
          (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j))) ≤
        l0LeafEFloorRho0 Rg := by
      have hΔ2' : normSq (vecSub β'
          (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j)) ≤
          l0LeafDelta2CMin Rg := hΔ2
      change (Rg.cMin / 4) * (l0LeafEPathCMin Rg + 2 * _) ≤
        (Rg.cMin / 4) * (l0LeafEPathCMin Rg + 2 * l0LeafDelta2CMin Rg)
      exact Rat.mul_le_mul_of_nonneg_left (by grind)
        (rat_div_nonneg (Rat.le_of_lt Rg.hcMinPos) (by decide : (0 : Rat) < 4))
    have hsqMul := Rat.mul_le_mul_of_nonneg_right haLe (ratSq_nonneg (h1 - l0LeafEwCMin Rg))
    have hrec' : h1 ≤ h0 -
        (R_a.cMin / (8 * (p : Rat) * ratSq R_a.L *
          finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)))) *
          ratSq (h1 - l0LeafEwCMin Rg) +
        (R_a.cMin / 4) * (l0LeafEPathCMin R_a + 2 * normSq (vecSub β'
          (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j))) := hrec
    grind

/-- **Full-Cycle Leaf Geometric Contraction at `ρ = 0` under Pure-BSS RSC (`<= std3`):** -/
theorem leaf_ccd_cycle_rsc_step {n p K : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec) (hK1 : 1 ≤ K) (hcard : nodeFixed1Count a ≤ K)
    {μK L_max : Rat} (hrsc : RestrictedStrongConvex Pl0 K μK)
    (hLnn : 0 ≤ L_max) (hL : ∀ j : Fin p, a j = .fixed1 → Pl0.colSq j ≤ L_max)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 βstar : RVec p} (hβ0 : (leafBwenProb Pl0 a).BoxFeas β0)
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hstepBox : ∀ st ∈ steps,
      (leafBwenProb Pl0 a).lo st.coord ≤ st.value ∧ st.value ≤ (leafBwenProb Pl0 a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb Pl0 a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0LeafEpsCoordCMin (leafRegimeOf Pl0 Rg a)) :
    let B_a := leafBwenProb Pl0 a
    let β' := approxCycle steps β0
    B_a.BoxFeas β' ∧
    B_a.obj β' - B_a.obj βstar ≤
      rscCycleFactorQ K μK L_max * (B_a.obj β0 - B_a.obj βstar) +
        l0LeafECycRsc Rg K μK L_max := by
  intro B_a β'
  let R_a := leafRegimeOf Pl0 Rg a
  obtain ⟨hlen, hnodup, hfinalBox, hbeforeBox, hbefore, hΔ2, hEw, hstepObj⟩ :=
    leaf_cycle_common R_a hcoords hacc hβ0 hstepBox hstepErr
  refine ⟨hfinalBox, ?_⟩
  have hcurvGeμ : ∀ j : Fin p, μK ≤ B_a.curv j := fun j => by
    let Sj : Fin p → Bool := fun k => k == j
    have hSjCnt : finCount Sj ≤ K := by
      have h1 : finCount Sj = 1 := by
        unfold finCount Sj
        have hfl := finSum_ite_bool_const (f := fun k : Fin p => k == j) (c := (1 : Rat))
        have heq : (fun k : Fin p => if (k == j) = true then (1 : Rat) else 0) =
            (fun k : Fin p => if k = j then (1 : Rat) else 0) :=
          funext fun k => by by_cases h : k = j <;> simp [h]
        rw [heq, finSum_ite_eq] at hfl
        have hnat : ((finCount (fun k : Fin p => k == j) : Nat) : Rat) = ((1 : Nat) : Rat) := by
          grind
        exact Rat.natCast_inj.mp hnat
      omega
    exact (rsc_colSq_ge_mu hrsc hSjCnt (beq_self_eq_true j)).2
  have hPath : actualStepSq steps β0 ≤
      (4 / μK) * (B_a.obj β0 - B_a.obj β') + l0LeafEPathRsc R_a μK := by
    have hp := B_a.actualStepSq_le_of_step_slack hrsc.1 hcurvGeμ
      (l0LeafEStepCMin_nonneg R_a) steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := l0_rsc_ccd_cycle_contraction Pl0 hrsc hLnn a hleaf hcard
    (fun j hj => hL j (by unfold leafSupportMask at hj; simpa using hj))
    hnodup hstar (fun j => approxCycle (steps.take j.val) β0)
    (fun j _ => leafBoxFeas_supportedOn Pl0 a hleaf (hbeforeBox j))
    (fun j _ => hbefore j) hEw hPath
  dsimp only at hcon
  let c := rscCycleRatioC K μK L_max
  have hcNN : 0 ≤ c := by
    dsimp only [c, rscCycleRatioC]
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by have := Rat.natCast_nonneg (a := K); grind) (Rat.natCast_nonneg (a := K)))
      (ratSq_nonneg L_max)) (rat_mul_pos hrsc.1 hrsc.1)
  have hcoefNN : 0 ≤ (K : Rat) * (K : Rat) * ratSq L_max / μK :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hrsc.1
  have hΔ2' : normSq (vecSub β'
      (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j)) ≤
      l0LeafDelta2CMin Rg := hΔ2
  have hnumLe := Rat.mul_le_mul_of_nonneg_left
    (by change l0LeafEPathRsc Rg μK + 4 * _ ≤ l0LeafEPathRsc Rg μK + 4 * l0LeafDelta2CMin Rg
        grind : l0LeafEPathRsc R_a μK + 4 * normSq (vecSub β'
        (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j)) ≤
      l0LeafEPathRsc Rg μK + 4 * l0LeafDelta2CMin Rg) hcoefNN
  have hEcycLe := rat_div_le_div_of_nonneg_right
    (by change l0LeafEwCMin Rg + _ ≤ l0LeafEwCMin Rg + _; grind :
      l0LeafEwCMin R_a + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
        (l0LeafEPathRsc R_a μK + 4 * normSq (vecSub β'
          (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j))) ≤
      l0LeafEwCMin Rg + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
        (l0LeafEPathRsc Rg μK + 4 * l0LeafDelta2CMin Rg)) (by grind : 0 < 1 + c)
  have hcon' : B_a.obj β' - B_a.obj βstar ≤
      rscCycleFactorQ K μK L_max * (B_a.obj β0 - B_a.obj βstar) +
        (l0LeafEwCMin R_a + ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
          (l0LeafEPathRsc R_a μK + 4 * normSq (vecSub β'
            (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j)))) / (1 + c) := hcon
  unfold l0LeafECycRsc; dsimp only [c] at hcon' hEcycLe ⊢; grind

/-- Geometric sweep induction step for `rscCycleFactorQ K μK L_max`. -/
theorem leaf_ccd_rsc_geom_step {K k : Nat} {μK L_max H0 E d0 d1 : Rat}
    (hμ : 0 < μK)
    (hPrev : d0 ≤ ratPow (rscCycleFactorQ K μK L_max) k * H0 +
      E / (1 - rscCycleFactorQ K μK L_max))
    (hStep : d1 ≤ rscCycleFactorQ K μK L_max * d0 + E) :
    d1 ≤ ratPow (rscCycleFactorQ K μK L_max) (k + 1) * H0 +
      E / (1 - rscCycleFactorQ K μK L_max) := by
  have ⟨hqNN, hqLt1⟩ := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμ
  let q := rscCycleFactorQ K μK L_max
  have hm := Rat.mul_le_mul_of_nonneg_left hPrev hqNN
  have h1qNe : 1 - q ≠ 0 := by grind
  have hident : q * (E / (1 - q)) + E = E / (1 - q) := by grind
  rw [ratPow_succ]; dsimp only [q] at hm hident ⊢; grind

/-! ## 3. Empty-Support Leaf Dual Step & `node_dual_lower` Tightness Math (`ρ = 0` Safe) -/

/-- Empty-support leaf (`∀ j, a j = .fixed0`) final dual step in `leaf_dual_lower` (zero `ρMin`). -/
theorem l0_empty_leaf_dual_final_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    (hL0 : L0ValidProb P lam0)
    {a : Fin P.p → NodeState} (ha0 : ∀ j : Fin P.p, a j = .fixed0)
    {θ : RVec P.n}
    {dfLo rBase rD : BitVec 64}
    (hdfF : f64IsFinite dfLo = true)
    (hBase : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dfLo) (unpackFloat .d 0#64)) rBase)
    (hD : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextDn rBase)) (unpackFloat .d 0#64)) rD)
    (hdfLo :
      let M_rh := l0LeafMrHat R
      let M_yt := (P.n : Rat) * R.M_y * M_rh
      let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
      let M_tt := (P.n : Rat) * ratSq M_rh
      let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
      let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
      let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
      let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
      dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat dfLo ∧
      (f64ValRat dfLo).abs ≤ M_df + dualFitErr) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    f64IsFinite (ivNextDn rBase) = true ∧ f64IsFinite (ivNextDn rD) = true ∧
    (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 ∧
    Pl0.nodeDualObj a θ - l0EmptyLeafDualFpErr R ≤ f64ValRat (ivNextDn rD) := by
  intro Pl0
  let M_rh := l0LeafMrHat R
  let M_yt := (P.n : Rat) * R.M_y * M_rh
  let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (P.n : Rat) * ratSq M_rh
  let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_base := M_df + dualFitErr
  let baseErr := dualFitErr + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : M_rh ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hMytNN : 0 ≤ M_yt := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN
  have hMttNN : 0 ≤ M_tt := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have h20nu : (P.n : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hnLe20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have h20ne : (P.n : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hnLe20 h1
      (c := -1050) (by omega)
  have hMyt634 : M_yt ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMy hnLe20 R.hNoOverflow.2.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN h1 hmrh414
      (c := 634) (by omega)
  have hMtt848 : M_tt ≤ pow2Z 848 := by
    have h1 := pow2Z_mul_le hmrhNN hmrhNN hmrh414 hmrh414 (c := 828) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 h1 (c := 848) (by omega)
  have hyt635 : M_yt + ytErr ≤ pow2Z 635 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMytNN
    have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 634 := by
      have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 633 by omega)
      have hb : pow2Z 634 = 2 * pow2Z 633 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h635 : pow2Z 635 = 2 * pow2Z 634 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 634; dsimp only [ytErr]; rw [h635]; grind
  have htt849 : M_tt + ttErr ≤ pow2Z 849 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMttNN
    have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 848 := by
      have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 847 by omega)
      have hb : pow2Z 848 = 2 * pow2Z 847 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h849 : pow2Z 849 = 2 * pow2Z 848 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 848; dsimp only [ttErr]; rw [h849]; grind
  have h4uH : 4 * u64 ≤ 1 / 2 := by
    rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hht850 : halfTtErr ≤ pow2Z 850 := by
    have httENN : 0 ≤ ttErr := Rat.mul_nonneg Rat.natCast_nonneg (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
      have := eta64_pos; grind)
    have hm := Rat.mul_le_mul_of_nonneg_right h4uH (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
    have he : 4 * eta64 ≤ pow2Z 849 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have h850 : pow2Z 850 = 2 * pow2Z 849 := by rw [← pow2Z_add_one]; rfl
    dsimp only [halfTtErr]; rw [h850]; grind
  have hMdf851 : M_df ≤ pow2Z 851 := by
    have ha := pow2Z_sum_le hyt635 (by have := pow2Z_pos 849; grind :
      (1 / 2) * (M_tt + ttErr) ≤ pow2Z 849) (k := 849) (c := 850) (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le ha hht850 (k := 850) (c := 851) (by omega) (by omega) (by omega)
    exact Rat.le_trans (by dsimp only [M_df]; grind) hb
  have hMdfNN : 0 ≤ M_df := by
    have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMytNN
      have := eta64_pos; grind : 0 ≤ 20 * u64 * M_yt + 20 * eta64)
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
      have := eta64_pos; grind : 0 ≤ 20 * u64 * M_tt + 20 * eta64)
    have h3 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
    have := eta64_pos; dsimp only [M_df, ytErr, ttErr, halfTtErr] at *; grind
  have hDfErr852 : dualFitErr ≤ pow2Z 852 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h4uH hMdfNN
    have he : 4 * eta64 ≤ pow2Z 850 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have h1 : ytErr + halfTtErr ≤ pow2Z 851 :=
      pow2Z_sum_le (by grind : ytErr ≤ pow2Z 635) hht850 (k := 850) (c := 851)
        (by omega) (by omega) (by omega)
    have h2 : 4 * u64 * M_df + 4 * eta64 ≤ pow2Z 851 := by
      have h851 : pow2Z 851 = 2 * pow2Z 850 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 850; rw [h851] at hMdf851 ⊢; grind
    have h852 : pow2Z 852 = 2 * pow2Z 851 := by rw [← pow2Z_add_one]; rfl
    dsimp only [dualFitErr]; rw [h852]; grind
  have hMbase853 : M_base ≤ pow2Z 853 :=
    pow2Z_sum_le hMdf851 hDfErr852 (k := 852) (c := 853) (by omega) (by omega) (by omega)
  have hBaseAbs : (f64ValRat dfLo + f64ValRat 0#64).abs ≤ M_base := by
    rw [f64ValRat_zero, show f64ValRat dfLo + 0 = f64ValRat dfLo by grind]; exact hdfLo.2
  have ⟨hbF, hbU, hbL⟩ := ivNextDn_fadd_tight hdfF f64IsFinite_zero hBase
    (Rat.le_trans hBaseAbs (Rat.le_trans hMbase853 (pow2Z_le_of_le (by omega))))
  rw [f64ValRat_zero, show f64ValRat dfLo + 0 = f64ValRat dfLo by grind] at hbU hbL
  have h4uBase := Rat.mul_le_mul_of_nonneg_left hdfLo.2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hMbaseNN : 0 ≤ M_base := Rat.le_trans (rat_abs_nonneg _) hdfLo.2
  have hBaseValAbs : (f64ValRat (ivNextDn rBase)).abs ≤ M_D := by
    have h4uNN := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMbaseNN
    have hdfENN : 0 ≤ dualFitErr := by
      have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMytNN
        have := eta64_pos; grind : 0 ≤ 20 * u64 * M_yt + 20 * eta64)
      have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
        have := eta64_pos; grind : 0 ≤ 20 * u64 * M_tt + 20 * eta64)
      have h3 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
      have h4 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMdfNN
      have := eta64_pos; dsimp only [dualFitErr, ytErr, ttErr, halfTtErr] at *; grind
    have := eta64_pos; have hb2 := hdfLo.2
    rw [rat_abs_le_iff] at hb2 ⊢; dsimp only [M_D, baseErr]; constructor <;> grind
  have hMD855 : M_D ≤ pow2Z 855 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h4uH hMbaseNN
    have he : 4 * eta64 ≤ pow2Z 852 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have h853 : pow2Z 853 = 2 * pow2Z 852 := by rw [← pow2Z_add_one]; rfl
    have h854 : pow2Z 854 = 2 * pow2Z 853 := by rw [← pow2Z_add_one]; rfl
    have h855 : pow2Z 855 = 2 * pow2Z 854 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 852; dsimp only [M_D, baseErr]; grind
  have hSubAbs : (f64ValRat (ivNextDn rBase) - f64ValRat 0#64).abs ≤ M_D := by
    rw [f64ValRat_zero, show f64ValRat (ivNextDn rBase) - 0 = f64ValRat (ivNextDn rBase) by grind]
    exact hBaseValAbs
  have ⟨hdF, hdU, hdL⟩ := ivNextDn_fsub_tight hbF f64IsFinite_zero hD
    (Rat.le_trans hSubAbs (Rat.le_trans hMD855 (pow2Z_le_of_le (by omega))))
  rw [f64ValRat_zero, show f64ValRat (ivNextDn rBase) - 0 = f64ValRat (ivNextDn rBase) by grind]
    at hdU hdL
  have h4uMD := Rat.mul_le_mul_of_nonneg_left hBaseValAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hDAbs1018 : (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 := by
    have hMDNN : 0 ≤ M_D := Rat.le_trans (rat_abs_nonneg _) hBaseValAbs
    have hm := Rat.mul_le_mul_of_nonneg_right h4uH hMDNN
    have he : 4 * eta64 ≤ pow2Z 855 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have h857 : pow2Z 857 = 4 * pow2Z 855 := by
      rw [show (857 : Int) = 856 + 1 by omega, pow2Z_add_one,
          show (856 : Int) = 855 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (857 : Int) ≤ 1018 by omega)
    have := pow2Z_pos 855
    rw [rat_abs_le_iff] at hBaseValAbs ⊢; constructor <;> grind
  have hNodeEq : Pl0.nodeDualObj a θ = dot P.y θ - (1 / 2) * normSq θ := by
    unfold L0BwenProb.nodeDualObj
    have h0 : finSum (fun j : Fin P.p => Pl0.nodeConjCoord j (a j) (Pl0.xtVec θ j)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        unfold L0BwenProb.nodeConjCoord; rw [ha0 j]), finSum_zero]
    change dot P.y θ - (1 / 2) * normSq θ - _ = _; rw [h0]; grind
  refine ⟨hbF, hdF, hDAbs1018, ?_⟩
  rw [hNodeEq]; unfold l0EmptyLeafDualFpErr
  dsimp only [M_rh, M_yt, ytErr, M_tt, ttErr, halfTtErr, M_df, dualFitErr,
    M_base, baseErr, M_D] at *
  grind

/-- Single `fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j])` step bound for
`bwen_l0_vsolv_node_dual_lower_comp_wp`. -/
theorem l0_node_dual_lam0_step {p j : Nat} {lam0 : RVec p} {a : Fin p → NodeState} {M_lam0 : Rat}
    (hpM : p ≤ l0VsolvMaxP) (hjLt : j < p)
    (hMl0 : 0 ≤ M_lam0) (hMl200 : M_lam0 ≤ pow2Z 200)
    (hlamNN : ∀ q : Fin p, 0 ≤ lam0 q) (hlamLe : ∀ q : Fin p, lam0 q ≤ M_lam0)
    (ha1 : a ⟨j, hjLt⟩ = .fixed1)
    {flLo : BitVec 64}
    (hflLo : rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0) -
      (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hflHi : f64ValRat flLo ≤ rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0)) :
    (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ pow2Z 950 ∧
    ∀ flN : BitVec 64,
      f64ValRat flLo + lam0 ⟨j, hjLt⟩ - 4 * u64 * (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs -
        4 * eta64 ≤ f64ValRat flN →
      f64ValRat flN ≤ f64ValRat flLo + lam0 ⟨j, hjLt⟩ →
      rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) -
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flN ∧
      f64ValRat flN ≤ rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) := by
  let M_l0s := (p : Rat) * M_lam0
  have hp12 : (p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hpM
  have hMlNN : 0 ≤ M_l0s := Rat.mul_nonneg Rat.natCast_nonneg hMl0
  have hMl212 : M_l0s ≤ pow2Z 212 :=
    pow2Z_mul_le Rat.natCast_nonneg hMl0 hp12 hMl200 (c := 212) (by omega)
  have hstep := rangeSum_step (Nat.zero_le _) hjLt (fun q => if a q = .fixed1 then lam0 q else 0)
  have hsumLe : rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) ≤ M_l0s := by
    unfold rangeSum M_l0s; rw [← finSum_const (n := p)]
    refine finSum_le fun q => by split <;> (try split) <;> grind [hlamLe q]
  have hsumNN : 0 ≤ rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) := by
    unfold rangeSum; exact finSum_nonneg fun q => by split <;> (try split) <;> grind [hlamNN q]
  have h8pu : 8 * (p : Rat) * u64 ≤ 1 / 2 := by
    have h8 : (8 : Rat) ≤ pow2Z 3 := by rw [pow2Z_3_eq]; exact Rat.le_refl
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg h8 hp12
      (c := 15) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := p); grind)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z (c := -38) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg_one ▸ pow2Z_le_of_le (by omega))
  have h8pe : (p : Rat) * (8 * eta64) ≤ pow2Z (-1060) := by
    have h8 : (8 : Rat) ≤ pow2Z 3 := by rw [pow2Z_3_eq]; exact Rat.le_refl
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 8) (Rat.le_of_lt eta64_pos) h8 eta64_le_pow2Z
      (c := -1072) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hp12 h1
      (c := -1060) (by omega)
  have hjLe : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hjLt)
  have herrNN : 0 ≤ 8 * u64 * M_l0s + 8 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hMlNN
    have := eta64_pos; grind
  have hjErrLe : (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ (1 / 2) * M_l0s + pow2Z (-1060) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLe herrNN
    have h2 := Rat.mul_le_mul_of_nonneg_right h8pu hMlNN
    grind
  have hAbs : (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ (3 / 2) * M_l0s + pow2Z (-1060) := by
    simp only [ha1, ↓reduceIte] at hstep
    rw [rat_abs_le_iff]; constructor <;> grind
  have h950 : (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ pow2Z 950 := by
    have h1 : (3 / 2) * M_l0s ≤ pow2Z 213 := by
      have h213 : pow2Z 213 = 2 * pow2Z 212 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 212; grind
    have h2 := pow2Z_sum_le h1 (pow2Z_le_of_le (show (-1060 : Int) ≤ 213 by omega))
      (k := 213) (c := 214) (by omega) (by omega) (by omega)
    exact Rat.le_trans hAbs (Rat.le_trans h2 (pow2Z_le_of_le (by omega)))
  refine ⟨h950, fun flN hGe hLe => ?_⟩
  have h4uAbs := Rat.mul_le_mul_of_nonneg_left hAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4ue : 4 * u64 * pow2Z (-1060) ≤ eta64 := by
    rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  rw [hstep, hcast]; simp only [ha1, ↓reduceIte]
  have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMlNN
  have := eta64_pos; dsimp only [M_l0s] at *; constructor <;> grind

/-- Final `base_lo = f64_add_lo(dual_fit_lo, fixed_lam0_lo)` and
`D_lo = f64_sub_lo(base_lo, conj_hi)` bounds for `bwen_l0_vsolv_node_dual_lower_comp_wp`! -/
theorem l0_node_dual_final_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {a : Fin P.p → NodeState} (hleaf : ∀ j : Fin P.p, a j ≠ .undec)
    {θ : RVec P.n} (hθBd : ∀ i : Fin P.n, (θ i).abs ≤ R.M_rHat)
    {dualFitLo flLo cjHi : BitVec 64}
    (hdfUb : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot P.y θ - (1 / 2) * normSq θ - 80 * ((P.n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64)
    (hflLo : finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      (P.p : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hflHi : f64ValRat flLo ≤ finSum (fun q => if a q = .fixed1 then lam0 q else 0))
    (hcjLo :
      let B_a := leafBwenProb (toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv) a
      finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) ≤ f64ValRat cjHi)
    (hcjUb :
      let B_a := leafBwenProb (toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv) a
      f64ValRat cjHi ≤ finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) +
        (P.p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64)) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ baseLo : BitVec 64,
      f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat cjHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat baseLo - f64ValRat cjHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat cjHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat cjHi →
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj a θ - l0NodeDualFpErr R M_lam0 ≤ f64ValRat dLo := by
  intro Pl0
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 R a
  let M_l0s := (P.p : Rat) * M_lam0
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp12 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  have hMr422 := regime_M_rHat_le_422 R
  have hMdfitNN := R.M_dfit_nonneg
  have hMconjNN := R.M_conj_nonneg
  have hδcNN := R.δ_conj_nonneg
  have hMlNN : 0 ≤ M_l0s := Rat.mul_nonneg Rat.natCast_nonneg hBaseReg.1
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    unfold BwenBoxRegime.M_dfit
    have h1 := pow2Z_mul_le R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMr422 (c := 622) (by omega)
    have h2 : ratSq R.M_rHat ≤ pow2Z 844 :=
      pow2Z_mul_le R.M_rHat_nonneg R.M_rHat_nonneg hMr422 hMr422 (c := 844) (by omega)
    have h3 := pow2Z_sum_le h1 h2 (k := 844) (c := 845) (by omega) (by omega) (by omega)
    have hnn : 0 ≤ R.M_y * R.M_rHat + ratSq R.M_rHat := by
      have := Rat.mul_nonneg R.hMy R.M_rHat_nonneg; have := ratSq_nonneg R.M_rHat; grind
    exact pow2Z_mul_le (Rat.natCast_nonneg (a := P.n)) hnn hn20 h3 (c := 866) (by omega)
  have hMconj868 : R.M_conj ≤ pow2Z 868 := by
    unfold BwenBoxRegime.M_conj
    have h1 := pow2Z_mul_le (Rat.natCast_nonneg (a := P.n)) R.hMX hn20 R.hNoOverflow.1
      (c := 220) (by omega)
    have hMdv : R.M_dual_v ≤ pow2Z 642 :=
      pow2Z_mul_le (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.M_rHat_nonneg h1 hMr422
        (c := 642) (by omega)
    have h2 := pow2Z_sum_le hMdv R.hNoOverflow.2.2.2.1 (k := 642) (c := 643)
      (by omega) (by omega) (by omega)
    have h3 := pow2Z_mul_le R.hMβ
      (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
      R.hNoOverflow.2.2.1 h2 (c := 843) (by omega)
    have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by omega)
    have h4 := pow2Z_mul_le R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
      (c := 600) (by omega)
    have h5 := pow2Z_sum_le h3 h4 (k := 843) (c := 844) (by omega) (by omega) (by omega)
    have hnn : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β := by
      have := Rat.mul_nonneg R.hMβ
        (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
      have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
    exact pow2Z_mul_le (Rat.natCast_nonneg (a := P.p)) hnn hp12 h5 (c := 868) (by omega)
  have hMl212 : M_l0s ≤ pow2Z 212 :=
    pow2Z_mul_le Rat.natCast_nonneg hBaseReg.1 hp12 hBaseReg.2.1 (c := 212) (by omega)
  have hSumFlLe : finSum (fun q => if a q = .fixed1 then lam0 q else 0) ≤ M_l0s := by
    unfold M_l0s; rw [← finSum_const (n := P.p)]
    exact finSum_le fun q => by split; exact hBaseReg.2.2 q; exact hBaseReg.1
  have hSumFlNN : 0 ≤ finSum (fun q => if a q = .fixed1 then lam0 q else 0) :=
    finSum_nonneg fun q => by split; exact (hL0.2.2.2 q).2.2; exact Rat.le_refl
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 / 2 := by
    have h8 : (8 : Rat) ≤ pow2Z 3 := by rw [pow2Z_3_eq]; exact Rat.le_refl
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg h8 hp12
      (c := 15) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z (c := -38) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg_one ▸ pow2Z_le_of_le (by omega))
  have hflAbs : (f64ValRat flLo).abs ≤ (3 / 2) * M_l0s + 8 * (P.p : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h8pu hMlNN
    have hpeNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff]; constructor <;> grind
  have hBaseSumAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      4 * R.M_dfit + (3 / 2) * M_l0s + 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have ht := rat_abs_add_le (f64ValRat dualFitLo) (f64ValRat flLo)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
  have h80e : 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 ≤ pow2Z 860 := by
    have hnp : (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 22 := by
      have hp20 : (P.p : Rat) ≤ pow2Z 20 := Rat.le_trans hp12 (pow2Z_le_of_le (by omega))
      have h120 : (1 : Rat) ≤ pow2Z 20 := pow2Z_zero ▸ pow2Z_le_of_le (by omega)
      have h22 : pow2Z 22 = 4 * pow2Z 20 := by
        rw [show (22 : Int) = 21 + 1 by omega, pow2Z_add_one,
            show (21 : Int) = 20 + 1 by omega, pow2Z_add_one]; grind
      have := pow2Z_pos 20; grind
    have h80 : (80 : Rat) ≤ pow2Z 7 := by
      rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, pow2Z_ofNat_eq 7]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 80)
      (by have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind)
      h80 hnp (c := 29) (by omega)
    exact Rat.le_trans (pow2Z_mul_le
      (by have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z (c := -1046) (by omega))
      (pow2Z_le_of_le (by omega))
  have hBase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 := by
    have h1 : 4 * R.M_dfit ≤ pow2Z 868 := by
      have h868 : pow2Z 868 = 4 * pow2Z 866 := by
        rw [show (868 : Int) = 867 + 1 by omega, pow2Z_add_one,
            show (867 : Int) = 866 + 1 by omega, pow2Z_add_one]; grind
      grind
    have h2 : (3 / 2) * M_l0s ≤ pow2Z 868 := by
      have h213 : pow2Z 213 = 2 * pow2Z 212 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 212
      exact Rat.le_trans (by grind : (3 / 2) * M_l0s ≤ pow2Z 213) (pow2Z_le_of_le (by omega))
    have h3 := pow2Z_sum_le h1 h2 (k := 868) (c := 869) (by omega) (by omega) (by omega)
    have h4 := pow2Z_sum_le h3 h80e (k := 869) (c := 870) (by omega) (by omega) (by omega)
    exact Rat.le_trans hBaseSumAbs (Rat.le_trans h4 (pow2Z_le_of_le (by omega)))
  refine ⟨hBase950, fun baseLo hbGe hbLe => ?_⟩
  have h4u8 : 4 * u64 ≤ (1 : Rat) / 8 := by
    rw [four_u64_eq]
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h8]; exact pow2Z_le_of_le (by omega)
  have h4uB := Rat.mul_le_mul_of_nonneg_left hBaseSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hbaseAbs : (f64ValRat baseLo).abs ≤
      5 * R.M_dfit + 2 * M_l0s + 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have hnpGe1 : (1 : Rat) ≤ (P.n : Rat) + (P.p : Rat) + 1 := by
      have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind
    have hnpNN : 0 ≤ ((P.n : Rat) + (P.p : Rat) + 1) * eta64 :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt eta64_pos)
    have he1 := Rat.mul_le_mul_of_nonneg_right hnpGe1 (Rat.le_of_lt eta64_pos)
    have h4uBound : 4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
        (1 / 8) * (4 * R.M_dfit + (3 / 2) * M_l0s +
          80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) :=
      Rat.le_trans h4uB (Rat.mul_le_mul_of_nonneg_right h4u8 (by grind))
    rw [rat_abs_le_iff] at hBaseSumAbs ⊢; constructor <;> grind
  have hConjAbs : (finSum fun q => B_a.conjCoord q (B_a.xtVec θ q)).abs ≤ R.M_conj := by
    have h1 := finSum_abs_le_l1 (fun q => B_a.conjCoord q (B_a.xtVec θ q)); unfold l1Norm at h1
    have h2 : finSum (fun q => (B_a.conjCoord q (B_a.xtVec θ q)).abs) ≤
        finSum (fun _ : Fin P.p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
      refine finSum_le fun q => ?_
      obtain ⟨z, ⟨hz1, hz2⟩, hv⟩ := B_a.conjCoord_attained q (B_a.xtVec θ q)
      have hzAbs : z.abs ≤ R.M_β := by
        have ⟨hloq, hhiq⟩ := R_a.hbox q
        change (B_a.lo q).abs ≤ R.M_β at hloq; change (B_a.hi q).abs ≤ R.M_β at hhiq
        rw [rat_abs_le_iff] at hloq hhiq ⊢; grind
      have hxtAbs : (B_a.xtVec θ q).abs ≤ R.M_dual_v := by
        unfold BwenProblem.xtVec dot BwenProblem.col BwenBoxRegime.M_dual_v
        have hfl1 := finSum_abs_le_l1 (fun i : Fin P.n => B_a.X i q * θ i); unfold l1Norm at hfl1
        refine Rat.le_trans hfl1 ?_
        have hc : (P.n : Rat) * R.M_X * R.M_rHat = (P.n : Rat) * (R.M_X * R.M_rHat) := by grind
        rw [hc, ← finSum_const (n := P.n)]
        refine finSum_le fun i => ?_; rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R_a.hX i q) (hθBd i)
      have hpenAbs : (B_a.penCoord q z).abs ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
        unfold BwenProblem.penCoord ratPosPart ratNegPart
        have hpNN : 0 ≤ B_a.lamPos q * (if 0 ≤ z then z else 0) +
            B_a.lamNeg q * (if z ≤ 0 then -z else 0) + (B_a.rho q / 2) * ratSq z := by
          have := Rat.mul_nonneg (R_a.hlamNN q).1 (by split <;> grind : 0 ≤ if 0 ≤ z then z else 0)
          have := Rat.mul_nonneg (R_a.hlamNN q).2 (by split <;> grind : 0 ≤ if z ≤ 0 then -z else 0)
          have := Rat.mul_nonneg (rat_div_nonneg (B_a.hrho q) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg z); grind
        rw [rat_abs_eq, ite_eq_left hpNN]
        have hlamQ : B_a.lamPos q ≤ R.M_lam ∧ B_a.lamNeg q ≤ R.M_lam := R_a.hlam q
        have hrhoQ : B_a.rho q ≤ R.M_ρ := R_a.hrhoHi q
        have hlin : B_a.lamPos q * (if 0 ≤ z then z else 0) +
            B_a.lamNeg q * (if z ≤ 0 then -z else 0) ≤ R.M_lam * R.M_β := by
          rw [rat_abs_le_iff] at hzAbs; by_cases hz0 : 0 ≤ z
          · rw [ite_eq_left hz0, show (if z ≤ 0 then -z else 0) = 0 by split <;> grind]
            have := rat_mul_le_mul (R_a.hlamNN q).1 hz0 hlamQ.1 hzAbs.2; grind
          · rw [ite_eq_right hz0, ite_eq_left (by grind : z ≤ 0)]
            have := rat_mul_le_mul (R_a.hlamNN q).2 (by grind : 0 ≤ -z) hlamQ.2
              (by grind : -z ≤ R.M_β)
            grind
        have hq : (B_a.rho q / 2) * ratSq z ≤ R.M_ρ * ratSq R.M_β := by
          have hsq : ratSq z ≤ ratSq R.M_β :=
            rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact hzAbs)
          have h1 := rat_mul_le_mul (B_a.hrho q) (ratSq_nonneg z) hrhoQ hsq
          have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
        grind
      have hvzAbs : (B_a.xtVec θ q * z).abs ≤ R.M_dual_v * R.M_β := by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxtAbs hzAbs
      have ht := rat_abs_add_le (B_a.xtVec θ q * z) (-B_a.penCoord q z)
      rw [rat_abs_neg, show B_a.xtVec θ q * z + -B_a.penCoord q z =
        B_a.xtVec θ q * z - B_a.penCoord q z by grind] at ht
      rw [hv]; grind
    rw [finSum_const] at h2; unfold BwenBoxRegime.M_conj; grind
  have h16pu : 16 * (P.p : Rat) * u64 ≤ 1 := by
    have h16 : (16 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; exact Rat.le_refl
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 16) Rat.natCast_nonneg h16 hp12
      (c := 16) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z (c := -37) (by omega)
    exact Rat.le_trans h2 (pow2Z_zero ▸ pow2Z_le_of_le (by omega))
  have hcjAbs : (f64ValRat cjHi).abs ≤
      2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h16pu hMconjNN
    have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hδcNN
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hConjAbs ⊢; constructor <;> grind
  have hSubAbs : (f64ValRat baseLo - f64ValRat cjHi).abs ≤
      5 * R.M_dfit + 2 * M_l0s + 2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj +
      112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have ht := rat_abs_add_le (f64ValRat baseLo) (-f64ValRat cjHi)
    rw [rat_abs_neg, show f64ValRat baseLo + -f64ValRat cjHi =
      f64ValRat baseLo - f64ValRat cjHi by grind] at ht
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hpδc860 : (P.p : Rat) * R.δ_conj ≤ pow2Z 860 := by
    have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
    have h1 := pow2Z_mul_le hnNN R.hMX hn20 R.hNoOverflow.1 (c := 220) (by omega)
    have hMdv642 : R.M_dual_v ≤ pow2Z 642 :=
      pow2Z_mul_le (Rat.mul_nonneg hnNN R.hMX) R.M_rHat_nonneg h1 hMr422 (c := 642) (by omega)
    have hδdv : R.δ_dual_v ≤ pow2Z 617 := by
      unfold BwenBoxRegime.δ_dual_v
      have h64 : (64 : Rat) ≤ pow2Z 6 := by rw [pow2Z_6_eq]; exact Rat.le_refl
      have ha1 := pow2Z_mul_le hnNN (Rat.mul_nonneg hnNN R.hMX) hn20 h1 (c := 240) (by omega)
      have ha2 := pow2Z_mul_le (Rat.mul_nonneg hnNN (Rat.mul_nonneg hnNN R.hMX)) R.M_rHat_nonneg
        ha1 hMr422 (c := 662) (by omega)
      have ha3 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 64) (Rat.le_of_lt u64_pos) h64
        u64_le_pow2Z (c := -47) (by omega)
      have hT1 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 64 * u64)
        (Rat.mul_nonneg (Rat.mul_nonneg hnNN (Rat.mul_nonneg hnNN R.hMX)) R.M_rHat_nonneg)
        ha3 ha2 (c := 615) (by omega)
      have hb1 := pow2Z_sum_le R.hNoOverflow.1 hMr422 (k := 422) (c := 423)
        (by omega) (by omega) (by omega)
      have hb2 := pow2Z_sum_le hb1 (pow2Z_zero ▸ pow2Z_le_of_le (show (0 : Int) ≤ 423 by omega))
        (k := 423) (c := 424) (by omega) (by omega) (by omega)
      have hXmrNN : 0 ≤ R.M_X + R.M_rHat + 1 := by
        have := R.hMX; have := R.M_rHat_nonneg; grind
      have hb3 := pow2Z_mul_le hXmrNN (Rat.le_of_lt (pow2Z_pos (-537))) hb2 Rat.le_refl
        (c := -113) (by omega)
      have h128 : (128 : Rat) ≤ pow2Z 7 := by
        rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, pow2Z_ofNat_eq 7]; decide
      have hb4 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt u64_pos) h128
        u64_le_pow2Z (c := -46) (by omega)
      have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
        pow2Z_mul_le hnNN hnNN hn20 hn20 (c := 40) (by omega)
      have hb5 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 128 * u64)
        (Rat.mul_nonneg hnNN hnNN) hb4 hn2 (c := -6) (by omega)
      have hT2 := pow2Z_mul_le
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 128 * u64) (Rat.mul_nonneg hnNN hnNN))
        (Rat.mul_nonneg hXmrNN (Rat.le_of_lt (pow2Z_pos (-537)))) hb5 hb3 (c := -119) (by omega)
      have hT3 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 64)
        (Rat.mul_nonneg hnNN (Rat.le_of_lt eta64_pos)) h64
        (pow2Z_mul_le hnNN (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z (c := -1055) (by omega))
        (c := -1049) (by omega)
      have h12 := pow2Z_sum_le hT1 hT2 (k := 615) (c := 616) (by omega) (by omega) (by omega)
      have h123 := pow2Z_sum_le h12 hT3 (k := 616) (c := 617) (by omega) (by omega) (by omega)
      have hT1' : 64 * (P.n : Rat) * (P.n : Rat) * u64 * R.M_X * R.M_rHat =
          64 * u64 * ((P.n : Rat) * ((P.n : Rat) * R.M_X) * R.M_rHat) := by grind
      have hT2' : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
          128 * u64 * ((P.n : Rat) * (P.n : Rat)) * ((R.M_X + R.M_rHat + 1) * pow2Z (-537)) := by
        grind
      have hT3' : 64 * (P.n : Rat) * eta64 = 64 * ((P.n : Rat) * eta64) := by grind
      rw [hT1', hT2', hT3']; exact h123
    have hδc840 : R.δ_conj ≤ pow2Z 840 := by
      unfold BwenBoxRegime.δ_conj
      have hT1 := pow2Z_mul_le (by have := R.hMβ; grind : 0 ≤ 4 * R.M_β) R.δ_dual_v_nonneg
        (pow2Z_mul_le (by decide : (0 : Rat) ≤ 4) R.hMβ (by rw [pow2Z_2_eq]; exact Rat.le_refl)
          R.hNoOverflow.2.2.1 (c := 202) (by omega))
        hδdv (c := 819) (by omega)
      have h2a := pow2Z_sum_le hMdv642 R.hNoOverflow.2.2.2.1 (k := 642) (c := 643)
        (by omega) (by omega) (by omega)
      have h2b := pow2Z_mul_le R.hMβ
        (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
        R.hNoOverflow.2.2.1 h2a (c := 843) (by omega)
      have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
        pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by omega)
      have h2c := pow2Z_mul_le R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
        (c := 600) (by omega)
      have h2d := pow2Z_sum_le h2b h2c (k := 843) (c := 844) (by omega) (by omega) (by omega)
      have h128u : 128 * u64 ≤ pow2Z (-46) := by
        have h128 : (128 : Rat) ≤ pow2Z 7 := by
          rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, pow2Z_ofNat_eq 7]; decide
        exact pow2Z_mul_le (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt u64_pos) h128
          u64_le_pow2Z (c := -46) (by omega)
      have hT2 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 128 * u64)
        (by have := Rat.mul_nonneg R.hMβ
              (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
            have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind) h128u h2d
        (c := 798) (by omega)
      have h3a := pow2Z_sum_le R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.2.2.1 (k := 200) (c := 201)
        (by omega) (by omega) (by omega)
      have h3b := pow2Z_sum_le h3a (pow2Z_zero ▸ pow2Z_le_of_le (show (0 : Int) ≤ 201 by omega))
        (k := 201) (c := 202) (by omega) (by omega) (by omega)
      have h128e : 128 * eta64 ≤ pow2Z (-1068) := by
        have h128 : (128 : Rat) ≤ pow2Z 7 := by
          rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, pow2Z_ofNat_eq 7]; decide
        exact pow2Z_mul_le (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt eta64_pos) h128
          eta64_le_pow2Z (c := -1068) (by omega)
      have hT3 := pow2Z_mul_le (by have := R.hMβ; have := R.hMρ; grind : 0 ≤ R.M_β + R.M_ρ + 1)
        (by have := eta64_pos; grind : 0 ≤ 128 * eta64) h3b h128e (c := -866) (by omega)
      have hT4 : 128 * pow2Z (-870) ≤ pow2Z (-863) := by
        have h128 : (128 : Rat) ≤ pow2Z 7 := by
          rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, pow2Z_ofNat_eq 7]; decide
        exact pow2Z_mul_le (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt (pow2Z_pos (-870))) h128
          Rat.le_refl (c := -863) (by omega)
      have ha := pow2Z_sum_le hT1 hT2 (k := 819) (c := 820) (by omega) (by omega) (by omega)
      have hb := pow2Z_sum_le hT3 hT4 (k := -863) (c := -862) (by omega) (by omega) (by omega)
      have hc := pow2Z_sum_le ha hb (k := 820) (c := 821) (by omega) (by omega) (by omega)
      have hT3' : 128 * (R.M_β + R.M_ρ + 1) * eta64 = (R.M_β + R.M_ρ + 1) * (128 * eta64) := by
        grind
      rw [hT3']; exact Rat.le_trans (by grind : _ ≤ _ + _)
        (Rat.le_trans hc (pow2Z_le_of_le (by omega)))
    exact pow2Z_mul_le (Rat.natCast_nonneg (a := P.p)) hδcNN hp12 hδc840 (c := 860) (by omega)
  have hSub950 : (f64ValRat baseLo - f64ValRat cjHi).abs ≤ pow2Z 950 := by
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h212 : pow2Z 212 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h860 : pow2Z 860 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h872 : pow2Z 872 = 16 * pow2Z 868 := by
      rw [show (872 : Int) = 871 + 1 by omega, pow2Z_add_one,
          show (871 : Int) = 870 + 1 by omega, pow2Z_add_one,
          show (870 : Int) = 869 + 1 by omega, pow2Z_add_one,
          show (869 : Int) = 868 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (872 : Int) ≤ 950 by omega)
    have h112 : 112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 ≤ 2 * pow2Z 860 := by
      have hnpNN : 0 ≤ (P.n : Rat) + (P.p : Rat) + 1 := by
        have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind
      have := Rat.mul_nonneg hnpNN (Rat.le_of_lt eta64_pos)
      grind
    have := pow2Z_pos 868; grind
  refine ⟨hSub950, fun dLo hdGe hdLe => ?_⟩
  have hDAbs1018 : (f64ValRat dLo).abs ≤ pow2Z 1018 := by
    have hm := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hSub950 (by have := u64_pos; grind : 0 ≤ 4 * u64))
      (Rat.mul_le_mul_of_nonneg_right h4u8 (Rat.le_trans (rat_abs_nonneg _) hSub950))
    have he : 4 * eta64 ≤ pow2Z 950 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have h952 : pow2Z 952 = 4 * pow2Z 950 := by
      rw [show (952 : Int) = 951 + 1 by omega, pow2Z_add_one,
          show (951 : Int) = 950 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (952 : Int) ≤ 1018 by omega)
    have := pow2Z_pos 950
    rw [rat_abs_le_iff] at hSub950 ⊢; constructor <;> grind
  have hNodeEq : Pl0.nodeDualObj a θ =
      dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) := by
    unfold L0BwenProb.nodeDualObj
    have hc : finSum (fun q : Fin P.p => Pl0.nodeConjCoord q (a q) (Pl0.xtVec θ q)) =
        finSum (fun q : Fin P.p => B_a.conjCoord q (B_a.xtVec θ q)) -
        finSum (fun q : Fin P.p => if a q = .fixed1 then lam0 q else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun q => ?_
      unfold L0BwenProb.nodeConjCoord
      cases ha : a q with
      | undec => exact absurd ha (hleaf q)
      | fixed1 =>
        have hxt : B_a.xtVec θ q = Pl0.xtVec θ q := rfl
        have hcc : B_a.conjCoord q (Pl0.xtVec θ q) = Pl0.conjCoord q (Pl0.xtVec θ q) := by
          unfold BwenProblem.conjCoord BwenProblem.penCoord; dsimp only [B_a, leafBwenProb]
          simp only [ha, reduceCtorEq, ↓reduceIte]
        rw [hxt, hcc]; simp only [↓reduceIte]; rfl
      | fixed0 =>
        have hcc0 : B_a.conjCoord q (B_a.xtVec θ q) = 0 := by
          obtain ⟨z, hz, hv⟩ := B_a.conjCoord_attained q (B_a.xtVec θ q)
          dsimp only [B_a, leafBwenProb] at hz; simp only [ha, ↓reduceIte] at hz
          rw [hv, show z = 0 by grind]; unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
          simp; grind
        rw [hcc0]; simp; grind
    change dot P.y θ - (1 / 2) * normSq θ - _ = _; rw [hc]; grind
  refine ⟨hDAbs1018, ?_⟩
  have h4uS := Rat.mul_le_mul_of_nonneg_left hSubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uδ := Rat.mul_le_mul_of_nonneg_right h4u8
    (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hδcNN; grind :
      0 ≤ (3 / 2) * (P.p : Rat) * R.δ_conj)
  have h4uE1 := Rat.mul_le_mul_of_nonneg_right h4u8
    (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p)
      grind : 0 ≤ 80 * ((P.n : Rat) + (P.p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have h4uE2 := Rat.mul_le_mul_of_nonneg_right h4u8
    (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p)
      grind : 0 ≤ 112 * ((P.n : Rat) + (P.p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have hEmpNN := l0EmptyLeafDualFpErr_nonneg R
  have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfitNN
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) h1
  have h3 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h3
  have h5 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMlNN
  have h6 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h5
  have h7 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
  have h8 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
  have h9 := eta64_pos
  rw [hNodeEq]; unfold l0NodeDualFpErr BwenBoxRegime.E_dual_lo
  dsimp only [M_l0s] at *; grind

/-! ## 4. Outward-Rounded Leaf Gap Closure (`ρ = 0` Box, `ρ = 0` RSC, & `K`-FP Floor Bridge) -/

private theorem l0_outward_gap_of_exact_margin {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {M_lam0 tol P_ex D_ex P_hi bestPHi D_lo gap_hi : Rat}
    (hMl : 0 ≤ M_lam0) (hBase : l0RelaxedCertBase R M_lam0 < tol)
    (hExact : P_ex - D_ex ≤ l0RelaxedDualMargin R M_lam0 tol)
    (hPHi : P_hi ≤ P_ex + l0LeafPrimalFpErr R M_lam0)
    (hDLo : D_ex - l0NodeDualFpErr R M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  have h1u : 0 < 1 + 4 * u64 := by have := u64_pos; grind
  have hPrNN := l0LeafPrimalFpErr_nonneg R hMl
  have hDuNN : 0 ≤ l0NodeDualFpErr R M_lam0 :=
    Rat.le_trans (l0EmptyLeafDualFpErr_nonneg R) (l0NodeDualFpErr_ge_empty R hMl)
  by_cases hle : bestPHi ≤ D_lo
  · have hg := hGap.1 hle
    have hmul := Rat.mul_nonneg (Rat.le_of_lt h1u) (by grind : 0 ≤ l0LeafPrimalFpErr R M_lam0 +
      l0NodeDualFpErr R M_lam0)
    unfold l0RelaxedCertBase at hBase; grind
  · have hg := hGap.2 (by grind)
    have hdiff : bestPHi - D_lo ≤ l0RelaxedDualMargin R M_lam0 tol +
        l0LeafPrimalFpErr R M_lam0 + l0NodeDualFpErr R M_lam0 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hdiff (Rat.le_of_lt h1u)
    have hcancel : (1 + 4 * u64) * l0RelaxedDualMargin R M_lam0 tol =
        tol - l0RelaxedCertBase R M_lam0 := by
      unfold l0RelaxedDualMargin
      have hne : 1 + 4 * u64 ≠ 0 := by grind
      grind
    unfold l0RelaxedCertBase at hcancel; grind

/-- **Regime (a): `ρ = 0` Finite-Box `O(1/K)` Outward-Rounded Leaf Gap Closure (`<= std3`):** -/
theorem l0_leaf_gap_closes_rho0_box {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec)
    {M_lam0 tol P_hi bestPHi D_lo gap_hi : Rat}
    (hMl : 0 ≤ M_lam0)
    {βstar β : RVec p} {θ : RVec n}
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb Pl0 a).BoxFeas γ →
      (leafBwenProb Pl0 a).obj βstar ≤ (leafBwenProb Pl0 a).obj γ)
    (hβ : (leafBwenProb Pl0 a).BoxFeas β)
    (hBase : l0RelaxedCertBase Rg M_lam0 < tol)
    (hPrim : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      l0BoxPrimalTarget Rg M_lam0 tol)
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb Pl0 a).res β i).abs ≤ l0LeafDeltaR0 Rg)
    (hPHi : P_hi ≤ Pl0.primalL0Obj β + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo : Pl0.nodeDualObj a θ - l0NodeDualFpErr Rg M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  let η := l0RelaxedDualMargin Rg M_lam0 tol
  have h1u : 0 < 1 + 4 * u64 := by have := u64_pos; grind
  have hηPos : 0 < η := rat_div_pos (by grind) h1u
  have hresSq : normSq (vecSub θ ((leafBwenProb Pl0 a).res β)) ≤ l0LeafResErrSq Rg := by
    unfold normSq vecSub l0LeafResErrSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hδNN : 0 ≤ l0LeafDeltaR0 Rg := by
      unfold l0LeafDeltaR0
      have := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 4 * (p : Rat)) (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
      have := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 4 * (p : Rat)) (Rat.le_of_lt eta64_pos); grind
    rw [rat_abs_eq (l0LeafDeltaR0 Rg), ite_eq_left hδNN]; exact hθErr i
  have hDS_le : (leafBwenProb Pl0 a).boxDiamSq ≤ Rg.D_box2 := by
    unfold BwenProblem.boxDiamSq BwenBoxRegime.D_box2; refine finSum_le fun j => ?_
    dsimp only [leafBwenProb]; by_cases h0 : a j = .fixed0
    · simp only [h0, ↓reduceIte]; rw [show (0 : Rat) - 0 = 0 by grind]
      rw [show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
      exact ratSq_nonneg (Pl0.hi j - Pl0.lo j)
    · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  have hFS_le : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤ Rg.F_X2 := by
    have h1 : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
        Pl0.toBwenProblem.frobSq := by
      unfold BwenProblem.frobSq; refine finSum_le fun j => ?_
      by_cases h1 : a j = .fixed1
      · simp [h1]
      · simp [h1, BwenProblem.colSq, normSq_nonneg]
    exact Rat.le_trans h1 Rg.frobSq_le_F_X2
  have hFS_nn : 0 ≤ finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) :=
    finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1
      · simp only [h1, ↓reduceIte]; exact normSq_nonneg _
      · simp only [h1, ↓reduceIte]; exact Rat.le_refl
  have hDF_le : (leafBwenProb Pl0 a).boxDiamSq *
      finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
      Rg.D_box2 * Rg.F_X2 :=
    rat_mul_le_mul (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn hDS_le hFS_le
  have hDF_div := rat_div_le_div_of_nonneg_right hDF_le hηPos
  have hdenPos : 0 < 3 + 4 * Rg.D_box2 * Rg.F_X2 / η := by
    have := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.mul_nonneg (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn)) hηPos
    grind
  have hPrimNN : 0 ≤ l0BoxPrimalTarget Rg M_lam0 tol := by
    have := hmin β hβ; grind
  have hResNN : 0 ≤ l0LeafResErrSq Rg :=
    Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hExact := l0_rsc_leaf_dual_gap_closes Pl0 a hleaf hstar hmin hβ θ hηPos hPrim hresSq (by
    have hm1 := Rat.mul_le_mul_of_nonneg_right
      (by grind : 3 + 4 * (leafBwenProb Pl0 a).boxDiamSq *
          finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) / η ≤
        3 + 4 * Rg.D_box2 * Rg.F_X2 / η) hPrimNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right
      (by grind : 1 + 2 * (leafBwenProb Pl0 a).boxDiamSq *
          finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) / η ≤
        1 + 2 * Rg.D_box2 * Rg.F_X2 / η) hResNN
    have hcancel : (3 + 4 * Rg.D_box2 * Rg.F_X2 / η) * l0BoxPrimalTarget Rg M_lam0 tol =
        (3 / 4) * η - (1 + 2 * Rg.D_box2 * Rg.F_X2 / η) * l0LeafResErrSq Rg := by
      unfold l0BoxPrimalTarget; dsimp only [η]
      have hne : 3 + 4 * Rg.D_box2 * Rg.F_X2 / l0RelaxedDualMargin Rg M_lam0 tol ≠ 0 := by grind
      grind
    grind)
  exact l0_outward_gap_of_exact_margin Rg hMl hBase hExact hPHi hDLo hBest hGap

/-- **Regime (b): `ρ = 0` Pure BSS RSC (`O(log(1/tol))`) Outward-Rounded Leaf Gap Closure
(`<= std3`):** -/
theorem l0_leaf_gap_closes_rsc {n p K T : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {μK L_max M_lam0 tol P_hi bestPHi D_lo gap_hi : Rat}
    (hμ : 0 < μK) (hLnn : 0 ≤ L_max) (hL : ∀ j : Fin p, a j = .fixed1 → Pl0.colSq j ≤ L_max)
    (hMl : 0 ≤ M_lam0)
    {βstar β : RVec p} {θ : RVec n}
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb Pl0 a).BoxFeas γ →
      (leafBwenProb Pl0 a).obj βstar ≤ (leafBwenProb Pl0 a).obj γ)
    (hβ : (leafBwenProb Pl0 a).BoxFeas β)
    (hBase : l0RelaxedCertBase Rg M_lam0 < tol)
    (hFl : l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max) <
      l0RscPrimalTarget Rg K L_max M_lam0 tol)
    (hT : l0RscIterBound Rg K μK L_max M_lam0 tol ≤ T)
    (hSub : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      ratPow (rscCycleFactorQ K μK L_max) T * l0LeafH0 Rg +
        l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb Pl0 a).res β i).abs ≤ l0LeafDeltaR0 Rg)
    (hPHi : P_hi ≤ Pl0.primalL0Obj β + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo : Pl0.nodeDualObj a θ - l0NodeDualFpErr Rg M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  let η := l0RelaxedDualMargin Rg M_lam0 tol
  have h1u : 0 < 1 + 4 * u64 := by have := u64_pos; grind
  have hηPos : 0 < η := rat_div_pos (by grind) h1u
  let fl := l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)
  have hhit := l0_rsc_ccd_log_iters_hit hμ (l0LeafH0_nonneg Rg) (by grind :
    0 < l0RscPrimalTarget Rg K L_max M_lam0 tol - fl) hT
  have hPrim : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      l0RscPrimalTarget Rg K L_max M_lam0 tol := by grind
  have hresSq : normSq (vecSub θ ((leafBwenProb Pl0 a).res β)) ≤ l0LeafResErrSq Rg := by
    unfold normSq vecSub l0LeafResErrSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hδNN : 0 ≤ l0LeafDeltaR0 Rg := by
      unfold l0LeafDeltaR0
      have := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 4 * (p : Rat)) (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
      have := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 4 * (p : Rat)) (Rat.le_of_lt eta64_pos); grind
    rw [rat_abs_eq (l0LeafDeltaR0 Rg), ite_eq_left hδNN]; exact hθErr i
  have hDS_le : (leafBwenProb Pl0 a).boxDiamSq ≤ Rg.D_box2 := by
    unfold BwenProblem.boxDiamSq BwenBoxRegime.D_box2; refine finSum_le fun j => ?_
    dsimp only [leafBwenProb]; by_cases h0 : a j = .fixed0
    · simp only [h0, ↓reduceIte]; rw [show (0 : Rat) - 0 = 0 by grind]
      rw [show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
      exact ratSq_nonneg (Pl0.hi j - Pl0.lo j)
    · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  have hFS_le : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
      (K : Rat) * L_max := by
    have h1 := finSum_le (f := fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0)
      (g := fun j : Fin p => if a j == .fixed1 then L_max else 0) fun j => by
        by_cases h1 : a j = .fixed1
        · simp [h1, hL j h1]
        · simp [h1]
    rw [finSum_ite_bool_const] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcard) hLnn
    exact Rat.le_trans h1 h2
  have hFS_nn : 0 ≤ finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) :=
    finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1
      · simp only [h1, ↓reduceIte]; exact normSq_nonneg _
      · simp only [h1, ↓reduceIte]; exact Rat.le_refl
  have hDF_le : (leafBwenProb Pl0 a).boxDiamSq *
      finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
      Rg.D_box2 * ((K : Rat) * L_max) :=
    rat_mul_le_mul (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn hDS_le hFS_le
  have hDF_div := rat_div_le_div_of_nonneg_right hDF_le hηPos
  have hdenPos : 0 < 3 + 4 * Rg.D_box2 * ((K : Rat) * L_max) / η := by
    have := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.mul_nonneg (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn)) hηPos
    grind
  have hPrimNN : 0 ≤ l0RscPrimalTarget Rg K L_max M_lam0 tol := by
    have := hmin β hβ; grind
  have hResNN : 0 ≤ l0LeafResErrSq Rg := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hExact := l0_rsc_leaf_dual_gap_closes Pl0 a hleaf hstar hmin hβ θ hηPos hPrim hresSq (by
    have hm1 := Rat.mul_le_mul_of_nonneg_right
      (by grind : 3 + 4 * (leafBwenProb Pl0 a).boxDiamSq *
          finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) / η ≤
        3 + 4 * Rg.D_box2 * ((K : Rat) * L_max) / η) hPrimNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right
      (by grind : 1 + 2 * (leafBwenProb Pl0 a).boxDiamSq *
          finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) / η ≤
        1 + 2 * Rg.D_box2 * ((K : Rat) * L_max) / η) hResNN
    have hcancel : (3 + 4 * Rg.D_box2 * ((K : Rat) * L_max) / η) *
          l0RscPrimalTarget Rg K L_max M_lam0 tol =
        (3 / 4) * η - (1 + 2 * Rg.D_box2 * ((K : Rat) * L_max) / η) * l0LeafResErrSq Rg := by
      unfold l0RscPrimalTarget; dsimp only [η]
      have hne : 3 + 4 * Rg.D_box2 * ((K : Rat) * L_max) /
          l0RelaxedDualMargin Rg M_lam0 tol ≠ 0 := by grind
      grind
    grind)
  exact l0_outward_gap_of_exact_margin Rg hMl hBase hExact hPHi hDLo hBest hGap

/-- Exact identification of `CR-1`'s `l0LeafFpFloorK` at `K = p` with `l0LeafFpFloor`
when `R.L = l0LeafLipK n p R.M_X`. -/
theorem l0LeafFpFloorK_eq_l0LeafFpFloor {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (M_lam0 : Rat) (hL : R.L = l0LeafLipK n p R.M_X) :
    l0LeafFpFloorK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin M_lam0 =
      l0LeafFpFloor R M_lam0 := by
  have h1 : l0LeafCcdDualFloorK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin =
      l0LeafCcdDualFloor R := by
    have hec : l0LeafECycK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin = l0LeafECyc R := by
      have h4p : ∀ x : Rat, 4 * (p : Rat) * x = 4 * ((p : Rat) * x) := fun _ => by grind
      unfold l0LeafECycK l0LeafECyc l0LeafDelta2; dsimp only; rw [hL, h4p]; rfl
    unfold l0LeafCcdDualFloorK l0LeafCcdDualFloor; dsimp only; rw [hL, hec]; rfl
  have h2 : l0LeafDualThetaErrK n p R.M_X R.M_y R.M_β = l0LeafDualThetaErr R := rfl
  have h3 : l0LeafPrimalFpErrK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ M_lam0 =
      l0LeafPrimalFpErr R M_lam0 := rfl
  have h4 : l0LeafDualFpErrK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin M_lam0 =
      l0LeafDualFpErr R M_lam0 := by
    have hrb : 4 * u64 * (R.M_ρ * R.M_β) = 4 * u64 * R.M_ρ * R.M_β := by grind
    simp only [l0LeafDualFpErrK, l0LeafDualFpErr, l0LeafHalfConjErr, l0LeafDualDotErr,
      l0LeafMrHatK, l0LeafMrHat, l0LeafDeltaRMaxK, l0LeafDeltaRMax, l0LeafMrK, BwenBoxRegime.M_r]
    rw [hrb]
  unfold l0LeafFpFloorK l0LeafFpFloor; rw [h1, h2, h3, h4]

/-! ## 5. Coercive Unbounded-Box (`[-∞, +∞]^p`) Global Exact `ℓ₀` Optimality Lift (`<= std3`) -/

private theorem posPartR_nonneg_rc {R : Type u} [ArchimedeanField R] (x : R) :
    (0 : R) ≤ posPartR x := by
  unfold posPartR; by_cases h : (0 : R) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact le_refl 0

private theorem negPartR_nonneg_rc {R : Type u} [ArchimedeanField R] (x : R) :
    (0 : R) ≤ negPartR x := by
  unfold negPartR; by_cases h : x ≤ 0
  · simp only [h, ↓reduceIte]
    have h1 := add_le_add_right h (-x)
    rwa [add_neg_cancel, zero_add] at h1
  · simp only [h, ↓reduceIte]; exact le_refl 0

/-- **Coercive Unbounded-Box (`[-∞, +∞]^p`) Archimedean Global Exact `ℓ₀`-Optimality Lift
(`l0_coercive_unbounded_opt_R`, `<= std3`):**
Composes `CR-1`'s `l0_leaf_coercive_{l2,rsc}_sublevel_R` + L1 coercive sublevel bound to lift
box-constrained `tol`-optimality on a coercive finite box `[-B, B]^p` directly to **UNCONSTRAINED
`[-∞, +∞]^p` global exact `ℓ₀`-optimality over EVERY `β' : Fin p → R`** in ANY
`[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`) — ZERO minimizer existence needed! -/
theorem l0_coercive_unbounded_opt_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (Pl0 : L0BwenProb m p) {B tol : Rat}
    (hlamNN : ∀ j : Fin p, 0 ≤ Pl0.lamPos j ∧ 0 ≤ Pl0.lamNeg j)
    (hCoerc : L0CoerciveBox Pl0 B)
    {βOut : Fin p → R}
    (hBoxOpt : ∀ β' : Fin p → R, Pl0.toBwenProblem.BoxFeasR β' →
      Pl0.objR βOut - Pl0.objR β' ≤ ofRat tol) :
    ∀ β' : Fin p → R, Pl0.objR βOut - Pl0.objR β' ≤ ofRat tol := by
  intro β'
  have h0Feas : Pl0.toBwenProblem.BoxFeasR (fun _ : Fin p => (0 : R)) := fun j =>
    ⟨by rw [← ofRat_zero (R := R)]; exact ofRat_le (Pl0.hzero j).1,
     by rw [← ofRat_zero (R := R)]; exact ofRat_le (Pl0.hzero j).2⟩
  have h0Obj : Pl0.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq Pl0.y) := by
    have h := Pl0.objR_ofRat (R := R) (fun _ : Fin p => (0 : Rat))
    have h0eq : (fun _ : Fin p => ofRat (R := R) (0 : Rat)) = fun _ => (0 : R) :=
      funext fun _ => ofRat_zero
    rw [h0eq] at h; rw [h]; congr 1
    unfold L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord BwenProblem.res vecSub
      BwenProblem.matVec BwenProblem.penCoord ratPosPart ratNegPart ratSq
    have hmv : ∀ i : Fin m, Pl0.y i - finSum (fun j : Fin p => Pl0.X i j * 0) = Pl0.y i :=
      fun i => by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]; grind
    have hfit : normSq (fun i : Fin m => Pl0.y i - finSum (fun j => Pl0.X i j * 0)) =
        normSq Pl0.y :=
      congrArg normSq (funext hmv)
    have hpen : finSum (fun j : Fin p =>
        (if (0 : Rat) = 0 then 0 else Pl0.lam0 j) +
        (Pl0.lamPos j * (if (0 : Rat) ≤ 0 then 0 else 0) +
         Pl0.lamNeg j * (if (0 : Rat) ≤ 0 then -0 else 0) +
         Pl0.rho j / 2 * (0 * 0))) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp; grind), finSum_zero]
    change (1 / 2) * normSq (fun i : Fin m => Pl0.y i - finSum (fun j => Pl0.X i j * 0)) + _ = _
    rw [hfit, hpen]; grind
  by_cases hsub : Pl0.objR β' ≤ ofRat ((1 / 2) * normSq Pl0.y)
  · have hBwenSub : Pl0.toBwenProblem.objR β' ≤ ofRat ((1 / 2) * normSq Pl0.y) := by
      have hge : Pl0.toBwenProblem.objR β' ≤ Pl0.objR β' := by
        rw [Pl0.objR_eq_bwen_add_l0]
        have hl0NN : (0 : R) ≤ finSumR (fun j =>
            open Classical in if β' j = 0 then (0 : R) else ofRat (Pl0.lam0 j)) :=
          finSumR_nonneg fun j => by
            by_cases hj : β' j = 0
            · simp only [hj, ↓reduceIte]; exact le_refl 0
            · simp only [hj, ↓reduceIte]; exact ofRat_nonneg (Pl0.hlam0 j)
        have hadd := add_le_add_left hl0NN (Pl0.toBwenProblem.objR β')
        rwa [add_zero] at hadd
      exact le_trans hge hsub
    have hAbsB : ∀ j : Fin p, absR (β' j) ≤ ofRat B := by
      rcases hCoerc with ⟨hB0, _, hCase⟩
      let Sall : Fin p → Bool := fun _ => true
      have hsuppAll : SupportedOnR Sall β' := fun _ h => by cases h
      have hcntAll : finCount Sall = p := by
        unfold finCount Sall
        have hfl := finSum_ite_bool_const (f := fun _ : Fin p => true) (c := (1 : Rat))
        simp only [↓reduceIte, finSum_const] at hfl
        exact Rat.natCast_inj.mp (by grind : ((finCount (fun _ : Fin p => true) : Nat) : Rat) =
          ((p : Nat) : Rat))
      rcases hCase with ⟨ρMin, hρPos, hρLo, hBsq⟩ | ⟨lamMin, hlamPos, hlamLo, hBl1⟩ |
        ⟨K, μK, hpK, hrsc, hBrsc⟩
      · intro j
        have hsq := le_trans ((l0_leaf_coercive_l2_sublevel_R Pl0 Sall hρPos hlamNN
          (fun k _ => hρLo k) hsuppAll hBwenSub).2 j) (ofRat_le hBsq)
        exact le_of_sqR_le (ofRat_nonneg hB0) (by rw [absR_sq, ← ofRat_sq]; exact hsq)
      · have hfit : (0 : R) ≤ ofRat (1 / 2) * normSqR (Pl0.toBwenProblem.resR β') :=
          mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg _)
        have hl1 : ofRat (R := R) lamMin * finSumR (fun k => absR (β' k)) ≤
            finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)) := by
          rw [← finSumR_mul_left]; refine finSumR_le fun k => ?_
          unfold BwenProblem.penCoordR
          have h1 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamLo k).1)
            (posPartR_nonneg_rc (β' k))
          have h2 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamLo k).2)
            (negPartR_nonneg_rc (β' k))
          have h3 := mul_nonneg (ofRat_nonneg (R := R) (rat_div_nonneg (Pl0.hrho k)
            (by decide : (0 : Rat) < 2))) (sq_nonneg (β' k))
          have h12 : ofRat (R := R) lamMin * absR (β' k) ≤
              ofRat (Pl0.lamPos k) * posPartR (β' k) + ofRat (Pl0.lamNeg k) * negPartR (β' k) := by
            rw [← posPartR_add_negPartR (β' k), left_distrib]
            exact le_trans (add_le_add_right h1 _) (add_le_add_left h2 _)
          have hadd := add_le_add_left h3
            (ofRat (R := R) (Pl0.lamPos k) * posPartR (β' k) +
              ofRat (Pl0.lamNeg k) * negPartR (β' k))
          rw [add_zero] at hadd; exact le_trans h12 hadd
        have hpenLe : finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)) ≤
            ofRat ((1 / 2) * normSq Pl0.y) := by
          have h0 := add_le_add_right hfit (finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)))
          rw [zero_add] at h0; exact le_trans h0 hBwenSub
        have hmul2 := mul_le_mul_of_nonneg_left (le_trans hl1 hpenLe)
          (le_of_lt (ofRat_two_pos (R := R)))
        rw [← mul_assoc, ← ofRat_mul, ← ofRat_mul,
          show (2 : Rat) * ((1 / 2) * normSq Pl0.y) = normSq Pl0.y by grind] at hmul2
        intro j
        have hle1 : absR (β' j) ≤ ofRat (normSq Pl0.y / (2 * lamMin)) := by
          rw [ofRat_div (normSq Pl0.y) (2 * lamMin) (by grind), le_div_iff (ofRat_pos (by grind))]
          have hsingle := finSumR_le_of_nonneg_single (fun k => absR_nonneg (β' k)) j
          have hm := mul_le_mul_of_nonneg_left hsingle
            (le_of_lt (ofRat_pos (R := R) (by grind : 0 < 2 * lamMin)))
          rw [mul_comm (absR (β' j))]; exact le_trans hm hmul2
        exact le_trans hle1 (ofRat_le hBl1)
      · intro j
        have hsq := le_trans ((l0_leaf_coercive_rsc_sublevel_R Pl0 hrsc hlamNN
          (by omega : finCount Sall ≤ K) hsuppAll hBwenSub).2.2 j) (ofRat_le hBrsc)
        exact le_of_sqR_le (ofRat_nonneg hB0) (by rw [absR_sq, ← ofRat_sq]; exact hsq)
    have hβ'Feas : Pl0.toBwenProblem.BoxFeasR β' := fun j => by
      have ha := absR_le_iff.mp (hAbsB j)
      have ⟨hloB, hhiB⟩ := hCoerc.2.1 j
      have h1 : ofRat (R := R) (Pl0.lo j) ≤ -ofRat B := by rw [← ofRat_neg]; exact ofRat_le hloB
      have h2 : ofRat (R := R) B ≤ ofRat (Pl0.hi j) := ofRat_le hhiB
      exact ⟨le_trans h1 ha.1, le_trans ha.2 h2⟩
    exact hBoxOpt β' hβ'Feas
  · have h0opt := hBoxOpt (fun _ => 0) h0Feas
    rw [h0Obj] at h0opt
    have hge : ofRat (R := R) ((1 / 2) * normSq Pl0.y) ≤ Pl0.objR β' :=
      (le_total _ _).resolve_left hsub
    have hneg : -Pl0.objR β' ≤ -ofRat (R := R) ((1 / 2) * normSq Pl0.y) := by
      have h1 := add_le_add_right hge (-Pl0.objR β' + -ofRat (R := R) ((1 / 2) * normSq Pl0.y))
      rw [← add_assoc, add_comm (ofRat _) (-Pl0.objR β'), add_assoc, add_neg_cancel, add_zero,
        ← add_assoc, add_neg_cancel, zero_add] at h1
      exact h1
    have hsubLe : Pl0.objR βOut - Pl0.objR β' ≤
        Pl0.objR βOut - ofRat ((1 / 2) * normSq Pl0.y) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_left hneg _
    exact le_trans hsubLe h0opt

end

#assert_std3 l0LeafEpsCoordCMin_nonneg
#assert_std3 l0LeafECycRsc_nonneg
#assert_std3 l0EmptyLeafDualFpErr_nonneg
#assert_std3 l0NodeDualFpErr_ge_empty
#assert_std3 l0LeafPrimalFpErr_nonneg
#assert_std3 l0_leaf_mrHat_of_res_err
#assert_std3 leaf_ccd_cycle_rho0_step
#assert_std3 leaf_ccd_cycle_rsc_step
#assert_std3 leaf_ccd_rsc_geom_step
#assert_std3 l0_empty_leaf_dual_final_step
#assert_std3 l0_node_dual_lam0_step
#assert_std3 l0_node_dual_final_bounds
#assert_std3 l0_leaf_gap_closes_rho0_box
#assert_std3 l0_leaf_gap_closes_rsc
#assert_std3 l0LeafFpFloorK_eq_l0LeafFpFloor
#assert_std3 l0_coercive_unbounded_opt_R

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
