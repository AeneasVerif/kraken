/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2DualGapTermination
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2Specs`: Tier-2 Dual-Gap Regime, Error Floors, & Contracts (`<= std3`)

Defines:
1. `Tier2DualGapRegime P`: finite-box strongly-convex (`ρMin > 0`) Tier-2 regime (`P.ng > 0`,
   `ELITIST_L12`, `GROUP_SGL`, `BWEN`, and heterogeneous block mixes) with strict complementarity
   `Tier2StrictComp P β* s* δ_sc` and active `GROUP_SGL` block size `≤ 4` (zero size restriction
   on `BWEN`, `ELITIST_L12`, or inactive `GROUP_SGL` blocks).
2. Computable outward-rounding dual-gap floors (`E_primal_t2`, `E_dual_t2`, `E_cert_t2`), linear
   amplification (`C_dual_t2`), inactive-zero identification threshold (`ε_ident`), and computable
   iteration bound (`iterBound H0 tol`) guaranteeing `obs.rc = 1#64` on `bwen_verified_solve_arena`.
3. Pure rational active-SGL cancellation & unit-direction Lipschitz bounds without requiring
   rational `‖β_g‖₂`, plus per-block infimal-convolution bridge lemmas.
4. Additive completeness contracts (`*T2CompSpec`, `*IdentSpec`, `bwenVsolvSolveCoreT2DualGapSpec`)
   layered via `specOr` over `Src.VerifiedSolver.bwenVerifiedSolverMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open Float.Model

/-! ## 1. `Tier2DualGapRegime` & Embedded `BwenBoxRegime` -/

/-- Finite-box strongly-convex (`ρMin > 0`) Tier-2 dual-gap termination regime (`ELITIST_L12`,
`GROUP_SGL`, `BWEN`, and heterogeneous mixes, `P.ng > 0`). -/
public structure Tier2DualGapRegime (P : UnifiedProb) where
  hngPos : P.ng > 0
  loVal : RVec P.p
  hiVal : RVec P.p
  hlo : ∀ c, P.lo c = some (loVal c)
  hhi : ∀ c, P.hi c = some (hiVal c)
  R : Tier2BlockRegime P
  hboxBd : ∀ c : Fin P.p, (loVal c).abs ≤ R.M_β ∧ (hiVal c).abs ≤ R.M_β
  hElitGwLo : ∀ g : Fin P.effNg, P.gKind g = .elitist → 0 < P.gWeight g → R.wMin ≤ P.gWeight g
  βstar : RVec P.p
  sStar : Fin P.effNg → Rat
  δ_sc : Rat
  hsc : Tier2StrictComp P βstar sStar δ_sc
  hδ_lo : pow2Z (-100) ≤ δ_sc
  /-- Active `GROUP_SGL` block size `≤ 4` guarantees `bwen_group_conj_hi`'s 6-try norm projection
  succeeds; `BWEN`, `ELITIST_L12`, and inactive `GROUP_SGL` blocks have NO size restriction. -/
  hSglActiveSz : ∀ g : Fin P.effNg,
    P.gKind g = .groupSgl → 0 < P.gWeight g → 0 < sStar g → P.g1 g - P.g0 g ≤ 4

namespace Tier2DualGapRegime

variable {P : UnifiedProb} (T2 : Tier2DualGapRegime P)

public theorem hcurv (T2 : Tier2DualGapRegime P) :
    ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c := fun c => by
  have h1 : 0 ≤ finSum (fun i => ratSq (P.X i c)) := finSum_nonneg fun _ => ratSq_nonneg _
  have h2 := T2.R.hrhoLo c; have h3 := T2.R.hρMinPos; grind

/-- Underlying finite-box `BwenProblem` sharing `X, y, lamPos, lamNeg, rho, lo, hi` with `P`. -/
@[expose] public def toBwen : BwenProblem P.n P.p :=
  P.toBwenProblem T2.loVal T2.hiVal T2.hlo T2.hhi T2.hcurv

/-- Exact embedded `BwenBoxRegime` with ZERO artificial inflation (`M_X = R.M_X`, `M_y = R.M_y`,
`M_β = R.M_β`, `cMin = ρMin = R.ρMin`). -/
@[expose] public def boxReg : BwenBoxRegime T2.toBwen where
  M_X := T2.R.M_X
  M_y := T2.R.M_y
  M_β := T2.R.M_β
  M_lam := T2.R.M_lam
  M_ρ := T2.R.M_ρ
  cMin := T2.R.ρMin
  ρMin := T2.R.ρMin
  L := T2.R.L_corr
  hMX := T2.R.hMX
  hMy := T2.R.hMy
  hMβ := T2.R.hMβ
  hMlam := T2.R.hMlam
  hMρ := T2.R.hMρ
  hcMinPos := T2.R.hρMinPos
  hρMinNN := Rat.le_of_lt T2.R.hρMinPos
  hX := T2.R.hX
  hy := T2.R.hy
  hbox := T2.hboxBd
  hlamNN := fun j => ⟨P.hlamPos j, P.hlamNeg j⟩
  hlam := T2.R.hlam
  hrhoHi := T2.R.hrhoHi
  hrhoLo := T2.R.hrhoLo
  hcurvLo := fun j => by
    change T2.R.ρMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j
    have h1 : 0 ≤ finSum (fun i => ratSq (P.X i j)) := finSum_nonneg fun _ => ratSq_nonneg _
    have h2 := T2.R.hrhoLo j; grind
  hLip := T2.R.hLip
  hDims := ⟨P.hn.1, P.hn.2, P.hp.1, P.hp.2⟩
  hNoOverflow :=
    ⟨Rat.le_trans T2.R.hNoOverflow.1 (pow2Z_le_of_le (by omega)),
     Rat.le_trans T2.R.hNoOverflow.2.1 (pow2Z_le_of_le (by omega)),
     Rat.le_trans T2.R.hNoOverflow.2.2.1 (pow2Z_le_of_le (by omega)),
     Rat.le_trans T2.R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega)),
     Rat.le_trans T2.R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by omega)),
     Rat.le_trans (pow2Z_le_of_le (by omega)) T2.R.hNoOverflow.2.2.2.2.2.2.1,
     T2.R.hNoOverflow.2.2.2.2.2.2.2.2.2⟩

public theorem rhoWellSep : T2.boxReg.RhoWellSeparated := fun j =>
  Or.inr (Rat.le_trans (pow2Z_le_of_le (by omega))
    (Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.1 (T2.R.hrhoLo j)))

public theorem hρPos (T2 : Tier2DualGapRegime P) : ∀ j : Fin P.p, 0 < P.rho j := fun j => by
  have := T2.R.hrhoLo j; have := T2.R.hρMinPos; grind

public theorem conjCoord_eq_optConjCoord (j : Fin P.p) (v : Rat) :
    T2.toBwen.conjCoord j v = P.optConjCoord j v := by
  unfold BwenProblem.conjCoord UnifiedProb.optConjCoord toBwen UnifiedProb.toBwenProblem
  dsimp only
  rw [ite_eq_left (T2.hρPos j), T2.hlo j, T2.hhi j]
  unfold optClamp ratClamp UnifiedProb.penCoord BwenProblem.penCoord
  dsimp only
  split
  · have h1 : ¬(T2.hiVal j < T2.loVal j) := by
      have hb := P.hbox j; rw [T2.hlo j, T2.hhi j] at hb
      have hle : T2.loVal j ≤ T2.hiVal j := of_decide_eq_true hb
      grind
    simp only [h1, ↓reduceIte]
  · split <;> rfl

/-! ## 2. Computable Tier-2 Magnitudes, Outward-Rounding Floors, & Iteration Bound -/

/-- Uniform bound on `|u_j|` across `BWEN`, `ELITIST`, active `GROUP_SGL`, and inactive
`GROUP_SGL` infimal-convolution splits. -/
@[expose] public def M_u : Rat :=
  2 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w + T2.boxReg.M_dual_v + 1)

/-- Uniform bound on `|w_j| = |v_j - u_j|` passed to `bwen_coord_conj_hi_p`. -/
@[expose] public def M_w_v : Rat := T2.boxReg.M_dual_v + T2.M_u + 1

/-- Uniform half-width bound on `[w_lo, w_hi] = [v_lo - u_j, v_hi - u_j]`. -/
@[expose] public def δ_w_v : Rat := T2.boxReg.δ_dual_v + 8 * u64 * T2.M_w_v + 8 * eta64

/-- Per-coordinate conjugate rounding overhead `coordConjDeltaGen` at `(M_w_v, δ_w_v)`. -/
@[expose] public def δ_conj_t2 : Rat :=
  coordConjDeltaGen T2.R.M_β T2.R.M_lam T2.R.M_ρ T2.M_w_v T2.δ_w_v

/-- Upper bound on block regularizer sum `∑_g (elitist_g + sgl_g)`. -/
@[expose] public def M_blk_reg : Rat :=
  (P.p : Rat) * ((T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) +
    T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1))

/-- Upper bound on total Tier-2 regularizer `reg_hi`. -/
@[expose] public def M_reg_t2 : Rat := T2.boxReg.M_reg + T2.M_blk_reg

/-- Outward-rounding overhead of `bwen_primal_upper` on Tier-2 (`P_hi - P.unifiedObj β s ≤ E`). -/
@[expose] public def E_primal_t2 : Rat :=
  T2.boxReg.E_primal_hi +
  256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
  256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64

/-- Upper bound on per-block Elitist `h1 = u_max² / (2 gw)`. -/
@[expose] public def M_h1 : Rat := ratSq T2.M_u / (2 * T2.R.wMin)

/-- Upper bound on total block conjugate sum `∑_g og_hi`. -/
@[expose] public def M_conj_t2 : Rat :=
  (P.p : Rat) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) + 1

/-- Per-block primal-error coefficient in `bwen_group_conj_hi_t2_comp_wp`. -/
@[expose] public def C_blk_dual : Rat :=
  (P.p : Rat) * T2.R.M_w / 2 + T2.R.M_w / T2.δ_sc +
  (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w +
    256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin

/-- Per-coordinate global-error (`‖β - β*‖₂² + ‖θ - res β‖₂²`) coefficient in
`bwen_group_conj_hi_t2_comp_wp`. -/
@[expose] public def C_coord_global : Rat :=
  (4 * (P.n : Rat) * ratSq T2.R.M_X * (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)) / T2.R.ρMin

/-- Per-coordinate FP dual-conjugate rounding overhead inside `bwen_group_conj_hi`. -/
@[expose] public def E_coord_dual_fp : Rat :=
  2 * T2.δ_conj_t2 +
  32 * u64 * T2.M_conj_t2 +
  (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin +
  64 * (T2.R.M_w + T2.R.M_β + 1) * eta64

/-- Per-block FP overhead inside `bwen_group_conj_hi` (`h1`, `cap` rounding, active-SGL `scale`
rounding). -/
@[expose] public def E_blk_dual_fp : Rat :=
  64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) +
  (4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1)) /
    T2.δ_sc +
  (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1)) / T2.R.ρMin +
  (2097152 * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1)) /
    (T2.R.ρMin * ratSq T2.δ_sc) +
  (65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1) * eta64) /
    (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) +
  (65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64) / (T2.R.wMin * T2.R.ρMin)

/-- Outward-rounding overhead of `bwen_dual_lower` on Tier-2 (combining `yt_lo`, `tt_hi`,
per-block `E_coord_dual_fp`, `E_blk_dual_fp`, and `omega_star_hi` summation). -/
@[expose] public def E_dual_t2 : Rat :=
  128 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit +
  (P.p : Rat) * (T2.E_coord_dual_fp + T2.E_blk_dual_fp) +
  64 * ((P.p : Rat) + 1) * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) +
  256 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64

/-- Total linear primal-to-dual amplification factor `C_dual_t2` on Tier-2. -/
@[expose] public def C_dual_t2 : Rat :=
  1 + (2 / T2.R.ρMin) * (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
    (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)

/-- Total Tier-2 residual-perturbation + outward-rounding certificate floor `E_cert_t2`. -/
@[expose] public def E_cert_t2 : Rat :=
  (1 + 4 * u64) *
    ((1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 +
      T2.E_primal_t2 + T2.E_dual_t2) +
  4 * eta64

/-- Maximum objective bump across 1 final inactive-identification sweep. -/
@[expose] public def E_final_cyc : Rat :=
  (P.p : Rat) * T2.R.E_step_blk + (P.p : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100))

/-- Lipschitz sensitivity of block correlations/thresholds for inactive-zero identification. -/
@[expose] public def L_ident : Rat :=
  2 * ((P.p : Rat) * (T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
    (P.p : Rat) * T2.R.M_w + 1))

/-- FP margin consumed during inactive-zero identification & inactive-SGL norm check. -/
@[expose] public def E_ident_fp : Rat :=
  T2.R.δ_c + T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z +
  (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
    T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) +
  64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64

/-- Primal suboptimality threshold ensuring EVERY intermediate iterate in the final cycle has
`‖β - β*‖₂ ≤ min (δ_sc / 2) (δ_sc / (4 * L_ident))`. -/
@[expose] public def ε_ident : Rat :=
  (T2.R.ρMin / 4) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))

/-- Primal suboptimality target before the final inactive-identification cycle to guarantee
`f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def primalTargetPreFinal (tol : Rat) : Rat :=
  min ((tol - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident / 2

/-- **Computable Tier-2 Dual-Gap Iteration Bound (`<= std3`):**
Running `≥ iterBound H0 tol` block cycles guarantees BOTH primal convergence AND inactive-zero
identification AND certified `gap_hi ≤ tol` (`obs.rc = 1#64`)! -/
@[expose] public def iterBound (H0 tol : Rat) : Nat :=
  T2.R.codeIterBound H0 (T2.primalTargetPreFinal tol) + 1

/-- Bundled computable budget predicate for Tier-2 guaranteed `obs.rc = 1#64` certification. -/
@[expose] public def BudgetOk (T2 : Tier2DualGapRegime P)
    (s0 : Fin P.effNg → Rat) (H0 : Rat) (tolBits : BitVec 64) (K : Nat) : Prop :=
  f64IsFinite tolBits = true ∧
  0 ≤ f64ValRat tolBits ∧
  K < 2 ^ 63 ∧
  P.NormBounds (optZeroClamp P) s0 ∧
  P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj T2.βstar T2.sStar ≤ H0 ∧
  0 ≤ H0 ∧
  P.unifiedObj T2.βstar T2.sStar + H0 + T2.R.E_cyc / (1 - T2.R.q_blk) +
    (P.p : Rat) * T2.R.E_step_blk + T2.R.E_virt ≤ (T2.R.ρMin / 2) * ratSq T2.R.M_β ∧
  T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
  T2.E_cert_t2 < f64ValRat tolBits ∧
  T2.R.E_cyc / (1 - T2.R.q_blk) < T2.primalTargetPreFinal (f64ValRat tolBits) ∧
  T2.E_final_cyc ≤ T2.primalTargetPreFinal (f64ValRat tolBits) ∧
  T2.iterBound H0 (f64ValRat tolBits) ≤ K

end Tier2DualGapRegime

/-! ## 3. Pure Rational Active-SGL & Strong-Convexity Helpers (`<= std3`) -/

/-- Strong-convexity primal distance bound over `Rat` for `UnifiedProb` (`<= std3`). -/
public theorem unifiedObj_strong_convex_dist_sq_rat (P : UnifiedProb)
    {ρMin : Rat} (hρMin : 0 < ρMin) (hρLo : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    {β βstar : RVec P.p} {s sStar : Fin P.effNg → Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hmin : ∀ (γ : RVec P.p) (sγ : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) :
    (ρMin / 2) * normSq (vecSub β βstar) ≤ P.unifiedObj β s - P.unifiedObj βstar sStar := by
  have hof : ∀ x : Rat, ArchimedeanField.ofRat (R := Rat) x = x := fun _ => rfl
  have h := P.primal_dist_sq_le (R := Rat)
    (βOut := fun j => ArchimedeanField.ofRat (β j))
    (βStar := fun j => ArchimedeanField.ofRat (βstar j))
    (sOut := fun g => ArchimedeanField.ofRat (s g))
    (sStar := fun g => ArchimedeanField.ofRat (sStar g))
    (tol := P.unifiedObj β s - P.unifiedObj βstar sStar)
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((P.normBoundsR_ofRat_iff (R := Rat) β s).mpr hs)
    ((P.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    ((P.normBoundsR_ofRat_iff (R := Rat) βstar sStar).mpr hsStar)
    hρMin (fun j => hρLo j)
    (by rw [P.objR_ofRat (R := Rat), P.objR_ofRat (R := Rat)]; exact Rat.le_refl)
    (fun z sz hz hsz => by
      have hz' : P.BoxFeas z := (P.boxFeasR_ofRat_iff (R := Rat) z).mp hz
      have hsz' : P.NormBounds z sz := (P.normBoundsR_ofRat_iff (R := Rat) z sz).mp hsz
      have heq1 : P.objR (R := Rat) (fun j => ArchimedeanField.ofRat (βstar j))
          (fun g => ArchimedeanField.ofRat (sStar g)) = P.unifiedObj βstar sStar :=
        P.objR_ofRat (R := Rat) βstar sStar
      have heq2 : P.objR (R := Rat) z sz = P.unifiedObj z sz :=
        P.objR_ofRat (R := Rat) z sz
      rw [heq1, heq2]; exact hmin z sz hz' hsz')
  have hdist : normSqR (R := Rat)
      (fun j : Fin P.p => ArchimedeanField.ofRat (β j) - ArchimedeanField.ofRat (βstar j)) =
      normSq (vecSub β βstar) := by
    unfold normSqR normSq vecSub sqR ratSq finSumR finSum; rfl
  change ρMin * normSqR (R := Rat) _ ≤ 2 * (P.unifiedObj β s - P.unifiedObj βstar sStar) at h
  rw [hdist] at h; grind

/-- **Exact Rational Active-SGL Cancellation WITHOUT Rational `‖β_g‖₂` (`<= std3`):**
For ANY rational `sHat > 0` with `|sHat² - ‖β_g‖₂²| ≤ Δ`:
`gw * s* - (gw / sHat) * ⟨β*_g, β_g⟩ ≤ (gw / (2 * sHat)) * (‖β_g - β*_g‖₂² + Δ)`. -/
public theorem tier2_sgl_active_cancel_approx {p g0 g1 : Nat} {gw sHat sStar Δ : Rat}
    {β βstar : RVec p} (hgw : 0 ≤ gw) (hsPos : 0 < sHat)
    (hΔ : ratSq sHat - rangeSum g0 g1 (fun j => ratSq (β j)) ≤ Δ)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    gw * sStar - (gw / sHat) * rangeSum g0 g1 (fun j => βstar j * β j) ≤
      (gw / (2 * sHat)) * (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ) := by
  have h2s : 0 < 2 * sHat := by grind
  have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
      rangeSum g0 g1 (fun j => ratSq (β j)) + ratSq sStar -
      2 * rangeSum g0 g1 (fun j => βstar j * β j) := by
    have h1 : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
        rangeSum g0 g1 (fun j => ratSq (β j)) + rangeSum g0 g1 (fun j => ratSq (βstar j)) -
        2 * rangeSum g0 g1 (fun j => βstar j * β j) := by
      unfold rangeSum
      rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
    rw [h1, hstarSq]
  have hamgm : 2 * sHat * sStar ≤ ratSq sHat + ratSq sStar := by
    have := ratSq_nonneg (sHat - sStar); unfold ratSq at this ⊢; grind
  have hle : 2 * sHat * sStar - 2 * rangeSum g0 g1 (fun j => βstar j * β j) ≤
      rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hle (rat_div_nonneg hgw h2s)
  have hc1 : (gw / (2 * sHat)) * (2 * sHat * sStar - 2 * rangeSum g0 g1 (fun j => βstar j * β j)) =
      gw * sStar - (gw / sHat) * rangeSum g0 g1 (fun j => βstar j * β j) := by grind
  grind

/-- **Exact Rational Active-SGL Unit-Direction Lipschitz WITHOUT Rational `‖β_g‖₂` (`<= std3`):**
For ANY rational `sHat ≥ m > 0`, `sStar ≥ m`, `|sHat² - ‖β_g‖₂²| ≤ Δ` (`0 ≤ Δ`):
`‖(gw / sHat) β_g - (gw / sStar) β*_g‖₂² ≤
(4 gw² / m²) * (‖β_g - β*_g‖₂² + Δ * (1 + sStar / sHat))`! -/
public theorem tier2_sgl_unit_dir_lipschitz_approx {p g0 g1 : Nat} {gw sHat sStar m Δ : Rat}
    {β βstar : RVec p} (_hgw : 0 ≤ gw) (hm : 0 < m) (hs : m ≤ sHat) (hsStar : m ≤ sStar)
    (hΔ0 : 0 ≤ Δ)
    (hΔ : (ratSq sHat - rangeSum g0 g1 (fun j => ratSq (β j))).abs ≤ Δ)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    rangeSum g0 g1 (fun j => ratSq ((gw / sHat) * β j - (gw / sStar) * βstar j)) ≤
      (4 * ratSq gw / ratSq m) *
        (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ * (1 + sStar / sHat)) := by
  have hsPos : 0 < sHat := by grind
  have hsSPos : 0 < sStar := by grind
  have hΔabs := rat_abs_le_iff.mp hΔ
  have hdiff : ∀ j : Fin p,
      (gw / sHat) * β j - (gw / sStar) * βstar j =
        (gw / sHat) * (β j - βstar j) + (gw * (sStar - sHat) / (sHat * sStar)) * βstar j :=
    fun j => by grind
  have hsq2 : rangeSum g0 g1 (fun j => ratSq ((gw / sHat) * β j - (gw / sStar) * βstar j)) ≤
      2 * ratSq (gw / sHat) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
      2 * ratSq (gw * (sStar - sHat) / (sHat * sStar)) * ratSq sStar := by
    rw [← hstarSq]; unfold rangeSum
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    refine finSum_le fun j => ?_
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr, and_self, ↓reduceIte]; rw [hdiff j]
      have h := ratSq_nonneg ((gw / sHat) * (β j - βstar j) -
        (gw * (sStar - sHat) / (sHat * sStar)) * βstar j)
      unfold ratSq at h ⊢; grind
    · simp only [hr, ↓reduceIte]; grind
  have hdot_le : rangeSum g0 g1 (fun j => β j * βstar j) ≤
      sHat * sStar + Δ * sStar / (2 * sHat) := by
    have hcs := cauchy_schwarz_sq
      (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then β j else 0)
      (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then βstar j else 0)
    have hd : dot (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then β j else 0)
        (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then βstar j else 0) =
        rangeSum g0 g1 (fun j => β j * βstar j) := by
      unfold dot rangeSum; exact finSum_congr fun j => by split <;> grind
    have h1 : normSq (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then β j else 0) =
        rangeSum g0 g1 (fun j => ratSq (β j)) := by
      unfold normSq rangeSum; exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
    have h2 : normSq (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then βstar j else 0) =
        ratSq sStar := by
      rw [← hstarSq]; unfold normSq rangeSum
      exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
    rw [hd, h1, h2] at hcs
    have hrhs_nn : 0 ≤ sHat * sStar + Δ * sStar / (2 * sHat) :=
      Rat.add_nonneg (Rat.mul_nonneg (by grind) (by grind))
        (rat_div_nonneg (Rat.mul_nonneg hΔ0 (by grind)) (by grind))
    have hsq_ub : ratSq (rangeSum g0 g1 (fun j => β j * βstar j)) ≤
        ratSq (sHat * sStar + Δ * sStar / (2 * sHat)) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right (by
        grind :
        rangeSum g0 g1 (fun j => ratSq (β j)) ≤ ratSq sHat + Δ) (ratSq_nonneg sStar)
      have hsq_extra : 0 ≤ ratSq (Δ * sStar / (2 * sHat)) := ratSq_nonneg _
      have hexp : ratSq (sHat * sStar + Δ * sStar / (2 * sHat)) =
          ratSq sHat * ratSq sStar + Δ * ratSq sStar + ratSq (Δ * sStar / (2 * sHat)) := by
        unfold ratSq; grind
      grind
    exact Rat.le_trans (rat_le_abs _)
      (rat_le_of_sq_le (rat_abs_nonneg _) hrhs_nn (by rw [rat_abs_sq]; exact hsq_ub))
  have htri : ratSq (sStar - sHat) ≤
      rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ * (1 + sStar / sHat) := by
    have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
        rangeSum g0 g1 (fun j => ratSq (β j)) + ratSq sStar -
        2 * rangeSum g0 g1 (fun j => β j * βstar j) := by
      rw [← hstarSq]; unfold rangeSum
      rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      exact finSum_congr fun j => by split <;> (try unfold ratSq) <;> grind
    have h2 : 2 * (Δ * sStar / (2 * sHat)) = Δ * (sStar / sHat) := by grind
    unfold ratSq at *; grind
  have hterm2 : ratSq (gw * (sStar - sHat) / (sHat * sStar)) * ratSq sStar =
      ratSq (gw / sHat) * ratSq (sStar - sHat) := by unfold ratSq; grind
  have hle_s : ratSq (gw / sHat) ≤ ratSq gw / ratSq m := by
    have hmsq : 0 < ratSq m := rat_mul_pos hm hm
    have hssq : ratSq m ≤ ratSq sHat := by
      unfold ratSq; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hs (by grind))
        (Rat.mul_le_mul_of_nonneg_right hs (by grind))
    have h1 : ratSq (gw / sHat) * ratSq sHat = ratSq gw := by unfold ratSq; grind
    rw [rat_le_div_iff hmsq]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hssq (ratSq_nonneg (gw / sHat)); grind
  have h2 := Rat.mul_le_mul_of_nonneg_left htri (ratSq_nonneg (gw / sHat))
  have hnn_d : 0 ≤ Δ * (1 + sStar / sHat) :=
    Rat.mul_nonneg hΔ0 (by have := rat_div_nonneg (by grind : 0 ≤ sStar) hsPos; grind)
  have hnn_b : 0 ≤ rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have h3 := Rat.mul_le_mul_of_nonneg_right hle_s (Rat.add_nonneg hnn_b hnn_d)
  have h4 : 0 ≤ ratSq (gw / sHat) * (Δ * (1 + sStar / sHat)) :=
    Rat.mul_nonneg (ratSq_nonneg _) hnn_d
  have h5 : 2 * ratSq (gw / sHat) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
      2 * ratSq (gw / sHat) * ratSq (sStar - sHat) ≤
      4 * (ratSq (gw / sHat) * (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
        Δ * (1 + sStar / sHat))) := by grind
  have h6 : 4 * (ratSq (gw / sHat) * (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
        Δ * (1 + sStar / sHat))) ≤
      (4 * ratSq gw / ratSq m) *
        (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ * (1 + sStar / sHat)) := by
    have hm := Rat.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Rat) ≤ 4)
    have hmul : 4 * (ratSq gw / ratSq m * (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
        Δ * (1 + sStar / sHat))) =
        (4 * ratSq gw / ratSq m) *
          (rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) + Δ * (1 + sStar / sHat)) := by grind
    grind
  grind

/-! ## 4. Additive Tier-2 Completeness Contracts (`<= std3`) -/

/-- Tighter `f64_mul_lo` shrink spec for active-SGL `tries < 6u`: multiplying a positive normal
`scale` by `d ≤ 1 - u64` drops by at least `(1 - 2 * u64)`! -/
@[expose] public def f64MulLoShrinkSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    pow2Z (-900) ≤ f64ValRat a ∧ f64ValRat a ≤ pow2Z 900 ∧
    pow2Z (-10) ≤ f64ValRat b ∧ f64ValRat b ≤ 1 - u64 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
        f64ValRat r →
      f64ValRat r ≤ f64ValRat a * f64ValRat b →
      f64ValRat r ≤ (1 - 2 * u64) * f64ValRat a →
      Q (r, ()) m

/-- Tighter `f64_sqrt_hi` upper bound `(1 + 5*u64)*B + 8*eta64` for active-SGL `tries < 6u`. -/
@[expose] public def f64SqrtHiTightSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ f64ValRat x ≤ pow2Z 900 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      0 ≤ f64ValRat r →
      f64ValRat x ≤ ratSq (f64ValRat r) →
      (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
        f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64) →
      Q (r, ()) m

/-- Tier-2 completeness contract for `bwen_primal_upper` (`P.ng > 0`, `ELITIST` + `GROUP_SGL`). -/
@[expose] public def bwenPrimalUpperT2CompSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      P.BoxFeas β ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite out'.P_hi = true →
        P.BoxFeas β →
        (∃ sβ : Fin P.effNg → Rat,
          P.NormBounds β sβ ∧
          P.unifiedObj β sβ ≤ f64ValRat out'.P_hi ∧
          ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
            f64ValRat out'.P_hi ≤ P.unifiedObj β s' + T2.E_primal_t2) →
        Q (true, ()) m'

/-- Tier-2 completeness contract for `bwen_group_is_pure`: returns `false` if `∀ j, P.rho j > 0`. -/
@[expose] public def bwenGroupIsPureT2CompSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, g0, g1, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧
      g0.toNat < g1.toNat ∧ g1.toNat ≤ P.p ∧
      (∀ j : Fin P.p, 0 < P.rho j) ∧
      Q (false, ()) m

/-- Tier-2 completeness contract for `bwen_group_conj_hi` (`BWEN`, `ELITIST`, active & inactive
`GROUP_SGL`), delivering BOTH exact soundness `P.BlockConjBound` AND the per-block KKT-aligned
infimal-convolution upper bound! -/
@[expose] public def bwenGroupConjHiT2CompSpec : Spec [i64, i64, i64, i64, i64, f64] [f64] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (hg : g.toNat < P.effNg) (betaWs thetaWs : List (BitVec 64))
      (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ betaPtr ≠ 0#64 ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      P.BoxFeas β ∧
      Tier2InactiveIdentified P T2.βstar T2.sStar β ∧
      normSq (vecSub β T2.βstar) ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (θ i).abs ≤ T2.boxReg.M_rHat ∧
        (θ i - P.res β i).abs ≤ T2.R.δ_r0) ∧
      f64IsFinite tauHi = true ∧ 0 ≤ f64ValRat tauHi ∧
      normSq θ ≤ ratSq (f64ValRat tauHi) ∧
      ratSq (f64ValRat tauHi) ≤
        2 * (P.n : Rat) * ratSq T2.boxReg.M_rHat + 300 * (P.n : Rat) * eta64 ∧
      let gF : Fin P.effNg := ⟨g.toNat, hg⟩
      ∀ (r : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
        out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.screenedCount = out0.screenedCount → out'.errCode = out0.errCode →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite r = true →
        P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
        (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
        P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
          T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
              T2.E_coord_dual_fp) +
          T2.E_blk_dual_fp →
        Q (r, ()) m'

/-- Tier-2 completeness contract for `bwen_dual_lower` (`return true` with tight `D_lo`). -/
@[expose] public def bwenDualLowerT2CompSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ betaPtr ≠ 0#64 ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      P.BoxFeas β ∧
      Tier2InactiveIdentified P T2.βstar T2.sStar β ∧
      normSq (vecSub β T2.βstar) ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (θ i).abs ≤ T2.boxReg.M_rHat ∧
        (θ i - P.res β i).abs ≤ T2.R.δ_r0) ∧
      ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.P_hi = out0.P_hi →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite out'.D_lo = true →
        (f64ValRat out'.D_lo).abs ≤ pow2Z 800 →
        (∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
        P.unifiedObj T2.βstar T2.sStar - f64ValRat out'.D_lo ≤
          (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
          (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2 →
        Q (true, ()) m'

/-- Tier-2 completeness contract for `bwen_rescale_kaczmarz_project`:
no-op when `∀ j, P.rho j > 0`. -/
@[expose] public def bwenRescaleKaczmarzT2CompSpec : Spec [i64, i64, i64] [] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ (∀ j : Fin P.p, 0 < P.rho j) ∧
      Q () m

/-- Tier-2 completeness contract for `bwen_rescale_compute_alpha`: returns `1.0` when
`∀ j, P.rho j > 0`! -/
@[expose] public def bwenRescaleComputeAlphaT2CompSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ (∀ j : Fin P.p, 0 < P.rho j) ∧
      Q (0x3FF0000000000000#64, ()) m

/-- Tier-2 completeness contract for `bwen_rescale_dual_for_beta` (`return true` on `retry = 0`
with `thetaWs' = rWs` exact!). -/
@[expose] public def bwenRescaleDualForBetaT2CompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (betaWs rWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ betaPtr ≠ 0#64 ∧
      betaWs.length = P.p ∧ rWs.length = P.n ∧ thetaWs.length = P.n ∧
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      P.BoxFeas β ∧
      Tier2InactiveIdentified P T2.βstar T2.sStar β ∧
      normSq (vecSub β T2.βstar) ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      (∀ i : Fin P.n,
        f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
        (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤ T2.R.δ_r0) ∧
      ∀ (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        (∀ i : Fin P.n,
          f64IsFinite (thetaWs'.getD i.val 0#64) = true ∧
          f64ValRat (thetaWs'.getD i.val 0#64) = f64ValRat (rWs.getD i.val 0#64)) →
        Q (true, ()) m'

/-- Tier-2 completeness contract for `bwen_check_cert_validated` (`return true` + full
`UnifiedCertWitness`!). -/
@[expose] public def bwenCheckCertValidatedT2CompSpec :
    Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, tolBits, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (sβ : Fin P.effNg → Rat) (betaWs thetaWs w2nWs : List (BitVec 64))
      (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧
      betaPtr ≠ 0#64 ∧ thetaPtr ≠ 0#64 ∧ work2nPtr ≠ 0#64 ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧ w2nWs.length = 2 * P.n ∧
      f64IsFinite tolBits = true ∧ 0 ≤ f64ValRat tolBits ∧
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      P.BoxFeas β ∧ P.NormBounds β sβ ∧
      Tier2InactiveIdentified P T2.βstar T2.sStar β ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      T2.E_cert_t2 < f64ValRat tolBits ∧
      P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
        min ((f64ValRat tolBits - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (θ i).abs ≤ T2.boxReg.M_rHat ∧
        (θ i - P.res β i).abs ≤ T2.R.δ_r0) ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        out'.certified = 1#64 → out'.errCode = 0#64 →
        UnifiedCertWitness P betaWs tolBits out'.D_lo out'.P_hi out'.gap_hi →
        Q (true, ()) m'

/-- Inactive-zero identifying block contract for `bwen_vsolv_update_group_elitist` (`ELITIST`). -/
@[expose] public def bwenVsolvUpdateGroupElitistIdentSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
      (hg : g.toNat < P.effNg) (sInit : Fin P.effNg → Rat) (ε0 : Rat),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      let gF : Fin P.effNg := ⟨g.toNat, hg⟩
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      P.gKind gF = .elitist ∧ 0 < P.gWeight gF ∧
      ColNorm2Tier2Ok P sb.cn2Ws ∧
      (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) ∧
      (∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true) ∧
      (∀ i : Fin P.n, (f64ValRat (sb.rWs.getD i.val 0#64) - P.res β0 i).abs ≤
        tier2DriftBound T2.R (P.g0 gF)) ∧
      Tier2Headroom T2.R (P.g1 gF - P.g0 gF) 1 β0 sInit ∧
      0 ≤ ε0 ∧
      P.unifiedObj β0 sInit - P.unifiedObj T2.βstar T2.sStar ≤ ε0 ∧
      ε0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk ≤ T2.ε_ident ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.betaTmpWs = sb.betaTmpWs →
        sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        let β' : RVec P.p := fun c => f64ValRat (sb'.betaWs.getD c.val 0#64)
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
          sb'.betaWs.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
        (∀ c : Fin P.p, f64IsFinite (sb'.betaWs.getD c.val 0#64) = true) →
        P.BoxFeas β' →
        (∀ i : Fin P.n, f64IsFinite (sb'.rWs.getD i.val 0#64) = true) →
        (∀ i : Fin P.n, (f64ValRat (sb'.rWs.getD i.val 0#64) - P.res β' i).abs ≤
          tier2DriftBound T2.R (P.g1 gF)) →
        (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → T2.βstar j = 0 → β' j = 0) →
        (∃ s' : Fin P.effNg → Rat,
          P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
          P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk) →
        Q (md, ()) m'

/-- Inactive-zero identifying contract for `bwen_vsolv_update_group_sgl` when `sStar g = 0`. -/
@[expose] public def bwenVsolvUpdateGroupSglZeroSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
      (hg : g.toNat < P.effNg) (sInit : Fin P.effNg → Rat),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      let gF : Fin P.effNg := ⟨g.toNat, hg⟩
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      P.gKind gF = .groupSgl ∧ 0 < P.gWeight gF ∧ T2.sStar gF = 0 ∧
      ColNorm2Tier2Ok P sb.cn2Ws ∧ GrpFrobOk P T2.R.M_X sb.gfrobWs ∧
      (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) ∧
      P.BoxFeas β0 ∧ P.NormBounds β0 sInit ∧
      (∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true) ∧
      (∀ i : Fin P.n, (f64ValRat (sb.rWs.getD i.val 0#64) - P.res β0 i).abs ≤
        tier2DriftBound T2.R (P.g0 gF)) ∧
      P.unifiedObj β0 sInit - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        let β' : RVec P.p := fun c => f64ValRat (sb'.betaWs.getD c.val 0#64)
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
          sb'.betaWs.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
        (∀ c : Fin P.p, f64IsFinite (sb'.betaWs.getD c.val 0#64) = true) →
        P.BoxFeas β' →
        (∀ i : Fin P.n, f64IsFinite (sb'.rWs.getD i.val 0#64) = true) →
        (∀ i : Fin P.n, (f64ValRat (sb'.rWs.getD i.val 0#64) - P.res β' i).abs ≤
          tier2DriftBound T2.R (P.g1 gF)) →
        (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = 0) →
        (∃ s' : Fin P.effNg → Rat,
          P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
          P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit) →
        Q (md, ()) m'

/-- Full-cycle inactive-zero identification contract for `bwen_vsolv_monotone_block_cycle`. -/
@[expose] public def bwenVsolvMonotoneBlockCycleT2IdentSpec : Spec [i64, i64] [f64] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
      (s0 : Fin P.effNg → Rat) (ε0 : Rat),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ColNorm2Tier2Ok P sb.cn2Ws ∧ GrpFrobOk P T2.R.M_X sb.gfrobWs ∧
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) ∧
      Tier2Headroom T2.R P.p P.effNg β0 s0 ∧
      0 ≤ ε0 ∧
      P.unifiedObj β0 s0 - P.unifiedObj T2.βstar T2.sStar ≤ ε0 ∧
      ε0 + T2.E_final_cyc ≤ T2.ε_ident ∧
      T2.E_ident_fp ≤ T2.δ_sc / 4 ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        let β' : RVec P.p := fun c => f64ValRat (sb'.betaWs.getD c.val 0#64)
        (∀ c : Fin P.p, f64IsFinite (sb'.betaWs.getD c.val 0#64) = true) →
        P.BoxFeas β' →
        Tier2InactiveIdentified P T2.βstar T2.sStar β' →
        (∃ s' : Fin P.effNg → Rat,
          P.NormBounds β' s' ∧
          P.unifiedObj β' s' - P.unifiedObj T2.βstar T2.sStar ≤ ε0 + T2.E_final_cyc) →
        Q (md, ()) m'

/-- Guaranteed `return true` Tier-2 dual-gap termination contract for `bwen_vsolv_solve_core`. -/
@[expose] public def bwenVsolvSolveCoreT2DualGapSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (s0 : Fin P.effNg → Rat) (H0 : Rat)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ Rm) m ∧
      probPtr ≠ 0#64 ∧ cfgPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      st.pBeta ≠ 0#64 ∧ st.pTheta ≠ 0#64 ∧ st.pWork2n ≠ 0#64 ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      T2.BudgetOk s0 H0 cfg.tol (if cfg.maxIters = 0#64 then 5000 else cfg.maxIters.toNat) ∧
      ∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        VsolvPtrsEq st' st →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st' sb' ⋆ Rm) m' →
        st'.cert.certified = 1#64 → st'.cert.errCode = 0#64 →
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
        Q (true, ()) m'

/-- Guaranteed `rc = 1#64` Tier-2 dual-gap termination contract for `bwen_verified_solve_arena`. -/
@[expose] public def bwenVerifiedSolveArenaT2DualGapSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∃ (pws aws : List (BitVec 64)) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
        (s0 : Fin P.effNg → Rat) (H0 : Rat),
        bytes64 pws = pb ∧ decodeProbWords pws = some P ∧ bytes64 aws = ab ∧
        bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length ∧ wb.length % 8 = 0 ∧
        workPtr.toNat + wb.length < 2 ^ 64 ∧ probPtr.toNat + pb.length < 2 ^ 64 ∧
        T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws) ∧
        ∀ (wb' : List UInt8) (m' : Mem 64),
          wb'.length = wb.length →
          (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
          BwenVsolvBytesWitness pb ab wb' →
          Q (1#64, ()) m'

#assert_std3 unifiedObj_strong_convex_dist_sq_rat
#assert_std3 tier2_sgl_active_cancel_approx
#assert_std3 tier2_sgl_unit_dir_lipschitz_approx

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
