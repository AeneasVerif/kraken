/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualRescaleCertComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrecomputeNorms
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Elitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Sgl
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SafeguardedStart
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.VerifiedSolveCore
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryPost
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.SolverComp`: Guaranteed Certified Exit (`rc = 1#64`) & 55-Fn `ModuleOk`

Verifies:
1. `bwen_vsolv_solve_core_comp_wp` (`bwenVsolvSolveCoreCompSpec`): under `DualGapBudgetOk`
   (Regime A `0 < ρMin ≤ cMin` OR Regime B `ρ = 0`, finite box), `bwen_vsolv_solve_core`
   UNCONDITIONALLY returns `true` with `st'.cert.certified = 1#64`, `errCode = bwenErrOk`,
   and `UnifiedCertWitness`!
2. `bwen_vsolv_solve_and_check_bytes_comp_wp` (`bwenVsolvSolveAndCheckBytesCompSpec`): whenever
   post-solve screening is disabled (`flags & 0x100 ≠ 0`) and `DualGapBudgetOk` holds,
   `bwen_vsolv_solve_and_check_bytes` GUARANTEES `rc = 1#64` together with `BwenVsolvBytesWitness`!
3. Packages `dualGapSolverCert`, `bwenDualGapTableImpl`, and `bwenDualGapModule_ok` (`55` fns,
   `<= std3`, zero `sorry`) for `Src.VerifiedSolver.bwenVerifiedSolverMod`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.SolverComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Elitist
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Sgl
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Dual-Gap Loop Invariant & Helper Lemmas -/

private structure BoxP (P : Prop) : Prop where
  unbox : P

private def DualGapLoopInv {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (βstar : RVec P.p) (H0 tol : Rat) (k : Nat) (betaWs : List (BitVec 64)) : Prop :=
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
  B.BoxFeas β ∧
  (0 < Reg.ρMin → Reg.ρMin ≤ Reg.cMin →
    B.obj β - B.obj βstar ≤
      ratPow (bwenCycleFactorQ P.p Reg.ρMin Reg.L) k * H0 +
        Reg.E_cyc / (1 - bwenCycleFactorQ P.p Reg.ρMin Reg.L)) ∧
  (0 < Reg.D_box2 → 0 < Reg.L → 0 < H0 → 0 < Reg.primalTargetBox tol →
    4 * Reg.E_w ≤ Reg.primalTargetBox tol →
    4 * Reg.E_floor_rho0 ≤ Reg.a_ccd * ratSq (Reg.primalTargetBox tol) →
    let b_eff := if 1 / H0 ≤ (5 / 32) * Reg.a_ccd then 1 / H0 else (5 / 32) * Reg.a_ccd
    let h := B.obj β - B.obj βstar
    h ≤ Reg.primalTargetBox tol ∨
      (Reg.primalTargetBox tol < h ∧ h ≤ H0 ∧ 1 / H0 + b_eff * (k : Rat) ≤ 1 / h))

private theorem dualGapLoopInv_zero {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {βstar : RVec P.p} {H0 tol : Rat} {betaWs : List (BitVec 64)}
    (hNg0 : P.ng = 0)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hStart : Tier1StartOk P betaWs) :
    DualGapLoopInv Reg βstar H0 tol 0 betaWs := by
  obtain ⟨hfin, hbox, hobjLe⟩ := hStart loVal hiVal hlo hhi hcurv
  have hobj0 := hobjLe hNg0
  have hh0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (fun c => f64ValRat (betaWs.getD c.val 0#64)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0 := by grind
  refine ⟨hfin, hbox, fun hρPos _ => ?_, fun _ _ _ _ _ _ => ?_⟩
  · have ⟨_, hq1⟩ := bwenCycleFactorQ_bounds P.p (L := Reg.L) hρPos
    have hEdiv : 0 ≤ Reg.E_cyc / (1 - bwenCycleFactorQ P.p Reg.ρMin Reg.L) :=
      rat_div_nonneg (Reg.E_cyc_nonneg hρPos) (by grind)
    rw [ratPow_zero]; grind
  · by_cases hle :
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
          (fun c => f64ValRat (betaWs.getD c.val 0#64)) -
          (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ Reg.primalTargetBox tol
    · exact Or.inl hle
    · right
      have hgt : Reg.primalTargetBox tol <
          (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
            (fun c => f64ValRat (betaWs.getD c.val 0#64)) -
            (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar := by grind
      have hinv := rat_one_div_le_one_div (by grind) hh0
      refine ⟨hgt, hh0, ?_⟩
      change 1 / H0 + _ * (0 : Rat) ≤ _; grind

private theorem dualGapLoopInv_step {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {βstar : RVec P.p} {H0 tol : Rat} {k : Nat}
    {cn2Ws betaWs betaWs' : List (BitVec 64)}
    (hNg0 : P.ng = 0)
    (hStar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar) (hH0nn : 0 ≤ H0)
    (hCn2 : ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) cn2Ws)
    (hInv : DualGapLoopInv Reg βstar H0 tol k betaWs)
    (hStep : P.ng = 0 → Tier1CycleProgress P cn2Ws betaWs betaWs') :
    DualGapLoopInv Reg βstar H0 tol (k + 1) betaWs' := by
  obtain ⟨hfin0, hbox0, hRegA0, hRegB0⟩ := hInv
  obtain ⟨hfin1, hbox1, hProg⟩ := hStep hNg0 loVal hiVal hlo hhi hcurv Reg hCn2 hfin0 hbox0
  obtain ⟨hStepA, hStepB⟩ := hProg βstar hStar
  refine ⟨hfin1, hbox1, fun hρPos hρLe => ?_, fun hDbox hL hH0p hepsP hEw hEfl => ?_⟩
  · have ⟨hq'0, hq'Le, hq1⟩ :=
      BwenBoxRegime.bwenCycleFactorQCurv_le (L := Reg.L) P.p hρPos hρLe
    exact contractive_floor_step_of_le_q hq'0 hq'Le hq1 hH0nn
      (Reg.E_cyc_curv_floor_eq hρPos) (hRegA0 hρPos hρLe) (hStepA hρPos hρLe)
  · have haPos : 0 < Reg.a_ccd := Reg.a_ccd_pos hDbox hL
    have hbH0 : (if 1 / H0 ≤ (5 / 32) * Reg.a_ccd then 1 / H0 else (5 / 32) * Reg.a_ccd) ≤
      1 / H0 := by
      split
      · exact Rat.le_refl
      · grind
    have hba : (if 1 / H0 ≤ (5 / 32) * Reg.a_ccd then 1 / H0 else (5 / 32) * Reg.a_ccd) ≤
        (5 / 32) * Reg.a_ccd := by
      split
      · assumption
      · exact Rat.le_refl
    exact reciprocal_trapping_step haPos hepsP hbH0 hba hEw hEfl (hStepB hDbox hL).1
      (hRegB0 hDbox hL hH0p hepsP hEw hEfl)

private theorem dualGapLoopInv_exit {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {βstar : RVec P.p} {H0 tol : Rat} {K : Nat} {betaWs : List (BitVec 64)}
    (hH0nn : 0 ≤ H0)
    (hReg : (0 < Reg.ρMin ∧ Reg.ρMin ≤ Reg.cMin ∧
        Reg.E_cyc / (1 - bwenCycleFactorQ P.p Reg.ρMin Reg.L) < Reg.primalTargetRho tol ∧
        Reg.bwenDualGapIterBoundRho H0 tol ≤ K) ∨
      (0 < Reg.D_box2 ∧ 0 < Reg.L ∧ 0 < H0 ∧ Reg.E_cert_box_base < tol ∧
        0 < Reg.primalTargetBox tol ∧ 4 * Reg.E_w ≤ Reg.primalTargetBox tol ∧
        4 * Reg.E_floor_rho0 ≤ Reg.a_ccd * ratSq (Reg.primalTargetBox tol) ∧
        Reg.bwenDualGapIterBoundBox H0 tol ≤ K))
    (hInv : DualGapLoopInv Reg βstar H0 tol K betaWs) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
    B.BoxFeas β ∧
    ((0 < Reg.ρMin ∧ B.obj β - B.obj βstar ≤ Reg.primalTargetRho tol) ∨
     (Reg.E_cert_box_base < tol ∧ B.obj β - B.obj βstar ≤ Reg.primalTargetBox tol)) ∧
    (∃ c : Fin P.p, 0 < P.rho c ∨ loVal c ≠ 0 ∨ hiVal c ≠ 0) := by
  obtain ⟨hfin, hbox, hRegA, hRegB⟩ := hInv
  refine ⟨hfin, hbox, ?_, ?_⟩
  · rcases hReg with ⟨hρPos, hρLe, hFloor, hK⟩ |
      ⟨hDbox, hL, hH0p, hTolBase, hepsP, hEw, hEfl, hK⟩
    · exact Or.inl ⟨hρPos, Rat.le_trans (hRegA hρPos hρLe)
        (bwenCodeIterBound_hit hρPos hH0nn hFloor hK)⟩
    · have haPos : 0 < Reg.a_ccd := Reg.a_ccd_pos hDbox hL
      have hbPos : 0 < (if 1 / H0 ≤
        (5 / 32) * Reg.a_ccd then 1 / H0 else (5 / 32) * Reg.a_ccd) := by
        split
        · exact rat_div_pos (by decide) hH0p
        · exact rat_mul_pos (by grind) haPos
      exact Or.inr ⟨hTolBase, reciprocal_trapping_exit_le hepsP hbPos
        (hRegB hDbox hL hH0p hepsP hEw hEfl) (bwenCodeIterBoundRho0_fuel Reg hK)⟩
  · rcases hReg with ⟨hρPos, _, _, _⟩ | ⟨hDbox, _, _, _, _, _, _, _⟩
    · let c0 : Fin P.p := ⟨0, P.hp.1⟩
      have h1 : Reg.ρMin ≤ P.rho c0 := Reg.hrhoLo c0
      exact ⟨c0, Or.inl (by grind)⟩
    · exact Classical.byContradiction fun hAll => by
        have hZ : ∀ c : Fin P.p, loVal c = 0 ∧ hiVal c = 0 := fun c => by
          by_cases hl : loVal c = 0
          · by_cases hh : hiVal c = 0
            · exact ⟨hl, hh⟩
            · exact False.elim (hAll ⟨c, Or.inr (Or.inr hh)⟩)
          · exact False.elim (hAll ⟨c, Or.inr (Or.inl hl)⟩)
        have hD0 : Reg.D_box2 = 0 := by
          unfold BwenBoxRegime.D_box2
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
            have ⟨h1, h2⟩ := hZ c
            change ratSq (hiVal c - loVal c) = 0
            rw [h1, h2]; unfold ratSq; grind), finSum_zero]
        grind

private theorem regime_refresh_res_bound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) :
    (∀ i : Fin n, (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r) ∧
    2 * R.M_r + 2 * (p : Rat) * eta64 < pow2Z 900 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  constructor
  · intro i
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p =>
      R.M_X * R.M_β) := by
      refine finSum_le fun j => ?_; rw [rat_abs_mul]
      have hβj : (β j).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j; rw [rat_abs_le_iff] at hlB hhB ⊢
        grind
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
    rw [finSum_const] at hb
    have hmul : (p : Rat) * (R.M_X * R.M_β) = (p : Rat) * R.M_X * R.M_β := by grind
    unfold BwenBoxRegime.M_r; have := R.hy i; grind
  · have hMr421 : R.M_r ≤ pow2Z 421 := by
      have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
        have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
        rwa [← pow2Z_add] at hm
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
      rw [← pow2Z_add] at hm
      have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
      have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
      unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind
    have hpe : 2 * (p : Rat) * eta64 ≤ pow2Z 422 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h54 : 2 * pow2Z (-1055) = pow2Z (-1054) := (pow2Z_add_one (-1055)).symm
      have hle := pow2Z_le_of_le (show (-1054 : Int) ≤ 422 by omega); grind
    have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
    have h423 : pow2Z 423 = 2 * pow2Z 422 := pow2Z_add_one 422
    have h424 : pow2Z 424 = 2 * pow2Z 423 := pow2Z_add_one 423
    have hle : pow2Z 424 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
    have h423p := pow2Z_pos 423
    grind

private theorem regime_res_abs_le_Mr' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, show B.y i + -(finSum fun j : Fin p => B.X i j * β j) =
    B.y i - finSum fun j : Fin p => B.X i j * β j by grind] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j); unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p =>
      R.M_X * R.M_β) := by
      refine finSum_le fun j => ?_; rw [rat_abs_mul]
      have hβj : (β j).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j; rw [rat_abs_le_iff] at hlB hhB ⊢
        grind
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
    rw [finSum_const] at hb
    have hmul : (p : Rat) * (R.M_X * R.M_β) = (p : Rat) * R.M_X * R.M_β := by grind
    grind
  have := R.hy i; grind

/-! ## 2. `bwen_vsolv_solve_core_comp_wp` (Guaranteed `return true` under `DualGapBudgetOk`) -/

private c0_subexpr! corePostPreNormSub from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]

set_option maxHeartbeats 500000 in
private theorem solve_core_post_prenorm_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hRescaleComp : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaCompSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hCheckValComp : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedCompSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec)
    {probPtr cfgPtr stPtr maxIters checkEveryW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {βstar : RVec P.p} {H0 : Rat}
    {cfg : BwenVsolvCfgStruct} {st st1 : BwenVsolvStateStruct} {sb1 : VsolvBufs}
    {Rm : Mem 64 → Prop} {m1 : Mem 64}
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0)
    (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hmaxEffEq : maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (hRhoSep : Reg.RhoWellSeparated)
    (hStar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hMin : ∀ γ, (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas γ →
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj γ)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hReg : (0 < Reg.ρMin ∧ Reg.ρMin ≤ Reg.cMin ∧
        Reg.E_cyc / (1 - bwenCycleFactorQ P.p Reg.ρMin Reg.L) <
          Reg.primalTargetRho (f64ValRat cfg.tol) ∧
        Reg.bwenDualGapIterBoundRho H0 (f64ValRat cfg.tol) ≤ bwenVsolvMaxItersEff cfg) ∨
      (0 < Reg.D_box2 ∧ 0 < Reg.L ∧ 0 < H0 ∧ Reg.E_cert_box_base < f64ValRat cfg.tol ∧
        0 < Reg.primalTargetBox (f64ValRat cfg.tol) ∧
        4 * Reg.E_w ≤ Reg.primalTargetBox (f64ValRat cfg.tol) ∧
        4 * Reg.E_floor_rho0 ≤ Reg.a_ccd * ratSq (Reg.primalTargetBox (f64ValRat cfg.tol)) ∧
        Reg.bwenDualGapIterBoundBox H0 (f64ValRat cfg.tol) ≤ bwenVsolvMaxItersEff cfg))
    (hpBetaNe : st.pBeta ≠ 0#64) (hpThetaNe : st.pTheta ≠ 0#64) (hpW2nNe : st.pWork2n ≠ 0#64)
    (hPtrs1 : VsolvPtrsEq st1 st) (hIt1Z : st1.iters = 0#64)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 Rm m1)
    (hCn2B : ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) sb1.cn2Ws)
    (hColdB : cfg.warmStart = 0#32 →
      ∀ j : Fin P.p, sb1.betaWs.getD j.val 0#64 =
        ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = bwenErrOk →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m')) :
    wp Γ Q X (corePostPreNormSub probPtr cfgPtr stPtr maxIters checkEveryW) m1 := by
  unfold corePostPreNormSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hmlV1 := fullMem_view.mp hm1
  sym =>
    fsteps_nogrp
    ftactic => {
  -- Join before `u64 since_chk = 0ULL; while (st->iters < max_iters)`
  refine wp_join0
    (fun mS =>
      ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
        VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧ sbS.cn2Ws = sb1.cn2Ws ∧
        VsolvBufsWf P.n P.p P.ng stS sbS ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS Rm mS ∧
        Tier1StartOk P sbS.betaWs)
    (fun _ mS ⟨stS, sbS, hPtrsS, hItS, hCn2S, hWfS, hmS, hStartS⟩ => ?_)
    (fun Jmain hJmain => ?_)
  rotate_left 1
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
            (hSafeStart (probPtr, cfgPtr, stPtr, ()) m1 _ X
              ⟨ps, pb, P, cfg, st1, sb1, Rm, hm1, hVal, hWf1,
                fun okS stS sbS mS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                    _ hCn2S _ _ _ _ hWfS hmS hT hF => ?_⟩)
          have hPtrsS : VsolvPtrsEq stS st :=
            vsolvPtrsEq_trans ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hPtrs1
          cases okS
          · sym =>
              fsteps_nogrp
              tactic => exact ⟨stS, sbS, hPtrsS, hit.trans hIt1Z, hCn2S, hWfS, hmS, hF rfl⟩
          · sym =>
              fsteps_nogrp
              tactic =>
                obtain ⟨hcert, herr, _, _, _, hw⟩ := hT rfl
                exact hQP.unbox stS sbS mS hPtrsS hWfS hmS hcert herr hw
      · ftactic =>
          have hwsEq : cfg.warmStart = 0#32 := by assumption
          have hStartCold : Tier1StartOk P sb1.betaWs :=
            tier1StartOk_of_zeroClamp hVal (fun k => hColdB hwsEq k)
          refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
          let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
          have hm3V := fullMem_view.mp hm3
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3 fun okR thWs4 cert4 m4 hWf4 hm4 =>
                  ?_))
              let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
              let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
              cases okR
              · sym =>
                  fsteps_nogrp
                  tactic => exact ⟨st4, sb4, hPtrs1, hIt1Z, rfl, hWf4, hm4, hStartCold⟩
              have hm4V := fullMem_view.mp hm4
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call
                    (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
                    (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
                      fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
                  let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
                  let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
                  cases okC
                  · sym =>
                      fsteps_nogrp
                      tactic => exact ⟨st5, sb5, hPtrs1, hIt1Z, rfl, hWf5, hm5, hStartCold⟩
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
                        exact hQP.unbox st5 sb5 m5 hPtrs1 hWf5 hm5 hcert herr hw
  -- Main `while (st->iters < max_iters)` loop + post-loop completeness!
  have hLoop0 : DualGapLoopInv Reg βstar H0 (f64ValRat cfg.tol) 0 sbS.betaWs :=
    dualGapLoopInv_zero Reg hNg0 hH0 hStartS
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i64])
        (fun n (_, ()) ml =>
          ∃ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs),
            VsolvPtrsEq stL st ∧
            stL.iters.toNat ≤ bwenVsolvMaxItersEff cfg ∧
            n = bwenVsolvMaxItersEff cfg - stL.iters.toNat ∧
            sbL.cn2Ws = sb1.cn2Ws ∧
            VsolvBufsWf P.n P.p P.ng stL sbL ∧
            FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL Rm ml ∧
            DualGapLoopInv Reg βstar H0 (f64ValRat cfg.tol) stL.iters.toNat sbL.betaWs)
        (fun Jw n (sc, ()) ml ihW ⟨stL, sbL, hPtrsL, hItLe, hnEq, hCn2L, hWfL, hmL, hInvL⟩ => ?_)
        (fun Jw hJw => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          tactic =>
            have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
            exact hJw (bwenVsolvMaxItersEff cfg) (0#64, ()) mS
              ⟨stS, sbS, hPtrsS, by omega, by omega, hCn2S, hWfS, hmS, h0.symm ▸ hLoop0⟩
      have hmLV := fullMem_view.mp hmL
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hItLt : stL.iters.toNat < bwenVsolvMaxItersEff cfg := by
              have : stL.iters.toNat < maxIters.toNat := (by assumption); omega
            refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
              (hMonoBlk (probPtr, stPtr, ()) ml _ X
                ⟨ps, pb, P, stL, sbL, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
                  sep_cast hmL (by unfold FullMem; ac_rfl), hVal, hWfL,
                  fun md sbL1 mL1 _ _ hCn2_1 _ _ _ _ _ hWfL1 hmL1 hProg1 => ?_⟩)
            have hmL1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL1 Rm mL1 :=
              sep_cast hmL1 (by unfold FullMem; ac_rfl)
            have hInv1 := dualGapLoopInv_step Reg hNg0 hStar hH0nn (hCn2L ▸ hCn2B) hInvL hProg1
            have hmL1V := fullMem_view.mp hmL1'
            let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
            have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
              bv64_add1_toNat stL.iters (by have := maxIters.isLt; omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_bind_mem_fresh
                  (P := FullMem probPtr ps pb cfgPtr cfg stPtr stL1 sbL1 Rm)
                  (by apply fullMem_view.mpr; dsimp only [stL1]; framecalc)
                  fun mL1' hmL1' => ?_
                have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
                refine wp_join_group (ts := [i64])
                  (fun _ mN =>
                    ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
                      VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
                      sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧
                      VsolvBufsWf P.n P.p P.ng stN sbN ∧
                      FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN Rm mN)
                  (fun _ (scN, ()) mN ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hWfN, hmN⟩ => ?_)
                  (fun Jnx hJnx => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ihW (bwenVsolvMaxItersEff cfg - stN.iters.toNat) (scN, ()) mN
                        (by rw [hItN, hItAdd]; omega)
                        ⟨stN, sbN, hPtrsN, by rw [hItN, hItAdd]; omega, rfl, hCn2N, hWfN, hmN,
                          hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1)⟩
                refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
                rotate_left 1
                · sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | exact hJck
                      | exact ⟨stL1, sbL1, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfL1', hmL1'⟩
                have hmL1'V := fullMem_view.mp hmL1'
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
                      (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1' fun rWsC mC hWfC hmC => ?_))
                    let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
                    have hmCV := fullMem_view.mp hmC
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
                          (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
                            fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
                        let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
                        let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
                        cases okR
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              exact ⟨stC2, sbC2, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfC2, hmC2⟩
                        have hmC2V := fullMem_view.mp hmC2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call
                              (vs :=
                                (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol, stL1.pWork2n, stPtr,
                                ())) rfl
                              (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2
                                fun okC w2nC certC3 mC3 hWfC3 hmC3 hokC => ?_))
                            let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
                            let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
                            cases okC
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  exact ⟨stC3, sbC3, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfC3,
                                  hmC3⟩
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
                                  exact hQP.unbox stC3 sbC3 mC3 hPtrsL hWfC3 hmC3 hcert herr hw
        -- Post-loop exit (`stL.iters = maxItersEff`): COMPLETENESS CHAIN GUARANTEES `return true`!
        ·
          ftactic =>
            have hItEq : stL.iters.toNat = bwenVsolvMaxItersEff cfg := by
              have hnot : ¬(stL.iters.toNat < maxIters.toNat) := (by assumption); omega
            obtain ⟨hBetaFinL, hBoxL, hTargetL, hNonZero⟩ :=
              dualGapLoopInv_exit Reg hH0nn hReg (hItEq ▸ hInvL)
            let βL : RVec P.p := fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)
            have ⟨hMrRow, hMr900⟩ := regime_refresh_res_bound Reg hBoxL
            let Rref : Mem 64 → Prop :=
              BwenVsolvCfgMem cfgPtr cfg ⋆ BwenVsolvStateMem stPtr stL ⋆
              array64 stL.pTheta sbL.thetaWs ⋆ array (t := i8) stL.pScreen sbL.scrBs ⋆
              array64 stL.pColNorm2 sbL.cn2Ws ⋆ array64 stL.pColNormHi sbL.cnhWs ⋆
              array64 stL.pGrpFrob sbL.gfrobWs ⋆ array64 stL.pWork2n sbL.w2nWs ⋆
              array64 stL.pBetaPrev sbL.betaPrevWs ⋆ array64 stL.pBetaTmp sbL.betaTmpWs ⋆
              array64 stL.pRTmp sbL.rTmpWs ⋆ Rm
            refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
              (hRefr (probPtr, stL.pBeta, stL.pR, ()) ml _ X
                ⟨ps, pb, P, sbL.betaWs, sbL.rWs, Rref,
                  by
                    unfold FullMem VsolvStateMem at hmL; dsimp only [Rref]
                    exact sep_cast hmL (by ac_rfl),
                  hVal, hWfL.1, hWfL.2.2.2.2.2.2.1, fun rWsF mF1 hrFL hmF1 hRefBd => ?_⟩)
            have hRefI := hRefBd Reg.M_r Reg.M_r_nonneg hBetaFinL hMrRow hMr900
            have hRefδ : ∀ i : Fin P.n,
                f64IsFinite (rWsF.getD i.val 0#64) = true ∧
                (f64ValRat (rWsF.getD i.val 0#64) - B.res βL i).abs ≤ Reg.δ_r0 ∧
                (f64ValRat (rWsF.getD i.val 0#64)).abs ≤ Reg.M_rHat := fun i => by
              obtain ⟨hf, herr⟩ := hRefI i
              have hresEq : P.res βL i = B.res βL i := rfl
              rw [hresEq] at herr
              have h1 :=
                Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                P.p)) (Rat.le_of_lt u64_pos))
                Reg.M_r_nonneg
              have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
              have hδ0 : (f64ValRat (rWsF.getD i.val 0#64) - B.res βL i).abs ≤ Reg.δ_r0 := by
                unfold BwenBoxRegime.δ_r0; grind
              have htri :=
                rat_abs_add_le (f64ValRat (rWsF.getD i.val 0#64) - B.res βL i) (B.res βL i)
              rw [show f64ValRat (rWsF.getD i.val 0#64) - B.res βL i + B.res βL i =
                f64ValRat (rWsF.getD i.val 0#64) by grind] at htri
              have hrb := regime_res_abs_le_Mr' Reg hBoxL i
              have hδMax : Reg.δ_r0 ≤ Reg.δ_rMax := by
                unfold BwenBoxRegime.δ_r0 BwenBoxRegime.δ_rMax; grind
              exact ⟨hf, hδ0, by unfold BwenBoxRegime.M_rHat; grind⟩
            let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
            have hWfF1 : VsolvBufsWf P.n P.p P.ng stL sbF1 :=
              ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1, hWfL.2.2.2.2.1,
               hWfL.2.2.2.2.2.1, hrFL, hWfL.2.2.2.2.2.2.2⟩
            have hmF1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbF1 Rm mF1 := by
              unfold FullMem VsolvStateMem; dsimp only [Rref] at hmF1
              exact sep_cast hmF1 (by ac_rfl)
            have hmF1V := fullMem_view.mp hmF1'
            have hstLBetaNe : stL.pBeta ≠ 0#64 := hPtrsL.1.symm ▸ hpBetaNe
            have hstLThetaNe : stL.pTheta ≠ 0#64 := hPtrsL.2.1.symm ▸ hpThetaNe
            have hstLW2nNe : stL.pWork2n ≠ 0#64 := hPtrsL.2.2.2.2.2.2.2.1.symm ▸ hpW2nNe
            sym =>
              fsteps_nogrp
              ftactic =>
                let Rres : Mem 64 → Prop :=
                  BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr stL ⋆
                  array (t := i8) stL.pScreen sbF1.scrBs ⋆ array64 stL.pColNorm2 sbF1.cn2Ws ⋆
                  array64 stL.pColNormHi sbF1.cnhWs ⋆ array64 stL.pGrpFrob sbF1.gfrobWs ⋆
                  array64 stL.pWork2n sbF1.w2nWs ⋆ array64 stL.pBetaPrev sbF1.betaPrevWs ⋆
                  array64 stL.pBetaTmp sbF1.betaTmpWs ⋆ array64 stL.pRTmp sbF1.rTmpWs ⋆ Rm
                refine head_wp_call
                  (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ())) rfl
                  (hRescaleComp (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ()) mF1 _ X
                    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg,
                      sbF1.betaWs, sbF1.rWs, sbF1.thetaWs, stL.cert, Rres,
                      by unfold FullMem at hmF1'; rw [vsolvStateMem_split_cert] at hmF1'
                         simp only [hstLBetaNe, ↓reduceIte]; dsimp only [Rres]
                         exact sep_cast hmF1' (by ac_rfl),
                      hVal, hNg0, hRhoSep, hNonZero, fun _ => hWfF1.1, hrFL, hWfF1.2.1,
                      fun i => ⟨(hRefδ i).1, (hRefδ i).2.2⟩,
                      fun thWsF certF mF2 hthL hmF2 hThEq => ?_⟩)
                let stF2 : BwenVsolvStateStruct := { stL with cert := certF }
                let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
                have hWfF2 : VsolvBufsWf P.n P.p P.ng stF2 sbF2 := ⟨hWfF1.1, hthL, hWfF1.2.2⟩
                have hmF2' : FullMem probPtr ps pb cfgPtr cfg stPtr stF2 sbF2 Rm mF2 := by
                  simp only [hstLBetaNe, ↓reduceIte] at hmF2
                  unfold FullMem; rw [vsolvStateMem_split_cert]
                  dsimp only [VsolvStateRest, Rres] at hmF2 ⊢; exact sep_cast hmF2 (by ac_rfl)
                have hmF2V := fullMem_view.mp hmF2'
                dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let Rcc : Mem 64 → Prop :=
                      BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr stF2 ⋆
                      array (t := i8) stF2.pScreen sbF2.scrBs ⋆ array64 stF2.pColNorm2 sbF2.cn2Ws ⋆
                      array64 stF2.pColNormHi sbF2.cnhWs ⋆ array64 stF2.pGrpFrob sbF2.gfrobWs ⋆
                      array64 stF2.pR sbF2.rWs ⋆ array64 stF2.pBetaPrev sbF2.betaPrevWs ⋆
                      array64 stF2.pBetaTmp sbF2.betaTmpWs ⋆ array64 stF2.pRTmp sbF2.rTmpWs ⋆ Rm
                    refine head_wp_call
                      (vs :=
                        (probPtr, stF2.pBeta, stF2.pTheta, cfg.tol, stF2.pWork2n, stPtr, ())) rfl
                      (hCheckValComp
                        (probPtr, stF2.pBeta, stF2.pTheta, cfg.tol, stF2.pWork2n, stPtr, ()) mF2 _ X
                        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, βstar,
                          sbF2.betaWs, sbF2.thetaWs, sbF2.w2nWs, stF2.cert, Rcc,
                          by unfold FullMem at hmF2'; rw [vsolvStateMem_split_cert] at hmF2'
                             dsimp only [Rcc]; exact sep_cast hmF2' (by ac_rfl),
                          hVal, hNg0, hRhoSep, hstLBetaNe, hstLThetaNe, hstLW2nNe,
                          htolF, htolNN, hWfF2.1, hthL, hWfF2.2.2.2.2.2.2.2.1,
                          hBetaFinL, fun i => (hThEq i).1, hBoxL, hStar, hMin,
                          fun i => by dsimp only [sbF2]; rw [(hThEq i).2]; exact (hRefδ i).2.1,
                          hTargetL,
                          fun w2nF certF3 mF3 hw2nL hmF3 hcert3 herr3 _ _ hw3 => ?_⟩)
                    let stF3 : BwenVsolvStateStruct := { stF2 with cert := certF3 }
                    let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
                    have hWfF3 : VsolvBufsWf P.n P.p P.ng stF3 sbF3 :=
                      ⟨hWfF2.1, hWfF2.2.1, hWfF2.2.2.1, hWfF2.2.2.2.1, hWfF2.2.2.2.2.1,
                       hWfF2.2.2.2.2.2.1, hWfF2.2.2.2.2.2.2.1, hw2nL, hWfF2.2.2.2.2.2.2.2.2⟩
                    have hmF3' : FullMem probPtr ps pb cfgPtr cfg stPtr stF3 sbF3 Rm mF3 := by
                      unfold FullMem; rw [vsolvStateMem_split_cert]
                      dsimp only [VsolvStateRest, Rcc] at hmF3 ⊢; exact sep_cast hmF3 (by ac_rfl)
                    dsimp only
                    sym =>
                      fsteps
                      tactic => exact hQP.unbox stF3 sbF3 mF3 hPtrsL hWfF3 hmF3' hcert3 herr3 hw3 }

set_option maxHeartbeats 500000 in
public theorem bwen_vsolv_solve_core_comp_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hRescaleComp : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaCompSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hCheckValComp : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedCompSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec) :
    ∀ xs m Q X, bwenVsolvSolveCoreCompSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, cfg, st, sb, Rm, hm, hpNe, hcfgNe, hstNe, hpBetaNe, hpThetaNe, hpW2nNe,
      hVal, hWf, hBudget, hQ⟩
  rcases hBudget with ⟨hNg0, htolF, htolNN, _hMax63, loVal, hiVal, hlo, hhi, hcurv, Reg,
    βstar, H0, hRhoSep, hStar, hMin, hH0, hH0nn, hReg⟩
  have hQP : BoxP (∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' Rm m' →
      st'.cert.certified = 1#64 → st'.cert.errCode = bwenErrOk →
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
      Q (true, ()) m') :=
    ⟨fun st' sb' m' hpt hwf' hm' hcert herr hw =>
      hQ st' sb' m' hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1 hpt.2.2.2.2.2.1
        hpt.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2.2.1
        hpt.2.2.2.2.2.2.2.2.2.2 hwf' hm' hcert herr hw⟩
  clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLens : ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
      pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
      pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
      pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
      pb.hiWs.length = ps.p.toNat ∧
      (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
        pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
        pb.gKindWs.length = ps.nGroups.toNat ∧
        pb.gWws.length = ps.nGroups.toNat) := fun _ _ =>
    ⟨hPn ▸ hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.1, hPn ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPp ▸ hloL, hPp ▸ hhiL,
     fun hgt _ => hPng ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hPng ▸ hgt)⟩
  unfold Func.wp bwen_vsolv_solve_core_body
  refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jbad1 hJbad1 => ?_)
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate (probPtr, ()) mem _ X ⟨fun h0 => absurd h0 hpNe, fun _ =>
      ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ Rm,
        sep_cast hm (by ac_rfl), hLens, fun okV hokV => ?_⟩⟩)
  cases okV
  · exact absurd (hokV.mpr ⟨P, hVal⟩) Bool.false_ne_true
  sym =>
    fsteps_nogrp
    ftactic =>
        refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jbad2 hJbad2 => ?_)
        have hmV := fullMem_view.mp hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_same (ts := [i64])
                (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
                (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
              rotate_left 1
              · sym =>
                  fsteps_nogrp
                  · tactic => unfold bwenVsolvMaxItersEff; have h0 : cfg.maxIters = 0#64 :=
                      (by assumption); simp [h0]
                  · tactic => unfold bwenVsolvMaxItersEff; have hne : cfg.maxIters ≠ 0#64 :=
                      (by assumption); simp [hne]
              refine wp_join_same_uncond (ts := [i64])
                (fun _ (chkFreq, ()) => ?_) (fun Jcf hJcf => ?_)
              rotate_left 1
              · sym => fsteps_nogrp; all_goals tactic => exact hJcf _
              sym =>
                fsteps_nogrp
                ftactic =>
                  let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
                  have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWf
                  refine wp_bind_mem_fresh
                    (P := FullMem probPtr ps pb cfgPtr cfg stPtr st0 sb Rm)
                    (by apply fullMem_view.mpr; dsimp only [st0]; framecalc)
                    fun m0 hm0 => ?_
                  refine wp_loop_inv_mu (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ P.p ∧
                      ∃ (scrBs' : List (BitVec 8)) (betaWs' : List (BitVec 64)),
                        scrBs'.length = P.p ∧ betaWs'.length = P.p ∧
                        (cfg.warmStart = 0#32 →
                          ∀ k : Fin P.p, k.val < j.toNat →
                            betaWs'.getD k.val 0#64 =
                              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
                        FullMem probPtr ps pb cfgPtr cfg stPtr st0
                          { sb with scrBs := scrBs', betaWs := betaWs' } Rm ml)
                    (fun (j, ()) => P.p - j.toNat)
                    (fun Ji hJi => by
                      sym => fsteps; tactic =>
                        exact ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
                          fun _ _ h => by simp at h, hm0⟩)
                    (fun Ji (j, ()) ml ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI =>
                      ?_)
                  have hmlV := fullMem_view.mp hml
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat < P.p := by omega
                        refine wp_join0
                          (fun mA => ∃ betaWs'' : List (BitVec 64),
                            betaWs''.length = P.p ∧
                            (cfg.warmStart = 0#32 →
                              ∀ k : Fin P.p, k.val < j.toNat + 1 →
                                betaWs''.getD k.val 0#64 =
                                  ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
                            FullMem probPtr ps pb cfgPtr cfg stPtr st0
                              { sb with scrBs := scrBs'.set j.toNat 0#8, betaWs := betaWs'' } Rm mA)
                          (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => ?_)
                          (fun Jws hJws => ?_)
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hj1 :=
                                  bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hj1 :=
                                  bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                                exact ⟨by rw [hj1]; omega, scrBs'.set j.toNat 0#8, betaWs'',
                                  by simp [hscrL], hbL'',
                                  fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hC :=
                                hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                              have hloG :=
                                getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j :=
                                j.toNat) (by omega) rfl
                              have hhiG :=
                                getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j :=
                                j.toNat) (by omega) rfl
                              have hloN' := hloG ▸ decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                              have hhiN' := hhiG ▸ decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                              refine wp_join_same (ts := [f64])
                                (fun (v, ()) =>
                                  v =
                                    ivClamp0 (pb.loWs.getD j.toNat 0#64)
                                    (pb.hiWs.getD j.toNat 0#64))
                                (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
                              · sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    have hidx :=
                                      bv64_mul8_div8 j (by unfold bwenMaxDim at hPpMax; omega)
                                    refine ⟨betaWs'.set j.toNat v, by simp [hbetaL], fun h0 k hk =>
                                      ?_, ?_⟩
                                    · by_cases hkj : k.val = j.toNat
                                      · rw [hkj, getD_set_self betaWs' j.toNat v 0#64 (by omega),
                                          hv]
                                      · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 (by omega)]
                                        exact hbetaEq h0 k (by omega)
                                    · apply fullMem_view.mpr; rw [← hidx]; framecalc
                              · refine wp_join0_same False (fun _ hF =>
                                  False.elim hF) (fun Jnan hJnan => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hltT : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                        true := by
                                        rw [← hloG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltT]; simp only [↓reduceIte]
                                      exact hloG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                        false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtT : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) =
                                        true := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtT]
                                      simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) =
                                        false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtF : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) =
                                        false := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
                          · tactic =>
                              refine ⟨betaWs', hbetaL, fun h0 => absurd h0 (by assumption), ?_⟩
                              apply fullMem_view.mpr; framecalc
                    · ftactic =>
                        let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
                        have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
                          ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
                        refine wp_join0
                          (fun mP =>
                            ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
                              VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
                              sbP.betaWs = betaWs' ∧ VsolvBufsWf P.n P.p P.ng stP sbP ∧
                              FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP Rm mP)
                          (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hWfP2, hmP⟩ => ?_)
                          (fun Jpre hJpre => ?_)
                        rotate_left 1
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine head_wp_call
                                  (vs :=
                                    (probPtr, st0.pBeta, st0.pTheta, cfg.tol, st0.pWork2n, stPtr,
                                    ())) rfl
                                  (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
                                    fun okC w2nC certC mC hWfC hmC hOkC => ?_))
                                let stC : BwenVsolvStateStruct := { st0 with cert := certC }
                                let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
                                cases okC
                                · sym => fsteps_nogrp; tactic =>
                                    exact ⟨stC, sbC, vsolvPtrsEq_refl st, rfl, rfl, hWfC, hmC⟩
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      obtain ⟨hcert, herr, _, _, _, hw⟩ := hOkC rfl
                                      exact hQP.unbox stC sbC mC (vsolvPtrsEq_refl st) hWfC hmC
                                        hcert herr hw
                            · tactic =>
                                exact ⟨st0, sbInit, vsolvPtrsEq_refl st, rfl, rfl, hWfInit, hml⟩
                        peel_blocks
                        refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                          (hPreNorm (probPtr, stPtr, ()) mP _ X
                            ⟨ps, pb, P, stP, sbP, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
                              sep_cast hmP (by unfold FullMem; ac_rfl), hVal, hWfP2,
                              fun okPre st1 sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                                  _ _ _ _ hB1 _ _ _ _ _ _ _ hWf1 hm1 hCompPre hSoundPre => ?_⟩)
                        have hX200 : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
                          fun i j => Rat.le_trans (Reg.hX i j) Reg.hNoOverflow.1
                        cases okPre
                        · exact absurd (hCompPre hX200) Bool.false_ne_true
                        have hPtrs1 : VsolvPtrsEq st1 st :=
                          vsolvPtrsEq_trans ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hPtrsP
                        have hCn2B := (hSoundPre rfl).2 loVal hiVal hlo hhi hcurv hX200
                        have hCold1 : cfg.warmStart = 0#32 → ∀ k : Fin P.p,
                            sb1.betaWs.getD k.val 0#64 =
                              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
                          fun h0 k => by rw [hB1, hBwsP]; exact hbetaEq h0 k (by omega)
                        have hm1' : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 Rm m1 :=
                          sep_cast hm1 (by unfold FullMem; ac_rfl)
                        refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
                        fsplit_wp (solve_core_post_prenorm_comp_wp (Reg := Reg)
                          hRescale hRescaleComp hCheckVal hCheckValComp hRefr hSafeStart hMonoBlk
                          hVal hNg0 htolF htolNN hMaxEq hRhoSep hStar hMin hH0 hH0nn hReg
                          hpBetaNe hpThetaNe hpW2nNe hPtrs1 (hit.trans hItPZ) hWf1 hm1' hCn2B
                          hCold1 hQP)
          · tactic =>
              have hge := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
              have hfl : fcmpLeaf .ge .d cfg.tol 0#64 = false := (by assumption)
              rw [hge] at hfl; cases hfl
          · tactic => exact False.elim (not_iv_is_finite_false htolF (by assumption))

/-! ## 3. `bwen_vsolv_solve_and_check_bytes_comp_wp` (Guaranteed `rc =
  1#64` when `flags & 0x100 ≠ 0`) -/

private c0_subexpr_slice! dgEntrySlice1 from bwen_verified_solve_arena_body at [] cut
  [k at [to_jnz 2, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0,
         to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
         to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF]]

private c0_subexpr_slice! dgEntryParseSlice from bwen_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF] cut
  [k at [to_call "bwen_vsolv_parse_prob_arena", callSkip 1, to_jnz 1, jnzT]]

private theorem dg_entry_slices_eq (probPtr plen auxPtr alen workPtr wlen : Val i64) :
    bwen_verified_solve_arena_body Val Cont
      (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) =
      dgEntrySlice1 probPtr plen alen workPtr wlen (fun nW pW =>
        dgEntryParseSlice probPtr plen workPtr nW pW (fun pP cP sP =>
          postParseSub auxPtr alen workPtr wlen nW pW pP cP sP)) := rfl

private theorem vsolvPtrsAt_core_ne_zero {workPtr : BitVec 64} {n p ng wlen : Nat}
    {st : BwenVsolvStateStruct}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hneed : bwenVsolvWorkBytes n p ng ≤ wlen)
    (hnoWrap : workPtr.toNat + wlen < 2 ^ 64)
    (hptrs : VsolvPtrsAt workPtr n p ng st) :
    st.pBeta ≠ 0#64 ∧ st.pTheta ≠ 0#64 ∧ st.pWork2n ≠ 0#64 := by
  have hwb := bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng
  rcases hptrs with ⟨hB, hT, _, _, _, _, _, hW, _, _, _⟩
  dsimp only [bwenOutHdrBytes, bwenAlign8] at hwb hB hT hW
  exact ⟨hB ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap,
         hT ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap,
         hW ▸ ptr_add_ne_zero (by omega) (by omega) hnoWrap⟩

private theorem dg_epilogue_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail true m3) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork true) m3 := by
  unfold epilogueSub
  rcases hEp with ⟨st2, sb2, hptrs2, hwf2P, hm3, hCert2, hConv2⟩
  obtain ⟨Rst2, hSt2⟩ := vsolv_open_hdr stPtrWork st2 sb2
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆ array64 stPtrWork (stWords st2) ⋆
      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        OpaqueFrame Rst2 ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3 := by
    rw [hSt2] at hm3; unfold OpaqueFrame; exact sep_cast hm3 (by ac_rfl)
  dsimp only [zeroOutHdr, stWords] at hmEpOpen
  clear hm3
  sym =>
    fsteps
    tactic =>
      refine (finish_solve_and_check
        (Q := fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m')
        (finalCert := true) hQ1 hwwsZ8 hpwsB hawsB
        hLayout hneedP hCfgW.1 hCfgW.2 hFromProbP hRevStateP hwf2P hptrs2 ?_
        hCert2 (fun hne => hConv2 (hPtrs.2.1 ▸ hne))) rfl
      dsimp only; rw [← hPtrs.1, ← hPtrs.2.1, ← hPtrs.2.2, hSt2]
      unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc

private theorem dg_post_solve_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hValP : ValidatedProb psP pbP P)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hw2 : UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hm3 : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      VsolvStateMem stPtrWork st2 sb2 ⋆
      (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork true) m3 :=
  post_solve_core_wp hScreen hPins hCheckVal hRefr hRescale hLayout hnM hpM hptrs2 hwf2P hm3
    (fun _ => ⟨P, hValP, hw2⟩)
    (fun _ P' hVal' => by
      have hEq : P' = P := by
        have h1 := decodeProbWords_of_parsed_validated_eq hLayout hVal'
        rw [hdecP, Option.some.injEq] at h1; exact h1.symm
      subst hEq; exact tier1SolveConverges_of_cert_validated hValP hw2)
    fun _ hEp =>
      dg_epilogue_comp_wp hQ1 hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs
        hFromProbP hRevStateP hEp

set_option maxHeartbeats 400000 in
private theorem dg_post_init_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCoreComp : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreCompSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st1 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hValP : ValidatedProb psP pbP P)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAux aws cfg3)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64) (hcfgNe : cfgPtrWork ≠ 0#64) (hstNe : stPtrWork ≠ 0#64)
    (hBne1 : st1.pBeta ≠ 0#64) (hTne1 : st1.pTheta ≠ 0#64) (hWne1 : st1.pWork2n ≠ 0#64)
    (hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1)
    (hwf0 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2) :
    wp Γ Q X (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m2 := by
  unfold postInitSub
  have hPn : psP.n.toNat = P.n := hValP.1
  have hPp : psP.p.toNat = P.p := hValP.2.1
  have hPng : psP.nGroups.toNat = P.ng := hValP.2.2.1
  let Rws : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
          CfgAfterAux aws cfgW ∧
          VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
        (fun _ mWS hWS => ?_) (fun _Jws hJws => ?_)
      rotate_left 1
      · have hpMax : bwenMaxDim = 1048576 := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgeP : 24 + psP.p.toNat * 8 ≤ alen.toNat := by omega
              have hSpAux1 : array64 auxPtr aws =
                  (array64 auxPtr (aws.take 3) ⋆
                    array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                      (aws.drop (3 + psP.p.toNat))) := by
                rw [array64_split_at auxPtr aws 3 (by omega),
                  array64_split_at (auxPtr + BitVec.ofNat 64 (8 * 3))
                    (aws.drop 3) psP.p.toNat (by simp; omega),
                  List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 8 * 3 + 8 * psP.p.toNat = 8 * (3 + psP.p.toNat) by omega,
                  show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]; ac_rfl
              let cfgW1 : BwenVsolvCfgStruct := { cfg3 with warmStart := 1#32 }
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hm2S
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                      ∃ betaWsL : List (BitVec 64), betaWsL.length = psP.p.toNat ∧
                        (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                          VsolvStateMem stPtrWork st1 { sb0 with betaWs := betaWsL } ⋆
                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml)
                    (fun (j, ()) _ => psP.p.toNat - j.toNat)
                    (fun J1 hJ1 => by
                      sym => fsteps_nogrp; tactic =>
                        refine ⟨Nat.zero_le _, sb0.betaWs, hwf0.1, ?_⟩
                        rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; framecalc)
                    (fun J1 (j, ()) ml ⟨hjLe, betaWsL, hbL, hml⟩ ih1 => ?_)
                  obtain ⟨RstB, hStB⟩ := vsolv_split_beta stPtrWork st1 sb0
                  have hmlO : (array64 stPtrWork (stWords st1) ⋆ array64 st1.pBeta betaWsL ⋆
                      array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                      OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆ OpaqueFrame RstB ⋆
                        array64 auxPtr (aws.take 3) ⋆
                        array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                          (aws.drop (3 + psP.p.toNat)) ⋆ OpaqueFrame Rws)) ml := by
                    rw [hStB, hSpAux1] at hml; unfold OpaqueFrame stWords
                    exact sep_cast hml (by ac_rfl)
                  dsimp only [stWords] at hmlO; clear hml
                  have hAuxL : ((aws.drop 3).take psP.p.toNat).length = psP.p.toNat := by
                    simp; omega
                  sym =>
                    fsteps_nogrp
                    · tactic => have hjLt : j.toNat < psP.p.toNat := by omega
                                rw [bv64_add1_toNat j (by omega)]; omega
                    · tactic =>
                        have hjLt : j.toNat < psP.p.toNat := by omega
                        have hj1 := bv64_add1_toNat j (by omega)
                        refine ⟨by rw [hj1]; omega,
                          betaWsL.set j.toNat (((aws.drop 3).take psP.p.toNat)[j.toNat]'(by omega)),
                          by simp [hbL], ?_⟩
                        rw [hStB, hSpAux1]; unfold OpaqueFrame at *; dsimp only [stWords] at *
                        framecalc
                    · ftactic =>
                        let sbW1 : VsolvBufs := { sb0 with betaWs := betaWsL }
                        have hwfW1 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1
                          sbW1 :=
                          ⟨hbL, hwf0.2⟩
                        have hmlB : (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                            VsolvStateMem stPtrWork st1 sbW1 ⋆ array64 auxPtr aws ⋆
                            OpaqueFrame Rws) ml := by
                          rw [hStB, hSpAux1]; unfold OpaqueFrame at hmlO
                          exact sep_cast hmlO (by ac_rfl)
                        clear hmlO
                        sym =>
                          fstep; fsteps_nogrp
                          · ftactic =>
                              have hgeN : 24 + psP.p.toNat * 8 + psP.n.toNat * 8 ≤ alen.toNat := by
                                omega
                              have hSpAux2 : array64 auxPtr aws =
                                  (array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                                      ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                    array64 (auxPtr + BitVec.ofNat 64
                                        (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                      (aws.drop (3 + psP.p.toNat + psP.n.toNat))) := by
                                rw [array64_split_at auxPtr aws (3 + psP.p.toNat) (by omega),
                                  array64_split_at _ (aws.drop (3 + psP.p.toNat)) psP.n.toNat
                                    (by simp; omega), List.drop_drop, BitVec.add_assoc,
                                  ← BitVec.ofNat_add, show 8 * (3 + psP.p.toNat) +
                                    8 * psP.n.toNat = 8 * (3 + psP.p.toNat + psP.n.toNat) by omega]
                                ac_rfl
                              let cfgW2 : BwenVsolvCfgStruct := { cfgW1 with warmStart := 2#32 }
                              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmlB
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64])
                                    (fun (i, ()) ml2 => i.toNat ≤ psP.n.toNat ∧
                                      ∃ thWsL : List (BitVec 64), thWsL.length = psP.n.toNat ∧
                                        (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                          VsolvStateMem stPtrWork st1 { sbW1 with thetaWs :=
                                            thWsL } ⋆
                                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml2)
                                    (fun (i, ()) _ => psP.n.toNat - i.toNat)
                                    (fun J2 hJ2 => by
                                      sym => fsteps_nogrp; tactic =>
                                        refine ⟨Nat.zero_le _, sbW1.thetaWs, hwfW1.2.1, ?_⟩
                                        rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]
                                        framecalc)
                                    (fun J2 (i, ()) ml2 ⟨hiLe, thWsL, hthL, hml2⟩ ih2 => ?_)
                                  obtain ⟨RstT, hStT⟩ := vsolv_split_theta stPtrWork st1 sbW1
                                  have hml2O : (array64 stPtrWork (stWords st1) ⋆
                                      array64 st1.pTheta thWsL ⋆
                                      array64 (auxPtr + 24#64 + psP.p * 8#64)
                                        ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                      OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                        OpaqueFrame RstT ⋆
                                        array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                        array64 (auxPtr + BitVec.ofNat 64
                                            (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                          (aws.drop (3 + psP.p.toNat + psP.n.toNat)) ⋆
                                        OpaqueFrame Rws)) ml2 := by
                                    rw [hStT, hSpAux2] at hml2
                                    rw [aux_theta_base_eq auxPtr psP.p hpM]
                                    unfold OpaqueFrame stWords; exact sep_cast hml2 (by ac_rfl)
                                  dsimp only [stWords] at hml2O; clear hml2
                                  have hAuxL2 : ((aws.drop (3 + psP.p.toNat)).take
                                      psP.n.toNat).length = psP.n.toNat := by simp; omega
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => have hiLt : i.toNat < psP.n.toNat := by omega
                                                rw [bv64_add1_toNat i (by omega)]; omega
                                    · tactic =>
                                        have hiLt : i.toNat < psP.n.toNat := by omega
                                        have hi1 := bv64_add1_toNat i (by omega)
                                        refine ⟨by rw [hi1]; omega, thWsL.set i.toNat
                                          (((aws.drop (3 +
                                            psP.p.toNat)).take psP.n.toNat)[i.toNat]'(by omega)),
                                          by simp [hthL], ?_⟩
                                        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                        unfold OpaqueFrame at *; dsimp only [stWords] at *
                                        framecalc
                                    · tactic =>
                                        let sbW2 : VsolvBufs := { sbW1 with thetaWs := thWsL }
                                        have hwfW2 : VsolvBufsWf psP.n.toNat psP.p.toNat
                                          psP.nGroups.toNat st1 sbW2 :=
                                          ⟨hwfW1.1, hthL, hwfW1.2.2⟩
                                        refine ⟨cfgW2, sbW2, hCfg3, hwfW2, ?_⟩
                                        rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                        unfold OpaqueFrame at hml2O
                                        exact sep_cast hml2O (by ac_rfl)
                          · tactic => exact ⟨cfgW1, sbW1, hCfg3, hwfW1, hmlB⟩
          · tactic => exact ⟨cfg3, sb0, hCfg3, hwf0, hm2S⟩
      rcases hWS with ⟨cfgW, sbW, hCfgW, hwfW, hmWS⟩
      unfold OpaqueFrame Rws at hmWS
      have hmCore : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          VsolvStateMem stPtrWork st1 sbW ⋆
          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
        rw [← hAuxArrEq] at hmWS
        have hm1' : ((bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ emp) ⋆
            (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
              array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
          rw [sep_emp]; exact sep_cast hmWS (by ac_rfl)
        exact sep_cast (sep_mono (fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0)) hm1') (by ac_rfl)
      clear hmWS
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call (vs := (probPtrWork, cfgPtrWork, stPtrWork, ())) rfl
            (hCoreComp (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
              ⟨psP, pbP, P, cfgW, st1, sbW, _, hmCore,
                hprobWorkNe, hcfgNe, hstNe, hBne1, hTne1, hWne1,
                hValP, hPn ▸ hPp ▸ hPng ▸ hwfW,
                hCfgW.1.symm ▸ hCfgW.2.symm ▸ hBudget,
                fun st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
                  hwf2 hm3 _ _ hw2 => ?_⟩)
          have hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 :=
            vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
          have hwf2P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2 :=
            hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf2
          dsimp only
          fsplit_wp (dg_post_solve_comp_wp hScreen hPins hCheckVal hRefr hRescale hQ1 hwwsZ8
            hpwsB hdecP hawsB hLayout hValP hnM hpM hneedP hCfgW hPtrs hFromProbP hRevStateP
            hptrs2 hwf2P hw2 hm3)

set_option maxHeartbeats 400000 in
private theorem dg_post_parse_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCoreComp : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreCompSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)} {P : UnifiedProb}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R
      (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m'))
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P) (hawsB : bytes64 aws = ab)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hNWw : workPtr.toNat + wb.length < 2 ^ 64) (hNWp : probPtr.toNat + pb.length < 2 ^ 64)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1) :
    wp Γ Q X (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  unfold postParseSub
  have hValP : ValidatedProb psP pbP P :=
    validatedProb_of_parsed_decode hLayout hdecP (hpwsB.symm ▸ hNWp)
  have hPn : psP.n.toNat = P.n := hValP.1
  have hPp : psP.p.toNat = P.p := hValP.2.1
  have hPng : psP.nGroups.toNat = P.ng := hValP.2.2.1
  have ⟨_, hcfgWorkNe, hstWorkNe⟩ :=
    vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw
  have hcfgNe : cfgPtrWork ≠ 0#64 := hPtrs.2.1.symm ▸ hcfgWorkNe
  have hstNe : stPtrWork ≠ 0#64 := hPtrs.2.2.symm ▸ hstWorkNe
  let Rblk6 : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆
    BwenVsolvStateMem stPtrWork st0 ⋆
    VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆ R
  have hmB6 : (cell64 cfgPtrWork cfg0.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg0.maxIters ⋆
      cell (t := i32) (cfgPtrWork + 16#64) cfg0.enableScreen ⋆
      cell (t := i32) (cfgPtrWork + 20#64) cfg0.checkFreq ⋆
      cell (t := i32) (cfgPtrWork + 24#64) cfg0.warmStart ⋆
      cell (t := i32) (cfgPtrWork + 28#64) cfg0.reserved ⋆
      array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m1 := by
    rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells, hAuxArrEq] at hm1
    unfold OpaqueFrame Rblk6; exact sep_cast hm1 (by ac_rfl)
  clear hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ cfg1 : BwenVsolvCfgStruct, cfg1.tol = vsolvEffTolBits aws ∧
          cfg1.maxIters = 5000#64 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg1 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ8 hJ8 => ?_) (fun _J8 hJ8 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge8 : (8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h1 : 1 ≤ aws.length := by change 8 ≤ alen.toNat at hge8; omega
              refine ⟨⟨aws.getD 0 0#64, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_ge8 h1, rfl, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells,
                GrindCheckers.Common.getD_eq_getElem aws 0 0#64 (by omega)]
              framecalc
          · tactic =>
              have hlt8 : ¬(8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h0 : aws.length = 0 := by change ¬(8 ≤ alen.toNat) at hlt8; omega
              refine ⟨⟨vsolvDefaultTolBits, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_lt8 h0, rfl, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]
              dsimp only [vsolvDefaultTolBits]; framecalc
      rcases hJ8 with ⟨cfg1, htol1, hmax1, hmJ8⟩
      rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmJ8
      refine wp_join0
        (fun m => ∃ cfg2 : BwenVsolvCfgStruct, CfgAfterAux aws cfg2 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg2 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ16 hJ16 => ?_) (fun _J16 hJ16 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have hposN : (0 : BitVec 64).toNat < (aws[1]'(by omega)).toNat := by assumption
              have hpos : (0#64 : BitVec 64) < aws.getD 1 0#64 := by
                rw [← h1E, BitVec.lt_def]; exact hposN
              refine ⟨{ cfg1 with maxIters := aws.getD 1 0#64 },
                ⟨htol1, vsolv_eff_max_ge16_pos _ h2 hpos rfl⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells, ← h1E]; framecalc
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have h0 : aws.getD 1 0#64 = 0#64 := by
                have hn : (aws[1]'(by omega)).toNat ≤ 0 := by omega
                rw [← h1E]; apply BitVec.eq_of_toNat_eq; change (aws[1]'(by omega)).toNat = 0; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_ge16_zero cfg1 h2 h0 hmax1⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; exact hmJ8
          · tactic =>
              have hlt16 : ¬(16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have hlt2 : aws.length < 2 := by change ¬(16 ≤ alen.toNat) at hlt16; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_lt16 cfg1 hlt2 hmax1⟩, ?_⟩
              rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; exact hmJ8
      rcases hJ16 with ⟨cfg2, hCfg2, hmJ16⟩
      rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells] at hmJ16
      refine wp_join0
        (fun m => ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ24 hJ24 => ?_) (fun _J24 hJ24 => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hge24 : (24 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h3 : 3 ≤ aws.length := by change 24 ≤ alen.toNat at hge24; omega
              have hMk : ∀ (e c : BitVec 32) m',
                  (cell64 cfgPtrWork cfg2.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg2.maxIters ⋆
                    cell (t := i32) (cfgPtrWork + 16#64) e ⋆
                    cell (t := i32) (cfgPtrWork + 20#64) c ⋆
                    cell (t := i32) (cfgPtrWork + 24#64) cfg2.warmStart ⋆
                    cell (t := i32) (cfgPtrWork + 28#64) cfg2.reserved ⋆
                    array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' →
                  ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
                    (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' :=
                fun e c _ hm' => ⟨⟨cfg2.tol, cfg2.maxIters, e, c, cfg2.warmStart, cfg2.reserved⟩,
                  ⟨hCfg2.1, hCfg2.2⟩,
                  by
                    rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]
                    exact sep_cast hm' (by ac_rfl)⟩
              sym =>
                fsteps
                · tactic =>
                    exact hMk 1#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 1#32 cfg2.checkFreq _ (by framecalc)
                · tactic =>
                    exact hMk 0#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 0#32 cfg2.checkFreq _ (by framecalc)
          · tactic =>
              exact ⟨cfg2, hCfg2,
                by rw [Solver.VerifiedSolveCore.bwenVsolvCfgMem_eq_cells]; exact hmJ16⟩
      rcases hJ24 with ⟨cfg3, hCfg3, hmJ24⟩
      unfold OpaqueFrame Rblk6 at hmJ24
      have hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
          (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
            VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
            array64 auxPtr aws ⋆ R)) mJ24 := sep_cast hmJ24 (by ac_rfl)
      clear hmJ24
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
            (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
              ⟨fun h => by rcases h with h | h <;> contradiction,
               fun _ _ => ⟨psP, st0, _, hmInit, fun okI st1 m2 hm2 hCompI hokI => ?_⟩⟩)
          cases okI
          · exact absurd (hCompI hwAl hn1 hnM hp1 hpM hngP (by omega)) Bool.false_ne_true
          have hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 :=
            vsolvPtrsAt_of_initLayout (hokI rfl).2.2.2.2.2.2.2
          have ⟨hBne1, hTne1, hWne1⟩ :=
            vsolvPtrsAt_core_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw hptrs1
          let Rws : Mem 64 → Prop :=
            bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
          have hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
              array64 auxPtr aws ⋆ OpaqueFrame Rws) m2 := by
            rw [vsolvStateMem_eq_of_ptrs hptrs1]; unfold OpaqueFrame Rws
            exact sep_cast hm2 (by ac_rfl)
          clear hm2
          sym =>
            fstep
            ftactic =>
              fsplit_wp (dg_post_init_comp_wp hCoreComp hScreen hPins hCheckVal hRefr hRescale
                hQ1 hwwsZ8 hpwsB hdecP hawsB hBudget hLayout hValP hnM hpM hneedP hAlenAws
                hAuxArrEq hCfg3 hPtrs hprobWorkNe hcfgNe hstNe hBne1 hTne1 hWne1 hptrs1
                (hwf0 st1) hToProb hFromProbP hRevStateP hm2S)

local macro "clear_dead_joins" : tactic =>
  `(tactic| repeat first
    | clear ‹∀ (_ : PUnit) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val []) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 64]) (_ : Mem 64), _›)

private theorem dg_validate_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    {probPtr plen auxPtr alen workPtr wlen : Val i64} {mem : Mem 64}
    {pb ab wb : List UInt8} {Rm : Mem 64 → Prop}
    {pwsDG awsDG : List (BitVec 64)} {PDG : UnifiedProb}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) mem)
    (hpl : plen.toNat = pb.length) (hal : alen.toNat = ab.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hab60 : ab.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpDG : bytes64 pwsDG = pb) (hdecDG : decodeProbWords pwsDG = some PDG)
    (haDG : bytes64 awsDG = ab)
    (hRet0Unz : ∀ m', (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) m' →
      NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m')
    (hRet0W8 : ∀ (wws : List (BitVec 64)) m',
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
        array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m' →
      NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (nW pW ngW : BitVec 64) (m0 : Mem 64),
      (wlen &&& 7#64) = 0#64 → (plen &&& 7#64) = 0#64 →
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      alen.toNat = 8 * awsDG.length → bytes auxPtr ab = array64 auxPtr awsDG →
      1 ≤ nW.toNat → nW.toNat ≤ bwenMaxDim → 1 ≤ pW.toNat → pW.toNat ≤ bwenMaxDim →
      ngW.toNat ≤ pW.toNat → nW = pwsDG.getD 2 0#64 → pW = pwsDG.getD 3 0#64 →
      ngW = pwsDG.getD 4 0#64 → bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length →
      bytes probPtr pb =
        (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
          pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
          array64 (probPtr + 64#64) (pwsDG.drop 8)) →
      (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
        pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pwsDG.drop 8) ⋆ bytes auxPtr ab ⋆
        array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0 →
      wp Γ Q X (k nW pW) m0) :
    wp Γ Q X (dgEntrySlice1 probPtr plen alen workPtr wlen k) mem := by
  unfold dgEntrySlice1
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine hRet0Unz mem hm fun _ _ _ _ _ pws P _ hdec hwb => ?_
        have hd := decodeProbWords_some_dims hdec
        have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
        dsimp only [bwenOutHdrBytes] at hwbEq; omega
  by_cases hwAl : (wlen &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0Unz mem hm fun _ _ hAl _ _ _ _ _ _ _ => hwAl hAl
  replace hwAl : (wlen &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hw8 : wb.length % 8 = 0 := by have := toNat_mod8_of_and7 wlen hwAl; omega
  obtain ⟨wws, hwwsL, hwwsB⟩ := GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmW8O⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    ftactic =>
        clear_dead_joins
        have hRet0W8' : ∀ m',
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64] ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) m' →
            NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m' := fun m' hm' hno =>
          hRet0W8 wws m' hwwsL hw8 hwwsGe8
            (by unfold OpaqueFrame at hm'; dsimp only [zeroOutHdr]; exact sep_cast hm' (by ac_rfl))
            hno
        by_cases hAuxBad : alen ≠ 0#64 ∧ (alen &&& 7#64) ≠ 0#64
        · rcases hAuxBad with ⟨haNe, hAuxAl⟩
          have haPos : (0#64 : BitVec 64) < alen := by
            rw [BitVec.lt_def]; change 0 < alen.toNat
            have : alen.toNat ≠ 0 := fun h => haNe (BitVec.eq_of_toNat_eq h); omega
          sym =>
            fsteps
            tactic =>
              refine hRet0W8' _ ?_ fun _ _ _ _ haux _ _ _ _ _ => hAuxAl (haux haNe)
              dsimp only [ivNInfBits, ivPInfBits]; framecalc
        have hAuxOk : alen ≠ 0#64 → (alen &&& 7#64) = 0#64 :=
          fun haNe => Classical.not_not.mp fun h2 => hAuxBad ⟨haNe, h2⟩
        clear hAuxBad
        focus
          refine wp_join0
            (fun m0 => (array64 workPtr zeroOutHdr ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) m0)
            (fun _ m0 hm0 => ?_) (fun _Ja hJa => ?_)
          rotate_left 1
          · sym =>
              fsteps
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
          clear_dead_joins
          by_cases hpLt64 : plen.toNat < 64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8' _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ _ _ pws P hbp hdec _ => ?_
                have h8 := (decodeProbWords_some_dims hdec).1
                have hlen : pb.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
                omega
          by_cases hpAl : (plen &&& 7#64) ≠ 0#64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8' _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ hpAl' _ _ _ _ _ _ => hpAl hpAl'
          replace hpAl : (plen &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
          have hpbL : pb.length = 8 * pwsDG.length := by rw [← hpDG, bytes64_length_eq]
          have habL : ab.length = 8 * awsDG.length := by rw [← haDG, bytes64_length_eq]
          have hpws0Ge8 : 8 ≤ pwsDG.length := by have := (decodeProbWords_some_dims hdecDG).1; omega
          have h8pws0 : 8 * pwsDG.length ≤ 2 ^ 64 := by omega
          have h8aws : 8 * awsDG.length ≤ 2 ^ 64 := by omega
          have hAlenAws : alen.toNat = 8 * awsDG.length := by omega
          have hAuxArrEq : bytes auxPtr ab = array64 auxPtr awsDG := by
            rw [← haDG, array64_eq_bytes auxPtr awsDG h8aws]
          have hSpP0 : bytes probPtr pb =
              (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, pwsDG.getD 2 0#64,
                pwsDG.getD 3 0#64, pwsDG.getD 4 0#64, pwsDG.getD 5 0#64, pwsDG.getD 6 0#64,
                pwsDG.getD 7 0#64] ⋆ array64 (probPtr + 64#64) (pwsDG.drop 8)) := by
            rw [← hpDG, ← array64_eq_bytes probPtr pwsDG h8pws0,
              array64_split_at probPtr pwsDG 8 hpws0Ge8, list_take8_eq pwsDG hpws0Ge8]
          let nW := pwsDG.getD 2 0#64; let pW := pwsDG.getD 3 0#64; let ngW := pwsDG.getD 4 0#64
          have hmP8O : (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
              pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
            OpaqueFrame (array64 (probPtr + 64#64) (pwsDG.drop 8) ⋆ bytes auxPtr ab ⋆
              array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) m0 := by
            unfold OpaqueFrame at hm0 ⊢; rw [hSpP0] at hm0; dsimp only [nW, pW, ngW]
            exact sep_cast hm0 (by ac_rfl)
          clear hm0
          sym =>
            fsteps
            ftactic =>
              clear_dead_joins
              have hmP8 : (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
                  pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
                array64 (probPtr + 64#64) (pwsDG.drop 8) ⋆ bytes auxPtr ab ⋆
                array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0 := by
                unfold OpaqueFrame at hmP8O; exact sep_cast hmP8O (by ac_rfl)
              clear hmP8O
              have hRet0P8 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m0 :=
                hRet0W8 wws m0 hwwsL hw8 hwwsGe8 (by rw [hSpP0]; exact sep_cast hmP8 (by ac_rfl))
              refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hProbSz (nW, pW, ngW, ()) _ _ X ?_)
              dsimp only [bwenProbBytesSizeSpec]
              let expPNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
              let expPBv := BitVec.ofNat 64 expPNat
              have hexpPLt := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
              have hexpPToNat : expPBv.toNat = expPNat := toNat_ofNat_lt64 (by omega)
              by_cases hSzNe : expPBv ≠ plen
              · sym =>
                  fsteps
                  tactic =>
                    refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                    have hpEq : pws' = pwsDG := bytes64_inj (hbp'.trans hpDG.symm)
                    subst hpEq; have hd := decodeProbWords_some_dims hdec'
                    apply hSzNe; apply BitVec.eq_of_toNat_eq
                    rw [hexpPToNat, hpl]; dsimp only [expPNat, nW, pW, ngW]
                    rw [hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2]; omega
              replace hSzNe : expPBv = plen := Classical.not_not.mp hSzNe
              sym =>
                fsteps
                ftactic =>
                  refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
                    (hWorkBytes (nW, pW, ngW, ()) _ _ X ?_)
                  dsimp only [bwenVsolvWorkBytesSpec]
                  let needNat := bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat
                  let needBv := BitVec.ofNat 64 needNat
                  have hneedLt := bwenVsolvWorkBytes_lt_2_60 nW.toNat pW.toNat ngW.toNat
                  have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
                  by_cases hNeed0 : needBv = 0#64
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                        have hpEq : pws' = pwsDG := bytes64_inj (hbp'.trans hpDG.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        have h0n : needNat = 0 := by rw [← hneedToNat, hNeed0]; rfl
                        dsimp only [needNat, nW, pW, ngW] at h0n
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at h0n
                        exact bwenVsolvWorkBytes_ne_zero_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
                          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 h0n
                  by_cases hWlt : wlen.toNat < needBv.toNat
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ pws' P hbp' hdec' hwbLe => ?_
                        have hpEq : pws' = pwsDG := bytes64_inj (hbp'.trans hpDG.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        rw [hneedToNat] at hWlt; dsimp only [needNat, nW, pW, ngW] at hWlt
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at hWlt; omega
                  have hneedNeN : needNat ≠ 0 := fun h0 =>
                    hNeed0 (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
                  obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                    valid_dims_of_bwenVsolvWorkBytes_ne_zero hneedNeN
                  have hwGeNeed : needNat ≤ wb.length := by rw [hneedToNat] at hWlt; omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hK wws nW pW ngW m0 hwAl hpAl hwwsL hw8 hwwsGe8
                        hAlenAws hAuxArrEq hn1 hnM hp1 hpM hngP rfl rfl rfl hwGeNeed hSpP0 hmP8

private theorem dg_parse_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    {probPtr plen auxPtr workPtr nW pW ngW : Val i64}
    {pb ab wb : List UInt8} {pwsDG wws : List (BitVec 64)} {PDG : UnifiedProb}
    {Rm : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpAl : (plen &&& 7#64) = 0#64)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hpDG : bytes64 pwsDG = pb) (hdecDG : decodeProbWords pwsDG = some PDG)
    (hNWw : workPtr.toNat + wb.length < 2 ^ 64)
    (hn1 : 1 ≤ nW.toNat) (hnM : nW.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pW.toNat) (hpM : pW.toNat ≤ bwenMaxDim) (hngP : ngW.toNat ≤ pW.toNat)
    (hnW : nW = pwsDG.getD 2 0#64) (hpW : pW = pwsDG.getD 3 0#64) (hngW : ngW = pwsDG.getD 4 0#64)
    (hwGeNeed : bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤ wb.length)
    (hSpP0 : bytes probPtr pb =
      (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
        pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
        array64 (probPtr + 64#64) (pwsDG.drop 8)))
    (hmP8 : (array64 probPtr [pwsDG.getD 0 0#64, pwsDG.getD 1 0#64, nW, pW, ngW,
      pwsDG.getD 5 0#64, pwsDG.getD 6 0#64, pwsDG.getD 7 0#64] ⋆
      array64 (probPtr + 64#64) (pwsDG.drop 8) ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m0)
    (hK : ∀ (psP : BwenProbStruct) (pbP : ProbBufs) (cfg0 : BwenVsolvCfgStruct)
      (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs)
      (probPtrWork cfgPtrWork stPtrWork : BitVec 64)
      (RprobTail Rtail : Mem 64 → Prop) (m1 : Mem 64),
      let wwsZ := zeroOutHdr ++ wws.drop 8
      wwsZ.length * 8 = wb.length →
      ParsedProbLayout probPtr pwsDG psP pbP →
      psP.n = nW → psP.p = pW → psP.nGroups = ngW →
      EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat →
      probPtrWork ≠ 0#64 →
      (∀ st, VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0) →
      (∀ m', (bytes probPtr (bytes64 pwsDG) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m' →
        (ProbMem probPtrWork psP pbP ⋆ RprobTail) m') →
      FromProbHyp probPtr workPtr pb psP pbP RprobTail →
      SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
          BwenVsolvStateMem stPtrWork st0 ⋆
          VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
          bytes auxPtr ab ⋆ Rm)) m1 →
      wp Γ Q X (k probPtrWork cfgPtrWork stPtrWork) m1) :
    wp Γ Q X (dgEntryParseSlice probPtr plen workPtr nW pW k) m0 := by
  unfold dgEntryParseSlice
  let wwsZ := zeroOutHdr ++ wws.drop 8
  have hwwsZL : wwsZ.length = wws.length := by dsimp only [wwsZ, zeroOutHdr]; simp; omega
  have hwwsZ8 : wwsZ.length * 8 = wb.length := by omega
  obtain ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hhdr0L, hwf0,
      hSlabFwd, hSlabRevRaw, hSlabRevState⟩ :=
    vsolv_work_slab_split (workPtr := workPtr) (wws := wwsZ)
      hn1 hnM hp1 hpM hngP (by omega) (by omega)
  have hhdr0Eq : hdrWs0 = zeroOutHdr := by
    obtain ⟨wb2, hwb2L, hmWb2, htake2, _⟩ :=
      hSlabRevRaw hdrWs0 ps0 cfg0 st0 sb0 ((bytes64 wwsZ).At workPtr)
        hhdr0L (hwf0 st0) (hSlabFwd _ rfl)
    have hwbEq : wb2 = bytes64 wwsZ :=
      bytes_eq_of_at_eq (by rw [hwb2L, bytes64_length_eq]; omega) (by omega) hmWb2
    rw [hwbEq, bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at htake2
    exact bytes64_inj htake2.symm
  subst hhdr0Eq
  obtain ⟨probPtrWork, cfgPtrWork, stPtrWork, hPDef, hCDef, hSDef⟩ :
      ∃ pP cP sP : BitVec 64, EntryPtrs workPtr pP cP sP nW.toNat pW.toNat :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hPtrsBv := vsolv_entry_ptrs_eq workPtr nW pW hpM
  have hProbAddrEq := hPtrsBv.1.trans hPDef.symm
  have hCfgAddrEq := hPtrsBv.2.1.trans hCDef.symm
  have hStAddrEq := hPtrsBv.2.2.1.trans hSDef.symm
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmSlab : (bytes probPtr pb ⋆ BwenProbMem probPtrWork ps0 ⋆
          (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
            BwenVsolvStateMem stPtrWork st0 ⋆
            VsolvWorkArraysMem workPtr nW.toNat pW.toNat ngW.toNat sb0 ⋆ Rtail ⋆
            bytes auxPtr ab ⋆ Rm)) m0 := by
        have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
            bytes workPtr (bytes64 wwsZ) := by
          rw [← array64_eq_bytes workPtr wwsZ (by omega), array64_append]; rfl
        have hmZ : (bytes workPtr (bytes64 wwsZ) ⋆
          (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ Rm)) m0 := by
          rw [← hcomb, hSpP0]; exact sep_cast hmP8 (by ac_rfl)
        rw [hPDef, hCDef, hSDef]
        exact sep_cast (sep_mono hSlabFwd hmZ) (by ac_rfl)
      clear hmP8 hPtrsBv hSlabFwd
      refine head_wp_call (vs := (probPtr, plen, probPtrWork, ()))
        (by simp only [vals, Arg.val, hProbAddrEq])
        (hParse (probPtr, plen, probPtrWork, ()) _ _ X
          ⟨pb, ps0, _, hmSlab, hpl, hpb60, fun okP psP m1 hm1 hCompP hokP => ?_⟩)
      cases okP
      · have hPneW : probPtrWork ≠ 0#64 :=
          hPDef ▸ (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hwGeNeed hNWw).1
        exact absurd (hCompP hPneW hpAl ⟨pwsDG, PDG, hpDG, hdecDG⟩) Bool.false_ne_true
      obtain ⟨hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
      have hpwsEq : pws = pwsDG := bytes64_inj (hpwsB.trans hpDG.symm)
      subst hpwsEq
      have hpsN : psP.n = nW := hLayout.2.2.2.2.1.trans hnW.symm
      have hpsP : psP.p = pW := hLayout.2.2.2.2.2.1.trans hpW.symm
      have hpsNg : psP.nGroups = ngW := hLayout.2.2.2.2.2.2.1.trans hngW.symm
      obtain ⟨RprobTail, hToProb, hFromProb⟩ :=
        bwn1_probBuf_split (probOutPtr := probPtrWork) (R := emp) hLayout
      have hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail := by
        intro m' hm'; rw [hpsN, hpsP] at hm' ⊢; rw [← hPDef] at hm' ⊢
        have h1 := hFromProb m' hm'; rwa [hpwsB] at h1
      dsimp only [wp, Arg.val]; refine ⟨fun _ => ?_, fun h => nomatch h⟩
      rw [hStAddrEq, hCfgAddrEq, hProbAddrEq]
      exact hK psP pbP cfg0 st0 sb0 probPtrWork cfgPtrWork stPtrWork RprobTail Rtail m1
        hwwsZ8 hLayout hpsN hpsP hpsNg
        ⟨hpsN ▸ hpsP ▸ hPDef, hpsN ▸ hpsP ▸ hCDef, hpsN ▸ hpsP ▸ hSDef⟩
        hprobWorkNe (fun st => hpsN ▸ hpsP ▸ hpsNg ▸ hwf0 st)
        hToProb hFromProbP
        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevState)
        (by rw [hpsN, hpsP, hpsNg]; exact hm1)

set_option maxHeartbeats 500000 in
public theorem bwen_verified_solve_arena_comp_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec)
    (hCoreComp : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreCompSpec) :
    ∀ xs m Q X, bwenVerifiedSolveArenaCompSpec xs m Q X →
      Func.wp Γ bwen_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  by_cases hDG :
      workPtr.toNat + wb.length < 2 ^ 64 ∧ probPtr.toNat + pb.length < 2 ^ 64 ∧
      ∃ (pws aws : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws = pb ∧ decodeProbWords pws = some P ∧ bytes64 aws = ab ∧
        DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)
  · rcases hDG with ⟨hNWw, hNWp, pwsDG, awsDG, PDG, hpDG, hdecDG, haDG, hBudget⟩
    have hQ1 : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb Rm
        (fun (rc, ()) m' => rc = 1#64 → Q (rc, ()) m') :=
          fun rc wb' m' hwbL h01 hm' hCert hConv hComp hrc1 =>
      hQ rc wb' m' hwbL h01 hm' hCert
        (fun hRun hZ hnwW hnwP =>
          ⟨hConv hRun hZ hnwW hnwP, fun _ _ _ _ _ _ _ => ⟨hrc1, hCert hrc1⟩⟩)
        hComp
    have hRet0Unz : ∀ m', (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) m' →
        NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m' := fun m' hm' hno =>
      hQ 0#64 wb m' rfl (Or.inl rfl) hm' (fun h => nomatch h)
        (fun ⟨_, hows, hne⟩ hrep _ _ => absurd (zero_hdr_word6_of_replicate hrep hows) hne)
        (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
          False.elim (hno h1 h2 h3 h4 h5 pws P hbp hdec hwb))
    have hRet0W8 : ∀ (wws : List (BitVec 64)) m',
        wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
          array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm) m' →
        NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m' :=
      fun wws m' hwwsL hw8 h8 hm' hno => by
        have hlen : (zeroOutHdr ++ wws.drop 8).length = wws.length := by simp [zeroOutHdr]; omega
        have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
            bytes workPtr (bytes64 (zeroOutHdr ++ wws.drop 8)) := by
          rw [← array64_eq_bytes workPtr _ (by omega), array64_append]; rfl
        refine hQ 0#64 (bytes64 (zeroOutHdr ++ wws.drop 8)) m'
          (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
          (fun ⟨ows, hows, hne⟩ _ _ _ => by
            rw [bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at hows
            have heq : ows = zeroOutHdr := bytes64_inj hows; rw [heq] at hne; exact absurd rfl hne)
          (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
            False.elim (hno h1 h2 h3 h4 h5 pws P hbp hdec hwb))
        have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
              (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ Rm)) m' := sep_cast hm' (by ac_rfl)
        rw [hcomb] at hm1; exact sep_cast hm1 (by ac_rfl)
    refine func_wp_eq (dg_entry_slices_eq probPtr plen auxPtr alen workPtr wlen) ?_
    exact dg_validate_slice_wp hProbSz hWorkBytes hm hpl hal hwl hpb60 hab60 hwb60
      hpDG hdecDG haDG hRet0Unz hRet0W8
      fun wws nW pW ngW m0 hwAl hpAl hwwsL hw8 hwwsGe8 hAlenAws hAuxArrEq
          hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8 =>
        dg_parse_slice_wp hParse hpl hpb60 hwb60 hpAl hwwsL hw8 hwwsGe8 hpDG hdecDG hNWw
          hn1 hnM hp1 hpM hngP hnW hpW hngW hwGeNeed hSpP0 hmP8
          fun psP pbP cfg0 st0 sb0 probPtrWork cfgPtrWork stPtrWork RprobTail Rtail m1
              hwwsZ8 hLayout hpsN hpsP hpsNg hPtrs hprobWorkNe hwf0 hToProb hFromProbP
              hRevStateP hm1 => by
            rw [← hpsN, ← hpsP]
            exact dg_post_parse_comp_wp hInit hCoreComp hScreen hPins hCheckVal hRefr hRescale hQ1
              hwl hwAl hwwsZ8 hpDG hdecDG haDG hBudget hNWw hNWp hLayout
              (hpsN ▸ hn1) (hpsN ▸ hnM) (hpsP ▸ hp1) (hpsP ▸ hpM)
              (hpsNg ▸ hpsP ▸ hngP) (hpsN ▸ hpsP ▸ hpsNg ▸ hwGeNeed)
              hAlenAws hAuxArrEq hPtrs hprobWorkNe hwf0 hToProb hFromProbP hRevStateP hm1
  · refine bwen_verified_solve_arena_wp Γ hProbSz hRescale hCheckVal hScreen hParse
      hWorkBytes hRefr hPreNorm hPins hInit hCore
      (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) mem Q X
      ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
        fun rc wb' m' hwbL h01 hm' hCert hConv hComp =>
          hQ rc wb' m' hwbL h01 hm' hCert
            (fun hRun hZ hnwW hnwP =>
              ⟨hConv hRun hZ hnwW hnwP, fun pws aws P hp hdec ha hB =>
                False.elim (hDG ⟨hnwW, hnwP, pws, aws, P, hp, hdec, ha, hB⟩)⟩)
            hComp⟩

set_option maxHeartbeats 600000 in
/-- Thin C/ABI wrapper `bwen_vsolv_solve_and_check_bytes` dual-gap completeness WP proof
(`<= std3`), delegating directly to `bwen_verified_solve_arena`. -/
public theorem bwen_vsolv_solve_and_check_bytes_comp_wp (Γ : Env)
    (hArenaComp : Γ.Has "bwen_verified_solve_arena" bwenVerifiedSolveArenaCompSpec) :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesCompSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  unfold Func.wp bwen_vsolv_solve_and_check_bytes_body
  have hRet0Unz : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
      (fun ⟨_, hows, hne⟩ hrep _ _ => absurd (zero_hdr_word6_of_replicate hrep hows) hne)
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0Unz
  by_cases hwLt64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hRet0Unz
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0Unz
  replace hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hw8 : wb.length % 8 = 0 := by have := mod8_of_or_and7 workPtr wlen hwAl; omega
  obtain ⟨wws, hwwsL, hwwsB⟩ := GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  have hRet0W8 : ∀ m',
      (array64 workPtr zeroOutHdr ⋆
        OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
          array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) m' →
      Q (0#64, ()) m' := by
    intro m' hm'
    unfold OpaqueFrame at hm'
    have hlen : (zeroOutHdr ++ wws.drop 8).length = wws.length := by simp [zeroOutHdr]; omega
    have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
        bytes workPtr (bytes64 (zeroOutHdr ++ wws.drop 8)) := by
      rw [← array64_eq_bytes workPtr _ (by omega), array64_append]; rfl
    refine hQ 0#64 (bytes64 (zeroOutHdr ++ wws.drop 8)) m'
      (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
      (fun ⟨ows, hows, hne⟩ _ _ _ => by
        rw [bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at hows
        have heq : ows = zeroOutHdr := bytes64_inj hows; rw [heq] at hne; exact absurd rfl hne)
    have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ Rm)) m' := sep_cast hm' (by ac_rfl)
    rw [hcomb] at hm1; exact sep_cast hm1 (by ac_rfl)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmSplit⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
          OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ Rm)) mem := by
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)
  clear hRet0Unz
  by_cases hp0 : probPtr = 0#64
  · clear hm; subst hp0
    sym =>
      fsteps
      tactic => refine hRet0W8 _ ?_; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  by_cases haBad : alen ≠ 0#64 ∧ (auxPtr = 0#64 ∨ ((auxPtr ||| alen) &&& 7#64) ≠ 0#64)
  · clear hm; rcases haBad with ⟨haNe, hAux⟩
    have haPos : (0#64 : BitVec 64) < alen := by
      rw [BitVec.lt_def]; change 0 < alen.toNat
      have : alen.toNat ≠ 0 := fun h => haNe (BitVec.eq_of_toNat_eq h); omega
    rcases hAux with hAuxN | hAuxAl
    · subst hAuxN
      sym =>
        fsteps
        tactic => refine hRet0W8 _ ?_; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
    · sym =>
        fsteps
        all_goals tactic =>
          refine hRet0W8 _ ?_; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  have hAuxOk : alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64 :=
    fun haNe =>
      ⟨fun h => haBad ⟨haNe, Or.inl h⟩,
       Classical.not_not.mp fun h => haBad ⟨haNe, Or.inr h⟩⟩
  clear haBad
  by_cases hpLt64 : plen.toNat < 64
  · clear hm
    sym =>
      fsteps
      all_goals tactic =>
        refine hRet0W8 _ ?_; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  by_cases hpAl : ((probPtr ||| plen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      all_goals tactic =>
        refine hRet0W8 _ ?_; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
  clear hmSplit hRet0W8
  replace hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
  by_cases ha0 : alen = 0#64
  · subst ha0
    sym =>
      fsteps
      ftactic =>
        exact head_wp_call (vs := (probPtr, plen, auxPtr, 0#64, workPtr, wlen, ())) rfl
          (hArenaComp (probPtr, plen, auxPtr, 0#64, workPtr, wlen, ()) mem _ X
            ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
              fun rc wb' m' hwbL h01 hmOut hCert hConvDG _ =>
                hQ rc wb' m' hwbL h01 hmOut hCert hConvDG⟩)
  · have ⟨haPtr, haAl⟩ := hAuxOk ha0
    have haPos : (0#64 : BitVec 64) < alen := by
      rw [BitVec.lt_def]; change 0 < alen.toNat
      have : alen.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h); omega
    sym =>
      fsteps
      ftactic =>
        exact head_wp_call (vs := (probPtr, plen, auxPtr, alen, workPtr, wlen, ())) rfl
          (hArenaComp (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) mem _ X
            ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
              fun rc wb' m' hwbL h01 hmOut hCert hConvDG _ =>
                hQ rc wb' m' hwbL h01 hmOut hCert hConvDG⟩)

/-! ## 4. Combined 55-Function `bwenDualGapTableImpl` & `bwenDualGapModule_ok` (`<= std3`) -/

public theorem dualGapSolverCert :
    SegCert dualGapCheckerSpecs verifiedSolverFns dualGapSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  has_spec hAddLoC : "f64_add_lo",
    (specOr f64AddLoSpec f64AddLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiSpec f64DivHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtLo : "f64_sqrt_lo", f64SqrtLoSpec from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hProbSz : "bwen_prob_bytes_size",
    bwenProbBytesSizeSpec from hCoreC in dualGapCheckerCoreSpecs
  has_spec hValidate : "bwen_validate_prob",
    bwenValidateProbSpec from hCoreC in dualGapCheckerCoreSpecs
  has_spec hPrimalC : "bwen_primal_upper", (specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec)
    from hCoreC in dualGapCheckerCoreSpecs
  has_spec hRescaleC : "bwen_rescale_dual_for_beta",
    (specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaCompSpec)
    from hEntC in dualGapCheckerEntrySpecs
  has_spec hCheckValC : "bwen_check_cert_validated",
    (specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedCompSpec)
    from hEntC in dualGapCheckerEntrySpecs
  has_spec hScreen : "bwen_cert_screen", bwenCertScreenSpec from hEntC in dualGapCheckerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes",
    bwenParseProbBytesSpec from hEntC in dualGapCheckerEntrySpecs
  has_spec hWorkBytes : "bwen_vsolv_work_bytes",
    bwenVsolvWorkBytesSpec from hSat in dualGapSolverSpecs
  has_spec hDotV : "bwen_vsolv_dot", bwenVsolvDotSpec from hSat in dualGapSolverSpecs
  has_spec hAxpy : "bwen_vsolv_axpy", bwenVsolvAxpySpec from hSat in dualGapSolverSpecs
  has_spec hRefr : "bwen_vsolv_refresh_residual", bwenVsolvRefreshResidualSpec
    from hSat in dualGapSolverSpecs
  has_spec hPrimLo : "bwen_vsolv_primal_lower",
    bwenVsolvPrimalLowerSpec from hSat in dualGapSolverSpecs
  has_spec hPreNorm : "bwen_vsolv_precompute_norms", bwenVsolvPrecomputeNormsSpec
    from hSat in dualGapSolverSpecs
  has_spec hCcd : "bwen_vsolv_monotone_ccd_cycle", bwenVsolvMonotoneCcdCycleSpec
    from hSat in dualGapSolverSpecs
  has_spec hElit : "bwen_vsolv_update_group_elitist", bwenVsolvUpdateGroupElitistSpec
    from hSat in dualGapSolverSpecs
  has_spec hBisectT : "bwen_vsolv_sgl_bisect_t",
    bwenVsolvSglBisectTSpec from hSat in dualGapSolverSpecs
  has_spec hSgl : "bwen_vsolv_update_group_sgl", bwenVsolvUpdateGroupSglSpec
    from hSat in dualGapSolverSpecs
  has_spec hMonoBlk : "bwen_vsolv_monotone_block_cycle", bwenVsolvMonotoneBlockCycleSpec
    from hSat in dualGapSolverSpecs
  has_spec hPins : "bwen_vsolv_apply_screen_pins", bwenVsolvApplyScreenPinsSpec
    from hSat in dualGapSolverSpecs
  has_spec hInit : "bwen_vsolv_init_state", bwenVsolvInitStateSpec from hSat in dualGapSolverSpecs
  has_spec hSafeStart : "bwen_vsolv_safeguarded_start", bwenVsolvSafeguardedStartSpec
    from hSat in dualGapSolverSpecs
  has_spec hCoreC' : "bwen_vsolv_solve_core",
    (specOr bwenVsolvSolveCoreSpec bwenVsolvSolveCoreCompSpec) from hSat in dualGapSolverSpecs
  has_spec hParseArena : "bwen_vsolv_parse_prob_arena",
    bwenVsolvParseProbArenaSpec from hSat in dualGapSolverSpecs
  has_spec hInitArena : "bwen_vsolv_init_state_arena",
    bwenVsolvInitStateArenaSpec from hSat in dualGapSolverSpecs
  has_spec hArenaC' : "bwen_verified_solve_arena",
    (specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaCompSpec)
    from hSat in dualGapSolverSpecs
  have hAddLo := has_of_specOr_left hAddLoC
  have hAddHi := has_of_specOr_left hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC
  have hMulLo := has_of_specOr_left hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC
  have hDivHi := has_of_specOr_left hDivHiC
  have hSqrtHi := has_of_specOr_left hSqrtHiC
  have hPrimal := has_of_specOr_left hPrimalC
  have hRescale := has_of_specOr_left hRescaleC; have hRescaleComp := has_of_specOr_right hRescaleC
  have hCheckVal := has_of_specOr_left hCheckValC
  have hCheckValComp := has_of_specOr_right hCheckValC
  have hCore := has_of_specOr_left hCoreC'; have hCoreComp := has_of_specOr_right hCoreC'
  have hArena := has_of_specOr_left hArenaC'; have hArenaComp := has_of_specOr_right hArenaC'
  exact ⟨SpecEntry.Impl.of (bwen_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_dot_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_axpy_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_refresh_residual_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_primal_lower_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi
      hDivHi hSqrtLo),
    SpecEntry.Impl.of (bwen_vsolv_precompute_norms_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotV),
    SpecEntry.Impl.of (bwen_vsolv_monotone_ccd_cycle_wp Γ hDotV hAxpy hRefr),
    SpecEntry.Impl.of (bwen_vsolv_update_group_elitist_wp Γ hDotV hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_sgl_bisect_t_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_update_group_sgl_wp Γ hDotV hAxpy hElit hBisectT),
    SpecEntry.Impl.of (bwen_vsolv_monotone_block_cycle_wp Γ hRefr hCcd hElit hSgl),
    SpecEntry.Impl.of (bwen_vsolv_apply_screen_pins_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_init_state_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_vsolv_safeguarded_start_wp Γ hPrimal hRescale hCheckVal hRefr hPrimLo),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_vsolv_solve_core_wp Γ hValidate hRescale hCheckVal hRefr hPreNorm hMonoBlk hSafeStart)
      (bwen_vsolv_solve_core_comp_wp Γ hValidate hRescale hRescaleComp hCheckVal hCheckValComp
        hRefr hPreNorm hMonoBlk hSafeStart)),
    SpecEntry.Impl.of (bwen_vsolv_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_vsolv_init_state_arena_wp Γ hWorkBytes),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_verified_solve_arena_wp Γ hProbSz hRescale hCheckVal hScreen hParseArena
        hWorkBytes hRefr hPreNorm hPins hInitArena hCore)
      (bwen_verified_solve_arena_comp_wp Γ hProbSz hRescale hCheckVal hScreen hParseArena
        hWorkBytes hRefr hPreNorm hPins hInitArena hCore hCoreComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_vsolv_solve_and_check_bytes_wp Γ hArena)
      (bwen_vsolv_solve_and_check_bytes_comp_wp Γ hArenaComp)),
    trivial⟩

public theorem bwenDualGapTableImpl (Γ : Env) (hSat : Γ.Sat bwenDualGapSpecs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenDualGapSpecs := by
  have h1 := dualGapIv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := dualGapCheckerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have h3 := dualGapCheckerEntryCert Γ hSat.left.left hSat.left.right
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns dualGapCheckerSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs (TableImpl.append_sigs h1 dualGapIv64Specs_sigs h2)
      (by simp [List.map_append, dualGapIv64Specs_sigs, dualGapCheckerCoreSpecs_sigs]) h3
  have h4 := dualGapSolverCert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs hChk dualGapCheckerSpecs_sigs h4

/-- **Closed 55-Function `ModuleOk` for `bwenVerifiedSolverMod` under `bwenDualGapEnv` (`<=
std3`):** -/
public theorem bwenDualGapModule_ok :
    ModuleOk bwenDualGapEnv Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenDualGapSpecs_names bwenDualGapTableImpl

#assert_std3 bwen_vsolv_solve_core_comp_wp
#assert_std3 bwen_verified_solve_arena_comp_wp
#assert_std3 bwen_vsolv_solve_and_check_bytes_comp_wp
#assert_std3 dualGapSolverCert
#assert_std3 bwenDualGapTableImpl
#assert_std3 bwenDualGapModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.SolverComp
