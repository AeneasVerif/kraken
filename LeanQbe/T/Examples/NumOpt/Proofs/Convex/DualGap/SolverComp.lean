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

/-! ## 2. Direct WP Helpers & `bwen_vsolv_solve_core_comp_wp` (Guaranteed `return true`) -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem ldF64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem wp_st_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val f64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem wp_st_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem fm_ld_p {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (probPtr + 8#64) = some ps.p :=
  loadVal_array64 (i := 1) (by dsimp only [List.length]; decide)
    (show (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) m from
      fperm% (fullMem_view.mp hm))

private theorem fm_ld_pLo {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (probPtr + 64#64) = some ps.pLo :=
  loadVal_array64 (i := 8) (by dsimp only [List.length]; decide)
    (show (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) m from
      fperm% (fullMem_view.mp hm))

private theorem fm_ld_pHi {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (probPtr + 72#64) = some ps.pHi :=
  loadVal_array64 (i := 9) (by dsimp only [List.length]; decide)
    (show (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) m from
      fperm% (fullMem_view.mp hm))

private theorem fm_ld_st_arr {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    (array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
      st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
       cell64 cfgPtr cfg.tol ⋆ cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
       cell (t := i32) (cfgPtr + 16#64) cfg.enableScreen ⋆
       cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆
       cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆
       cell (t := i32) (cfgPtr + 28#64) cfg.reserved ⋆
       array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array64 st.pBeta sb.betaWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
       array (t := i8) st.pScreen sb.scrBs ⋆
       (ProbRest ps pb ⋆
        BufRest st.pTheta st.pColNorm2 st.pColNormHi st.pGrpFrob st.pR st.pWork2n
          st.pBetaTmp st.pRTmp
          sb.thetaWs sb.cn2Ws sb.cnhWs sb.gfrobWs sb.rWs sb.w2nWs
          sb.betaTmpWs sb.rTmpWs ⋆ R))) m :=
  fperm% (fullMem_view.mp hm)

private theorem fm_ld_pBeta {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 72#64) = some st.pBeta :=
  loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_pTheta {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 80#64) = some st.pTheta :=
  loadVal_array64 (i := 10) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_pScreen {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 88#64) = some st.pScreen :=
  loadVal_array64 (i := 11) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_pR {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 120#64) = some st.pR :=
  loadVal_array64 (i := 15) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_pWork2n {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 128#64) = some st.pWork2n :=
  loadVal_array64 (i := 16) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_iters {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (stPtr + 160#64) = some st.iters :=
  loadVal_array64 (i := 20) (by dsimp only [List.length]; decide) (fm_ld_st_arr hm)

private theorem fm_ld_tol {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m f64 cfgPtr = some cfg.tol := by
  have h : (cell64 cfgPtr cfg.tol ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact loadVal_cell (t := f64) (by decide) h

private theorem fm_ld_maxIters {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i64 (cfgPtr + 8#64) = some cfg.maxIters := by
  have h : (cell64 (cfgPtr + 8#64) cfg.maxIters ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact loadVal_cell (t := i64) (by decide) h

private theorem fm_ld_checkFreq {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i32 (cfgPtr + 20#64) = some cfg.checkFreq := by
  have h : (cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact loadVal_cell (t := i32) (by decide) h

private theorem fm_ld_warmStart {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m i32 (cfgPtr + 24#64) = some cfg.warmStart := by
  have h : (cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact loadVal_cell (t := i32) (by decide) h

private theorem fm_ld_lo {probPtr cfgPtr stPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.loWs.length)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m f64 (ps.pLo + j * 8#64) = some pb.loWs[j.toNat] := by
  have h : (array64 ps.pLo pb.loWs ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact ldF64_mul8 hj h

private theorem fm_ld_hi {probPtr cfgPtr stPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hj : j.toNat < pb.hiWs.length)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    loadVal m f64 (ps.pHi + j * 8#64) = some pb.hiWs[j.toNat] := by
  have h : (array64 ps.pHi pb.hiWs ⋆ _) m := fperm% (fullMem_view.mp hm)
  exact ldF64_mul8 hj h

private theorem fm_st_iters {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {v : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr { st with iters := v.val } sb R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v (Arg.var (stPtr + 160#64)) cont) m := by
  refine wp_st_i64 stPtr 20 rfl (fm_ld_st_arr hm) (by dsimp only [List.length]; decide)
    fun m' hm' => ?_
  dsimp only [List.set, Arg.val] at hm'
  exact hk m' (fullMem_view.mpr (fperm% hm'))

private theorem fm_st_screen {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr cfgPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {v : Arg Val i8} {cont : Expr Val Cont rs}
    (hj : j.toNat < sb.scrBs.length)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
        { sb with scrBs := sb.scrBs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v (Arg.var (st.pScreen + j)) cont) m := by
  have h : (array (t := i8) st.pScreen sb.scrBs ⋆ _) m := fperm% (fullMem_view.mp hm)
  have ha : st.pScreen + j = st.pScreen + BitVec.ofNat 64 (i8.bytes * j.toNat) := by
    change st.pScreen + j = st.pScreen + BitVec.ofNat 64 (1 * j.toNat)
    rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [array_focus (t := i8) st.pScreen sb.scrBs hj, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i8) v.val (by decide) h
  rw [← sep_assoc, ← array_set (t := i8) st.pScreen sb.scrBs hj] at h2
  rw [ha]; refine ⟨h1, hk _ (fullMem_view.mpr ?_)⟩
  dsimp only [Arg.val] at h2 ⊢; exact fperm% h2

private theorem fm_st_beta {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr cfgPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {v : Arg Val f64} {cont : Expr Val Cont rs}
    (hj : j.toNat < sb.betaWs.length)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
        { sb with betaWs := sb.betaWs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v (Arg.var (st.pBeta + j * 8#64)) cont) m := by
  have h : (array64 st.pBeta sb.betaWs ⋆ _) m := fperm% (fullMem_view.mp hm)
  refine wp_st_f64 st.pBeta j.toNat (addr_mul8 st.pBeta j j.toNat rfl) h hj fun m' hm' => ?_
  exact hk m' (fullMem_view.mpr (fperm% hm'))

private c0_subexpr! corePostPreNormSub from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]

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
  fsteps_straight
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
  · fsteps_straight; refine wp_ld (fm_ld_warmStart hm1) ?_; fsteps_straight
    fguard => hwsNe hwsEq
    · fsteps_straight
      refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
        (hSafeStart (probPtr, cfgPtr, stPtr, ()) m1 _ X
          ⟨ps, pb, P, cfg, st1, sb1, Rm, hm1, hVal, hWf1,
            fun okS stS sbS mS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                _ hCn2S _ _ _ _ hWfS hmS hT hF => ?_⟩)
      have hPtrsS : VsolvPtrsEq stS st :=
        vsolvPtrsEq_trans ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hPtrs1
      cases okS
      · dsimp only; fguard; fsteps_straight
        exact hJmain mS ⟨stS, sbS, hPtrsS, hit.trans hIt1Z, hCn2S, hWfS, hmS, hF rfl⟩
      · dsimp only; fguard; fsteps_straight
        obtain ⟨hcert, herr, _, _, _, hw⟩ := hT rfl
        exact hQP.unbox stS sbS mS hPtrsS hWfS hmS hcert herr hw
    · have hStartCold : Tier1StartOk P sb1.betaWs :=
        tier1StartOk_of_zeroClamp hVal (fun k => hColdB hwsEq k)
      fsteps_straight
      refine wp_ld (fm_ld_pBeta hm1) ?_; fsteps_straight
      refine wp_ld (fm_ld_pR hm1) ?_; fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
        (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
      let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
      dsimp only; fsteps_straight
      refine wp_ld (fm_ld_pBeta hm3) ?_; fsteps_straight
      refine wp_ld (fm_ld_pR hm3) ?_; fsteps_straight
      refine wp_ld (fm_ld_pTheta hm3) ?_; fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
        (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3 fun okR thWs4 cert4 m4 hWf4 hm4 => ?_))
      let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
      let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
      cases okR
      · dsimp only; fguard; fsteps_straight
        exact hJmain m4 ⟨st4, sb4, hPtrs1, hIt1Z, rfl, hWf4, hm4, hStartCold⟩
      dsimp only; fguard; fsteps_straight
      refine wp_ld (fm_ld_pBeta hm4) ?_; fsteps_straight
      refine wp_ld (fm_ld_pTheta hm4) ?_; fsteps_straight
      refine wp_ld (fm_ld_tol hm4) ?_; fsteps_straight
      refine wp_ld (fm_ld_pWork2n hm4) ?_; fsteps_straight
      refine head_wp_call
        (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
        (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
          fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
      let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
      let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
      cases okC
      · dsimp only; fguard; fsteps_straight
        exact hJmain m5 ⟨st5, sb5, hPtrs1, hIt1Z, rfl, hWf5, hm5, hStartCold⟩
      · dsimp only; fguard; fsteps_straight
        obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
        exact hQP.unbox st5 sb5 m5 hPtrs1 hWf5 hm5 hcert herr hw
  -- Main `while (st->iters < max_iters)` loop + post-loop completeness!
  have hLoop0 : DualGapLoopInv Reg βstar H0 (f64ValRat cfg.tol) 0 sbS.betaWs :=
    dualGapLoopInv_zero Reg hNg0 hH0 hStartS
  fsteps_straight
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
  · fsteps_straight
    have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
    exact hJw (bwenVsolvMaxItersEff cfg) (0#64, ()) mS
      ⟨stS, sbS, hPtrsS, by omega, by omega, hCn2S, hWfS, hmS, h0.symm ▸ hLoop0⟩
  fsteps_straight; refine wp_ld (fm_ld_iters hmL) ?_; fsteps_straight
  fguard => hItLt0 hItGe0
  · have hItLt : stL.iters.toNat < bwenVsolvMaxItersEff cfg := by omega
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
      (hMonoBlk (probPtr, stPtr, ()) ml _ X
        ⟨ps, pb, P, stL, sbL, BwenVsolvCfgMem cfgPtr cfg ⋆ Rm,
          sep_cast hmL (by unfold FullMem; ac_rfl), hVal, hWfL,
          fun md sbL1 mL1 _ _ hCn2_1 _ _ _ _ _ hWfL1 hmL1 hProg1 => ?_⟩)
    have hmL1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL1 Rm mL1 :=
      sep_cast hmL1 (by unfold FullMem; ac_rfl)
    have hInv1 := dualGapLoopInv_step Reg hNg0 hStar hH0nn (hCn2L ▸ hCn2B) hInvL hProg1
    let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
    have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
      bv64_add1_toNat stL.iters (by have := maxIters.isLt; omega)
    dsimp only; fsteps_straight
    refine wp_ld (fm_ld_iters hmL1') ?_; fsteps_straight
    refine fm_st_iters hmL1' fun mL1' hmL1' => ?_
    dsimp only [Arg.val] at hmL1'; fsteps_straight
    have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
    refine wp_join_group (ts := [i64])
      (fun _ mN =>
        ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
          VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
          sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧
          VsolvBufsWf P.n P.p P.ng stN sbN ∧
          FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN Rm mN)
      (fun _ (scN, ()) mN ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hWfN, hmN⟩ => by
        fsteps_straight
        exact ihW (bwenVsolvMaxItersEff cfg - stN.iters.toNat) (scN, ()) mN
          (by rw [hItN, hItAdd]; omega)
          ⟨stN, sbN, hPtrsN, by rw [hItN, hItAdd]; omega, rfl, hCn2N, hWfN, hmN,
            hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1)⟩)
      (fun Jnx hJnx => ?_)
    refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
    rotate_left 1
    · fguard => _ _
      · fsteps_straight; exact hJck
      fguard => _ _
      · fsteps_straight; exact hJck
      · fsteps_straight
        exact hJnx _ mL1' ⟨stL1, sbL1, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfL1', hmL1'⟩
    fsteps_straight
    refine wp_ld (fm_ld_pBeta hmL1') ?_; fsteps_straight
    refine wp_ld (fm_ld_pR hmL1') ?_; fsteps_straight
    refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
      (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1' fun rWsC mC hWfC hmC => ?_))
    let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
    dsimp only; fsteps_straight
    refine wp_ld (fm_ld_pBeta hmC) ?_; fsteps_straight
    refine wp_ld (fm_ld_pR hmC) ?_; fsteps_straight
    refine wp_ld (fm_ld_pTheta hmC) ?_; fsteps_straight
    refine head_wp_call
      (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
      (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
        fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
    let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
    let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
    cases okR
    · dsimp only; fguard; fsteps_straight
      exact hJnx _ mC2 ⟨stC2, sbC2, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfC2, hmC2⟩
    dsimp only; fguard; fsteps_straight
    refine wp_ld (fm_ld_pBeta hmC2) ?_; fsteps_straight
    refine wp_ld (fm_ld_pTheta hmC2) ?_; fsteps_straight
    refine wp_ld (fm_ld_tol hmC2) ?_; fsteps_straight
    refine wp_ld (fm_ld_pWork2n hmC2) ?_; fsteps_straight
    refine head_wp_call
      (vs := (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol, stL1.pWork2n, stPtr, ())) rfl
      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2
        fun okC w2nC certC3 mC3 hWfC3 hmC3 hokC => ?_))
    let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
    let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
    cases okC
    · dsimp only; fguard; fsteps_straight
      exact hJnx _ mC3 ⟨stC3, sbC3, hPtrsL, rfl, rfl, hCn2_1.trans hCn2L, hWfC3, hmC3⟩
    · dsimp only; fguard; fsteps_straight
      obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC rfl
      exact hQP.unbox stC3 sbC3 mC3 hPtrsL hWfC3 hmC3 hcert herr hw
  -- Post-loop exit (`stL.iters = maxItersEff`): COMPLETENESS CHAIN GUARANTEES `return true`!
  · have hItEq : stL.iters.toNat = bwenVsolvMaxItersEff cfg := by omega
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
    fsteps_straight
    refine wp_ld (fm_ld_pBeta hmL) ?_; fsteps_straight
    refine wp_ld (fm_ld_pR hmL) ?_; fsteps_straight
    refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
      (hRefr (probPtr, stL.pBeta, stL.pR, ()) ml _ X
        ⟨ps, pb, P, sbL.betaWs, sbL.rWs, Rref,
          by unfold FullMem VsolvStateMem at hmL; dsimp only [Rref]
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
      have h1 := Rat.mul_nonneg
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)) Reg.M_r_nonneg
      have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      have hδ0 : (f64ValRat (rWsF.getD i.val 0#64) - B.res βL i).abs ≤ Reg.δ_r0 := by
        unfold BwenBoxRegime.δ_r0; grind
      have htri := rat_abs_add_le (f64ValRat (rWsF.getD i.val 0#64) - B.res βL i) (B.res βL i)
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
    have hstLBetaNe : stL.pBeta ≠ 0#64 := hPtrsL.1.symm ▸ hpBetaNe
    have hstLThetaNe : stL.pTheta ≠ 0#64 := hPtrsL.2.1.symm ▸ hpThetaNe
    have hstLW2nNe : stL.pWork2n ≠ 0#64 := hPtrsL.2.2.2.2.2.2.2.1.symm ▸ hpW2nNe
    fsteps_straight
    refine wp_ld (fm_ld_pBeta hmF1') ?_; fsteps_straight
    refine wp_ld (fm_ld_pR hmF1') ?_; fsteps_straight
    refine wp_ld (fm_ld_pTheta hmF1') ?_; fsteps_straight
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
    dsimp only; fguard; fsteps_straight
    refine wp_ld (fm_ld_pBeta hmF2') ?_; fsteps_straight
    refine wp_ld (fm_ld_pTheta hmF2') ?_; fsteps_straight
    refine wp_ld (fm_ld_tol hmF2') ?_; fsteps_straight
    refine wp_ld (fm_ld_pWork2n hmF2') ?_; fsteps_straight
    let Rcc : Mem 64 → Prop :=
      BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr stF2 ⋆
      array (t := i8) stF2.pScreen sbF2.scrBs ⋆ array64 stF2.pColNorm2 sbF2.cn2Ws ⋆
      array64 stF2.pColNormHi sbF2.cnhWs ⋆ array64 stF2.pGrpFrob sbF2.gfrobWs ⋆
      array64 stF2.pR sbF2.rWs ⋆ array64 stF2.pBetaPrev sbF2.betaPrevWs ⋆
      array64 stF2.pBetaTmp sbF2.betaTmpWs ⋆ array64 stF2.pRTmp sbF2.rTmpWs ⋆ Rm
    refine head_wp_call
      (vs := (probPtr, stF2.pBeta, stF2.pTheta, cfg.tol, stF2.pWork2n, stPtr, ())) rfl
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
    dsimp only; fsteps_straight
    exact hQP.unbox stF3 sbF3 mF3 hPtrsL hWfF3 hmF3' hcert3 herr3 hw3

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
  dsimp only; fguard; fguard; fguard; fsteps_straight
  refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jbad2 hJbad2 => ?_)
  fsteps_straight; refine wp_ld (fm_ld_tol hm) ?_; fsteps_straight
  fguard => _ htolNF
  rotate_left 1; · exact False.elim (not_iv_is_finite_false htolF htolNF)
  fsteps_straight; refine wp_ld (fm_ld_tol hm) ?_; fsteps_straight
  have htolGe0 : fcmpLeaf .ge .d cfg.tol 0#64 = true := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
  fguard => _ htolLt
  rotate_left 1; · rw [htolGe0] at htolLt; cases htolLt
  fsteps_straight; refine wp_ld (fm_ld_p hm) ?_; fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
  rotate_left 1
  · fsteps_straight; refine wp_ld (fm_ld_maxIters hm) ?_; fsteps_straight
    fguard => h0 hne
    · fsteps_straight; exact hJmi (5000#64, ()) (by unfold bwenVsolvMaxItersEff; simp [h0])
    · fsteps_straight; refine wp_ld (fm_ld_maxIters hm) ?_; fsteps_straight
      exact hJmi (cfg.maxIters, ()) (by unfold bwenVsolvMaxItersEff; simp [hne])
  fsteps_straight
  refine wp_join_same_uncond (ts := [i64])
    (fun _ (chkFreq, ()) => ?_) (fun Jcf hJcf => ?_)
  rotate_left 1
  · fsteps_straight; refine wp_ld (fm_ld_checkFreq hm) ?_; fsteps_straight
    fguard => _ _
    · fsteps_straight; exact hJcf _
    · fsteps_straight; refine wp_ld (fm_ld_checkFreq hm) ?_; fsteps_straight; exact hJcf _
  fsteps_straight
  let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
  have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWf
  refine fm_st_iters hm fun m0 hm0 => ?_
  dsimp only [Arg.val] at hm0; fsteps_straight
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
      fsteps_straight; apply hJi
      exact ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
        fun _ _ h => by simp at h, hm0⟩)
    (fun Ji (j, ()) ml ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI => ?_)
  fsteps_straight; fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < P.p := by omega
    fsteps_straight
    refine wp_ld (fm_ld_pScreen hml) ?_; fsteps_straight
    refine fm_st_screen (by dsimp only; omega) hml fun mS1 hmS1 => ?_
    dsimp only [Arg.val] at hmS1; fsteps_straight
    refine wp_join0
      (fun mA => ∃ betaWs'' : List (BitVec 64),
        betaWs''.length = P.p ∧
        (cfg.warmStart = 0#32 →
          ∀ k : Fin P.p, k.val < j.toNat + 1 →
            betaWs''.getD k.val 0#64 =
              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr st0
          { sb with scrBs := scrBs'.set j.toNat 0#8, betaWs := betaWs'' } Rm mA)
      (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => by
        fsteps_straight
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
        exact ihI (j + 1#64, ()) mA (by dsimp only; rw [hj1]; omega)
          ⟨by rw [hj1]; omega, scrBs'.set j.toNat 0#8, betaWs'',
            by simp [hscrL], hbL'',
            fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩)
      (fun Jws hJws => ?_)
    fsteps_straight; refine wp_ld (fm_ld_warmStart hmS1) ?_; fsteps_straight
    fguard => hws0 hwsNe
    · have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
      have hloG := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
      have hhiG := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
      have hloN' := hloG ▸ decodeLoBound_not_nan hC.2.2.2.2.2.2.1
      have hhiN' := hhiG ▸ decodeHiBound_not_nan hC.2.2.2.2.2.2.2
      fsteps_straight
      refine wp_ld (fm_ld_pBeta hmS1) ?_; fsteps_straight
      refine wp_ld (fm_ld_pLo hmS1) ?_; fsteps_straight
      refine wp_ld (fm_ld_lo (by omega) hmS1) ?_; fsteps_straight
      refine wp_ld (fm_ld_pHi hmS1) ?_; fsteps_straight
      refine wp_ld (fm_ld_hi (by omega) hmS1) ?_; fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (v, ()) => v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
        (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
      · fsteps_straight
        refine fm_st_beta (by dsimp only; omega) hmS1 fun mB1 hmB1 => ?_
        dsimp only [Arg.val] at hmB1; fsteps_straight
        refine hJws mB1 ⟨betaWs'.set j.toNat v, by simp [hbetaL], fun h0 k hk => ?_, hmB1⟩
        by_cases hkj : k.val = j.toNat
        · rw [hkj, getD_set_self betaWs' j.toNat v 0#64 (by omega), hv]
        · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 (by omega)]
          exact hbetaEq h0 k (by omega)
      · refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jnan hJnan => ?_)
        fguard
        fguard => hloNan _; · exact absurd hloNan hloN'
        fguard => hhiNan _; · exact absurd hhiNan hhiN'
        fguard => hltT hltF
        · fsteps_straight; refine hJcl _ ?_
          have hltT' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = true := hloG ▸ hltT
          dsimp only [ivClamp0]; rw [hltT']; simp only [↓reduceIte]; exact hloG
        · fguard => hgtT hgtF
          · fsteps_straight; refine hJcl _ ?_
            have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := hloG ▸ hltF
            have hgtT' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true := hhiG ▸ hgtT
            dsimp only [ivClamp0]; rw [hltF', hgtT']
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
          · fsteps_straight; refine hJcl _ ?_
            have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := hloG ▸ hltF
            have hgtF' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = false := hhiG ▸ hgtF
            dsimp only [ivClamp0]; rw [hltF', hgtF']; rfl
    · fsteps_straight
      exact hJws mS1 ⟨betaWs', hbetaL, fun h0 => absurd h0 hwsNe, hmS1⟩
  · let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
    have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit := ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
    fsteps_straight
    refine wp_join0
      (fun mP =>
        ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
          VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
          sbP.betaWs = betaWs' ∧ VsolvBufsWf P.n P.p P.ng stP sbP ∧
          FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP Rm mP)
      (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hWfP2, hmP⟩ => ?_)
      (fun Jpre hJpre => ?_)
    rotate_left 1
    · fsteps_straight; refine wp_ld (fm_ld_warmStart hml) ?_; fsteps_straight
      fguard => _ _
      · fsteps_straight
        refine wp_ld (fm_ld_pBeta hml) ?_; fsteps_straight
        refine wp_ld (fm_ld_pTheta hml) ?_; fsteps_straight
        refine wp_ld (fm_ld_tol hml) ?_; fsteps_straight
        refine wp_ld (fm_ld_pWork2n hml) ?_; fsteps_straight
        refine head_wp_call
          (vs := (probPtr, st0.pBeta, st0.pTheta, cfg.tol, st0.pWork2n, stPtr, ())) rfl
          (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
            fun okC w2nC certC mC hWfC hmC hOkC => ?_))
        let stC : BwenVsolvStateStruct := { st0 with cert := certC }
        let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
        cases okC
        · dsimp only; fguard; fsteps_straight
          exact hJpre mC ⟨stC, sbC, vsolvPtrsEq_refl st, rfl, rfl, hWfC, hmC⟩
        · dsimp only; fguard; fsteps_straight
          obtain ⟨hcert, herr, _, _, _, hw⟩ := hOkC rfl
          exact hQP.unbox stC sbC mC (vsolvPtrsEq_refl st) hWfC hmC hcert herr hw
      · fsteps_straight
        exact hJpre ml ⟨st0, sbInit, vsolvPtrsEq_refl st, rfl, rfl, hWfInit, hml⟩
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

/-! ## 3. `bwen_vsolv_solve_and_check_bytes_comp_wp` (Guaranteed `rc =
  1#64` when `flags & 0x100 ≠ 0`) -/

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
    have hRet0 : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb Rm Q := by
      intro wb' m' hwbL hm' hEq hNoC3
      refine hQ 0#64 wb' m' hwbL (Or.inl rfl) hm' (fun h => nomatch h)
        (fun ⟨ows, hows, hne⟩ hrep _ _ => ?_)
        (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
          False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))
      rcases hEq with rfl | htake
      · exact absurd (zero_hdr_word6_of_replicate hrep hows) hne
      · rw [htake] at hows; have heq : ows = zeroOutHdr := bytes64_inj hows
        rw [heq] at hne; exact absurd rfl hne
    refine bwen_verified_solve_arena_entry_wp hProbSz hParse hWorkBytes hInit
      hm hpl hal hwl hpb60 hab60 hwb60 hRet0 ?_
    intro pws aws wwsZ psP pbP cfgW st1 sbW RprobTail Rtail probPtrWork cfgPtrWork stPtrWork mWS
      _hwAl hwwsZ8 hpwsB hawsB hLayout hn1 hnM hp1 hpM hngP hneedP hPtrs hprobWorkNe hstNe
      hCfgWF hptrs1 hwfW hFromProbP hRevStateP hmCore
    have hpwsEq : pws = pwsDG := bytes64_inj (hpwsB.trans hpDG.symm)
    have hawsEq : aws = awsDG := bytes64_inj (hawsB.trans haDG.symm)
    subst hpwsEq hawsEq
    have hValP : ValidatedProb psP pbP PDG :=
      validatedProb_of_parsed_decode hLayout hdecDG (hpwsB.symm ▸ hNWp)
    have hPn : psP.n.toNat = PDG.n := hValP.1
    have hPp : psP.p.toNat = PDG.p := hValP.2.1
    have hPng : psP.nGroups.toNat = PDG.ng := hValP.2.2.1
    have hcfgNe : cfgPtrWork ≠ 0#64 :=
      hPtrs.2.1.symm ▸ (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw).2.1
    have ⟨hBne1, hTne1, hWne1⟩ :=
      vsolvPtrsAt_core_ne_zero hn1 hnM hp1 hpM hngP hneedP hNWw hptrs1
    have hCfgW : CfgAfterAux aws cfgW := ⟨hCfgWF.1, hCfgWF.2.1⟩
    exact hCoreComp (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
      ⟨psP, pbP, PDG, cfgW, st1, sbW, _, hmCore,
        hprobWorkNe, hcfgNe, hstNe, hBne1, hTne1, hWne1,
        hValP, hPn ▸ hPp ▸ hPng ▸ hwfW,
        hCfgW.1.symm ▸ hCfgW.2.symm ▸ hBudget,
        fun st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
          hwf2 hm3 _ _ hw2 =>
          dg_post_solve_comp_wp hScreen hPins hCheckVal hRefr hRescale hQ1 hwwsZ8
            hpwsB hdecDG hawsB hLayout hValP hnM hpM hneedP hCfgW hPtrs hFromProbP hRevStateP
            (vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11')
            (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf2) hw2 hm3⟩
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
  fguard => _ _
  · fsteps_straight; exact hRet0Unz
  fguard => _ hwGe64
  · fsteps_straight; exact hRet0Unz
  fguard => _ hwAl
  · fsteps_straight; exact hRet0Unz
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
  fsteps_straight; apply wp_unroll_group; intro Jf hJf
  have hFail : Jf () mem := by
    apply hJf
    have hz : ∀ k : BitVec 64, workPtr + k + 0#64 * 8#64 = workPtr + k := fun k => by
      rw [BitVec.zero_mul, BitVec.add_zero]
    fsteps_straight; apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 0 (hz 0#64) hmSplit (by dsimp only [List.length]; decide)
      fun m1 hm1 => ?_
    dsimp only [List.set, Arg.val] at hm1; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 1 (hz 8#64) hm1 (by dsimp only [List.length]; decide)
      fun m2 hm2 => ?_
    dsimp only [List.set, Arg.val] at hm2; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 2 (hz 16#64) hm2 (by dsimp only [List.length]; decide)
      fun m3 hm3 => ?_
    dsimp only [List.set, Arg.val] at hm3; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 3 (hz 24#64) hm3 (by dsimp only [List.length]; decide)
      fun m4 hm4 => ?_
    dsimp only [List.set, Arg.val] at hm4; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 4 (hz 32#64) hm4 (by dsimp only [List.length]; decide)
      fun m5 hm5 => ?_
    dsimp only [List.set, Arg.val] at hm5; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 5 (hz 40#64) hm5 (by dsimp only [List.length]; decide)
      fun m6 hm6 => ?_
    dsimp only [List.set, Arg.val] at hm6; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 6 (hz 48#64) hm6 (by dsimp only [List.length]; decide)
      fun m7 hm7 => ?_
    dsimp only [List.set, Arg.val] at hm7; fsteps_straight
    apply wp_unroll_group; intro _ _; fsteps_straight
    refine wp_st_i64 workPtr 7 (hz 56#64) hm7 (by dsimp only [List.length]; decide)
      fun m8 hm8 => ?_
    dsimp only [List.set, Arg.val] at hm8; fsteps_straight
    exact hRet0W8 m8 hm8
  clear hJf hmSplit hRet0W8
  fguard => _ _
  · fsteps_straight; exact hFail
  fsteps_straight; apply wp_unroll_group; intro Ja hJa
  have hAfterAux : Ja () mem := by
    apply hJa
    fguard => _ _
    · fsteps_straight; exact hFail
    fguard => _ _
    · fsteps_straight; exact hFail
    fsteps_straight
    exact head_wp_call (vs := (probPtr, plen, auxPtr, alen, workPtr, wlen, ())) rfl
      (hArenaComp (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) mem _ X
        ⟨pb, ab, wb, Rm, hm, hpl, hal, hwl, hpb60, hab60, hwb60,
          fun rc wb' m' hwbL h01 hmOut hCert hConvDG _ =>
            hQ rc wb' m' hwbL h01 hmOut hCert hConvDG⟩)
  clear hJa
  fguard => _ _
  · fguard => _ _
    · fsteps_straight; exact hFail
    fguard => _ _
    · fsteps_straight; exact hFail
    fsteps_straight; exact hAfterAux
  · fsteps_straight; exact hAfterAux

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
