/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Claims
public import LeanQbe.T.Examples.NumOpt.Amd64.Checker
public import LeanQbe.T.Examples.NumOpt.Amd64.CscChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.DualGap
public import LeanQbe.T.Examples.NumOpt.Amd64.Tier2Conv
public import LeanQbe.T.Examples.NumOpt.Amd64.Coercive
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Amd64.Claims`: Closed x86-64 `byteSem` Presentation Facade (`<= std3`)

Single-entry presentation module for EVERY closed host-free x86-64 `byteSem` machine-code theorem
in `NumOpt` (`0` `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`):

1. **Five Closed x86-64 `CodeImage` Realizations (`Realization byteSem`)**:
   - `checkerReal` (`bwenCheckerImg`, `39` fns)
   - `cscCheckerReal` (`bwenCscCheckerImg`, `33` fns)
   - `solverReal` (`bwenVerifiedSolverImg`, `58` fns, exporting `bwen_verified_solve_arena`)
   - `l0SolverReal` (`bwenL0VerifiedSolverImg`, `55` fns, exporting `bwen_l0_verified_solve_arena`)
   - `l0CardSolverReal` (`bwenL0CardSolverImg`, `55` fns, exporting `bwen_l0_card_*_arena`)
2. **Total Termination + `hRun`-Free Guaranteed Certification (`Realization.exists_returns`)**:
   - `solver_total_certified_termination` (halting + `obs.rc = 1#64` + duality + sphere, no `hRun`)
   - `solver_total_certified_archimedean` (halting + `obs.rc = 1#64` + `[ArchimedeanField R]` opt)
   - `solver_tier2_total_convergence` & `solver_tier2_total_primal_dist_sq_le` (Group / SGL / Elit)
   - `solver_coercive_{enet,lasso}_total` & `solver_coercive_enet_archimedean_primal_dist`
   - `l0_total_global_opt` & `l0_total_archimedean_global_opt` (halting + `rc = 1#64` + exact `ℓ₀`)
   - `l0_card_{solver,path}_total_returns` & `checker_total_returns` & `csc_checker_total_returns`
3. **Direct x86-64 `byteSem` → `[ArchimedeanField R]` & Sharp Primal Distance**:
   - `checker_archimedean_opt` & `checker_primal_dist_sq_le` & `checker_unified_dual_sphere`
   - `csc_checker_archimedean_opt` & `csc_checker_primal_dist_sq_le`
   - `solver_archimedean_opt` & `solver_primal_dist_sq_le`
   - `l0_archimedean_global_opt`
   - `l0_card_archimedean_topm_rashomon` & `l0_card_archimedean_global_opt`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Claims

open LeanQbe.T.Examples.NumOpt.Amd64

/-! ## 1. Closed x86-64 `byteSem` Realizations -/

public noncomputable abbrev checkerReal := Checker.bwenCheckerReal
public noncomputable abbrev cscCheckerReal := CscChecker.bwenCscCheckerReal
public noncomputable abbrev solverReal := Solver.bwenVerifiedSolverReal
public noncomputable abbrev dualGapReal := DualGap.bwenDualGapX64Real
public noncomputable abbrev tier2Real := Tier2Conv.bwenVerifiedSolverTier2Real
public noncomputable abbrev tier2DualGapReal := Tier2Conv.bwenTier2DualGapX64Real
public noncomputable abbrev l0SolverReal := L0Solver.bwenL0VerifiedSolverReal
public noncomputable abbrev l0CardSolverReal := L0CardSolver.bwenL0CardSolverReal
public noncomputable abbrev l0CardCompleteReal := L0CardSolver.bwenL0CardCompleteReal

/-! ## 2. Total Termination & `hRun`-Free Machine-Code Certification (`<= std3`) -/

public abbrev checker_total_returns := @Checker.bwenCheckerX64_total_returns
public abbrev checker_out_total_returns := @Checker.bwenCheckerOutX64_total_returns
public abbrev csc_checker_total_returns := @CscChecker.bwenCscCheckerX64_total_returns
public abbrev csc_checker_out_total_returns :=
  @CscChecker.bwenCscCheckerOutX64_total_returns
public abbrev solver_total_returns := @Solver.bwenVerifiedSolverX64_total_returns
public abbrev solver_total_certified_termination :=
  @DualGap.bwenVerifiedSolverX64_total_certified_termination
public abbrev solver_total_certified_archimedean :=
  @DualGap.bwenVerifiedSolverX64_total_certified_archimedean
public abbrev solver_tier2_total_convergence :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_convergence
public abbrev solver_tier2_total_primal_dist_sq_le :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_primal_dist_sq_le
public abbrev solver_tier2_total_certified_termination :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_certified_termination
public abbrev solver_tier2_total_certified_archimedean :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_certified_archimedean
public abbrev solver_coercive_enet_total :=
  @Coercive.bwenVerifiedSolverX64_coercive_enet_total
public abbrev solver_coercive_lasso_total :=
  @Coercive.bwenVerifiedSolverX64_coercive_lasso_total
public abbrev solver_coercive_enet_archimedean_primal_dist :=
  @Coercive.bwenVerifiedSolverX64_coercive_enet_archimedean_primal_dist
public abbrev l0_total_global_opt := @L0Solver.bwenL0VerifiedSolverX64_total_global_opt
public abbrev l0_total_archimedean_global_opt :=
  @L0Solver.bwenL0VerifiedSolverX64_total_archimedean_global_opt
public abbrev l0_card_solver_total_returns :=
  @L0CardSolver.bwenL0CardSolverX64_total_returns
public abbrev l0_card_path_total_returns :=
  @L0CardSolver.bwenL0CardPathX64_total_returns
public abbrev l0_card_total_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_total_global_opt
public abbrev l0_card_total_archimedean_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_total_archimedean_global_opt

/-! ## 3. Direct x86-64 `byteSem` → `[ArchimedeanField R]` & Primal Distance (`<= std3`) -/

public abbrev checker_unified_dual_sphere := @Checker.bwenCheckerX64_unified_dual_sphere
public abbrev checker_archimedean_opt := @Checker.bwenCheckerX64_archimedean_opt
public abbrev checker_primal_dist_sq_le := @Checker.bwenCheckerX64_primal_dist_sq_le
public abbrev checker_screen_sound := @Checker.bwenCheckerX64_screen_sound
public abbrev checker_screen_archimedean := @Checker.bwenCheckerX64_screen_archimedean
public abbrev csc_checker_archimedean_opt := @CscChecker.bwenCscCheckerX64_archimedean_opt
public abbrev csc_checker_primal_dist_sq_le :=
  @CscChecker.bwenCscCheckerX64_primal_dist_sq_le
public abbrev solver_archimedean_opt := @Solver.bwenVerifiedSolverX64_archimedean_opt
public abbrev solver_primal_dist_sq_le := @Solver.bwenVerifiedSolverX64_primal_dist_sq_le
public abbrev solver_screen_sound := @Solver.bwenVerifiedSolverX64_screen_sound
public abbrev solver_screen_archimedean := @Solver.bwenVerifiedSolverX64_screen_archimedean
public abbrev solver_code_convergence_arena :=
  @Solver.bwenVerifiedSolverX64_code_convergence_arena
public abbrev solver_rho0_convergence_arena :=
  @Solver.bwenVerifiedSolverX64_rho0_convergence_arena
public abbrev solver_dual_gap_termination_arena :=
  @DualGap.bwenVerifiedSolverX64_dual_gap_termination_arena
public abbrev solver_tier2_block_convergence_arena :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_block_convergence_arena
public abbrev l0_global_opt_complete_arena :=
  @L0Solver.bwenL0VerifiedSolverX64_global_opt_complete_arena
public abbrev l0_archimedean_global_opt :=
  @L0Solver.bwenL0VerifiedSolverX64_archimedean_global_opt
public abbrev l0_card_global_opt_complete_arena :=
  @L0CardSolver.bwenL0CardSolverX64_global_opt_complete_arena
public abbrev l0_card_archimedean_topm_rashomon :=
  @L0CardSolver.bwenL0CardSolverX64_archimedean_topm_rashomon
public abbrev l0_card_archimedean_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_archimedean_global_opt

/-! ## 4. `#assert_std3` Kernel Axiom Guards -/

#assert_std3 checker_total_returns
#assert_std3 checker_out_total_returns
#assert_std3 csc_checker_total_returns
#assert_std3 csc_checker_out_total_returns
#assert_std3 solver_total_returns
#assert_std3 solver_total_certified_termination
#assert_std3 solver_total_certified_archimedean
#assert_std3 solver_tier2_total_convergence
#assert_std3 solver_tier2_total_primal_dist_sq_le
#assert_std3 solver_tier2_total_certified_termination
#assert_std3 solver_tier2_total_certified_archimedean
#assert_std3 solver_coercive_enet_total
#assert_std3 solver_coercive_lasso_total
#assert_std3 solver_coercive_enet_archimedean_primal_dist
#assert_std3 l0_total_global_opt
#assert_std3 l0_total_archimedean_global_opt
#assert_std3 l0_card_solver_total_returns
#assert_std3 l0_card_path_total_returns
#assert_std3 l0_card_total_global_opt
#assert_std3 l0_card_total_archimedean_global_opt
#assert_std3 checker_unified_dual_sphere
#assert_std3 checker_archimedean_opt
#assert_std3 checker_primal_dist_sq_le
#assert_std3 checker_screen_sound
#assert_std3 checker_screen_archimedean
#assert_std3 csc_checker_archimedean_opt
#assert_std3 csc_checker_primal_dist_sq_le
#assert_std3 solver_archimedean_opt
#assert_std3 solver_primal_dist_sq_le
#assert_std3 solver_screen_sound
#assert_std3 solver_screen_archimedean
#assert_std3 solver_code_convergence_arena
#assert_std3 solver_rho0_convergence_arena
#assert_std3 solver_dual_gap_termination_arena
#assert_std3 solver_tier2_block_convergence_arena
#assert_std3 l0_global_opt_complete_arena
#assert_std3 l0_archimedean_global_opt
#assert_std3 l0_card_global_opt_complete_arena
#assert_std3 l0_card_archimedean_topm_rashomon
#assert_std3 l0_card_archimedean_global_opt

end LeanQbe.T.Examples.NumOpt.Amd64.Claims
