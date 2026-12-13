/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrecomputeNorms
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Elitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Sgl
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.VerifiedSolveCore
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Solver`: Closed 55-Function `ModuleOk` for `bwenVerifiedSolverMod` (`<= std3`)

Reuses `bwenCheckerTableImpl` verbatim for the 39-function Checker prefix (`iv64.h` +
`bwen_checker.h`) and stitches all 16 verified safeguarded monotone solver functions from private
`Solver/*` leaf imports into:
- `verifiedSolverCert : SegCert bwenCheckerSpecs verifiedSolverFns verifiedSolverSpecs`
- `bwenVerifiedSolverTableImpl`
- `bwenVerifiedSolverModule_ok : ModuleOk bwenVerifiedSolverEnv bwenVerifiedSolverMod`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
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

/-- Segment certificate for all 16 `bwen_verified_solver.h` functions on top of the 39-function
verified Checker prefix. -/
public theorem verifiedSolverCert :
    SegCert bwenCheckerSpecs verifiedSolverFns verifiedSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hSqrtLo : "f64_sqrt_lo", f64SqrtLoSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hProbSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCoreC in checkerCoreSpecs
  has_spec hValidate : "bwen_validate_prob", bwenValidateProbSpec from hCoreC in checkerCoreSpecs
  has_spec hPrimal : "bwen_primal_upper", bwenPrimalUpperSpec from hCoreC in checkerCoreSpecs
  has_spec hRescale : "bwen_rescale_dual_for_beta", bwenRescaleDualForBetaSpec
    from hEntC in checkerEntrySpecs
  has_spec hCheckVal : "bwen_check_cert_validated", bwenCheckCertValidatedSpec
    from hEntC in checkerEntrySpecs
  has_spec hScreen : "bwen_cert_screen", bwenCertScreenSpec from hEntC in checkerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes", bwenParseProbBytesSpec
    from hEntC in checkerEntrySpecs
  has_spec hWorkBytes : "bwen_vsolv_work_bytes", bwenVsolvWorkBytesSpec
    from hSat in verifiedSolverSpecs
  has_spec hDotV : "bwen_vsolv_dot", bwenVsolvDotSpec from hSat in verifiedSolverSpecs
  has_spec hAxpy : "bwen_vsolv_axpy", bwenVsolvAxpySpec from hSat in verifiedSolverSpecs
  has_spec hRefr : "bwen_vsolv_refresh_residual", bwenVsolvRefreshResidualSpec
    from hSat in verifiedSolverSpecs
  has_spec hPrimLo : "bwen_vsolv_primal_lower", bwenVsolvPrimalLowerSpec
    from hSat in verifiedSolverSpecs
  has_spec hPreNorm : "bwen_vsolv_precompute_norms", bwenVsolvPrecomputeNormsSpec
    from hSat in verifiedSolverSpecs
  has_spec hCcd : "bwen_vsolv_monotone_ccd_cycle", bwenVsolvMonotoneCcdCycleSpec
    from hSat in verifiedSolverSpecs
  has_spec hElit : "bwen_vsolv_update_group_elitist", bwenVsolvUpdateGroupElitistSpec
    from hSat in verifiedSolverSpecs
  has_spec hBisectT : "bwen_vsolv_sgl_bisect_t", bwenVsolvSglBisectTSpec
    from hSat in verifiedSolverSpecs
  has_spec hSgl : "bwen_vsolv_update_group_sgl", bwenVsolvUpdateGroupSglSpec
    from hSat in verifiedSolverSpecs
  has_spec hMonoBlk : "bwen_vsolv_monotone_block_cycle", bwenVsolvMonotoneBlockCycleSpec
    from hSat in verifiedSolverSpecs
  has_spec hPins : "bwen_vsolv_apply_screen_pins", bwenVsolvApplyScreenPinsSpec
    from hSat in verifiedSolverSpecs
  has_spec hInit : "bwen_vsolv_init_state", bwenVsolvInitStateSpec
    from hSat in verifiedSolverSpecs
  has_spec hSafeStart : "bwen_vsolv_safeguarded_start", bwenVsolvSafeguardedStartSpec
    from hSat in verifiedSolverSpecs
  has_spec hCore : "bwen_vsolv_solve_core", bwenVsolvSolveCoreSpec
    from hSat in verifiedSolverSpecs
  has_spec hParseArena : "bwen_vsolv_parse_prob_arena", bwenVsolvParseProbArenaSpec
    from hSat in verifiedSolverSpecs
  has_spec hInitArena : "bwen_vsolv_init_state_arena", bwenVsolvInitStateArenaSpec
    from hSat in verifiedSolverSpecs
  has_spec hArena : "bwen_verified_solve_arena", bwenVerifiedSolveArenaSpec
    from hSat in verifiedSolverSpecs
  exact ⟨SpecEntry.Impl.of (bwen_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_dot_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_axpy_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_refresh_residual_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_primal_lower_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi
      hDivHi hSqrtLo),
    SpecEntry.Impl.of (bwen_vsolv_precompute_norms_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi
      hDotV),
    SpecEntry.Impl.of (bwen_vsolv_monotone_ccd_cycle_wp Γ hDotV hAxpy hRefr),
    SpecEntry.Impl.of (bwen_vsolv_update_group_elitist_wp Γ hDotV hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_sgl_bisect_t_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_update_group_sgl_wp Γ hDotV hAxpy hElit hBisectT),
    SpecEntry.Impl.of (bwen_vsolv_monotone_block_cycle_wp Γ hRefr hCcd hElit hSgl),
    SpecEntry.Impl.of (bwen_vsolv_apply_screen_pins_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_init_state_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_vsolv_safeguarded_start_wp Γ hPrimal hRescale hCheckVal hRefr hPrimLo),
    SpecEntry.Impl.of (bwen_vsolv_solve_core_wp Γ hValidate hRescale hCheckVal hRefr hPreNorm
      hMonoBlk hSafeStart),
    SpecEntry.Impl.of (bwen_vsolv_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_vsolv_init_state_arena_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_verified_solve_arena_wp Γ hProbSz hRescale hCheckVal hScreen
      hParseArena hWorkBytes hRefr hPreNorm hPins hInitArena hCore),
    SpecEntry.Impl.of (bwen_vsolv_solve_and_check_bytes_wp Γ hArena),
    trivial⟩

/-- Complete 55-function `TableImpl` for `Src.VerifiedSolver.bwenVerifiedSolverMod`. -/
public theorem bwenVerifiedSolverTableImpl (Γ : Env) (hSat : Γ.Sat bwenVerifiedSolverSpecs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenVerifiedSolverSpecs := by
  have h1 := bwenCheckerTableImpl Γ hSat.left
  have h2 := verifiedSolverCert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs h1 bwenCheckerSpecs_sigs h2

/-- **Closed 55-Function `ModuleOk` for `Src.VerifiedSolver.bwenVerifiedSolverMod` (`<= std3`):** -/
public theorem bwenVerifiedSolverModule_ok :
    ModuleOk bwenVerifiedSolverEnv Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenVerifiedSolverSpecs_names bwenVerifiedSolverTableImpl

#assert_std3 bwenVerifiedSolverTableImpl
#assert_std3 bwenVerifiedSolverModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Solver
