/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Elitist
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Sgl
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver`: Closed 47-Function `ModuleOk` for `bwenVerifiedSolverMod` (`<= std3`)

Reuses `bwenCheckerTableImpl` verbatim for the 31-function Checker prefix (`iv64.h` +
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
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry

/-- Segment certificate for all 16 `bwen_verified_solver.h` functions on top of the 31-function
verified Checker prefix. -/
public theorem verifiedSolverCert :
    SegCert bwenCheckerSpecs verifiedSolverFns verifiedSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  have hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec :=
    Env.Sat.has (e := ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec :=
    Env.Sat.has (e := ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec :=
    Env.Sat.has (e := ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool], bwenPrimalUpperSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
        bwenRescaleDualForBetaSpec, true⟩)
      hEntC (by simp [checkerEntrySpecs]) (by xfree)
  have hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec :=
    Env.Sat.has
      (e := ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
        bwenCheckCertValidatedSpec, true⟩)
      hEntC (by simp [checkerEntrySpecs]) (by xfree)
  have hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec :=
    Env.Sat.has
      (e := ⟨"bwen_cert_screen", [i64, i64, i64, i64, i64], [i64], bwenCertScreenSpec, true⟩)
      hEntC (by simp [checkerEntrySpecs]) (by xfree)
  have hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩)
      hEntC (by simp [checkerEntrySpecs]) (by xfree)
  have hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hDotV : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec :=
    Env.Sat.has (e := ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec :=
    Env.Sat.has (e := ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [],
        bwenVsolvRefreshResidualSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hPrimLo : Γ.Has "bwen_vsolv_primal_lower" bwenVsolvPrimalLowerSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool],
        bwenVsolvPrecomputeNormsSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hCcd : Γ.Has "bwen_vsolv_monotone_ccd_cycle" bwenVsolvMonotoneCcdCycleSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64],
        bwenVsolvMonotoneCcdCycleSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hElit : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
        bwenVsolvUpdateGroupElitistSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hBisectT : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64],
        bwenVsolvSglBisectTSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hSgl : Γ.Has "bwen_vsolv_update_group_sgl" bwenVsolvUpdateGroupSglSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
        bwenVsolvUpdateGroupSglSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
        bwenVsolvMonotoneBlockCycleSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool],
        bwenVsolvApplyScreenPinsSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hInit : Γ.Has "bwen_vsolv_init_state" bwenVsolvInitStateSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool],
        bwenVsolvInitStateSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool],
        bwenVsolvSafeguardedStartSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
  have hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec :=
    Env.Sat.has
      (e := ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool], bwenVsolvSolveCoreSpec, true⟩)
      hSat (by simp [verifiedSolverSpecs]) (by xfree)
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
    SpecEntry.Impl.of (bwen_vsolv_solve_and_check_bytes_wp Γ hProbSz hRescale hCheckVal hScreen
      hParse hWorkBytes hRefr hPreNorm hPins hInit hCore),
    trivial⟩

/-- Complete 47-function `TableImpl` for `Src.VerifiedSolver.bwenVerifiedSolverMod`. -/
public theorem bwenVerifiedSolverTableImpl (Γ : Env) (hSat : Γ.Sat bwenVerifiedSolverSpecs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenVerifiedSolverSpecs := by
  have h1 := bwenCheckerTableImpl Γ hSat.left
  have h2 := verifiedSolverCert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs h1 bwenCheckerSpecs_sigs h2

/-- **Closed 47-Function `ModuleOk` for `Src.VerifiedSolver.bwenVerifiedSolverMod` (`<= std3`):** -/
public theorem bwenVerifiedSolverModule_ok :
    ModuleOk bwenVerifiedSolverEnv Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenVerifiedSolverSpecs_names bwenVerifiedSolverTableImpl

#assert_std3 bwenVerifiedSolverTableImpl
#assert_std3 bwenVerifiedSolverModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Solver
