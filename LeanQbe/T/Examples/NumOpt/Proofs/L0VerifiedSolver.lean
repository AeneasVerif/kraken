/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.SolveEntry
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0VerifiedSolver`: Closed 47-Function `ModuleOk` for `bwenL0VerifiedSolverMod`

Reuses `bwenCheckerTableImpl` verbatim for the 39-function Checker prefix (`iv64.h` +
`bwen_checker.h`) and stitches all 8 direct verified in-place `ℓ₀` BnB solver functions from
`Proofs/L0Solver/*` into:
- `l0VerifiedSolverCert : SegCert bwenCheckerSpecs l0VerifiedSolverFns l0VerifiedSolverSpecs`
- `bwenL0VerifiedSolverTableImpl`
- `bwenL0VerifiedSolverModule_ok : ModuleOk bwenL0VerifiedSolverEnv bwenL0VerifiedSolverMod`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.SolveEntry

/-- Segment certificate for all 8 `bwen_l0_verified_solver.h` functions on top of the 39-function
verified Checker prefix. -/
public theorem l0VerifiedSolverCert :
    SegCert bwenCheckerSpecs l0VerifiedSolverFns l0VerifiedSolverSpecs := by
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
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hDot : Γ.Has "iv_dot_f64" ivDotF64Spec :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩)
      hIv (by simp [iv64Specs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec :=
    Env.Sat.has
      (e := ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64], bwenCoordConjHiPSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool], bwenPrimalUpperSpec, true⟩)
      hCoreC (by simp [checkerCoreSpecs]) (by xfree)
  have hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩)
      hEntC (by simp [checkerEntrySpecs]) (by xfree)
  have hWorkBytes : Γ.Has "bwen_l0_vsolv_work_bytes" bwenL0VsolvWorkBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_work_bytes", [i64, i64], [i64], bwenL0VsolvWorkBytesSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_validate_prob", [i64, i64], [.bool],
        bwenL0VsolvValidateProbSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hPrimL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_primal_upper", [i64, i64, i64, i64, i64], [.bool],
        bwenL0VsolvPrimalUpperSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_node_dual_lower", [i64, i64, i64, i64, i64], [.bool],
        bwenL0VsolvNodeDualLowerSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_screen_node", [i64, i64, i64, i64, f64, i64], [i64],
        bwenL0VsolvScreenNodeSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hProp : Γ.Has "bwen_l0_vsolv_node_propose" bwenL0VsolvNodeProposeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_node_propose", [i64, i64, i64, i64, i64, i64], [],
        bwenL0VsolvNodeProposeSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
        bwenL0VsolvDfsCoreSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_l0_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_l0_vsolv_validate_prob_wp Γ hValidate),
    SpecEntry.Impl.of (bwen_l0_vsolv_primal_upper_wp Γ hAddHi hPrimal),
    SpecEntry.Impl.of (bwen_l0_vsolv_node_dual_lower_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi
      hDot hNorm hCoord),
    SpecEntry.Impl.of (bwen_l0_vsolv_screen_node_wp Γ hAddHi hDot hCoord),
    SpecEntry.Impl.of (bwen_l0_vsolv_node_propose_wp Γ),
    SpecEntry.Impl.of (bwen_l0_vsolv_dfs_core_wp Γ hSubHi hPrimL0 hDualL0 hScreenL0 hProp),
    SpecEntry.Impl.of (bwen_l0_vsolv_solve_and_check_bytes_wp Γ hParse hWorkBytes hValL0 hDfs),
    trivial⟩

/-- Complete 47-function `TableImpl` for `Src.L0VerifiedSolver.bwenL0VerifiedSolverMod`. -/
public theorem bwenL0VerifiedSolverTableImpl (Γ : Env)
    (hSat : Γ.Sat bwenL0VerifiedSolverSpecs) :
    TableImpl Γ Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns bwenL0VerifiedSolverSpecs := by
  have h1 := bwenCheckerTableImpl Γ hSat.left
  have h2 := l0VerifiedSolverCert Γ hSat.left hSat.right
  rw [bwenL0VerifiedSolverFns_eq]
  exact TableImpl.append_sigs h1 bwenCheckerSpecs_sigs h2

/-- Closed 47-function `ModuleOk` for `Src.L0VerifiedSolver.bwenL0VerifiedSolverMod` (`<= std3`). -/
public theorem bwenL0VerifiedSolverModule_ok :
    ModuleOk bwenL0VerifiedSolverEnv Src.L0VerifiedSolver.bwenL0VerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenL0VerifiedSolverMod_checkAcyclicTrie bwenL0VerifiedSolverMod_allWf
    bwenL0VerifiedSolverSpecs_names bwenL0VerifiedSolverTableImpl

#assert_std3 l0VerifiedSolverCert
#assert_std3 bwenL0VerifiedSolverTableImpl
#assert_std3 bwenL0VerifiedSolverModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver
