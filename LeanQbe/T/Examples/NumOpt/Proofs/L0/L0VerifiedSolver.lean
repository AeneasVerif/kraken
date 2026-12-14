/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualRescaleCertComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.CoreHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.DualAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.NodeDualCompWp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.NodePropose
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalWp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafDualWp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdWp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCertify
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.DfsCore
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.SolveEntry
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0VerifiedSolver`: Closed 53-Function `ModuleOk` for `bwenL0VerifiedSolverMod`

Reuses `bwenCheckerTableImpl` verbatim for the 39-function Checker prefix (`iv64.h` +
`bwen_checker.h`) and stitches all 14 direct verified in-place `ℓ₀` BnB solver functions from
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
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodeDualCompWp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodePropose
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalWp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualWp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdWp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCertify
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.SolveEntry

/-- Segment certificate for all 16 `bwen_l0_verified_solver.h` functions on top of the 39-function
DualGap-enabled verified Checker prefix (`dualGapCheckerSpecs`). -/
public theorem l0VerifiedSolverCert :
    SegCert dualGapCheckerSpecs l0VerifiedSolverFns l0VerifiedSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  have hUp : Γ.Has "f64_next_up" f64NextUpSpec :=
    Env.Sat.has (e := ⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hDn : Γ.Has "f64_next_dn" f64NextDnSpec :=
    Env.Sat.has (e := ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddLoC : Γ.Has "f64_add_lo" (specOr f64AddLoSpec f64AddLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_lo", [f64, f64], [f64],
      specOr f64AddLoSpec f64AddLoCompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddHiC : Γ.Has "f64_add_hi" (specOr f64AddHiSpec f64AddHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64],
      specOr f64AddHiSpec f64AddHiCompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubLoC : Γ.Has "f64_sub_lo" (specOr f64SubLoSpec f64SubLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64],
      specOr f64SubLoSpec f64SubLoCompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubHiC : Γ.Has "f64_sub_hi" (specOr f64SubHiSpec f64SubHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64],
      specOr f64SubHiSpec f64SubHiCompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hMulHiC : Γ.Has "f64_mul_hi" (specOr f64MulHiSpec f64MulHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64],
      specOr f64MulHiSpec f64MulHiCompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hDotC : Γ.Has "iv_dot_f64" (specOr ivDotF64Spec ivDotF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool],
      specOr ivDotF64Spec ivDotF64CompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hNormC : Γ.Has "iv_norm2_sq_f64" (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool],
      specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64],
      bwenProbBytesSizeSpec, true⟩) hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hCoordC : Γ.Has "bwen_coord_conj_hi_p"
      (specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec) :=
    Env.Sat.has
      (e := ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
        specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hPrimalC : Γ.Has "bwen_primal_upper" (specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec) :=
    Env.Sat.has
      (e := ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool],
        specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hAddLo := has_of_specOr_left hAddLoC; have hAddLoComp := has_of_specOr_right hAddLoC
  have hAddHi := has_of_specOr_left hAddHiC; have hAddHiComp := has_of_specOr_right hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC; have hSubLoComp := has_of_specOr_right hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC
  have hMulHi := has_of_specOr_left hMulHiC; have hMulHiComp := has_of_specOr_right hMulHiC
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNorm := has_of_specOr_left hNormC; have hNormComp := has_of_specOr_right hNormC
  have hCoord := has_of_specOr_left hCoordC; have hCoordComp := has_of_specOr_right hCoordC
  have hPrimal := has_of_specOr_left hPrimalC
  have _hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩)
      hEntC (by simp [dualGapCheckerEntrySpecs]) (by xfree)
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
  have hDualL0C : Γ.Has "bwen_l0_vsolv_node_dual_lower"
      (specOr bwenL0VsolvNodeDualLowerSpec bwenL0VsolvNodeDualLowerCompSpec) :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_node_dual_lower", [i64, i64, i64, i64, i64], [.bool],
        specOr bwenL0VsolvNodeDualLowerSpec bwenL0VsolvNodeDualLowerCompSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hDualL0 := has_of_specOr_left hDualL0C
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
  have hHalfConj : Γ.Has "bwen_l0_vsolv_half_conj_hi" bwenL0VsolvHalfConjHiSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_half_conj_hi", [f64, f64, f64], [f64],
        bwenL0VsolvHalfConjHiSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hLeafPrim : Γ.Has "bwen_l0_vsolv_leaf_primal_upper" bwenL0VsolvLeafPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_leaf_primal_upper", [i64, i64, i64, i64], [.bool],
        bwenL0VsolvLeafPrimalUpperSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hLeafDual : Γ.Has "bwen_l0_vsolv_leaf_dual_lower" bwenL0VsolvLeafDualLowerSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_leaf_dual_lower", [i64, i64, i64, i64, i64], [.bool],
        bwenL0VsolvLeafDualLowerSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hRefr : Γ.Has "bwen_l0_vsolv_refresh_res" bwenL0VsolvRefreshResSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_refresh_res", [i64, i64, i64], [],
        bwenL0VsolvRefreshResSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hLeafCcd : Γ.Has "bwen_l0_vsolv_leaf_ccd" bwenL0VsolvLeafCcdSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_leaf_ccd", [i64, i64, i64, i64, i64, i64], [],
        bwenL0VsolvLeafCcdSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_leaf_certify", [i64, i64, i64, f64, i64], [.bool],
        bwenL0VsolvLeafCertifySpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_vsolv_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
        bwenL0VsolvDfsCoreSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hParseArena : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_parse_prob_arena", [i64, i64, i64], [.bool],
        bwenL0ParseProbArenaSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  have hArena : Γ.Has "bwen_l0_verified_solve_arena" bwenL0VerifiedSolveArenaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        bwenL0VerifiedSolveArenaSpec, true⟩)
      hSat (by simp [l0VerifiedSolverSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_l0_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_l0_vsolv_validate_prob_wp Γ hValidate),
    SpecEntry.Impl.of (bwen_l0_vsolv_primal_upper_wp Γ hAddHi hPrimal),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_vsolv_node_dual_lower_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi hDot hNorm hCoord)
      (bwen_l0_vsolv_node_dual_lower_comp_wp Γ hAddLoComp hAddHiComp hSubLoComp hMulHiComp
        hDotComp hNormComp hCoordComp)),
    SpecEntry.Impl.of (bwen_l0_vsolv_screen_node_wp Γ hAddHi hDot hCoord),
    SpecEntry.Impl.of (bwen_l0_vsolv_node_propose_wp Γ),
    SpecEntry.Impl.of (bwen_l0_vsolv_half_conj_hi_wp Γ hUp hDn),
    SpecEntry.Impl.of (bwen_l0_vsolv_leaf_primal_upper_wp Γ hUp hDn),
    SpecEntry.Impl.of (bwen_l0_vsolv_leaf_dual_lower_wp Γ hUp hDn hHalfConj),
    SpecEntry.Impl.of (bwen_l0_vsolv_refresh_res_wp Γ),
    SpecEntry.Impl.of (bwen_l0_vsolv_leaf_ccd_wp Γ hRefr),
    SpecEntry.Impl.of (bwen_l0_vsolv_leaf_certify_wp Γ hUp hPrimL0 hDualL0C
      hLeafCcd hLeafPrim hLeafDual),
    SpecEntry.Impl.of (bwen_l0_vsolv_dfs_core_wp Γ hSubHi hPrimL0 hDualL0 hScreenL0 hProp
      hLeafPrim hLeafCert),
    SpecEntry.Impl.of (bwen_l0_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_l0_verified_solve_arena_wp Γ hParseArena hWorkBytes hValL0 hDfs),
    SpecEntry.Impl.of (bwen_l0_vsolv_solve_and_check_bytes_wp Γ hArena),
    trivial⟩

/-- Complete 55-function `TableImpl` for `Src.L0VerifiedSolver.bwenL0VerifiedSolverMod`. -/
public theorem bwenL0VerifiedSolverTableImpl (Γ : Env)
    (hSat : Γ.Sat bwenL0VerifiedSolverSpecs) :
    TableImpl Γ Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns bwenL0VerifiedSolverSpecs := by
  have h1 := dualGapIv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := dualGapCheckerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have h3 := dualGapCheckerEntryCert Γ hSat.left.left hSat.left.right
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns dualGapCheckerSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs (TableImpl.append_sigs h1 dualGapIv64Specs_sigs h2)
      (by simp [List.map_append, dualGapIv64Specs_sigs, dualGapCheckerCoreSpecs_sigs]) h3
  have h4 := l0VerifiedSolverCert Γ hSat.left hSat.right
  rw [bwenL0VerifiedSolverFns_eq]
  exact TableImpl.append_sigs hChk dualGapCheckerSpecs_sigs h4

/-- Closed 53-function `ModuleOk` for `Src.L0VerifiedSolver.bwenL0VerifiedSolverMod` (`<= std3`). -/
public theorem bwenL0VerifiedSolverModule_ok :
    ModuleOk bwenL0VerifiedSolverEnv Src.L0VerifiedSolver.bwenL0VerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenL0VerifiedSolverMod_checkAcyclicTrie bwenL0VerifiedSolverMod_allWf
    bwenL0VerifiedSolverSpecs_names bwenL0VerifiedSolverTableImpl

#assert_std3 l0VerifiedSolverCert
#assert_std3 bwenL0VerifiedSolverTableImpl
#assert_std3 bwenL0VerifiedSolverModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver
