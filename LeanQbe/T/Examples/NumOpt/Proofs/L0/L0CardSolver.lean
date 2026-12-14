/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CoreHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DualAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.NodePropose
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopM
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntry
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardSolver`: Closed 52-Function `ModuleOk` for `bwenL0CardSolverMod`

Reuses `bwenCheckerTableImpl` verbatim for the 39-function Checker prefix (`iv64.h` +
`bwen_checker.h`) and stitches all 13 unified verified `ℓ₀`-Card / Cardinality-Capped Path /
Rashomon Top-`M` solver functions from `Proofs/L0Card/*` into:
- `l0CardSolverCert : SegCert bwenCheckerSpecs l0CardSolverFns l0CardSolverSpecs`
- `bwenL0CardSolverTableImpl`
- `bwenL0CardSolverModule_ok : ModuleOk bwenL0CardSolverEnv bwenL0CardSolverMod`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardSolver

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CoreHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopM
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry

/-- Segment certificate for all 13 `bwen_l0_card_solver.h` functions on top of the 39-function
verified Checker prefix. -/
public theorem l0CardSolverCert :
    SegCert bwenCheckerSpecs l0CardSolverFns l0CardSolverSpecs := by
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
  have hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩)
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
  have hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64],
      bwenProbBytesSizeSpec, true⟩) hCoreC (by simp [checkerCoreSpecs]) (by xfree)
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
  have hWorkBytes : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64],
        bwenL0CardWorkBytesSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hValCard : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
        bwenL0CardValidateProbSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hPrimCard : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
        bwenL0CardPrimalUpperSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
        bwenL0CardPoolInsertSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool],
        bwenL0CardTryCloseLeafSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
        bwenL0CardComputeConjSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64],
        bwenL0CardSelectMuSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
        bwenL0CardNodeDualLowerSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
        bwenL0CardScreenNodeSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hProp : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
        bwenL0CardNodeProposeSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
        bwenL0CardDfsCoreSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hParseArena : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
        bwenL0CardParseProbArenaSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hSolveArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        bwenL0CardSolveBytesSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  have hPathArena : Γ.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec :=
    Env.Sat.has
      (e := ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
        bwenL0CardPathBytesSpec, true⟩)
      hSat (by simp [l0CardSolverSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_l0_card_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_l0_card_validate_prob_wp Γ hValidate),
    SpecEntry.Impl.of (bwen_l0_card_primal_upper_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_l0_card_pool_insert_wp Γ),
    SpecEntry.Impl.of (bwen_l0_card_try_close_leaf_wp Γ hSubHi),
    SpecEntry.Impl.of (bwen_l0_card_compute_conj_wp Γ hDot hCoord),
    SpecEntry.Impl.of (bwen_l0_card_select_mu_wp Γ),
    SpecEntry.Impl.of (bwen_l0_card_node_dual_lower_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi
      hDot hNorm),
    SpecEntry.Impl.of (bwen_l0_card_screen_node_wp Γ hAddLo hAddHi),
    SpecEntry.Impl.of (bwen_l0_card_node_propose_wp Γ),
    SpecEntry.Impl.of (bwen_l0_card_dfs_core_wp Γ hSubHi hPrimCard hPoolIns hTryClose
      hConj hSelMu hDual hScreen hProp),
    SpecEntry.Impl.of (bwen_l0_card_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_l0_card_solve_arena_wp Γ hParseArena hWorkBytes hValCard
      hPrimCard hPoolIns hDfs),
    SpecEntry.Impl.of (bwen_l0_card_solve_bytes_wp Γ hSolveArena),
    SpecEntry.Impl.of (bwen_l0_card_path_arena_wp Γ hParseArena hWorkBytes hValCard hDfs),
    SpecEntry.Impl.of (bwen_l0_card_path_bytes_wp Γ hPathArena),
    trivial⟩

/-- Complete 52-function `TableImpl` for `Src.L0CardSolver.bwenL0CardSolverMod`. -/
public theorem bwenL0CardSolverTableImpl (Γ : Env)
    (hSat : Γ.Sat bwenL0CardSolverSpecs) :
    TableImpl Γ Src.L0CardSolver.bwenL0CardSolverMod.fns bwenL0CardSolverSpecs := by
  have h1 := bwenCheckerTableImpl Γ hSat.left
  have h2 := l0CardSolverCert Γ hSat.left hSat.right
  rw [bwenL0CardSolverFns_eq]
  exact TableImpl.append_sigs h1 bwenCheckerSpecs_sigs h2

/-- Closed 52-function `ModuleOk` for `Src.L0CardSolver.bwenL0CardSolverMod` (`<= std3`). -/
public theorem bwenL0CardSolverModule_ok :
    ModuleOk bwenL0CardSolverEnv Src.L0CardSolver.bwenL0CardSolverMod :=
  ModuleOk.ofCanonicalTrie bwenL0CardSolverMod_checkAcyclicTrie bwenL0CardSolverMod_allWf
    bwenL0CardSolverSpecs_names bwenL0CardSolverTableImpl

#assert_std3 l0CardSolverCert
#assert_std3 bwenL0CardSolverTableImpl
#assert_std3 bwenL0CardSolverModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardSolver
