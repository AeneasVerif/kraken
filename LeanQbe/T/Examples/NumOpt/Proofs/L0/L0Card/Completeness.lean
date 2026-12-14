/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualRescaleCertComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CoreHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DualAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.NodePropose
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopM
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntry
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPoolComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompCore
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveArenaComp
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.Completeness`: Closed 55-Function Completeness `ModuleOk`

Assembles the closed 55-function `ModuleOk` for `Src.L0CardSolver.bwenL0CardSolverMod` under the
additive `specOr` completeness environment `bwenL0CardCompleteEnv` (`<= std3`, zero `sorry`, zero
`maxHeartbeats` overrides):
- Reuses `dualGapIv64Cert`, `dualGapCheckerCoreCert`, and `dualGapCheckerEntryCert` verbatim for
  the 39-function Checker prefix.
- Reuses all 16 existing soundness proofs verbatim on `Or.inl`, paired with the 8 completeness WP
  proofs (`validate_prob`, `primal_upper`, `pool_insert`, `compute_conj`, `node_dual_lower`,
  `node_propose`, `dfs_core`, `solve_arena`) on `Or.inr` via `impl_of_specOr`.
- Exports:
  - `l0CardCompleteSolverCert`
  - `bwenL0CardCompleteTableImpl`
  - **`bwenL0CardCompleteModule_ok : ModuleOk bwenL0CardCompleteEnv bwenL0CardSolverMod`**
  - **`bwenL0CardCompleteEnv_wp_solve_arena`**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.Completeness

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CoreHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.NodePropose
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopM
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPoolComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp

/-- Segment certificate for all 16 `bwen_l0_card_solver.h` functions under the additive `specOr`
completeness contracts (`<= std3`). -/
public theorem l0CardCompleteSolverCert :
    SegCert dualGapCheckerSpecs l0CardSolverFns l0CardCompleteSolverSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hAddLoBoth : Γ.Has "f64_add_lo" (specOr f64AddLoSpec f64AddLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_lo", [f64, f64], [f64],
      specOr f64AddLoSpec f64AddLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddLo := has_of_specOr_left hAddLoBoth
  have hAddLoC := has_of_specOr_right hAddLoBoth
  have hAddHiBoth : Γ.Has "f64_add_hi" (specOr f64AddHiSpec f64AddHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_add_hi", [f64, f64], [f64],
      specOr f64AddHiSpec f64AddHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hAddHi := has_of_specOr_left hAddHiBoth
  have hAddHiC := has_of_specOr_right hAddHiBoth
  have hSubLoBoth : Γ.Has "f64_sub_lo" (specOr f64SubLoSpec f64SubLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_lo", [f64, f64], [f64],
      specOr f64SubLoSpec f64SubLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubLo := has_of_specOr_left hSubLoBoth
  have hSubLoC := has_of_specOr_right hSubLoBoth
  have hSubHiBoth : Γ.Has "f64_sub_hi" (specOr f64SubHiSpec f64SubHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_sub_hi", [f64, f64], [f64],
      specOr f64SubHiSpec f64SubHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hSubHi := has_of_specOr_left hSubHiBoth
  have hSubHiC := has_of_specOr_right hSubHiBoth
  have hMulLoBoth : Γ.Has "f64_mul_lo" (specOr f64MulLoSpec f64MulLoCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_lo", [f64, f64], [f64],
      specOr f64MulLoSpec f64MulLoCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hMulLo := has_of_specOr_left hMulLoBoth
  have hMulLoC := has_of_specOr_right hMulLoBoth
  have hMulHiBoth : Γ.Has "f64_mul_hi" (specOr f64MulHiSpec f64MulHiCompSpec) :=
    Env.Sat.has (e := ⟨"f64_mul_hi", [f64, f64], [f64],
      specOr f64MulHiSpec f64MulHiCompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hMulHi := has_of_specOr_left hMulHiBoth
  have hMulHiC := has_of_specOr_right hMulHiBoth
  have hDotBoth : Γ.Has "iv_dot_f64" (specOr ivDotF64Spec ivDotF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool],
      specOr ivDotF64Spec ivDotF64CompSpec, true⟩) hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hDot := has_of_specOr_left hDotBoth
  have hDotC := has_of_specOr_right hDotBoth
  have hNormBoth : Γ.Has "iv_norm2_sq_f64" (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec) :=
    Env.Sat.has (e := ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool],
      specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec, true⟩)
      hIv (by simp [dualGapIv64Specs]) (by xfree)
  have hNorm := has_of_specOr_left hNormBoth
  have hNormC := has_of_specOr_right hNormBoth
  have hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec :=
    Env.Sat.has (e := ⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64],
      bwenProbBytesSizeSpec, true⟩) hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec :=
    Env.Sat.has (e := ⟨"bwen_validate_prob", [i64], [.bool],
      bwenValidateProbSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hCoordBoth : Γ.Has "bwen_coord_conj_hi_p"
      (specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
      specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hCoord := has_of_specOr_left hCoordBoth
  have hCoordC := has_of_specOr_right hCoordBoth
  have hPrimalBoth : Γ.Has "bwen_primal_upper"
      (specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool],
      specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec, true⟩)
      hCoreC (by simp [dualGapCheckerCoreSpecs]) (by xfree)
  have hPrimal := has_of_specOr_left hPrimalBoth
  have hPrimalC := has_of_specOr_right hPrimalBoth
  have hWorkBytes : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64],
      bwenL0CardWorkBytesSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hValCardBoth : Γ.Has "bwen_l0_card_validate_prob"
      (specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
      specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hValCard := has_of_specOr_left hValCardBoth
  have hValCardC := has_of_specOr_right hValCardBoth
  have hPrimCardBoth : Γ.Has "bwen_l0_card_primal_upper"
      (specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
      specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hPrimCard := has_of_specOr_left hPrimCardBoth
  have hPrimCardC := has_of_specOr_right hPrimCardBoth
  have hPoolInsBoth : Γ.Has "bwen_l0_card_pool_insert"
      (specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
      specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hPoolIns := has_of_specOr_left hPoolInsBoth
  have hPoolInsC := has_of_specOr_right hPoolInsBoth
  have hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool],
      bwenL0CardTryCloseLeafSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hConjBoth : Γ.Has "bwen_l0_card_compute_conj"
      (specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
      specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hConj := has_of_specOr_left hConjBoth
  have hConjC := has_of_specOr_right hConjBoth
  have hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64],
      bwenL0CardSelectMuSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hDualBoth : Γ.Has "bwen_l0_card_node_dual_lower"
      (specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerLeafCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
      specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerLeafCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hDual := has_of_specOr_left hDualBoth
  have hDualLeafC := has_of_specOr_right hDualBoth
  have hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
      bwenL0CardScreenNodeSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hPropBoth : Γ.Has "bwen_l0_card_node_propose"
      (specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
      specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hProp := has_of_specOr_left hPropBoth
  have hPropC := has_of_specOr_right hPropBoth
  have hDfsBoth : Γ.Has "bwen_l0_card_dfs_core"
      (specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreCompSpec) :=
    Env.Sat.has (e := ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
      specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hDfs := has_of_specOr_left hDfsBoth
  have hDfsC := has_of_specOr_right hDfsBoth
  have hParseArena : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
      bwenL0CardParseProbArenaSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  have hSolveArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec :=
    has_of_specOr_left (Env.Sat.has (e := ⟨"bwen_l0_card_solve_arena",
      [i64, i64, i64, i64, i64, i64], [i64],
      specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaCompSpec, true⟩)
      hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree))
  have hPathArena : Γ.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec :=
    Env.Sat.has (e := ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardPathBytesSpec, true⟩) hSat (by simp [l0CardCompleteSolverSpecs]) (by xfree)
  exact ⟨SpecEntry.Impl.of (bwen_l0_card_work_bytes_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_validate_prob_wp Γ hValidate)
      (bwen_l0_card_validate_prob_comp_wp Γ hValidate)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_primal_upper_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi)
      (bwen_l0_card_primal_upper_comp_wp Γ hAddHiC hSubLoC hSubHiC hMulLoC hMulHiC)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_pool_insert_wp Γ)
      (bwen_l0_card_pool_insert_m1_comp_wp Γ)),
    SpecEntry.Impl.of (bwen_l0_card_try_close_leaf_wp Γ hSubHi),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_compute_conj_wp Γ hDot hCoord)
      (bwen_l0_card_compute_conj_comp_wp Γ hDotC hCoordC)),
    SpecEntry.Impl.of (bwen_l0_card_select_mu_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_node_dual_lower_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi hDot hNorm)
      (bwen_l0_card_node_dual_lower_leaf_comp_wp Γ hAddLoC hAddHiC hSubLoC hMulHiC hDotC hNormC)),
    SpecEntry.Impl.of (bwen_l0_card_screen_node_wp Γ hAddLo hAddHi),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_node_propose_wp Γ)
      (bwen_l0_card_node_propose_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_l0_card_dfs_core_wp Γ hSubHi hPrimCard hPoolIns hTryClose hConj hSelMu hDual hScreen
        hProp)
      (bwen_l0_card_dfs_core_comp_wp Γ hSubHi hSubHiC hPrimCard hPrimCardC hPoolInsC hConj hConjC
        hSelMu hDual hDualLeafC hScreen hProp hPropC)),
    SpecEntry.Impl.of (SolveBytes.bwen_l0_card_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (impl_of_specOr
      (SolveBytes.bwen_l0_card_solve_arena_wp Γ hParseArena hWorkBytes hValCard hPrimCard hPoolIns
        hDfs)
      (bwen_l0_card_solve_arena_comp_wp Γ hParseArena hWorkBytes hValCard hValCardC hPrimCard
        hPoolIns hDfs hDfsC)),
    SpecEntry.Impl.of (SolveBytes.bwen_l0_card_solve_bytes_wp Γ hSolveArena),
    SpecEntry.Impl.of (bwen_l0_card_path_arena_wp Γ hParseArena hWorkBytes hValCard hDfs),
    SpecEntry.Impl.of (bwen_l0_card_path_bytes_wp Γ hPathArena),
    trivial⟩

/-- Complete 55-function `TableImpl` for `Src.L0CardSolver.bwenL0CardSolverMod` under
`bwenL0CardCompleteSpecs`. -/
public theorem bwenL0CardCompleteTableImpl (Γ : Env) (hSat : Γ.Sat bwenL0CardCompleteSpecs) :
    TableImpl Γ Src.L0CardSolver.bwenL0CardSolverMod.fns bwenL0CardCompleteSpecs := by
  have h1 := dualGapIv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := dualGapCheckerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have h3 := dualGapCheckerEntryCert Γ hSat.left.left hSat.left.right
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns dualGapCheckerSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs (TableImpl.append_sigs h1 dualGapIv64Specs_sigs h2)
      (by simp [List.map_append, dualGapIv64Specs_sigs, dualGapCheckerCoreSpecs_sigs]) h3
  have h4 := l0CardCompleteSolverCert Γ hSat.left hSat.right
  rw [bwenL0CardSolverFns_eq]
  exact TableImpl.append_sigs hChk dualGapCheckerSpecs_sigs h4

/-- **Closed 55-Function Completeness `ModuleOk` (`bwenL0CardCompleteModule_ok`, `<= std3`):** -/
public theorem bwenL0CardCompleteModule_ok :
    ModuleOk bwenL0CardCompleteEnv Src.L0CardSolver.bwenL0CardSolverMod :=
  ModuleOk.ofCanonicalTrie bwenL0CardSolverMod_checkAcyclicTrie bwenL0CardSolverMod_allWf
    bwenL0CardCompleteSpecs_names bwenL0CardCompleteTableImpl

/-- Direct WP corollary for `bwen_l0_card_solve_arena` under `bwenL0CardCompleteEnv` (`<= std3`). -/
public theorem bwenL0CardCompleteEnv_wp_solve_arena :
    ∀ xs m Q X, bwenL0CardSolveArenaCompSpec xs m Q X →
      Func.wp bwenL0CardCompleteEnv Src.L0CardSolver.bwen_l0_card_solve_arena_body xs m Q X := by
  have hmem : Src.L0CardSolver.bwen_l0_card_solve_arena ∈
      Src.L0CardSolver.bwenL0CardSolverMod.fns := by
    rw [bwenL0CardSolverFns_eq]; simp [l0CardSolverFns]
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardCompleteModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_solve_arena post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardCompleteEnv_has_solve_arena xs m Q X hs)

#assert_std3 l0CardCompleteSolverCert
#assert_std3 bwenL0CardCompleteTableImpl
#assert_std3 bwenL0CardCompleteModule_ok
#assert_std3 bwenL0CardCompleteEnv_wp_solve_arena

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.Completeness
