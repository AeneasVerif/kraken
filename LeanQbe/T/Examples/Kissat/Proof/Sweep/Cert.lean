/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpCands
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpCone
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpDriver
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpDriver0
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpDriver1
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpEls0
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpEls1
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpPart0
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition
import LeanQbe.T.Examples.Kissat.Proof.Sweep.Shim
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpSim

/-! # Canonical Segment Certificate for `Kissat.Src.Sweep` (`Kissat.Proof.Sweep.Cert`)
    `20` C0 fns against `Kissat.Src.Sweep.fns` on flat `CanonicalEnv`. -/
set_option autoImplicit false
public section

namespace LeanQbe.T.Examples.Kissat.Proof.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Sweep` (`20` fns). -/
theorem cert : SegCert Spec.deps Src.Sweep.fns Spec.specs := by
  intro Γ hdeps hrows
  have hKitten : Γ.Sat Kitten.Spec.specs := hdeps.left.left.left.left
  have hClause : Γ.Sat Clause.Spec.specs := hdeps.left.left.left.right
  have hCong : Γ.Sat Congruence.Spec.specs := hdeps.left.left.right
  have hWatch : Γ.Sat Watch.Spec.specs := hdeps.left.right
  have hDense : Γ.Sat Dense.Spec.specs := hdeps.right
  -- Upstream capabilities
  have hMaxV := Kitten.Spec.has_kitten_max_vars hKitten
  have hInit := Kitten.Spec.has_kitten_init hKitten
  have hAddClHw := Kitten.Spec.has_kitten_add_clause_hw hKitten
  have hK6Solve := Kitten.Spec.has_kitten_solve hKitten
  have hK6Flip := Kitten.Spec.has_kitten_flip_literal hKitten
  have hAddLive := Kitten.Spec.has_kitten_add_live_clause hKitten
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hClause
  have hAddBin := Clause.Spec.has_kissat_new_binary_clause hClause
  have hFind := Congruence.Spec.has_kissat_congruence_find hCong
  have hWatchPush := Watch.Spec.has_kissat_push_watch hWatch
  have hOccCnt := Dense.Spec.has_kissat_count_occurrences hDense
  have hDenseProp := Dense.Spec.has_kissat_dense_propagate hDense
  -- Intra-segment capabilities
  have hCone := has_kissat_sweep_add_cone hrows
  have hRefineSig := has_kissat_sweep_refine_signatures hrows
  have hRand := has_kissat_sweep_randomize_phases hrows
  have hSwpSolve := has_kissat_sweep_solve hrows
  have hFlipR := has_kissat_sweep_flip_round hrows
  have hSim := has_kissat_sweep_simulate hrows
  have hRearm := has_kissat_sweep_rearm hrows
  have hBuildPht := has_kissat_sweep_build_partition_table hrows
  have hExtractPht := has_kissat_sweep_extract_partition_table hrows
  have hRefinePart := has_kissat_sweep_refine_partition hrows
  have hUnits := has_kissat_sweep_backbone_units hrows
  have hClasses := has_kissat_sweep_equivalence_classes hrows
  have hElsAr := has_kissat_sweep_substitute_arena hrows
  have hElsLit := has_kissat_sweep_substitute_literal hrows
  have hDenseEls := has_kissat_sweep_dense_substitute hrows
  have hSweepVar := has_kissat_sweep_variable hrows
  have hCandSift := has_kissat_sweep_candidate_sift hrows
  have hCollectCands := has_kissat_sweep_collect_candidates hrows
  have hSweepVars := has_kissat_sweep_variables hrows
  exact
    ⟨ SpecEntry.Impl.of (kissat_sweep_add_cone_wp Γ hMaxV hInit hAddClHw)
    , SpecEntry.Impl.of (kissat_sweep_refine_signatures_wp Γ hMaxV)
    , SpecEntry.Impl.of (kissat_sweep_randomize_phases_wp Γ hMaxV)
    , SpecEntry.Impl.of (kissat_sweep_solve_wp Γ hRand hK6Solve)
    , SpecEntry.Impl.of (kissat_sweep_flip_round_wp Γ hMaxV hK6Flip)
    , SpecEntry.Impl.of (kissat_sweep_simulate_wp Γ hMaxV hSwpSolve hRefineSig hFlipR)
    , SpecEntry.Impl.of (kissat_sweep_rearm_wp Γ)
    , SpecEntry.Impl.of (kissat_sweep_build_partition_table_wp Γ hMaxV)
    , SpecEntry.Impl.of (kissat_sweep_extract_partition_table_wp Γ hMaxV)
    , SpecEntry.Impl.of fun a m Q X h => Proofs.Sweep.kissat_sweep_refine_partition_wp Γ
        (hMaxV.of_le Shim.kittenMaxVars_le_m6) a m Q X (Shim.sweepRefinePart_legacy_le a m Q X h)
    , SpecEntry.Impl.of
        (kissat_sweep_backbone_units_wp Γ hMaxV hK6Flip hRefineSig hSwpSolve hAddUnit hAddLive
          hRearm)
    , SpecEntry.Impl.of
        (kissat_sweep_equivalence_classes_wp Γ hMaxV hBuildPht hExtractPht hK6Flip hRefineSig
          hRefinePart hSwpSolve hAddLive hRearm)
    , SpecEntry.Impl.of (kissat_sweep_substitute_arena_wp Γ hFind hWatchPush hAddUnit hAddBin)
    , SpecEntry.Impl.of (kissat_sweep_substitute_literal_wp Γ hAddUnit hAddBin hElsAr)
    , SpecEntry.Impl.of (kissat_sweep_dense_substitute_wp Γ hFind hAddUnit hElsLit hAddBin
        hDenseProp)
    , SpecEntry.Impl.of (kissat_sweep_variable_wp Γ hMaxV hFind hCone hSim hUnits hClasses
        hDenseEls)
    , SpecEntry.Impl.of (kissat_sweep_candidate_sift_wp Γ)
    , SpecEntry.Impl.of (kissat_sweep_collect_candidates_wp Γ hOccCnt hCandSift)
    , SpecEntry.Impl.of
        (kissat_sweep_variables_wp Γ hMaxV hDenseProp hOccCnt hCollectCands hSweepVar hFind)
    , SpecEntry.Impl.of (kissat_sweep_wp Γ hMaxV hSweepVars)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Sweep

end
