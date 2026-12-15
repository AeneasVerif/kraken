/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_steps_cap
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_clause_lines
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_up
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_down
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_count_literal_degree
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_connect_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_match_large
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_scan_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_pick_candidate
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_filter_row
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_commit
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_try_literal
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_update_literal
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor

/-!
# Canonical Upward-Only Certificate Hub for `Factor` (`Proofs.Factor`)

Assembles `SegCert deps Src.Factor.fns Spec.Factor.specs` from the `14` per-function FrameCalc V2
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Factor.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

public theorem specs_length :
    Spec.Factor.specs.length = Src.Factor.fns.length := rfl

public theorem specs_sigs :
    Spec.Factor.specs.map SpecEntry.sig = Src.Factor.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Factor.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Factor.specs.all SpecEntry.noExit = true := rfl

/-- Upstream specification table covering all `9` external callees of `Src.Factor`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Watch.specs ++ Spec.Limits.specs ++
    Spec.Internal.specs ++ Spec.Heap.specs ++ Spec.Backtrack.specs

/-- Canonical upward-only `14`-function segment certificate for `Kissat.Src.Factor`. -/
public theorem cert : SegCert deps Src.Factor.fns Spec.Factor.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hWa : Γ.Sat Spec.Watch.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hInt : Γ.Sat Spec.Internal.specs := by sat_proj hDeps
  have hHp : Γ.Sat Spec.Heap.specs := by sat_proj hDeps
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec :=
    SpecTable.has_at hAr 1 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Watch.defragVectorsSpec :=
    SpecTable.has_at hWa 5 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" Watch.pushWatchSpec :=
    SpecTable.has_at hWa 6 rfl (by xfree)
  have hUnwatch : Γ.Has "kissat_factor_unwatch_large" Watch.factorUnwatchLargeSpec :=
    SpecTable.has_at hWa 15 rfl (by xfree)
  have hFlush : Γ.Has "kissat_factor_flush_large" Watch.factorFlushLargeSpec :=
    SpecTable.has_at hWa 16 rfl (by xfree)
  have hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec :=
    SpecTable.has_at hLim 6 rfl (by xfree)
  have hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec :=
    SpecTable.has_at hLim 11 rfl (by xfree)
  have hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec :=
    SpecTable.has_at hLim 12 rfl (by xfree)
  have hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLim 14 rfl (by xfree)
  have hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec :=
    SpecTable.has_at hInt 12 rfl (by xfree)
  have hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec :=
    SpecTable.has_at hHp 1 rfl (fun _ _ _ _ _ h => h)
  have hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec :=
    SpecTable.has_at hOwn 0 rfl factorStepsCapSpec_xfree
  have hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec :=
    SpecTable.has_at hOwn 1 rfl factorClauseLinesSpec_xfree
  have hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec :=
    SpecTable.has_at hOwn 2 rfl factorHeapUpSpec_xfree
  have hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec :=
    SpecTable.has_at hOwn 3 rfl factorHeapDownSpec_xfree
  have hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec :=
    SpecTable.has_at hOwn 4 rfl factorCountLitDegSpec_xfree
  have hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec :=
    SpecTable.has_at hOwn 5 rfl factorConnectClausesSpec_xfree
  have hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec :=
    SpecTable.has_at hOwn 6 rfl factorMatchLargeSpec_xfree
  have hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec :=
    SpecTable.has_at hOwn 7 rfl factorScanCandidatesSpec_xfree
  have hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec :=
    SpecTable.has_at hOwn 8 rfl factorPickCandidateSpec_xfree
  have hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec :=
    SpecTable.has_at hOwn 9 rfl factorFilterRowSpec_xfree
  have hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec :=
    SpecTable.has_at hOwn 10 rfl factorCommitSpec_xfree
  have hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec :=
    SpecTable.has_at hOwn 11 rfl factorTryLiteralSpec_xfree
  have hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec :=
    SpecTable.has_at hOwn 12 rfl factorUpdateLiteralSpec_xfree
  unfold Src.Factor.fns Spec.Factor.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_factor_steps_cap_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_clause_lines_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_heap_up_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_heap_down_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_count_literal_degree_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_connect_clauses_wp Γ hFlush hNext hPush hDeg)
  · exact SpecEntry.Impl.of (kissat_factor_match_large_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_scan_candidates_wp hClines hNext)
  · exact SpecEntry.Impl.of (kissat_factor_pick_candidate_wp Γ)
  · exact SpecEntry.Impl.of (kissat_factor_filter_row_wp hClines hMatch)
  · exact SpecEntry.Impl.of
      (kissat_factor_commit_wp Γ hCap hFill hDefrag hInitFresh hMarkAdded hPush hAlloc hUnwatch)
  · exact SpecEntry.Impl.of (kissat_factor_try_literal_wp Γ hCap hScan hPick hFilter hCommit)
  · exact SpecEntry.Impl.of (kissat_factor_update_literal_wp Γ hDeg hUp hDown)
  · exact SpecEntry.Impl.of
      (kissat_factor_wp Γ hCap hConn hFlush hBubbleDown hUp hDown hTry hUpd hExtGet hExtSet)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Factor.fns, Spec.Factor.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
