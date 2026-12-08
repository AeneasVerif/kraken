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

public theorem specs_xfree :
    ∀ e ∈ Spec.Factor.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Factor.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact factorStepsCapSpec_xfree
  · exact factorClauseLinesSpec_xfree
  · exact factorHeapUpSpec_xfree
  · exact factorHeapDownSpec_xfree
  · exact factorCountLitDegSpec_xfree
  · exact factorConnectClausesSpec_xfree
  · exact factorMatchLargeSpec_xfree
  · exact factorScanCandidatesSpec_xfree
  · exact factorPickCandidateSpec_xfree
  · exact factorFilterRowSpec_xfree
  · exact factorCommitSpec_xfree
  · exact factorTryLiteralSpec_xfree
  · exact factorUpdateLiteralSpec_xfree
  · exact factorSpec_xfree

/-- Upstream specification table covering all `9` external callees of `Src.Factor`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Watch.specs ++ Spec.Limits.specs ++
    Spec.Internal.specs ++ Spec.Heap.specs ++ Spec.Backtrack.specs

/-- Canonical upward-only `14`-function segment certificate for `Kissat.Src.Factor`. -/
public theorem cert : SegCert deps Src.Factor.fns Spec.Factor.specs := by
  intro Γ hDeps hOwn
  have hNext : Γ.Has "kissat_arena_next" Arena.arenaNextSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_arena_next", [i64, i32], [i32], Arena.arenaNextSpec, true⟩)
      (by simp [deps, Spec.Arena.specs]) (by xfree)
  have hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_allocate_clause", [i64, i32, i32, .bool], [i64],
        Arena.allocClauseSpec, true⟩)
      (by simp [deps, Spec.Arena.specs]) (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Watch.defragVectorsSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_defrag_vectors", [i64], [], Watch.defragVectorsSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hPush : Γ.Has "kissat_push_watch" Watch.pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        Watch.pushWatchSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hUnwatch : Γ.Has "kissat_factor_unwatch_large" Watch.factorUnwatchLargeSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_factor_unwatch_large", [i64, i32, i32], [],
        Watch.factorUnwatchLargeSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hFlush : Γ.Has "kissat_factor_flush_large" Watch.factorFlushLargeSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_factor_flush_large", [i64], [],
        Watch.factorFlushLargeSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_fill_u64", [i64, i64, i64], [], Limits.fillU64Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_ext_get64", [i64, i64], [i64], Limits.extGet64Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_ext_set64", [i64, i64, i64], [], Limits.extSet64Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_mark_added_literal", [i64, i32], [],
        Limits.markAddedLiteralSpec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_init_fresh_variable", [i64, i32], [],
        Internal.kissatInitFreshVariableSpec, true⟩)
      (by simp [deps, Spec.Internal.specs]) (by xfree)
  have hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_bubble_down", [i64, i32], [], Heap.bubbleDownSpec, true⟩)
      (by simp [deps, Spec.Heap.specs]) (by xfree)
  have hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 0) (by decide))
      factorStepsCapSpec_xfree
  have hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 1) (by decide))
      factorClauseLinesSpec_xfree
  have hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 2) (by decide))
      factorHeapUpSpec_xfree
  have hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 3) (by decide))
      factorHeapDownSpec_xfree
  have hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 4) (by decide))
      factorCountLitDegSpec_xfree
  have hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 5) (by decide))
      factorConnectClausesSpec_xfree
  have hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 6) (by decide))
      factorMatchLargeSpec_xfree
  have hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 7) (by decide))
      factorScanCandidatesSpec_xfree
  have hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 8) (by decide))
      factorPickCandidateSpec_xfree
  have hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 9) (by decide))
      factorFilterRowSpec_xfree
  have hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 10) (by decide))
      factorCommitSpec_xfree
  have hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 11) (by decide))
      factorTryLiteralSpec_xfree
  have hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec :=
    Env.Sat.has hOwn (List.getElem_mem (l := Spec.Factor.specs) (n := 12) (by decide))
      factorUpdateLiteralSpec_xfree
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

end LeanQbe.T.Examples.Kissat.Proofs.Factor
