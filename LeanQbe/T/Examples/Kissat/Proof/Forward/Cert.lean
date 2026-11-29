/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp0
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp1b
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp1c
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp2a
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp2b
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp3
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp4

/-!
# Canonical Segment Certificate for `Kissat.Src.Forward` (`Proof.Forward.Cert`)

Assembles `Proof.Forward.cert : SegCert Spec.deps Src.Forward.fns Spec.specs` from the canonical
per-function WP proofs (`Wp0`..`Wp4`) and upstream `Proof.*` capability tables (`0` legacy imports,
`0` `@[expose]` on theorems/lemmas/sections).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Forward.fns` (`9` fns). -/
theorem cert : SegCert Spec.deps Src.Forward.fns Spec.specs := by
  intro Γ hdeps hrows
  have hArena := hdeps.left.left.left.left
  have hWatch := hdeps.left.left.left.right
  have hClause := hdeps.left.left.right
  have hCollect := hdeps.left.right
  have hDense := hdeps.right
  have hArenaNext := Arena.Spec.has_kissat_arena_next hArena
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hWatch
  have hWatchPush := Watch.Spec.has_kissat_push_watch hWatch
  have hUnwatch := Watch.Spec.has_kissat_unwatch_large hWatch
  have hAddBin := Clause.Spec.has_kissat_new_binary_clause hClause
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hClause
  have hSweepBins := Collect.Spec.has_kissat_flush_binary_watches hCollect
  have hOcc := Dense.Spec.has_kissat_count_occurrences hDense
  have hFlushUnits := Dense.Spec.has_kissat_dense_flush_units hDense
  have hDedup := Spec.has_kissat_remove_duplicated_binaries hrows
  have hFlushLarge := Spec.has_kissat_forward_flush_large hrows
  have hReconnect := Spec.has_kissat_forward_reconnect_irredundant hrows
  have hScanLit := Spec.has_kissat_forward_scan_literal hrows
  have hCheckCl := Spec.has_kissat_forward_check_clause hrows
  have hConnectSub := Spec.has_kissat_forward_connect_subsumer hrows
  have hCollectSort := Spec.has_kissat_forward_collect_and_sort hrows
  unfold Src.Forward.fns Spec.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_remove_duplicated_binaries_wp Γ hAddUnit)
  · exact SpecEntry.Impl.of (kissat_forward_flush_large_wp Γ hDefrag)
  · exact SpecEntry.Impl.of (kissat_forward_dense_roundtrip_wp Γ hFlushLarge hSweepBins hWatchPush)
  · exact SpecEntry.Impl.of (kissat_forward_reconnect_irredundant_wp Γ hFlushLarge hArenaNext
      hWatchPush)
  · exact SpecEntry.Impl.of (kissat_forward_scan_literal_wp Γ hOcc)
  · exact SpecEntry.Impl.of
      (kissat_forward_check_clause_wp Γ hScanLit hUnwatch hAddUnit hAddBin hFlushUnits)
  · exact SpecEntry.Impl.of (kissat_forward_connect_subsumer_wp Γ hOcc hWatchPush)
  · exact SpecEntry.Impl.of (kissat_forward_collect_and_sort_wp Γ hArenaNext)
  · exact SpecEntry.Impl.of
      (kissat_forward_subsume_during_elimination_wp Γ hDedup hFlushUnits hCollectSort hFlushLarge
        hCheckCl hConnectSub
        hArenaNext hReconnect)

end LeanQbe.T.Examples.Kissat.Proof.Forward
