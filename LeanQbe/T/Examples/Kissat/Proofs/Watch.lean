/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_sift
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_radix_sort
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_slow
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_pop_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_remove_binary_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_delete_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_prioritize_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_sort_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_ternary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_flush_large

/-!
# Canonical Upward-Only Certificate Hub for `Watch` (`Proofs.Watch`)

Assembles `SegCert [] Src.Watch.fns Spec.Watch.specs` from the `17` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Watch.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `0` external Kissat dependencies).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

public theorem specs_length : Spec.Watch.specs.length = 17 := rfl

public theorem specs_sigs :
    Spec.Watch.specs.map SpecEntry.sig = Src.Watch.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Watch.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Watch.specs.all SpecEntry.noExit = true := rfl

/-- Closed upward-only `SegCert` covering all `17` functions in `Src.Watch.fns` (`0` deps). -/
public theorem cert : SegCert [] Src.Watch.fns Spec.Watch.specs := by
  intro Γ _ hOwn
  have hSift : Γ.Has "kissat_vector_sift" vectorSiftSpec :=
    SpecTable.has_at hOwn 0 rfl vectorSiftSpec_xfree
  have hRadix : Γ.Has "kissat_vector_radix_sort" vectorRadixSortSpec :=
    SpecTable.has_at hOwn 1 rfl vectorRadixSortSpec_xfree
  have hDefragImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec :=
    SpecTable.has_at hOwn 2 rfl defragVectorsImplSpec_xfree
  have hSlow : Γ.Has "kissat_push_watch_slow" pushWatchSlowSpec :=
    SpecTable.has_at hOwn 3 rfl pushWatchSlowSpec_xfree
  have hImpl : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec :=
    SpecTable.has_at hOwn 4 rfl pushWatchImplSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    SpecTable.has_at hOwn 5 rfl defragVectorsSpec_xfree
  have hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec :=
    SpecTable.has_at hOwn 10 rfl removeBinaryWatchSpec_xfree
  simp only [Src.Watch.fns, Spec.Watch.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vector_sift_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vector_radix_sort_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_defrag_vectors_impl_wp Γ hSift hRadix⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_slow_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_impl_wp Γ hSlow⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_defrag_vectors_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_wp Γ hImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_pop_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_unwatch_large_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_remove_binary_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_delete_binary_wp Γ hRem⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_prioritize_binaries_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sort_binary_watches_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_ternary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_factor_unwatch_large_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_factor_flush_large_wp Γ hDefrag⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Watch.fns, Spec.Watch.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
