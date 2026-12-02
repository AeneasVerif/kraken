/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
public import LeanQbe.T.Logic.CanonicalEnv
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
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 1. Table Metadata & `Spec.XFree` Coverage -/

public theorem specs_length : Spec.Watch.specs.length = 17 := rfl

public theorem specs_sigs :
    Spec.Watch.specs.map SpecEntry.sig = Src.Watch.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Watch.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Watch.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Watch.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Watch.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact vectorSiftSpec_xfree
  · exact vectorRadixSortSpec_xfree
  · exact defragVectorsImplSpec_xfree
  · exact pushWatchSlowSpec_xfree
  · exact pushWatchImplSpec_xfree
  · exact defragVectorsSpec_xfree
  · exact pushWatchSpec_xfree
  · exact popWatchSpec_xfree
  · exact unwatchLargeSpec_xfree
  · exact hasBinarySpec_xfree
  · exact removeBinaryWatchSpec_xfree
  · exact deleteBinarySpec_xfree
  · exact prioritizeBinariesSpec_xfree
  · exact sortBinaryWatchesSpec_xfree
  · exact hasTernarySpec_xfree
  · exact factorUnwatchLargeSpec_xfree
  · exact factorFlushLargeSpec_xfree

/-! ## 2. Canonical Table `Γ.Has` Projections -/

public theorem has_vector_sift {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_vector_sift" vectorSiftSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_vector_sift", [i64, i64, i64, i64], [], vectorSiftSpec, true⟩)
    (by simp [Spec.Watch.specs]) vectorSiftSpec_xfree

public theorem has_vector_radix_sort {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_vector_radix_sort" vectorRadixSortSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [],
      vectorRadixSortSpec, true⟩)
    (by simp [Spec.Watch.specs]) vectorRadixSortSpec_xfree

public theorem has_defrag_vectors_impl {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_defrag_vectors_impl", [i64], [], defragVectorsImplSpec, true⟩)
    (by simp [Spec.Watch.specs]) defragVectorsImplSpec_xfree

public theorem has_push_watch_slow {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_push_watch_slow" pushWatchSlowSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool],
      pushWatchSlowSpec, true⟩)
    (by simp [Spec.Watch.specs]) pushWatchSlowSpec_xfree

public theorem has_push_watch_impl {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_push_watch_impl" pushWatchImplSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_push_watch_impl", [i64, i32, i32, i32, i32], [.bool],
      pushWatchImplSpec, true⟩)
    (by simp [Spec.Watch.specs]) pushWatchImplSpec_xfree

public theorem has_defrag_vectors {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩)
    (by simp [Spec.Watch.specs]) defragVectorsSpec_xfree

public theorem has_remove_binary_watch {Γ : Env} (h : Γ.Sat Spec.Watch.specs) :
    Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_remove_binary_watch", [i64, i32, i32], [],
      removeBinaryWatchSpec, true⟩)
    (by simp [Spec.Watch.specs]) removeBinaryWatchSpec_xfree

/-! ## 3. Canonical `17`-Function `SegCert` Assembly -/

/-- Closed upward-only `SegCert` covering all `17` functions in `Src.Watch.fns` (`0` deps). -/
public theorem cert : SegCert [] Src.Watch.fns Spec.Watch.specs := by
  intro Γ _ hOwn
  have hSift := has_vector_sift hOwn
  have hRadix := has_vector_radix_sort hOwn
  have hDefragImpl := has_defrag_vectors_impl hOwn
  have hSlow := has_push_watch_slow hOwn
  have hImpl := has_push_watch_impl hOwn
  have hDefrag := has_defrag_vectors hOwn
  have hRem := has_remove_binary_watch hOwn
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

end LeanQbe.T.Examples.Kissat.Proofs.Watch
