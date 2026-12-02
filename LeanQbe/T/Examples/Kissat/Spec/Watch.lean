/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_sift
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_radix_sort
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_prioritize_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large

/-!
# Watch Vector & Occurrence Stack Specification Hub (`Spec.Watch`)

Canonical `17`-function specification table `Spec.Watch.specs` matching `Src.Watch.fns` 1:1.

Zero inline `: Spec` contracts, zero theorems, zero `Proof.*` imports, zero `Src.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T

/-- Canonical `17`-function specification table for `Src.Watch.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_vector_sift", [i64, i64, i64, i64], [], vectorSiftSpec, true⟩
  , ⟨"kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [], vectorRadixSortSpec, true⟩
  , ⟨"kissat_defrag_vectors_impl", [i64], [], defragVectorsImplSpec, true⟩
  , ⟨"kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool], pushWatchSlowSpec, true⟩
  , ⟨"kissat_push_watch_impl", [i64, i32, i32, i32, i32], [.bool], pushWatchImplSpec, true⟩
  , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩
  , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
  , ⟨"kissat_has_binary", [i64, i32, i32], [.bool], hasBinarySpec, true⟩
  , ⟨"kissat_remove_binary_watch", [i64, i32, i32], [], removeBinaryWatchSpec, true⟩
  , ⟨"kissat_delete_binary", [i64, i32, i32], [], deleteBinarySpec, true⟩
  , ⟨"kissat_prioritize_binaries", [i64], [.bool], prioritizeBinariesSpec, true⟩
  , ⟨"kissat_sort_binary_watches", [i64], [], sortBinaryWatchesSpec, true⟩
  , ⟨"kissat_has_ternary", [i64, i32, i32, i32], [.bool], hasTernarySpec, true⟩
  , ⟨"kissat_factor_unwatch_large", [i64, i32, i32], [], factorUnwatchLargeSpec, true⟩
  , ⟨"kissat_factor_flush_large", [i64], [], factorFlushLargeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Watch
