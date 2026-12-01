/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap

/-!
# Canonical Upward-Only Certificate Hub for `Compact-A` (`Proofs.CompactA`)

Assembles `SegCert ([] : List SpecEntry) fnsA specsA` over the `5` migrated Tier-0 Compact
functions (`kissat_compact_variables`, `kissat_compact_queue_sift`, `kissat_compact_queue`,
`kissat_compact_heap_sift`, `kissat_compact_heap`) with `0` `Proof.*` imports and `0` `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.CompactA

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Compact

/-- The `5` C0 functions in the `Compact-A` Tier-0 slice. -/
@[expose] public def fnsA : List Fn :=
  [ kissat_compact_variables
  , kissat_compact_queue_sift
  , kissat_compact_queue
  , kissat_compact_heap_sift
  , kissat_compact_heap ]

/-- Canonical `5`-row specification table for `Compact-A`, aligned 1-to-1 with `fnsA`. -/
@[expose] public def specsA : List SpecEntry :=
  [ ⟨"kissat_compact_variables", [i64, i64, i64], [], compactVarsSpec, true⟩
  , ⟨"kissat_compact_queue_sift", [i64, i64, i64, i64], [], compactSiftQSpec, true⟩
  , ⟨"kissat_compact_queue", [i64, i64], [], compactQueueSpec, true⟩
  , ⟨"kissat_compact_heap_sift", [i64, i64, i64, i64, i64], [], compactSiftHSpec, true⟩
  , ⟨"kissat_compact_heap", [i64, i64], [], compactHeapSpec, true⟩ ]

/-- Every function in `fnsA` belongs to `Src.Compact.fns`. -/
public theorem fnsA_subset : ∀ f ∈ fnsA, f ∈ Src.Compact.fns := by
  intro f hf
  simp only [fnsA, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [Src.Compact.fns, compact_fns]

/-- Signatures of `specsA` match `fnsA` 1-to-1. -/
public theorem specsA_sigs :
    specsA.map SpecEntry.sig = fnsA.map Fn.sig := rfl

/-- Function names in `specsA` are duplicate-free. -/
public theorem specsA_nodup : (specsA.map SpecEntry.name).Nodup := by decide

/-- Every entry in `specsA` is non-exiting (`noExit = true`). -/
public theorem specsA_noExit : specsA.all SpecEntry.noExit = true := rfl

/-- Every contract in `specsA` is `XFree`. -/
public theorem specsA_xfree : ∀ e ∈ specsA, e.spec.XFree := by
  intro e he
  simp only [specsA, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact compactVarsSpec_xfree
  · exact compactSiftQSpec_xfree
  · exact compactQueueSpec_xfree
  · exact compactSiftHSpec_xfree
  · exact compactHeapSpec_xfree

/-- Every row of `specsA` matches an entry in `Spec.Compact.specs`. -/
public theorem specsA_subset : ∀ e ∈ specsA, e ∈ Spec.Compact.specs := by
  intro e he
  simp only [specsA, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Spec.Compact.specs]

/-- Canonical segment certificate for `Compact-A` (`5` functions, `deps = []`). -/
public theorem certA : SegCert deps fnsA specsA := by
  intro Γ _ hOwn
  have hSiftQ : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec :=
    hOwn.has (e := ⟨"kissat_compact_queue_sift", [i64, i64, i64, i64], [],
      compactSiftQSpec, true⟩)
      (by simp [specsA]) compactSiftQSpec_xfree
  have hSiftH : Γ.Has "kissat_compact_heap_sift" compactSiftHSpec :=
    hOwn.has (e := ⟨"kissat_compact_heap_sift", [i64, i64, i64, i64, i64], [],
      compactSiftHSpec, true⟩)
      (by simp [specsA]) compactSiftHSpec_xfree
  simp only [fnsA, specsA]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_compact_variables_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_wp Γ hSiftQ)
  · exact SpecEntry.Impl.of (kissat_compact_heap_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_heap_wp Γ hSiftH)

end LeanQbe.T.Examples.Kissat.Proofs.CompactA
