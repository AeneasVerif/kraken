/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Transitive.Spec
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proof.Transitive.Shim

/-!
# Transitive Reduction Certificate (`Proof.Transitive.Cert`)

Assembles the closed-segment `SegCert Spec.deps Src.Transitive.fns Spec.specs` from the FrameCalc
WP proofs in `Proofs.Transitive.*` bridged via `Proof.Transitive.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Transitive

open LeanQbe.T

theorem cert : SegCert Spec.deps Src.Transitive.fns Spec.specs := by
  intro Γ hdeps hrows
  have hBtS : Γ.Sat Backtrack.Spec.specs := fun e he => hdeps e (by simp [Spec.deps, he])
  have hClS : Γ.Sat Clause.Spec.specs := fun e he => hdeps e (by simp [Spec.deps, he])
  have hPrS : Γ.Sat PropSearch.Spec.specs := fun e he => hdeps e (by simp [Spec.deps, he])
  have hWaS : Γ.Sat Watch.Spec.specs := fun e he => hdeps e (by simp [Spec.deps, he])
  have hDel := Watch.Spec.has_kissat_remove_binary_watch hWaS
  have hAu := Clause.Spec.has_kissat_assign_unit hClS
  have hBt := Backtrack.Spec.has_kissat_backtrack hBtS
  have hPri := Watch.Spec.has_kissat_prioritize_binaries hWaS
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPrS
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hWaS
  have hLit := Spec.has_kissat_transitive_reduce_literal hrows
  have hSort := Spec.has_kissat_transitive_sort_candidates hrows
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_transitive_reduce_literal_full_wp Γ hDel hAu⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_sort_candidates_full_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      kissat_transitive_reduction_full_wp Γ hBt hPri hSort hLit hProp hDefrag⟩, trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Transitive
