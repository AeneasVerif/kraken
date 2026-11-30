/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_mark
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_sort_deduced_clause
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_lower_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_block
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_and_minimize_impl

/-!
# Segment Certificate for `Kissat.Src.Minimize`

Assembles the closed-segment `SegCert [] Src.Minimize.fns Spec.specs` from the six FrameCalc
WP proofs in `Proofs.Minimize.*` (`kissat_minimize_mark_wp`, `kissat_sort_deduced_clause_wp`,
`kissat_minimize_literal_wp`, `kissat_shrink_lower_literal_wp`, `kissat_shrink_block_wp`,
`kissat_shrink_and_minimize_impl_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Minimize

public section

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Minimize.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := Spec.specs_nodup

theorem specs_noExit : ∀ e ∈ Spec.specs, e.noExit = true := by
  intro e he
  simp only [Spec.specs, Examples.Kissat.Spec.Minimize.specs, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cert : SegCert [] Src.Minimize.fns Spec.specs := by
  intro Γ _ hSat
  have hMm := Examples.Kissat.Spec.Minimize.has_kissat_minimize_mark hSat
  have hST := Examples.Kissat.Spec.Minimize.has_kissat_sort_deduced_clause hSat
  have hDfs := Examples.Kissat.Spec.Minimize.has_kissat_minimize_literal hSat
  have hSL := Examples.Kissat.Spec.Minimize.has_kissat_shrink_lower_literal hSat
  have hSB := Examples.Kissat.Spec.Minimize.has_kissat_shrink_block hSat
  simp only [Src.Minimize.fns, Spec.specs, Examples.Kissat.Spec.Minimize.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (Proofs.Minimize.kissat_minimize_mark_wp Γ)
  · exact SpecEntry.Impl.of (Proofs.Minimize.kissat_sort_deduced_clause_wp Γ)
  · exact SpecEntry.Impl.of (Proofs.Minimize.kissat_minimize_literal_wp Γ hMm)
  · exact SpecEntry.Impl.of (Proofs.Minimize.kissat_shrink_lower_literal_wp Γ hMm hDfs)
  · exact SpecEntry.Impl.of (Proofs.Minimize.kissat_shrink_block_wp Γ hMm hSL)
  · exact SpecEntry.Impl.of
      (Proofs.Minimize.kissat_shrink_and_minimize_impl_wp Γ hST hMm hSB hDfs)

end

end LeanQbe.T.Examples.Kissat.Proof.Minimize
