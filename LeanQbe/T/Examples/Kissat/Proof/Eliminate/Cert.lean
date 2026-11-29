/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Spec

import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp0
import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp0b
import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp1
import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp2
import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp3
import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Wp4
import LeanQbe.T.Logic.C0Step

/-!
# Kissat Eliminate L5 Segment Certificate (`Proof/Eliminate/Cert`)

Assembles all `16` flat `CanonicalEnv` WP proofs for `Src.Eliminate.fns` into
`theorem cert : SegCert Spec.deps Src.Eliminate.fns Spec.specs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Eliminate

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Kissat

private theorem impl_of_noExit_wp {Γ : Env} {nm : Sym} {as rs : List Ty}
    {body : Func as rs} {S : Spec as rs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wp Γ body xs m Q X) :
    SpecEntry.Impl Γ ⟨nm, as, rs, body⟩ ⟨nm, as, rs, S, true⟩ :=
  ⟨⟨rfl, rfl, rfl⟩, fun xs m Q _X hs =>
    wp_mono (fun _ _ h => h) (fun _ _ _ _ h => h.elim) _ m (hwp xs m Q _ hs)⟩

public section

/-- Canonical `L5` segment certificate for all `16` functions of `Src.Eliminate.fns`. -/
theorem cert : SegCert Spec.deps Src.Eliminate.fns Spec.specs := by
  intro Γ hD hΓ
  dsimp only [Src.Eliminate.fns, Spec.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact impl_of_noExit_wp (kissat_bve_collect_occurrences_wp Γ)
  · exact impl_of_noExit_wp (kissat_generate_resolvent_pair_wp Γ)
  · exact impl_of_noExit_wp (kissat_bve_weaken_clauses_wp Γ
      (Spec.deps_has_kissat_weaken_binary hD)
      (Spec.deps_has_kissat_weaken_clause hD)
      (Spec.deps_has_kissat_delete_binary hD))
  · exact impl_of_noExit_wp (kissat_bve_commit_resolvents_wp Γ
      (Spec.deps_has_kissat_assign_unit hD)
      (Spec.deps_has_kissat_new_binary_clause hD)
      (Spec.deps_has_kissat_allocate_clause hD)
      (Spec.deps_has_kissat_push_watch hD))
  · exact impl_of_noExit_wp (kissat_bve_extend_need_wp Γ)
  · exact impl_of_noExit_wp (kissat_bve_weaken_unit_wp Γ
      (Spec.deps_has_kissat_delete_binary hD))
  · exact impl_of_noExit_wp (kissat_eliminate_variable_wp Γ
      (Spec.has_kissat_bve_collect_occurrences hΓ)
      (Spec.has_kissat_bve_extend_need hΓ)
      (Spec.has_kissat_bve_weaken_unit hΓ)
      (Spec.deps_has_kissat_deactivate_variable hD)
      (Spec.deps_has_kissat_find_gates hD)
      (Spec.deps_has_kissat_find_gates_fallback hD)
      (Spec.has_kissat_generate_resolvent_pair hΓ)
      (Spec.deps_has_kissat_assign_at_level hD)
      (Spec.deps_has_kissat_defrag_vectors hD)
      (Spec.deps_has_kissat_remove_binary_watch hD)
      (Spec.has_kissat_bve_weaken_clauses hΓ)
      (Spec.has_kissat_bve_commit_resolvents hΓ)
      (Spec.deps_has_kissat_dense_flush_units hD))
  · exact impl_of_noExit_wp (kissat_eliminate_variable_score_wp Γ
      (Spec.deps_has_kissat_count_occurrences hD)
      (Spec.deps_has_f64u_mul hD)
      (Spec.deps_has_f64u_to_u64 hD))
  · exact impl_of_noExit_wp (kissat_elim_heap_up_wp Γ)
  · exact impl_of_noExit_wp (kissat_elim_heap_down_wp Γ)
  · exact impl_of_noExit_wp (kissat_elim_heap_push_wp Γ
      (Spec.has_kissat_eliminate_variable_score hΓ)
      (Spec.has_kissat_elim_heap_up hΓ)
      (Spec.has_kissat_elim_heap_down hΓ))
  · exact impl_of_noExit_wp (kissat_elim_heap_pop_wp Γ
      (Spec.has_kissat_elim_heap_down hΓ))
  · exact impl_of_noExit_wp (kissat_elim_collect_neighbors_wp Γ)
  · exact impl_of_noExit_wp (kissat_eliminate_variables_wp Γ
      (Spec.deps_has_kissat_forward_subsume_during_elimination hD)
      (Spec.deps_has_kissat_dense_flush_units hD)
      (Spec.has_kissat_elim_heap_push hΓ)
      (Spec.has_kissat_elim_heap_pop hΓ)
      (Spec.has_kissat_elim_collect_neighbors hΓ)
      (Spec.has_kissat_eliminate_variable hΓ))
  · exact impl_of_noExit_wp (kissat_has_elim_candidates_wp Γ)
  · exact impl_of_noExit_wp (kissat_eliminate_wp Γ
      (Spec.deps_has_kissat_elim_delta_ticks hD)
      (Spec.deps_has_kissat_nlogpown hD)
      (Spec.deps_has_f64u_mul hD)
      (Spec.deps_has_f64u_to_u64 hD)
      (Spec.deps_has_kissat_scale_delta hD)
      (Spec.has_kissat_has_elim_candidates hΓ)
      (Spec.deps_has_kissat_enter_dense_mode_extended hD)
      (Spec.deps_has_kissat_forward_subsume_during_elimination hD)
      (Spec.deps_has_kissat_resume_sparse_mode hD)
      (Spec.has_kissat_eliminate_variables hΓ)
      (Spec.deps_has_kissat_classify hD))

end

end LeanQbe.T.Examples.Kissat.Proof.Eliminate
