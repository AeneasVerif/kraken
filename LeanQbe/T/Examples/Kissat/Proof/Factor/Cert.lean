/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec

import LeanQbe.T.Examples.Kissat.Proof.Factor.Wp0
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpConnect
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpScan1
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpPickUpd
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpFilter1
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpCommit3
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpTop
import LeanQbe.T.Examples.Kissat.Proof.Factor.WpFactor
import LeanQbe.T.Logic.C0Step

/-!
# Kissat Factor L5 Segment Certificate (`Proof/Factor/Cert`)

Assembles all `15` zero-legacy `CanonicalEnv` WP proofs for `Src.Factor.fns` into
`theorem cert : SegCert Spec.deps Src.Factor.fns Spec.specs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Factor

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

/-- Canonical `L5` segment certificate for all `15` functions of `Src.Factor.fns`. -/
theorem cert : SegCert Spec.deps Src.Factor.fns Spec.specs := by
  intro Γ hDeps hΓ
  dsimp only [Src.Factor.fns, Src.Factor.factor_fns, Spec.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact impl_of_noExit_wp (kissat_factor_steps_cap_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_clause_lines_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_heap_up_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_heap_down_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_count_literal_degree_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_connect_clauses_wp Γ
      (Spec.deps_has_kissat_factor_flush_large hDeps)
      (Spec.deps_has_kissat_arena_next hDeps)
      (Spec.deps_has_kissat_push_watch hDeps)
      (Spec.has_kissat_factor_count_literal_degree hΓ))
  · exact impl_of_noExit_wp (kissat_factor_match_large_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_scan_candidates_wp Γ (Spec.has_kissat_factor_clause_lines
    hΓ))
  · exact impl_of_noExit_wp (kissat_factor_pick_candidate_wp Γ)
  · exact impl_of_noExit_wp (kissat_factor_filter_row_wp Γ
      (Spec.has_kissat_factor_clause_lines hΓ)
      (Spec.has_kissat_factor_match_large hΓ))
  · exact impl_of_noExit_wp (kissat_factor_commit_wp Γ
      (Spec.has_kissat_factor_steps_cap hΓ)
      (Spec.deps_has_kissat_defrag_vectors hDeps)
      (Spec.deps_has_kissat_fill_u64 hDeps)
      (Spec.deps_has_kissat_init_fresh_variable hDeps)
      (Spec.deps_has_kissat_assign_at_level hDeps)
      (Spec.deps_has_kissat_allocate_clause hDeps)
      (Spec.deps_has_kissat_push_watch hDeps)
      (Spec.deps_has_kissat_factor_unwatch_large hDeps))
  · exact impl_of_noExit_wp (kissat_factor_try_literal_wp Γ
      (Spec.has_kissat_factor_steps_cap hΓ)
      (Spec.has_kissat_factor_scan_candidates hΓ)
      (Spec.has_kissat_factor_pick_candidate hΓ)
      (Spec.has_kissat_factor_filter_row hΓ)
      (Spec.has_kissat_factor_commit hΓ))
  · exact impl_of_noExit_wp (kissat_factor_update_literal_wp Γ
      (Spec.has_kissat_factor_count_literal_degree hΓ)
      (Spec.has_kissat_factor_heap_up hΓ)
      (Spec.has_kissat_factor_heap_down hΓ))
  · exact impl_of_noExit_wp (kissat_factor_wp Γ
      (Spec.has_kissat_factor_steps_cap hΓ)
      (Spec.has_kissat_factor_connect_clauses hΓ)
      (Spec.deps_has_kissat_factor_flush_large hDeps)
      (Spec.has_kissat_factor_heap_up hΓ)
      (Spec.has_kissat_factor_heap_down hΓ)
      (Spec.has_kissat_factor_try_literal hΓ)
      (Spec.has_kissat_factor_update_literal hΓ))
  · exact impl_of_noExit_wp (kissat_has_factor_candidates_wp Γ)

end

end LeanQbe.T.Examples.Kissat.Proof.Factor
