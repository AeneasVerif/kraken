/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec

import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp0
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp1
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp2
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp3
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp4
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp5
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp6
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp7a
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp7
import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp8
import LeanQbe.T.Logic.C0Step

/-!
# Kissat Watch L0 Segment Certificate (`Proof/Watch/Cert`)

Assembles all `17` `CanonicalEnv` WP proofs for `Src.Watch.fns` into
`theorem cert : SegCert [] Src.Watch.fns Spec.specs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Watch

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

/-- Canonical `L0` segment certificate for all `17` functions of `Src.Watch.fns`. -/
theorem cert : SegCert [] Src.Watch.fns Spec.specs := by
  intro Γ _ hΓ
  dsimp only [Src.Watch.fns, Src.Watch.watch_fns, Spec.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact impl_of_noExit_wp (kissat_vector_sift_wp Γ)
  · exact impl_of_noExit_wp (kissat_vector_radix_sort_wp Γ)
  · exact impl_of_noExit_wp (kissat_defrag_vectors_impl_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_push_watch_slow_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_push_watch_impl_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_defrag_vectors_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_push_watch_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_pop_watch_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_unwatch_large_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_has_binary_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_remove_binary_watch_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_delete_binary_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_prioritize_binaries_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_sort_binary_watches_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_has_ternary_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_factor_unwatch_large_wp Γ hΓ)
  · exact impl_of_noExit_wp (kissat_factor_flush_large_wp Γ (Spec.has_kissat_defrag_vectors hΓ))

end

end LeanQbe.T.Examples.Kissat.Proof.Watch
