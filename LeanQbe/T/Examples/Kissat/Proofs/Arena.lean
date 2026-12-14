/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Arena.kissat_arena_next
import LeanQbe.T.Examples.Kissat.Proofs.Arena.kissat_allocate_clause

/-!
# Segment Certificate Hub for `Kissat.Src.Arena` (`Proofs.Arena`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Arena.fns Spec.Arena.specs`
from the per-function leaf WP proofs under `Proofs/Arena/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Arena

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Arena
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-- Signature list of `Spec.Arena.specs` matches `Src.Arena.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Arena.specs.map SpecEntry.sig = Src.Arena.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Arena` (`2` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Arena.fns Spec.Arena.specs := fun Γ _ _ => by
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_arena_next_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_allocate_clause_wp Γ⟩, trivial⟩

public theorem specs_noExit : Spec.Arena.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Arena.fns, Spec.Arena.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Arena
