/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_read_u32
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_count_atoms
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate_node
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate

/-!
# Segment Certificate Hub for `Bitblast.Src.Validate` (`Proofs.Validate`)

Upward-only hub establishing `specs_sigs` and
`SegCert [] Src.Validate.fns Spec.Validate.specs` from the `4` per-function leaf WP
proofs under `Proofs/Validate/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Validate

/-- Signature list of `Spec.Validate.specs` matches `Src.Validate.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Validate.specs.map SpecEntry.sig = Src.Validate.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.Validate` (`4` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Validate.fns Spec.Validate.specs := fun Γ _ hSat => by
  have hRead := Spec.Validate.has_bv_read_u32 hSat
  have hCount := Spec.Validate.has_bv_count_atoms hSat
  have hNode := Spec.Validate.has_bv_validate_node hSat
  simp only [Src.Validate.fns, Src.Validate.validate_fns, Spec.Validate.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_read_u32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_count_atoms_wp Γ hRead⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_validate_node_wp Γ hRead⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_validate_wp Γ hRead hCount hNode⟩, trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
