/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_hash_pair
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_init
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_mk_and
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_not
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_or
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_xor
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_beq
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_ite
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_mark
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_release
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_alloc

/-!
# Segment Certificate Hub for `Bitblast.Src.Aig` (`Proofs.Aig`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Aig.fns Spec.Aig.specs`
from the `11` per-function leaf WP proofs under `Proofs/Aig/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Aig

/-- Signature list of `Spec.Aig.specs` matches `Src.Aig.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Aig.specs.map SpecEntry.sig = Src.Aig.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.Aig` (`11` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Aig.fns Spec.Aig.specs := fun Γ _ hSat => by
  have hHash := Spec.Aig.has_bv_hash_pair hSat
  have hMkAnd := Spec.Aig.has_bv_mk_and hSat
  have hXor := Spec.Aig.has_bv_aig_xor hSat
  simp only [Src.Aig.fns, Src.Aig.aig_fns, Spec.Aig.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_hash_pair_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_mk_and_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_not_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_or_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_xor_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_beq_wp Γ hXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_ite_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_mark_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_release_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_alloc_wp Γ⟩, trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
