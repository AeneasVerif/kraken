/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_coi_mark
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dec_len
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_lit_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dec
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_lit
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dimacs_hdr
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_clause_end
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write

/-!
# Segment Certificate Hub for `Bitblast.Src.Tseitin` (`Proofs.Tseitin`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Tseitin.fns Spec.Tseitin.specs`
from the `8` per-function leaf WP proofs under `Proofs/Tseitin/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin

/-- Signature list of `Spec.Tseitin.specs` matches `Src.Tseitin.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Tseitin.specs.map SpecEntry.sig = Src.Tseitin.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.Tseitin` (`8` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Tseitin.fns Spec.Tseitin.specs := fun Γ _ hSat => by
  have hDecLen := Spec.Tseitin.has_bv_dec_len hSat
  have hLitBytes := Spec.Tseitin.has_bv_lit_bytes hSat
  have hWriteDec := Spec.Tseitin.has_bv_write_dec hSat
  have hWriteLit := Spec.Tseitin.has_bv_write_lit hSat
  have hWriteHdr := Spec.Tseitin.has_bv_write_dimacs_hdr hSat
  have hWriteEnd := Spec.Tseitin.has_bv_write_clause_end hSat
  simp only [Src.Tseitin.fns, Src.Tseitin.tseitin_fns, Spec.Tseitin.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_coi_mark_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_dec_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lit_bytes_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_write_dec_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_write_lit_wp Γ hWriteDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_write_dimacs_hdr_wp Γ hWriteDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_write_clause_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_dimacs_write_wp Γ hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd⟩,
    trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
