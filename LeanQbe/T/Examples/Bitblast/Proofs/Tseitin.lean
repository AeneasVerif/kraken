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

Upward-only hub establishing `Spec.Tseitin.{specs_nodup,specs_noExit,specs_xfree}`, `specs_sigs`,
and `SegCert [] Src.Tseitin.fns Spec.Tseitin.specs` from the `8` per-function leaf WP proofs
under `Proofs/Tseitin/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open LeanQbe.T

public theorem bvCoiMarkSpec_xfree : bvCoiMarkSpec.XFree := fun _ _ _ _ _ h => h

public theorem bvDimacsWriteSpec_xfree : bvDimacsWriteSpec.XFree := fun _ _ _ _ _ h => h

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ _ _ h => h

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

public theorem has_bv_coi_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_coi_mark" bvCoiMarkSpec :=
  own_has h 0 rfl

public theorem has_bv_dimacs_write {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_dimacs_write" bvDimacsWriteSpec :=
  own_has h 7 rfl

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin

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
  have hDecLen := own_has hSat 1 rfl
  have hLitBytes := own_has hSat 2 rfl
  have hWriteDec := own_has hSat 3 rfl
  have hWriteLit := own_has hSat 4 rfl
  have hWriteHdr := own_has hSat 5 rfl
  have hWriteEnd := own_has hSat 6 rfl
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
