/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_is_ws
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_is_digit
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_ws_comments
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_ws1
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_read_nat
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_parse_header
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_next_lit
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_check_model
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_clause

/-!
# Segment Certificate Hub for `Kissat.Src.Dimacs` (`Proofs.Dimacs`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Dimacs.fns Spec.Dimacs.specs`
from the per-function leaf WP proofs under `Proofs/Dimacs/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Dimacs

public theorem specs_sigs :
    Spec.Dimacs.specs.map SpecEntry.sig = Src.Dimacs.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Dimacs` (`9` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Dimacs.fns Spec.Dimacs.specs := fun Γ _ hSat => by
  have hWs : Γ.Has "kissat_is_ws" kissatIsWsSpec :=
    SpecTable.has_at hSat 0 rfl (by xfree)
  have hDig : Γ.Has "kissat_is_digit" kissatIsDigitSpec :=
    SpecTable.has_at hSat 1 rfl (by xfree)
  have hSkip := SpecTable.has_at hSat 2 rfl (fun _ _ _ _ _ h => h)
  have hWs1 : Γ.Has "kissat_skip_ws1" kissatSkipWs1Spec :=
    SpecTable.has_at hSat 3 rfl (by xfree)
  have hNat : Γ.Has "kissat_read_nat" kissatReadNatSpec :=
    SpecTable.has_at hSat 4 rfl (by xfree)
  have hHdr := SpecTable.has_at hSat 5 rfl (fun _ _ _ _ _ h => h)
  have hLit : Γ.Has "kissat_next_lit" kissatNextLitSpec :=
    SpecTable.has_at hSat 6 rfl (fun _ _ _ _ _ h => h)
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_is_ws_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_is_digit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_ws_comments_wp Γ hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_ws1_wp Γ hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_read_nat_wp Γ hDig hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_parse_header_wp Γ hSkip hWs1 hNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_next_lit_wp Γ hSkip hNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_check_model_wp Γ hHdr hLit hSkip⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_clause_wp Γ hLit⟩, trivial⟩

public theorem specs_noExit : Spec.Dimacs.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Dimacs.fns, Spec.Dimacs.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
