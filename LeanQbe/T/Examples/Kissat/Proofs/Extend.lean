/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_weaken_binary
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_weaken_clause
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_extend_stack
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_unpermute_model
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_extend

/-!
# Canonical Upward-Only Certificate Hub for `Extend` (`Proofs.Extend`)

Assembles `SegCert [] Src.Extend.fns Spec.Extend.specs` from the `5` leaf WP proofs
in `LeanQbe.T.Examples.Kissat.Proofs.Extend.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Extend

public theorem specs_sigs : Spec.Extend.specs.map SpecEntry.sig = Src.Extend.fns.map Fn.sig :=
  rfl

public theorem cert : SegCert ([] : List SpecEntry) Src.Extend.fns Spec.Extend.specs := by
  intro Γ _ hOwn
  have hStack : Γ.Has "kissat_extend_stack" Spec.Extend.extendStackSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hUnperm : Γ.Has "kissat_unpermute_model" Spec.Extend.unpermuteModelSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  simp only [TableImpl, Src.Extend.fns, Src.Extend.extend_fns, Spec.Extend.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_stack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_unpermute_model_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_wp Γ hStack hUnperm⟩

public theorem specs_noExit : Spec.Extend.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Extend.fns, Spec.Extend.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Extend
