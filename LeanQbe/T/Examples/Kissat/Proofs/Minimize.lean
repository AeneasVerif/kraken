/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_mark
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_sort_deduced_clause
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_lower_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_block
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_and_minimize_impl

/-!
# Canonical Upward-Only Certificate Hub for `Minimize` (`Proofs.Minimize`)

Assembles `SegCert deps Src.Minimize.fns Spec.Minimize.specs` from the `6` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Minimize.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Minimize
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-- Empty dependency table (`Src.Minimize` calls zero external functions). -/
@[expose] public def deps : List SpecEntry := []

public theorem specs_sigs :
    Spec.Minimize.specs.map SpecEntry.sig = Src.Minimize.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Minimize.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Minimize.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Minimize` (`6` functions, `0` deps). -/
public theorem cert : SegCert deps Src.Minimize.fns Spec.Minimize.specs := by
  intro Γ _ hOwn
  have hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_deduced_clause" kissatSortDeducedClauseSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  simp only [Src.Minimize.fns, Spec.Minimize.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_minimize_mark_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sort_deduced_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_minimize_literal_wp Γ hMm⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_lower_literal_wp Γ hMm hDfs⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_block_wp Γ hMm hSL⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_and_minimize_impl_wp Γ hSort hMm hSB hDfs⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Minimize.fns, Spec.Minimize.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
