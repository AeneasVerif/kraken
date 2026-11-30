/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.LegacySpec
public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Minimize.ShimSort
import LeanQbe.T.Examples.Kissat.Proof.Minimize.ShimM2
import LeanQbe.T.Examples.Kissat.Proof.Minimize.ShimM3

/-!
# Flipped Specification Table & Legacy Adapters for `Kissat.Src.Minimize` (`Proof.Minimize.Spec`)

Flips `specs` to the small-footprint `Spec.Minimize.specs` table while preserving legacy
`Proof.Minimize.Spec.*` contracts (`LegacySpec`) and `has_*` projections via `ShimSort`,
`ShimM2`, and `ShimM3`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

/-- Flipped canonical `SpecEntry` table (`Spec.Minimize.specs`), matching `Src.Minimize.fns`
1-to-1. -/
abbrev specs : List SpecEntry := Examples.Kissat.Spec.Minimize.specs

theorem specs_sigs : specs.map SpecEntry.sig = Minimize.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup :=
  Examples.Kissat.Spec.Minimize.specs_nodup

theorem specs_noExit : specs.all SpecEntry.noExit = true :=
  Examples.Kissat.Spec.Minimize.specs_noExit

theorem has_kissat_minimize_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_minimize_mark" minMarkSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_minimize_mark h).of_le
    Proof.Minimize.minimize_mark_legacy_le

theorem has_kissat_sort_deduced_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sort_deduced_clause" sortTmpSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_sort_deduced_clause h).of_le
    Proof.Minimize.sort_deduced_clause_legacy_le

theorem has_kissat_minimize_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_minimize_literal" minLitDfsSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_minimize_literal h).of_le
    Proof.Minimize.minimize_literal_legacy_le

theorem has_kissat_shrink_lower_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_lower_literal" shrinkLowerSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_shrink_lower_literal h).of_le
    Proof.Minimize.shrink_lower_literal_legacy_le

theorem has_kissat_shrink_block {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_block" shrinkBlkSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_shrink_block h).of_le
    Proof.Minimize.shrink_block_legacy_le

theorem has_kissat_shrink_and_minimize_impl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_and_minimize_impl" minShrinkSpec :=
  (Examples.Kissat.Spec.Minimize.has_kissat_shrink_and_minimize_impl h).of_le
    Proof.Minimize.shrink_and_minimize_impl_legacy_le

end LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec
