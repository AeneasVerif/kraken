/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.Base
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_uf_find
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_refute
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Cardinality` (`Vibesat.Spec.Cardinality`)

Re-exports both `Cardinality` contracts (`vibesat_card_uf_find`, `vibesat_card_refute`) and
provides `specs`, `specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `: Spec` defs in hub, `0` `Proofs.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Cardinality

open LeanQbe.T

/-- Canonical `2`-row `SpecEntry` table matching `Vibesat.Src.Cardinality.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_card_uf_find", [i64, i32], [i32], vibesatCardUfFindSpec, true⟩
  , ⟨"vibesat_card_refute",  [i64],      [i64], vibesatCardRefuteSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact vibesatCardUfFindSpec_xfree
  · exact vibesatCardRefuteSpec_xfree

theorem mem_vibesat_card_uf_find :
    ⟨"vibesat_card_uf_find", [i64, i32], [i32], vibesatCardUfFindSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_vibesat_card_refute :
    ⟨"vibesat_card_refute", [i64], [i64], vibesatCardRefuteSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_vibesat_card_uf_find {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec :=
  Env.Sat.has h mem_vibesat_card_uf_find vibesatCardUfFindSpec_xfree

theorem has_vibesat_card_refute {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_card_refute" vibesatCardRefuteSpec :=
  Env.Sat.has h mem_vibesat_card_refute vibesatCardRefuteSpec_xfree

end LeanQbe.T.Examples.Vibesat.Spec.Cardinality
