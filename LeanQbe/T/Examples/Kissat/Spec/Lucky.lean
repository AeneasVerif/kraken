/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_order
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_scan
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_polar
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Lucky` (`Spec.Lucky`)

Re-exports all `4` per-function `Lucky` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.Lucky.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_lucky_order", [i64], [i64], luckyOrderSpec, true⟩
  , ⟨"kissat_lucky_scan", [i64, .bool, .bool], [i64], luckyScanSpec, true⟩
  , ⟨"kissat_lucky_polar", [i64], [i64], luckyPolarSpec, true⟩
  , ⟨"kissat_lucky", [i64], [i64], luckySpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact luckyOrderSpec_xfree
  · exact luckyScanSpec_xfree
  · exact luckyPolarSpec_xfree
  · exact luckySpec_xfree

theorem mem_kissat_lucky_order :
    ⟨"kissat_lucky_order", [i64], [i64], luckyOrderSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_lucky_scan :
    ⟨"kissat_lucky_scan", [i64, .bool, .bool], [i64], luckyScanSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_lucky_polar :
    ⟨"kissat_lucky_polar", [i64], [i64], luckyPolarSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_lucky :
    ⟨"kissat_lucky", [i64], [i64], luckySpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_kissat_lucky_order {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_lucky_order" luckyOrderSpec :=
  Env.Sat.has h mem_kissat_lucky_order luckyOrderSpec_xfree

theorem has_kissat_lucky_scan {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_lucky_scan" luckyScanSpec :=
  Env.Sat.has h mem_kissat_lucky_scan luckyScanSpec_xfree

theorem has_kissat_lucky_polar {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_lucky_polar" luckyPolarSpec :=
  Env.Sat.has h mem_kissat_lucky_polar luckyPolarSpec_xfree

theorem has_kissat_lucky {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_lucky" luckySpec :=
  Env.Sat.has h mem_kissat_lucky luckySpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky
