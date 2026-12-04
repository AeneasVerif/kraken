/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes_seeded
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Search` (`Spec.Search`)

Re-exports all `5` per-function `Search` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Search.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩
  , ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩
  , ⟨"kissat_search", [i64], [i64], searchSpec, true⟩
  , ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], solveBytesSeededSpec, true⟩
  , ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact preprocessSpec_xfree
  · exact simplifySpec_xfree
  · exact searchSpec_xfree
  · exact solveBytesSeededSpec_xfree
  · exact solveBytesSpec_xfree

theorem mem_kissat_preprocess :
    ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_simplify :
    ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_search :
    ⟨"kissat_search", [i64], [i64], searchSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_solve_bytes_seeded :
    ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], solveBytesSeededSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_solve_bytes :
    ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_kissat_preprocess {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_preprocess" preprocessSpec :=
  Env.Sat.has h mem_kissat_preprocess preprocessSpec_xfree

theorem has_kissat_simplify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_simplify" simplifySpec :=
  Env.Sat.has h mem_kissat_simplify simplifySpec_xfree

theorem has_kissat_search {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_search" searchSpec :=
  Env.Sat.has h mem_kissat_search searchSpec_xfree

theorem has_kissat_solve_bytes_seeded {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_solve_bytes_seeded" solveBytesSeededSpec :=
  Env.Sat.has h mem_kissat_solve_bytes_seeded solveBytesSeededSpec_xfree

theorem has_kissat_solve_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_solve_bytes" solveBytesSpec :=
  Env.Sat.has h mem_kissat_solve_bytes solveBytesSpec_xfree

theorem solveBytesSeededDualSpec_xfree : Spec.XFree Solver.solveBytesSeededDualSpec := by
  unfold Solver.solveBytesSeededDualSpec Lib.FnContract.toSpec
  xfree

theorem solveBytesDualSpec_xfree : Spec.XFree Solver.solveBytesDualSpec := by
  unfold Solver.solveBytesDualSpec Lib.FnContract.toSpec
  xfree

/-- Dual SAT+UNSAT `5`-row `SpecEntry` table matching `Src.Search.fns` 1-to-1
(`I-1` non-breaking companion to `Spec.Search.specs`). -/
@[expose] def dualSpecs : List SpecEntry :=
  [ ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩
  , ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩
  , ⟨"kissat_search", [i64], [i64], searchSpec, true⟩
  , ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], Solver.solveBytesSeededDualSpec, true⟩
  , ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], Solver.solveBytesDualSpec, true⟩ ]

theorem dualSpecs_nodup : (dualSpecs.map SpecEntry.name).Nodup := by decide

theorem dualSpecs_noExit : dualSpecs.all SpecEntry.noExit = true := rfl

theorem dualSpecs_xfree : ∀ e ∈ dualSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [dualSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact preprocessSpec_xfree
  · exact simplifySpec_xfree
  · exact searchSpec_xfree
  · exact solveBytesSeededDualSpec_xfree
  · exact solveBytesDualSpec_xfree

theorem has_kissat_preprocess_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_preprocess" preprocessSpec :=
  Env.Sat.has h List.mem_cons_self preprocessSpec_xfree

theorem has_kissat_simplify_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_simplify" simplifySpec :=
  Env.Sat.has h (.tail _ List.mem_cons_self) simplifySpec_xfree

theorem has_kissat_search_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_search" searchSpec :=
  Env.Sat.has h (.tail _ (.tail _ List.mem_cons_self)) searchSpec_xfree

theorem has_kissat_solve_bytes_seeded_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_solve_bytes_seeded" Solver.solveBytesSeededDualSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ List.mem_cons_self))) solveBytesSeededDualSpec_xfree

theorem has_kissat_solve_bytes_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_solve_bytes" Solver.solveBytesDualSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    solveBytesDualSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Search
