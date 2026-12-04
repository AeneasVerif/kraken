/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Vibesat.Spec.Search.Base
public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_preprocess_m6
public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_solve_bytes_wasm
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Vibesat.Src.Search` (`Vibesat.Spec.Search`)

Re-exports all `5` `Search` contracts (reusing `Kissat.Spec.Search.{simplifySpec, searchSpec}`
and dual SAT+UNSAT `Kissat.Spec.Solver.solveBytesDualSpec`), and provides `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `: Spec` defs in hub, `0` `Proof.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Canonical `5`-row dual SAT+UNSAT `SpecEntry` table matching `Vibesat.Src.Search.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_preprocess_m6", [i64, i64], [i64], vibesatPreprocessSpec, true⟩
  , ⟨"vibesat_simplify_m6", [i64, .bool, .bool], [i64],
      Kissat.Spec.Search.simplifySpec, true⟩
  , ⟨"vibesat_search_m6", [i64], [i64], Kissat.Spec.Search.searchSpec, true⟩
  , ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩
  , ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesDualSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem solveBytesDualSpec_xfree : Spec.XFree Solver.solveBytesDualSpec := by
  unfold Solver.solveBytesDualSpec Kissat.Spec.Lib.FnContract.toSpec
  xfree

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact vibesatPreprocessSpec_xfree
  · exact Kissat.Spec.Search.simplifySpec_xfree
  · exact Kissat.Spec.Search.searchSpec_xfree
  · exact vibesatSolveBytesWasmSpec_xfree
  · exact solveBytesDualSpec_xfree

theorem mem_vibesat_preprocess_m6 :
    ⟨"vibesat_preprocess_m6", [i64, i64], [i64], vibesatPreprocessSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_vibesat_simplify_m6 :
    ⟨"vibesat_simplify_m6", [i64, .bool, .bool], [i64],
      Kissat.Spec.Search.simplifySpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_vibesat_search_m6 :
    ⟨"vibesat_search_m6", [i64], [i64], Kissat.Spec.Search.searchSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_vibesat_solve_bytes_wasm :
    ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_vibesat_solve_bytes :
    ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesDualSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_vibesat_preprocess_m6 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_preprocess_m6" vibesatPreprocessSpec :=
  Env.Sat.has h mem_vibesat_preprocess_m6 vibesatPreprocessSpec_xfree

theorem has_vibesat_simplify_m6 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_simplify_m6" Kissat.Spec.Search.simplifySpec :=
  Env.Sat.has h mem_vibesat_simplify_m6 Kissat.Spec.Search.simplifySpec_xfree

theorem has_vibesat_search_m6 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_search_m6" Kissat.Spec.Search.searchSpec :=
  Env.Sat.has h mem_vibesat_search_m6 Kissat.Spec.Search.searchSpec_xfree

theorem has_vibesat_solve_bytes_wasm {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_solve_bytes_wasm" vibesatSolveBytesWasmSpec :=
  Env.Sat.has h mem_vibesat_solve_bytes_wasm vibesatSolveBytesWasmSpec_xfree

theorem has_vibesat_solve_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "vibesat_solve_bytes" Solver.solveBytesDualSpec :=
  Env.Sat.has h mem_vibesat_solve_bytes solveBytesDualSpec_xfree

end LeanQbe.T.Examples.Vibesat.Spec.Search
