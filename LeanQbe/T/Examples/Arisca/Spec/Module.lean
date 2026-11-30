/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Lib.WasmGuest
public import LeanQbe.T.Examples.Arisca.Spec.Module.Base
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Module` (`Arisca.Spec.Module`)

Re-exports all `2` per-function `Module` contracts and defines `specs`,
`specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Module

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec.Lib

/-- Canonical `2`-row `SpecEntry` table matching `Module` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ariscaFullSolveAndCheckAigSpec_xfree
  · exact ariscaFullSolveAndCheckBytesSpec_xfree

theorem mem_arisca_full_solve_and_check_aig :
    ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩ ∈ specs :=
List.mem_cons_self

theorem mem_arisca_full_solve_and_check_bytes :
    ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_arisca_full_solve_and_check_aig {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec :=
  T.Env.Sat.has h mem_arisca_full_solve_and_check_aig ariscaFullSolveAndCheckAigSpec_xfree

theorem has_arisca_full_solve_and_check_bytes {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec :=
  T.Env.Sat.has h mem_arisca_full_solve_and_check_bytes ariscaFullSolveAndCheckBytesSpec_xfree

/-- External Wasm guest specification row (`arisca_wasm_solve_aig`). -/
@[expose] def externSpecs : List SpecEntry :=
  [ ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by decide

theorem externSpecs_noExit : externSpecs.all SpecEntry.noExit = true := rfl

theorem externSpecs_xfree : ∀ e ∈ externSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact wasmSolveAigSpec_xfree

theorem mem_arisca_wasm_solve_aig :
    ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ∈ externSpecs :=
  List.mem_cons_self

theorem has_arisca_wasm_solve_aig {Γ : T.Env} (h : Γ.Sat externSpecs) :
    Γ.Has "arisca_wasm_solve_aig" wasmSolveAigSpec :=
  T.Env.Sat.has h mem_arisca_wasm_solve_aig wasmSolveAigSpec_xfree

end LeanQbe.T.Examples.Arisca.Spec.Module

end
