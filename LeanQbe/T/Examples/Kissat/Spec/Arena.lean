/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Arena` (`Spec.Arena`)

Re-exports all per-function `Arena` contracts and defines `specs`, `specs_nodup`, `specs_noExit`,
`mem_*`, and `has_*` (`0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Arena

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Arena.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩
  , ⟨"kissat_allocate_clause", [i64, i32, i32, .bool], [i64], allocClauseSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem mem_kissat_arena_next :
    ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_allocate_clause :
    ⟨"kissat_allocate_clause", [i64, i32, i32, .bool], [i64], allocClauseSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_kissat_arena_next {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_arena_next" arenaNextSpec :=
  Env.Sat.has h mem_kissat_arena_next arenaNextSpec_xfree

theorem has_kissat_allocate_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_allocate_clause" allocClauseSpec :=
  Env.Sat.has h mem_kissat_allocate_clause allocClauseSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Arena
