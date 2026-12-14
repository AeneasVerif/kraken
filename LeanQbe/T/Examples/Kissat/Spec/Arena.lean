/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Arena` (`Spec.Arena`)

Coalesced specification module defining `Arena` contracts and `specs` matching
`Src.Arena.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `1` protected-caller projection).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Arena

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_arena_next(h, cref)`. -/
@[expose] def arenaNextSpec : Spec [i64, i32] [i32] := fun (hp, cref, ()) m Q _ =>
  ∃ (h : FullHdr) (ar : List (BitVec 32)) (R : Mem 64 → Prop),
    ArenaOk h ar ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ R) m ∧
    Q (BitVec.ofNat 32 (arenaNextOff ar h.arena_len.toNat cref.toNat), ()) m

/-- Small-footprint specification of `kissat_allocate_clause(h, sz, glue, red)`. -/
@[expose] def allocClauseSpec : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, sz, glue, red, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      ArenaOk h ar ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ R) m ∧
      let a := h.arena_len.toNat
      if h.arena_cap.toNat - a < 3 + sz.toNat then
        Q (0xFFFFFFFF#64, ()) m
      else
        ∀ m',
          (Eq ((h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)).At hp) ⋆
            array (t := i32) h.arena
              (((ar.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz) ⋆ R) m' →
          Q (h.arena_len, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Arena.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩
  , ⟨"kissat_allocate_clause", [i64, i32, i32, .bool], [i64], allocClauseSpec, true⟩ ]

theorem has_kissat_arena_next {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_arena_next" arenaNextSpec :=
  Env.Sat.has h List.mem_cons_self (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Arena
