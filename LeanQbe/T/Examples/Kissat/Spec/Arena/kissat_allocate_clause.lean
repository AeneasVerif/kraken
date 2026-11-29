/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base

/-!
# Specification of `kissat_allocate_clause` (`Spec.Arena.kissat_allocate_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Arena

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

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

theorem allocClauseSpec_xfree : Spec.XFree allocClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Arena
