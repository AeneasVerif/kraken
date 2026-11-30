/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base

/-!
# Specification of `kissat_arena_next` (`Spec.Arena.kissat_arena_next`)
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

theorem arenaNextSpec_xfree : Spec.XFree arenaNextSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Arena
