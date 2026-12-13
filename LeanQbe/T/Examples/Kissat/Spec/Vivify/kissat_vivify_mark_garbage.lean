/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_mark_garbage` (`Spec.Vivify.kissat_vivify_mark_garbage`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`14` arrays) specification of `kissat_vivify_mark_garbage(h, cref)`:
unreasons `cref`, sets `PH_GARB`, updates `arena_garbage`/`num_*`, and marks `FL_ELIM_C` flags on
irredundant literals while preserving `VivDeduceCoreOk`, `arenaClauseRefs`, and all other
clauses. -/
@[expose] def vivMarkGarbSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivMarkGarbArrs vs ∧
      VivDeduceCoreOk F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h vivMarkGarbArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivMarkGarbArrs vs' →
        VivDeduceCoreOk F0 F_cur h' vs' →
        (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        arenaClauseGarb vs'.arena cref.toNat = true →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
          arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
          arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
          arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) →
        (∀ a, a ∉ vivMarkGarbArrs → vs' a = vs a) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivMarkGarbArrs vs' ⋆ R) m' →
        Q () m'

theorem vivMarkGarbSpec_xfree : Spec.XFree vivMarkGarbSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
