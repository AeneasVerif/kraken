/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Specification of `kissat_forward_mark_removed_clause`
(`Spec.Dense.kissat_forward_mark_removed_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array specification of `kissat_forward_mark_removed_clause(h, cref)`:
for a live irredundant clause at `cref`, sets `FL_ELIM_C` (`0x400`) on unassigned variable
flags in `flags` while leaving `FL_ACTIVE | FL_ELIM | FL_SUBST` and all other arrays/header words
unchanged. -/
@[expose] def forwardMarkRemovedClauseSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (fl : List (BitVec 32))
      (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ar.length = h.arena_cap.toNat ∧
      vals.length = 2 * h.max_vars.toNat ∧
      fl.length = h.max_vars.toNat ∧
      cref.toNat + 2 < ar.length ∧
      ((ar[cref.toNat]?.getD 0#32 &&& 0x00480000#32) = 0#32 →
        cref.toNat + 3 + (ar[cref.toNat + 2]?.getD 0#32).toNat ≤ h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        fl'.length = fl.length →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~0x00000400#32) = (fl[v]?.getD 0#32 &&& ~~~0x00000400#32)) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.flags fl' ⋆ R) m' →
        Q () m'

theorem forwardMarkRemovedClauseSpec_xfree : Spec.XFree forwardMarkRemovedClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
