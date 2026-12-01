/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_has_root_lit` (`Spec.Vivify.kissat_vivify_has_root_lit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) read-only specification of
`kissat_vivify_has_root_lit(h, cref, sz)`: level-0 assignment scan over `cref`. -/
@[expose] def vivHasL0Spec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, cref, sz, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivHasL0Arrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      sz.toNat = arenaClauseSize vs.arena cref.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h vivHasL0Arrs vs ⋆ R) m ∧
      ∀ r : Bool, Q (r, ()) m

theorem vivHasL0Spec_xfree : Spec.XFree vivHasL0Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
