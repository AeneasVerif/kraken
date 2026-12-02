/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_clear_tier` (`Spec.Vivify.kissat_vivify_clear_tier`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`1` array) specification of `kissat_vivify_clear_tier(h, tier_mode)`:
clears `PH_VIV` on matching non-garbage tier clauses in place, preserving `ArenaClausesInv`,
`ArenaVarsNodup`, `arenaClauseRefs`, and all non-`PH_VIV` clause header bits. -/
@[expose] def vivClearTierSpec : Spec [i64, i64] [] :=
  fun (hp, _tier_mode, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivClearTierArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h vivClearTierArrs vs ⋆ R) m ∧
      ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
        ar'.length = h.arena_cap.toNat →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        VivArenaVivPres h.arena_len.toNat vs.arena ar' →
        (Eq (h.At hp) ⋆ ArrSet h vivClearTierArrs { vs with arena := ar' } ⋆ R) m' →
        Q () m'

theorem vivClearTierSpec_xfree : Spec.XFree vivClearTierSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
