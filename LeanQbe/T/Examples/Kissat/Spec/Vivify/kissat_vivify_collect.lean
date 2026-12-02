/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_collect` (`Spec.Vivify.kissat_vivify_collect`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` arrays) specification of `kissat_vivify_collect(h, tier_mode)`:
2-pass candidate collection into `red_refs[0 ..< bn)` setting `PH_VIV` when no prioritized
clauses exist, preserving `ArenaClausesInv`, `ArenaVarsNodup`, `arenaClauseRefs`, and all
non-`PH_VIV` clause header bits. -/
@[expose] def vivCollectSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tier_mode, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.red_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivCollectArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m ∧
      ∀ (bn : BitVec 64) (ar' rr' : List (BitVec 32)) (m' : Mem 64),
        bn.toNat ≤ h.red_cap.toNat →
        ar'.length = h.arena_cap.toNat →
        rr'.length = h.red_cap.toNat →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        VivArenaVivPres h.arena_len.toNat vs.arena ar' →
        (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with arena := ar', red_refs := rr' } ⋆ R) m' →
        Q (bn, ()) m'

theorem vivCollectSpec_xfree : Spec.XFree vivCollectSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
