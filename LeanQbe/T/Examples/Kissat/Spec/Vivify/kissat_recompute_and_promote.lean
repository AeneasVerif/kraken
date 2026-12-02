/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_recompute_and_promote` (`Spec.Vivify.kissat_recompute_and_promote`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`4` arrays) specification of `kissat_recompute_and_promote(h, cref)`:
recomputes clause LBD/glue using `frame_trail` high-bit marks and `min_clr`, restores
`frame_trail`, and lowers the stored glue in place while preserving `ArenaClausesInv`,
`ArenaVarsNodup`, `arenaClauseRefs`, and all non-glue clause header bits. -/
@[expose] def vivRecomputePromoteSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      h.cur_level.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivRecomputeArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (∀ L ≤ h.cur_level.toNat, (vs.frame_trail[L]?.getD 0#32).toNat ≤ h.max_vars.toNat) ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivRecomputeArrs vs ⋆ R) m ∧
      ∀ (ar' mclr' : List (BitVec 32)) (m' : Mem 64),
        let vs' : ArrVals := { vs with arena := ar', min_clr := mclr' }
        ar'.length = h.arena_cap.toNat →
        mclr'.length = h.max_vars.toNat →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        VivArenaGluePres h.arena_len.toNat vs.arena ar' →
        (Eq (h.At hp) ⋆ ArrSet h vivRecomputeArrs vs' ⋆ R) m' →
        Q () m'

theorem vivRecomputePromoteSpec_xfree : Spec.XFree vivRecomputePromoteSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
