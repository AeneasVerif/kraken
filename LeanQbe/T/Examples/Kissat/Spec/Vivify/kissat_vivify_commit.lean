/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_commit` (`Spec.Vivify.kissat_vivify_commit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`19` arrays) specification of
`kissat_vivify_commit(h, cref, olen, implied)`: prefix-preserving commit of
`work_stk2[0 ..< olen)` entailed by `F_cur` at any `cur_level` (with `FL_*` flags on irred),
preserving `CoreWitnessInv` and `arenaClauseRefs`. -/
@[expose] def vivCommitSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, cref, olen, _implied, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivCommitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      olen.toNat ≤ h.max_vars.toNat ∧
      (olen.toNat < arenaClauseSize vs.arena cref.toNat →
        (∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        ((vs.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.work_stk2.take olen.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivCommitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.probing = h.probing →
        h'.fuel = h.fuel →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vivCommitSpec_xfree : Spec.XFree vivCommitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
