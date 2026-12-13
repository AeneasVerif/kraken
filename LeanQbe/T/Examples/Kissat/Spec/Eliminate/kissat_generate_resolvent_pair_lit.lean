/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_generate_resolvent_pair_lit`
(`Spec.Eliminate.kissat_generate_resolvent_pair_lit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`12`-array) specification of
`kissat_generate_resolvent_pair_lit(h, l0, pc, nc)`: resolves `pc` (containing `l0`) with `nc`
(containing `l0 ^^^ 1`), returning `0#32` (tautology/satisfied, possibly eliminating satisfied `nc`
via `PH_GARB` + BVE heap push), `1#32`, or `2#32` (non-tautological entailed unit from `pc`). -/
@[expose] def generateResolventPairLitSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, l0, pc, nc, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ 1060 ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveResolvePairArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Level0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      l0.toNat < 2 * h.cur_vars.toNat ∧
      (if (pc &&& 0x80000000#32) ≠ 0#32 then
        let ot := (pc &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, ot])
      else
        pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        (∀ l ∈ arenaClauseLits vs.arena pc.toNat, l < 2 * h.cur_vars.toNat) ∧
        ((arenaClauseLits vs.arena pc.toNat).map (· / 2)).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vs.arena pc.toNat))) ∧
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc ∧
      (if (pc &&& 0x80000000#32) ≠ 0#32 then
        vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
      else
        ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
          vs.values[l]?.getD 0#8 ≠ 1#8) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveResolvePairArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (ag' ni' nr' tl' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr').set_tmp_len
          tl'
        ArrLensOk h' bveResolvePairArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        LitMarksClear h.max_vars.toNat vs'.lit_mark →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        tl'.toNat ≤ h.cur_vars.toNat →
        (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) →
        (r = 1#32 → tl' = 1#64 →
          if (pc &&& 0x80000000#32) ≠ 0#32 then
            (vs'.tmp_lits[0]?.getD 0#32).toNat ≠ (pc &&& 0x7FFFFFFF#32).toNat
          else
            ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
              l ≠ (vs'.tmp_lits[0]?.getD 0#32).toNat) →
        (r ≠ 0#32 →
          (∀ k < tl'.toNat, (vs'.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          ((vs'.tmp_lits.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs'.tmp_lits.take tl'.toNat).map BitVec.toNat))) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveResolvePairArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem generateResolventPairLitSpec_xfree : Spec.XFree generateResolventPairLitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate