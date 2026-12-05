/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_match_ternary_clause`
(`Spec.Gates.kissat_match_ternary_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_match_ternary_clause(h, opp_lit, x, y, opp_off, opp_n)`. May mark level-0 satisfied
clauses garbage via `kissat_bve_elim_clause` and writes at most `scratch_buf[4132 .. 4134)`. -/
@[expose] def matchTernaryClauseSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, _opp_lit, _x, _y, opp_off, opp_n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      opp_off.toNat + opp_n.toNat ≤ gatesM8.winLo ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ j < opp_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[opp_off.toNat + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf 4132 4134 →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates