/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_find_and_gate`
(`Spec.Gates.kissat_find_and_gate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`11`-array) contract for `kissat_find_and_gate(h, lit, lit_n, opp_n)`.
Reads/restores `lit_mark` (`LitMarkClear`), may mark level-0 satisfied irredundant clauses garbage
via `kissat_bve_elim_clause`, and writes at most `scratch_buf[4002 .. 4132)` and
`scratch_buf[4133]`. -/
@[expose] def findAndGateSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveGateM8Arrs vs ∧
      LitMarkClear vs.lit_mark ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit_n.toNat ≤ gatesM8.half ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ i < lit_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveGateM8Arrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveGateM8Arrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        LitMarkClear vs'.lit_mark →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf lit_off lit_n.toNat)
          vs.arena vs'.arena →
        vs'.scratch_buf.length = vs.scratch_buf.length →
        (∀ i < vs.scratch_buf.length,
          (i < gatesM8.winLo ∨ (gatesM8.winHi ≤ i ∧ i ≠ bveHeapIdx h)) →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveGateM8Arrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates