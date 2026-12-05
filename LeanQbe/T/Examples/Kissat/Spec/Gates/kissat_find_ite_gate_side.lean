/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_find_ite_gate_side`
(`Spec.Gates.kissat_find_ite_gate_side`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_find_ite_gate_side(h, v, np, nn, neg)`. May mark level-0 satisfied clauses garbage via
`kissat_bve_elim_clause` and writes at most `scratch_buf[4002 .. 4138)`. -/
@[expose] def findIteGateSideSpec : Spec [i64, i32, i32, i32, .bool] [.bool] :=
  fun (hp, v, np, nn, _neg, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ gatesM8Ite.capMin ≤ h.scratch_cap.toNat ∧
      ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ gatesM8Ite.half ∧ nn.toNat ≤ gatesM8Ite.half ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat
          (vs.scratch_buf[gatesM8Ite.half + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf gatesM8Ite.winLo gatesM8Ite.winHi →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates