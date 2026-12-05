/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_bve_get_ternary_clause`
(`Spec.Gates.kissat_bve_get_ternary_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10`-array) contract for
`kissat_bve_get_ternary_clause(h, v_lit, cr, out_off)`: extracts non-pivot unassigned literals into
`scratch_buf[out_off ..< out_off + 2)` and may eliminate `cr` via `kissat_bve_elim_clause` if
satisfied at level 0. -/
@[expose] def bveGetTernaryClauseSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, _v_lit, cr, out_off, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      GatesBveBounds h ∧ ArrLensOk h bveElimClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      out_off.toNat + 2 ≤ h.scratch_cap.toNat ∧ out_off.toNat + 2 ≤ 2 ^ 32 ∧
      bveHeapIdx h ≠ out_off.toNat ∧ bveHeapIdx h ≠ out_off.toNat + 1 ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena vs'.arena →
        vs'.scratch_buf.length = vs.scratch_buf.length →
        (∀ i < vs.scratch_buf.length,
          (i < out_off.toNat ∨ out_off.toNat + 2 ≤ i) → i ≠ bveHeapIdx h →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates