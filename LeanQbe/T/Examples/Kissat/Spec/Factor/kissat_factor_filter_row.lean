/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_filter_row` (`Spec.Factor.kissat_factor_filter_row`)

Small-footprint `6`-array contract for `kissat_factor_filter_row(h, row_off, nrow_off, par_off,
cur_qn, best_lit)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `6`-array (`factorFilterRowArrs`) contract for
`kissat_factor_filter_row(h, row_off, nrow_off, par_off, cur_qn, best_lit)`: filters clauses
containing both the current quotient literals and `best_lit` into `scratch_buf[nrow_off ..)`
with parent indices in `scratch_buf[par_off ..)`, restoring `arena`, `lit_mark`, `watch_vec`,
`watch_stk`, and `repr` verbatim and updating `h.ant_sz`. -/
@[expose] def factorFilterRowSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, row_off, nrow_off, par_off, cur_qn, best_lit, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (step bump : Nat)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorFilterRowArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      0 < factorStepsCap h.scratch_cap.toNat ∧
      1 ≤ step ∧ step < factorStepsCap h.scratch_cap.toNat ∧
      row_off.toNat =
        (vs.scratch_buf[factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat ∧
      cur_qn.toNat =
        (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat ∧
      nrow_off.toNat = bump ∧ nrow_off.toNat ≤ par_off.toNat ∧
      par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat ∧
      best_lit.toNat < 2 * h.cur_vars.toNat ∧
      FactorBvaMatrixInv F_cur h vs step bump ∧
      (∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8) ∧
      (∀ r < step,
        (vs.lit_mark[(vs.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorFilterRowArrs vs ⋆ R) m ∧
      ∀ (new_qn : BitVec 32) (sb' : List (BitVec 32)) (ant' : BitVec 64) (m' : Mem 64),
        let h' := h.set_ant_sz ant'
        let vs' := vs.set .scratch_buf sb'
        let max_new := par_off.toNat - nrow_off.toNat
        sb'.length = h.scratch_cap.toNat →
        new_qn.toNat ≤ max_new →
        (∀ idx < h.scratch_cap.toNat,
          ¬ (nrow_off.toNat ≤ idx ∧ idx < nrow_off.toNat + max_new) →
          ¬ (par_off.toNat ≤ idx ∧ idx < par_off.toNat + max_new) →
          sb'[idx]? = vs.scratch_buf[idx]?) →
        (∀ nm < new_qn.toNat,
          let pi := (sb'[par_off.toNat + nm]?.getD 0#32).toNat
          let nw := sb'[nrow_off.toNat + nm]?.getD 0#32
          pi < cur_qn.toNat ∧
          ∃ res : List Nat,
            (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
            FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
              (vs.scratch_buf[step - 1]?.getD 0#32).toNat
              (vs.scratch_buf[row_off.toNat + pi]?.getD 0#32) res ∧
            FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
              best_lit.toNat nw res ∧
            (∀ t < step, (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
            (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res))) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorFilterRowArrs vs' ⋆ R) m' →
        Q (new_qn, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
