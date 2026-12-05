/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_scan_candidates`
(`Spec.Factor.kissat_factor_scan_candidates`)

Small-footprint `11`-array contract for `kissat_factor_scan_candidates(h, row_off, cur_qn,
init_lits)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `11`-array (`factorScanArrs`) contract for
`kissat_factor_scan_candidates(h, row_off, cur_qn, init_lits)`: collects distinct unassigned
active candidate literals bounded by `init_lits` into `work_stk1`, restoring `lit_mark` and
`arena` to their entry values and updating `h.ant_sz`. -/
@[expose] def factorScanCandidatesSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, row_off, cur_qn, init_lits, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorScanArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8) ∧
      row_off.toNat + cur_qn.toNat ≤ h.scratch_cap.toNat ∧
      (∀ i < cur_qn.toNat,
        FactorScanEntryOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[row_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m ∧
      ∀ (ncntd : BitVec 32) (ar' ws' ws1' ws2' : List (BitVec 32)) (ant' : BitVec 64)
        (m' : Mem 64),
        let h' := h.set_ant_sz ant'
        let vs' := (((vs.set .arena ar').set .wsort ws').set .work_stk1 ws1').set
          .work_stk2 ws2'
        ArrLensOk h' factorScanArrs vs' →
        (∀ i < h.arena_cap.toNat,
          ar'[i]? = vs.arena[i]? ∨
          (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
            ar'[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) →
        ncntd.toNat ≤ 2 * h.max_vars.toNat →
        (∀ i < ncntd.toNat,
          (ws1'[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
          (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorScanArrs vs' ⋆ R) m' →
        Q (ncntd, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
