/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_copy_condbin`
(`Spec.Congruence.kissat_congruence_copy_condbin`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`4` arrays + external `array64`) specification of
`kissat_congruence_copy_condbin(h, lit, out, cap)`. -/
@[expose] def congCopyCondbinSpec : Spec [i64, i32, i64, i64] [i64] :=
  fun (hp, lit, out, cap, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (out0 : List (BitVec 64))
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h congCopyCondbinArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      out0.length = cap.toNat ∧ cap.toNat < 2 ^ 61 ∧
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out0 ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
        out'.length = cap.toNat → cnt.toNat ≤ cap.toNat →
        SortedRange64 out' 0 cnt.toNat →
        (∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
        (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
        Q (cnt, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
