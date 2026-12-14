/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_has_clause_k`
(`Spec.Congruence.kissat_congruence_has_clause_k`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`7` arrays) specification of
`kissat_congruence_has_clause_k(h, k, ht_off, ht_sz)`. -/
@[expose] def congHasClauseKSpec : Spec [i64, i32, i64, i64] [.bool] :=
  fun (hp, k, ht_off, ht_sz, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congHasClauseKArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
        vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ 3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat ∧
      CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
      (∀ i < k.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ i j, i < j → j < k.toNat →
        (vs.tmp_lits[i]?.getD 0#32).toNat / 2 ≠ (vs.tmp_lits[j]?.getD 0#32).toNat / 2) ∧
      (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (m' : Mem 64),
        let vs' := vs.set .lit_mark lm'
        lm'.length = 2 * h.max_vars.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        (ok = true → (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((List.range k.toNat).map fun i => (vs.tmp_lits[i]?.getD 0#32).toNat))) →
        (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs' ⋆ R) m' → Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
