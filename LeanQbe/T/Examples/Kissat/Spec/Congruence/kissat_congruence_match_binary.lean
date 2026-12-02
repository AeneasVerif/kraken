/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_match_binary`
(`Spec.Congruence.kissat_congruence_match_binary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `ArrSet` (`3` arrays, read-only) specification of
`kissat_congruence_match_binary(h, x, l, k)`. -/
@[expose] def congMatchBinarySpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, x, l, k, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ ArrLensOk h congCountBinsArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      x.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, l.toNat]) ∨
          (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, k.toNat])) →
        Q (ok, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Congruence
