/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base

/-!
# Specification of `kissat_new_clause` (`Spec.Clause.kissat_new_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`7` arrays) specification of
`kissat_new_clause(h, len, glue, red)`: handles `< 2` no-op, `= 2` binary watch push +
rollback + `flags`/`glue_used` + `num_binary` update, and `≥ 3` arena clause allocation +
literal copy + large watch push + rollback (`0` theorems, `0` `FullMem`). -/
@[expose] def newClauseSpec : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, len, _glue, red, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      NewClauseOk F_cur h vs ∧
      NewClauseTmpOk F_cur h vs len ∧
      (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ R) m ∧
      if len.toNat < 2 then
        Q (0xFFFFFFFF#64, ()) m
      else if len.toNat = 2 then
        ∀ (r wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
          let h' := newClauseBinHdr h wlen' wu' nb'
          NewClauseBinPost F_cur h h' vs vs' r →
          (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ R) m' →
          Q (r, ()) m'
      else
        ∀ (r alen' wlen' wu' fred' ni' nr' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
          let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
          NewClauseLargePost F_cur h h' vs vs' len red r →
          (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ R) m' →
          Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Clause
