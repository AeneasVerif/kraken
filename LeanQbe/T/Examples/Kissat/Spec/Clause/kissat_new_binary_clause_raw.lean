/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base

/-!
# Specification of `kissat_new_binary_clause_raw` (`Spec.Clause.kissat_new_binary_clause_raw`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`5` arrays) specification of `kissat_new_binary_clause_raw(h, a, b)`:
bounds check (`0`), raw binary watch insertion (`1` / `2` on OOM) + `kissat_mark_added_literal` +
`num_binary` update without checking literal values or assigning units. -/
@[expose] def addBinRawSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AddBinRawOk h vs ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        Spec.Dense.ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
          ar vs.watch_vec vs.watch_stk) ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h addBinRawArrs vs ⋆ R) m ∧
      ∀ (r wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := addBinRawHdr h wlen' wu' nb' oom'
        AddBinRawPost F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' addBinRawArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Clause
