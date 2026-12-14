/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base

/-!
# Specification of `kissat_new_binary_clause_impl` (`Spec.Clause.kissat_new_binary_clause_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_new_binary_clause_impl(h, a, b)`: handles bounds/tautology/satisfied no-op (`0`),
level-0 conflict (`20`), unit propagation via `kissat_assign_at_level` (`1`), binary watch
insertion + `kissat_mark_added_literal` (`flags`/`glue_used`) + `num_binary` (`1`), and
OOM (`2`). -/
@[expose] def addBinSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AddBinOk F0 F_cur h vs ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        Spec.Dense.ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
          ar vs.watch_vec vs.watch_stk) ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆ R) m ∧
      ∀ (r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
        AddBinPost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' addBinArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Clause
