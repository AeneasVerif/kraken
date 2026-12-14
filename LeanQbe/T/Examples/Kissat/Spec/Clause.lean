/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Clause` (`Spec.Clause`)

Coalesced specification module defining `Clause` contracts and `specs` matching
`Src.Clause.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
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

/-- Small-footprint `ArrSet` (`10` arrays) specification of `kissat_new_binary_clause(h, a, b)`,
forwarding `kissat_new_binary_clause_impl`. -/
@[expose] def addBinTopSpec : Spec [i64, i32, i32] [i64] :=
  addBinSpec

/-- Small-footprint `ArrSet` (`16` arrays) specification of `kissat_assign_unit(h, lit)`:
backtracks to level `0` if `cur_level > 0`, checks literal bounds, checks satisfied/falsified,
and propagates at level `0` via `kissat_assign_at_level` (`0` theorems, `0` `FullMem`). -/
@[expose] def assignUnitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AssignUnitOk F0 F_cur h vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        AssignUnitPost F0 F_cur h h' vs vs' lit ok →
        (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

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

/-- Canonical `5`-row `SpecEntry` table matching `Src.Clause.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩
  , ⟨"kissat_new_binary_clause_impl", [i64, i32, i32], [i64], addBinSpec, true⟩
  , ⟨"kissat_new_binary_clause_raw", [i64, i32, i32], [i64], addBinRawSpec, true⟩
  , ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64], addBinTopSpec, true⟩
  , ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Clause
