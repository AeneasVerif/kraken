/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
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
