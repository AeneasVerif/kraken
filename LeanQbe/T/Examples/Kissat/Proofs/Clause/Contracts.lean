/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Clause` (`Proofs.Clause.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `5` `Spec.Clause` contracts (`new_clause`,
`new_binary_clause_impl`, `new_binary_clause_raw`, `new_binary_clause`, `assign_unit`)
(`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## 1. `Spec.Clause` Callee `ArrContract`s (`5/5`) -/

/-- Canonical `ArrContract` for `kissat_new_clause(h, len, glue, red)` (`7` arrays). -/
@[expose] public def newClauseC : ArrContract [i64, i32, i32, .bool] [i64] (List (List Nat)) where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := newClauseArrs
  pre  := fun (_, len, _, _, ()) F_cur h vs =>
    NewClauseOk F_cur h vs ∧ NewClauseTmpOk F_cur h vs len
  noop := fun (_, len, _, _, ()) _ _ _ (r, ()) => len.toNat < 2 ∧ r = 0xFFFFFFFF#64
  post := fun (_, len, _, red, ()) F_cur h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧ ¬ (len.toNat < 2) ∧
    if len.toNat = 2 then
      (∃ wlen' wu' nb', h' = newClauseBinHdr h wlen' wu' nb') ∧ NewClauseBinPost F_cur h h' vs vs' r
    else
      (∃ alen' wlen' wu' fred' ni' nr', h' = newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ∧
      NewClauseLargePost F_cur h h' vs vs' len red r

public theorem newClauseC_le : newClauseC.toSpec.Le newClauseSpec := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, ⟨hok, htmp⟩, hm, hNoop, hPost⟩
  dsimp [newClauseC] at hm hNoop hPost
  refine ⟨F_cur, h, vs, R, hok, htmp, hm, ?_⟩
  by_cases hlt2 : len.toNat < 2
  · simp only [hlt2, ↓reduceIte]
    exact hNoop _ ⟨hlt2, rfl⟩
  · simp only [hlt2, ↓reduceIte]
    by_cases heq2 : len.toNat = 2
    · simp only [heq2, ↓reduceIte]
      intro r wlen' wu' nb' vs' m' hpost hm'
      let h' := newClauseBinHdr h wlen' wu' nb'
      have hp_post : newClauseC.post (hp, len, glue, red, ()) F_cur h vs (r, ()) h' vs' := by
        dsimp [newClauseC]
        exact ⟨rfl, hlt2, by simp only [heq2, ↓reduceIte]; exact ⟨⟨wlen', wu', nb', rfl⟩, hpost⟩⟩
      exact hPost (r, ()) h' vs' m' hp_post hm'
    · simp only [heq2, ↓reduceIte]
      intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost hm'
      let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
      have hp_post : newClauseC.post (hp, len, glue, red, ()) F_cur h vs (r, ()) h' vs' := by
        dsimp [newClauseC]
        exact ⟨rfl, hlt2, by
          simp only [heq2, ↓reduceIte]
          exact ⟨⟨alen', wlen', wu', fred', ni', nr', rfl⟩, hpost⟩⟩
      exact hPost (r, ()) h' vs' m' hp_post hm'

arr_contract_bundle! newClauseC for newClauseSpec

/-- Canonical `ArrContract` for `kissat_new_binary_clause_impl(h, a, b)` (`17` arrays). -/
@[expose] public def addBinC : ArrContract [i64, i32, i32] [i64] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := addBinArrs
  pre  := fun (_, a, b, ()) (F0, F_cur) h vs =>
    AddBinOk F0 F_cur h vs ∧
    (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk) ∧
    (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
  post := fun _ (F0, F_cur) h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl',
      h' = addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') ∧
    AddBinPost F0 F_cur h h' vs vs' r

public theorem addBinC_le : addBinC.toSpec.Le addBinSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hok, hmw, hent⟩, hm, _, hPost⟩
  dsimp [addBinC] at hm hPost
  refine ⟨F0, F_cur, h, vs, R, hok, hmw, hent, hm, ?_⟩
  intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' h' hpost hm'
  exact hPost (r, ()) h' vs' m'
    ⟨rfl, ⟨te', unass', unfl', wlen', wu', nb', oom', inc', qsi', qss', qf', ql', hl', rfl⟩,
      hpost⟩ hm'

arr_contract_bundle! addBinC for addBinSpec

/-- Canonical `ArrContract` for `kissat_new_binary_clause(h, a, b)` (`17` arrays). -/
@[expose] public def addBinTopC : ArrContract [i64, i32, i32] [i64] (CNF Nat × List (List Nat)) :=
  addBinC

public theorem addBinTopC_le : addBinTopC.toSpec.Le addBinTopSpec := addBinC_le

arr_contract_bundle! addBinTopC for addBinTopSpec

/-- Canonical `ArrContract` for `kissat_new_binary_clause_raw(h, a, b)` (`5` arrays). -/
@[expose] public def addBinRawC : ArrContract [i64, i32, i32] [i64] (List (List Nat)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := addBinRawArrs
  pre  := fun (_, a, b, ()) F_cur h vs =>
    AddBinRawOk h vs ∧
    (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk) ∧
    (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
  post := fun _ F_cur h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu' nb' oom', h' = addBinRawHdr h wlen' wu' nb' oom') ∧
    AddBinRawPost F_cur h h' vs vs' r

public theorem addBinRawC_le : addBinRawC.toSpec.Le addBinRawSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, ⟨hok, hmw, hent⟩, hm, _, hPost⟩
  dsimp [addBinRawC] at hm hPost
  refine ⟨F_cur, h, vs, R, hok, hmw, hent, hm, ?_⟩
  intro r wlen' wu' nb' oom' vs' m' h' hpost hm'
  exact hPost (r, ()) h' vs' m' ⟨rfl, ⟨wlen', wu', nb', oom', rfl⟩, hpost⟩ hm'

arr_contract_bundle! addBinRawC for addBinRawSpec

/-- Canonical `ArrContract` for `kissat_assign_unit(h, lit)` (`16` arrays). -/
@[expose] public def assignUnitC : ArrContract [i64, i32] [.bool] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, ()) => hp
  arrs := assignUnitArrs
  pre  := fun (_, lit, ()) (F0, F_cur) h vs =>
    AssignUnitOk F0 F_cur h vs ∧
    (lit.toNat < 2 * h.cur_vars.toNat → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
  post := fun (_, lit, ()) (F0, F_cur) h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql',
      h' = assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql') ∧
    AssignUnitPost F0 F_cur h h' vs vs' lit ok

public theorem assignUnitC_le : assignUnitC.toSpec.Le assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hok, hent⟩, hm, _, hPost⟩
  dsimp [assignUnitC] at hm hPost
  refine ⟨F0, F_cur, h, vs, R, hok, hent, hm, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h' hpost hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨rfl, ⟨te', prop', cl', unass', unfl', inc', ta', ba', hl', qsi', qss', qf', ql', rfl⟩,
      hpost⟩ hm'

arr_contract_bundle! assignUnitC for assignUnitSpec

end LeanQbe.T.Examples.Kissat.Proofs.Clause
