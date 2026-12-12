/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound

/-!
# Pure RAT & Full-LRAT Soundness (`LratBytes.Proofs.Lib.RatSound`)

Proves equisatisfiability soundness for pure RAT and RUP/RAT clause addition steps
(`ratExhaustivePure_sound`, `clauseCheckPure_sound`) against `Std.Sat.CNF.exists_sat_add_of_rat`,
along with stream-length helpers for RAT hint scanning.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test

/-! ## 1. Active clause table semantics (`tableToCnf`) -/

/-- The CNF formed by all active (`some lits`) entries of clause table `table`. -/
public noncomputable def tableToCnf (table : List (Option (List (BitVec 64)))) : CNF Nat :=
  table.foldl
    (fun acc opt => match opt with | some lits => acc.add (toClause lits) | none => acc)
    CNF.empty

private theorem mem_foldl_tableToCnf (table : List (Option (List (BitVec 64))))
    (acc : CNF Nat) (c : CNF.Clause Nat) :
    c ∈ table.foldl
      (fun a opt => match opt with | some lits => a.add (toClause lits) | none => a) acc ↔
      c ∈ acc ∨ ∃ lits, some lits ∈ table ∧ toClause lits = c := by
  induction table generalizing acc with
  | nil => simp
  | cons opt tl ih =>
    cases opt with
    | none =>
      simp only [List.foldl_cons, List.mem_cons, ih]
      exact ⟨fun h => h.elim Or.inl fun ⟨l, hm, hc⟩ => Or.inr ⟨l, Or.inr hm, hc⟩,
        fun h => h.elim Or.inl fun ⟨l, hm, hc⟩ =>
          hm.elim (fun h0 => nomatch h0) fun hm' => Or.inr ⟨l, hm', hc⟩⟩
    | some hd =>
      simp only [List.foldl_cons, ih, CNF.mem_add, List.mem_cons, Option.some.injEq]
      constructor
      · rintro ((rfl | hacc) | ⟨l, hm, rfl⟩)
        · exact Or.inr ⟨hd, Or.inl rfl, rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨l, Or.inr hm, rfl⟩
      · rintro (hacc | ⟨l, rfl | hm, rfl⟩)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨l, hm, rfl⟩

public theorem mem_tableToCnf_iff {table : List (Option (List (BitVec 64)))}
    {c : CNF.Clause Nat} :
    c ∈ tableToCnf table ↔ ∃ lits, some lits ∈ table ∧ toClause lits = c := by
  have h := mem_foldl_tableToCnf table CNF.empty c
  simp only [CNF.not_mem_empty, false_or] at h
  exact h

public theorem tableToCnf_entailsClause {table : List (Option (List (BitVec 64)))}
    {i : Nat} {lits : List (BitVec 64)} (h : table[i]? = some (some lits)) :
    CNF.EntailsClause (tableToCnf table) (toClause lits) :=
  CNF.entails_clause_of_mem (mem_tableToCnf_iff.mpr ⟨lits, List.mem_of_getElem? h, rfl⟩)

public theorem tableToCnf_set_none_entails (table : List (Option (List (BitVec 64)))) (did : Nat) :
    (tableToCnf table).Entails (tableToCnf (table.set did none)) := by
  apply CNF.entails_of_all_mem
  intro c hc
  obtain ⟨lits, hmem, rfl⟩ := mem_tableToCnf_iff.mp hc
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
  have hlt : j < table.length := by simpa using hj
  by_cases hjd : j = did
  · subst hjd; rw [List.getElem_set_self (by simpa using hlt)] at hj_eq; cases hj_eq
  · rw [List.getElem_set_ne (Ne.symm hjd) (by simpa using hlt)] at hj_eq
    exact mem_tableToCnf_iff.mpr ⟨lits, hj_eq ▸ List.getElem_mem hlt, rfl⟩

public theorem tableToCnf_set_some_entails {table : List (Option (List (BitVec 64)))} (id : Nat)
    (clits : List (BitVec 64)) :
    ((tableToCnf table).add (toClause clits)).Entails (tableToCnf (table.set id (some clits))) := by
  apply CNF.entails_of_all_mem
  intro c hc
  obtain ⟨lits, hmem, rfl⟩ := mem_tableToCnf_iff.mp hc
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
  have hlt : j < table.length := by simpa using hj
  by_cases hji : j = id
  · subst hji; rw [List.getElem_set_self (by simpa using hlt)] at hj_eq
    cases hj_eq; exact CNF.mem_add.mpr (Or.inl rfl)
  · rw [List.getElem_set_ne (Ne.symm hji) (by simpa using hlt)] at hj_eq
    exact CNF.mem_add.mpr
      (Or.inr (mem_tableToCnf_iff.mpr ⟨lits, hj_eq ▸ List.getElem_mem hlt, rfl⟩))

private theorem mem_foldl_clauses (clauses : List (List (BitVec 64))) (acc : CNF Nat)
    (c : CNF.Clause Nat) :
    c ∈ clauses.foldl (fun a ls => a.add (toClause ls)) acc ↔
      c ∈ acc ∨ ∃ ls ∈ clauses, toClause ls = c := by
  induction clauses generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, CNF.mem_add, List.mem_cons]
    constructor
    · rintro ((rfl | hacc) | ⟨ls, hm, rfl⟩)
      · exact Or.inr ⟨hd, Or.inl rfl, rfl⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨ls, Or.inr hm, rfl⟩
    · rintro (hacc | ⟨ls, rfl | hm, rfl⟩)
      · exact Or.inl (Or.inr hacc)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨ls, hm, rfl⟩

public theorem initClauseTable_entails (cap : Nat) (clauses : List (List (BitVec 64))) :
    (clauses.foldl (fun acc ls => acc.add (toClause ls)) CNF.empty).Entails
      (tableToCnf (initClauseTable cap clauses)) := by
  apply CNF.entails_of_all_mem
  intro c hc
  obtain ⟨lits, hmem, rfl⟩ := mem_tableToCnf_iff.mp hc
  unfold initClauseTable at hmem
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_replicate, Option.some.injEq] at hmem
  rcases hmem with hnil | ⟨⟨cl, hcl, rfl⟩ | ⟨_, hnone⟩⟩
  · cases hnil
  · exact (mem_foldl_clauses clauses CNF.empty (toClause cl)).mpr (Or.inr ⟨cl, hcl, rfl⟩)
  · cases hnone

/-! ## 2. `rfl` step equations & stream-length helpers (avoiding `.eq_def` bloat) -/

private theorem hintHasNegAux_succ (fuel target : Nat) (bs : List UInt8) :
    hintHasNegAux (fuel + 1) target bs =
      match readLeb128Pure bs with
      | none => false
      | some (0, _) => false
      | some (u, bs') => if u == target then true else hintHasNegAux fuel target bs' := rfl

private theorem ratSubRupAux_succ (fuel mv cap : Nat)
    (table : List (Option (List (BitVec 64)))) (vals : List (BitVec 64))
    (trailLen : Nat) (bs : List UInt8) :
    ratSubRupAux (fuel + 1) mv cap table vals trailLen bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, _) => none
      | some (u, bs') =>
        if u % 2 != 0 then none
        else
          let aid := u / 2
          if aid < cap then
            match table[aid]? with
            | some (some alits) =>
              match rupInnerPure mv alits 0 vals trailLen with
              | none => none
              | some (unit, vals', trailLen') =>
                if unit != 0 then ratSubRupAux fuel mv cap table vals' trailLen' bs'
                else some bs'
            | _ => none
          else none := rfl

private theorem ratLoopAux_succ (fuel mv cap : Nat) (pivot : BitVec 64)
    (table : List (Option (List (BitVec 64)))) (baseVals : List (BitVec 64))
    (btl : Nat) (bsStart bs : List UInt8) :
    ratLoopAux (fuel + 1) mv cap pivot table baseVals btl bsStart bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') =>
        if ratExhaustivePure cap (-pivot) table bsStart then some bs' else none
      | some (u, bs') =>
        if u % 2 == 0 then
          if u / 2 < cap then
            match table[u / 2]? with
            | some (some _) => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs'
            | _ => none
          else none
        else
          if u / 2 < cap then
            match table[u / 2]? with
            | some (some dlits) =>
              match ratExtendPure mv (-pivot) dlits baseVals btl with
              | .fail => none
              | .taut => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs'
              | .ok extVals extLen =>
                match ratSubRupAux (bs'.length + 1) mv cap table extVals extLen bs' with
                | none => none
                | some bs'' => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs''
            | _ => none
          else none := rfl

private theorem consumeHintsAux_succ (fuel id : Nat)
    (table : List (Option (List (BitVec 64)))) (bs : List UInt8) :
    consumeHintsAux (fuel + 1) id table bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') => some bs'
      | some (u, bs') =>
        if u % 2 != 0 then none
        else if u / 2 < id then
          match table[u / 2]? with
          | some (some _) => consumeHintsAux fuel id table bs'
          | _ => none
        else none := rfl

private theorem clausePhase2Aux_succ (fuel mv id : Nat) (clits : List (BitVec 64))
    (table : List (Option (List (BitVec 64)))) (vals : List (BitVec 64))
    (tl : Nat) (allowEmpty : Bool) (bs : List UInt8) :
    clausePhase2Aux (fuel + 1) mv id clits table vals tl allowEmpty bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') =>
        if allowEmpty then
          match clits with
          | [] => none
          | pivot :: _ =>
            if ratExhaustivePure table.length (-pivot) table bs then some bs' else none
        else none
      | some (u, bs') =>
        if u % 2 != 0 then
          match clits with
          | [] => none
          | pivot :: _ => ratCheckPure mv table.length pivot table vals tl bs
        else if u / 2 < id then
          match table[u / 2]? with
          | some (some alits) =>
            match rupInnerPure mv alits 0 vals tl with
            | none => none
            | some (unit, vals', tl') =>
              if unit != 0 then clausePhase2Aux fuel mv id clits table vals' tl' false bs'
              else consumeHintsPure id table bs'
          | _ => none
        else none := rfl

private theorem ratExtendPure_nil (mv : Nat) (negPivot : BitVec 64)
    (vals : List (BitVec 64)) (trailLen : Nat) :
    ratExtendPure mv negPivot [] vals trailLen = .ok vals trailLen := rfl

private theorem ratExtendPure_cons (mv : Nat) (negPivot lit : BitVec 64)
    (lits vals : List (BitVec 64)) (trailLen : Nat) :
    ratExtendPure mv negPivot (lit :: lits) vals trailLen =
      if lit == negPivot then ratExtendPure mv negPivot lits vals trailLen
      else
        let idx := (bvAbs lit).toNat
        let val := evalAssignedLit (vals.getD idx 0) lit
        if val.slt 0 then ratExtendPure mv negPivot lits vals trailLen
        else if (0 : BitVec 64).slt val then .taut
        else if trailLen == mv + 1 then .fail
        else ratExtendPure mv negPivot lits (vals.set idx (bvSignByte (-lit))) (trailLen + 1) :=
  rfl

private theorem clauseContainsPure_iff {lit : BitVec 64} {alits : List (BitVec 64)} :
    clauseContainsPure lit alits = true ↔ lit ∈ alits := by
  induction alits with
  | nil => simp [clauseContainsPure]
  | cons hd tl ih =>
    simp only [clauseContainsPure, List.mem_cons]
    by_cases heq : hd = lit
    · subst heq; simp
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, ih, Ne.symm heq, false_or]

private theorem hintHasNegAux_fuel_irrel {f1 f2 target : Nat} {bs : List UInt8}
    (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    hintHasNegAux f1 target bs = hintHasNegAux f2 target bs := by
  induction f1 generalizing f2 bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      rw [hintHasNegAux_succ, hintHasNegAux_succ]
      rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩
      · rfl
      · rfl
      · have hlt := (readLeb128Pure_some hleb).2.1
        change (if u_pred + 1 == target then true else hintHasNegAux f1 target bs') =
          if u_pred + 1 == target then true else hintHasNegAux f2 target bs'
        by_cases hu : (u_pred + 1 == target) = true <;>
          simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) (by omega)

public theorem hintHasNegPure_of_read_zero {target : Nat} {bs bs' : List UInt8}
    (h : readLeb128Pure bs = some (0, bs')) : hintHasNegPure target bs = false := by
  unfold hintHasNegPure; rw [hintHasNegAux_succ, h]; rfl

public theorem hintHasNegPure_step {target u : Nat} {bs bs' : List UInt8}
    (h : readLeb128Pure bs = some (u, bs')) (h0 : u ≠ 0) (hne : u ≠ target) :
    hintHasNegPure target bs = hintHasNegPure target bs' := by
  rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨u_pred, rfl⟩
  have hlt := (readLeb128Pure_some h).2.1
  rw [hintHasNegPure, hintHasNegPure, hintHasNegAux_succ, h]
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact hintHasNegAux_fuel_irrel (by omega) (by omega)

public theorem hintHasNegPure_head {u : Nat} {bs bs' : List UInt8}
    (h : readLeb128Pure bs = some (u, bs')) (h0 : u ≠ 0) :
    hintHasNegPure u bs = true := by
  rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨u_pred, rfl⟩
  unfold hintHasNegPure; rw [hintHasNegAux_succ, h]; simp only [beq_self_eq_true, ↓reduceIte]

private theorem ratSubRupAux_lt {fuel mv cap : Nat} {table : List (Option (List (BitVec 64)))}
    {vals : List (BitVec 64)} {tl : Nat} {bs bs' : List UInt8}
    (h : ratSubRupAux fuel mv cap table vals tl bs = some bs') : bs'.length < bs.length := by
  induction fuel generalizing vals tl bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [ratSubRupAux_succ, hleb] at h
    · nomatch h
    · nomatch h
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      dsimp only at h
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases haid : (u_pred + 1) / 2 < cap <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          rcases hin : rupInnerPure mv alits 0 vals tl with _ | ⟨unit, vals', tl'⟩ <;>
            rw [hin] at h <;> first | cases h | dsimp only at h
          by_cases hu : (unit != 0) = true <;> simp only [hu, ↓reduceIte] at h
          · exact Nat.lt_trans (ih h) hlt1
          · cases h; exact hlt1
        · cases h

private theorem ratSubRupAux_preserves_odd_hint {fuel mv cap : Nat}
    {table : List (Option (List (BitVec 64)))} {vals : List (BitVec 64)}
    {tl : Nat} {bs bs_out : List UInt8}
    (h : ratSubRupAux fuel mv cap table vals tl bs = some bs_out) :
    ∀ {k : Nat}, hintHasNegPure (2 * k + 1) bs = hintHasNegPure (2 * k + 1) bs_out := by
  intro k
  induction fuel generalizing vals tl bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [ratSubRupAux_succ, hleb] at h
    · nomatch h
    · nomatch h
    · dsimp only at h
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · have heven : u_pred + 1 ≠ 2 * k + 1 := by
          simp only [bne_iff_ne, ne_eq] at hodd; omega
        have hstep := hintHasNegPure_step hleb (Nat.succ_ne_zero _) heven
        by_cases haid : (u_pred + 1) / 2 < cap <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          rcases hin : rupInnerPure mv alits 0 vals tl with _ | ⟨unit, vals', tl'⟩ <;>
            rw [hin] at h <;> first | cases h | dsimp only at h
          by_cases hu : (unit != 0) = true <;> simp only [hu, ↓reduceIte] at h
          · exact hstep.trans (ih h)
          · cases h; exact hstep
        · cases h

private theorem ratLoopAux_lt {fuel mv cap : Nat} {pivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {baseVals : List (BitVec 64)} {btl : Nat}
    {bsStart bs bs' : List UInt8}
    (h : ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs = some bs') :
    bs'.length < bs.length := by
  induction fuel generalizing bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [ratLoopAux_succ, hleb] at h
    · nomatch h
    · by_cases hexh : ratExhaustivePure cap (-pivot) table bsStart = true <;>
        simp only [hexh, Bool.false_eq_true, ↓reduceIte] at h
      · cases h; exact (readLeb128Pure_some hleb).2.1
      · cases h
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      by_cases heven : ((u_pred + 1) % 2 == 0) = true <;>
        simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
      · by_cases haid : (u_pred + 1) / 2 < cap <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | _ <;>
            rw [htbl] at h <;> first | cases h | exact Nat.lt_trans (ih h) hlt1
        · cases h
      · by_cases hrid : (u_pred + 1) / 2 < cap <;> simp only [hrid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | dlits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          cases hext : ratExtendPure mv (-pivot) dlits baseVals btl <;>
            rw [hext] at h <;> dsimp only at h
          · cases h
          · exact Nat.lt_trans (ih h) hlt1
          · rcases hsub : ratSubRupAux (bs1.length + 1) mv cap table _ _ bs1 with _ | bs2 <;>
              rw [hsub] at h <;> first | cases h | dsimp only at h
            exact Nat.lt_trans (ih h) (Nat.lt_trans (ratSubRupAux_lt hsub) hlt1)
        · cases h

private theorem consumeHintsAux_lt_local {fuel id : Nat} {table : List (Option (List (BitVec 64)))}
    {bs bs' : List UInt8} (h : consumeHintsAux fuel id table bs = some bs') :
    bs'.length < bs.length := by
  induction fuel generalizing bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hl : readLeb128Pure bs with _ | ⟨_ | up, b1⟩ <;>
      rw [consumeHintsAux_succ, hl] at h
    · nomatch h
    · cases h; exact (readLeb128Pure_some hl).2.1
    · have hl1 := (readLeb128Pure_some hl).2.1
      by_cases hodd : ((up + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases haid : (up + 1) / 2 < id <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(up + 1) / 2]? with _ | _ | _ <;>
            rw [htbl] at h <;> first | cases h | exact Nat.lt_trans (ih h) hl1
        · cases h

private theorem clausePhase2Aux_lt {fuel mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {vals : List (BitVec 64)} {tl : Nat}
    {allowEmpty : Bool} {bs bs' : List UInt8}
    (h : clausePhase2Aux fuel mv id clits table vals tl allowEmpty bs = some bs') :
    bs'.length < bs.length := by
  induction fuel generalizing vals tl allowEmpty bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [clausePhase2Aux_succ, hleb] at h
    · nomatch h
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      cases allowEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · cases h
      · cases clits with
        | nil => cases h
        | cons pivot _ =>
          by_cases hexh : ratExhaustivePure table.length (-pivot) table bs = true <;>
            simp only [hexh, Bool.false_eq_true, ↓reduceIte] at h
          · cases h; exact hlt1
          · cases h
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases clits with
        | nil => cases h
        | cons pivot _ => exact ratLoopAux_lt h
      · by_cases haid : (u_pred + 1) / 2 < id <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          rcases hin : rupInnerPure mv alits 0 vals tl with _ | ⟨unit, vals', tl'⟩ <;>
            rw [hin] at h <;> first | cases h | dsimp only at h
          by_cases hu : (unit != 0) = true <;> simp only [hu, ↓reduceIte] at h
          · exact Nat.lt_trans (ih h) hlt1
          · exact Nat.lt_trans (consumeHintsAux_lt_local h) hlt1
        · cases h

public theorem clauseCheckPure_lt {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8}
    (h : clauseCheckPure mv id clits table bs = some bs') : bs'.length < bs.length := by
  unfold clauseCheckPure at h
  cases hp : rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 <;> rw [hp] at h
  · nomatch h
  · exact consumeHintsAux_lt_local h
  · exact clausePhase2Aux_lt h

/-! ## 3. Semantic RAT soundness proofs -/

private theorem ratExhaustiveAux_sound {cap : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8} :
    ∀ (rem k : Nat), rem = cap - k →
      ratExhaustiveAux cap negPivot table bs k = true →
      ∀ j, k ≤ j → j < cap → ∀ alits, table[j]? = some (some alits) →
        negPivot ∈ alits → hintHasNegPure (2 * j + 1) bs = true
  | 0, k, hrem, _, j, hkj, hjcap, _, _, _ => by omega
  | rem + 1, k, hrem, hk, j, hkj, hjcap, alits, htbl, hmem => by
    have hkcap : k < cap := by omega
    rw [ratExhaustiveAux] at hk
    simp only [hkcap, ↓reduceDIte] at hk
    rcases Nat.eq_or_lt_of_le hkj with rfl | hgt
    · simp only [htbl, clauseContainsPure_iff.mpr hmem, ↓reduceIte] at hk
      split at hk <;> first | assumption | contradiction
    · have ih_ok : ratExhaustiveAux cap negPivot table bs (k + 1) = true := by
        rcases htblk : table[k]? with _ | _ | klits
        · simpa [htblk] using hk
        · simpa [htblk] using hk
        · simp only [htblk] at hk
          by_cases hc : clauseContainsPure negPivot klits = true
          · simp only [hc, ↓reduceIte] at hk
            by_cases hh : hintHasNegPure (2 * k + 1) bs = true
            · simpa [hh] using hk
            · simp [hh] at hk
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hk; exact hk
      exact ratExhaustiveAux_sound rem (k + 1) (by omega) ih_ok j hgt hjcap alits htbl hmem

public theorem ratExhaustivePure_sound {cap : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8}
    (h : ratExhaustivePure cap negPivot table bs = true) :
    ∀ j, 1 ≤ j → j < cap → ∀ alits, table[j]? = some (some alits) →
      negPivot ∈ alits → hintHasNegPure (2 * j + 1) bs = true :=
  ratExhaustiveAux_sound (cap - 1) 1 rfl h

private theorem assign_sat_of_entails_base {F : CNF Nat} {clits dlits : List (BitVec 64)}
    {pivot : BitVec 64} {initAssign baseAssign : Assignment}
    (hinit : ∀ x : Literal Nat, x ∈ toClause clits ↔ initAssign.get? x.1 = some !x.2)
    (hbase : CNF.Entails (F ++ initAssign.toCNF) (F ++ baseAssign.toCNF)) :
    ∀ a, F.Sat a →
      ¬ (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate).Sat a →
      baseAssign.toCNF.Sat a := by
  intro a hF hnsat
  have hnc : ¬ (toClause clits).Sat a := fun hs =>
    hnsat (CNF.Clause.sat_append.mpr (Or.inl hs))
  have hinit_sat : initAssign.toCNF.Sat a := by
    have hneg := isNegationOf_of_iff_falsified hinit
    rw [CNF.isNegationOf_def] at hneg
    exact (hneg a).mpr hnc
  have he := (CNF.entails_def (F ++ initAssign.toCNF) (F ++ baseAssign.toCNF)).mp hbase a
    (CNF.sat_append.mpr ⟨hF, hinit_sat⟩)
  exact (CNF.sat_append.mp he).2

private theorem ratExtendPure_loop_sound {mv : Nat} {pivot : BitVec 64}
    {clits dlits : List (BitVec 64)} {F : CNF Nat}
    (hpiv : IsValidLit mv pivot) (hdlits : ∀ x ∈ dlits, IsValidLit mv x) :
    ∀ (rem i : Nat) (curAssign : Assignment) (trailLen : Nat),
      i ≤ dlits.length → rem = dlits.length - i →
      (∀ a, F.Sat a →
        ¬ (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate).Sat a →
        curAssign.toCNF.Sat a) →
      (ratExtendPure mv (-pivot) (dlits.drop i) (assignBytes mv curAssign) trailLen = .taut →
        CNF.EntailsClause F (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate)) ∧
      (∀ vals' len',
        ratExtendPure mv (-pivot) (dlits.drop i) (assignBytes mv curAssign) trailLen =
          .ok vals' len' →
        ∃ extAssign, vals' = assignBytes mv extAssign ∧
          ∀ a, F.Sat a →
            ¬ (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate).Sat a →
            extAssign.toCNF.Sat a)
  | 0, i, curAssign, trailLen, hi, hrem, hinv => by
    obtain rfl : i = dlits.length := by omega
    rw [List.drop_length, ratExtendPure_nil]
    exact ⟨(fun h => nomatch h), fun vals' len' h => by
      injection h with hv _; subst hv; exact ⟨curAssign, rfl, hinv⟩⟩
  | rem + 1, i, curAssign, trailLen, _, hrem, hinv => by
    have hlt : i < dlits.length := by omega
    have hlit : IsValidLit mv dlits[i] := hdlits dlits[i] (List.getElem_mem hlt)
    rw [List.drop_eq_getElem_cons hlt, ratExtendPure_cons]; dsimp only
    by_cases hnp : dlits[i] = -pivot
    · simp only [hnp, beq_self_eq_true, ↓reduceIte]
      exact ratExtendPure_loop_sound hpiv hdlits rem (i + 1) curAssign trailLen hlt
        (by omega) hinv
    · simp only [beq_false_of_ne hnp, Bool.false_eq_true, ↓reduceIte,
        assignBytes_getD curAssign hlit]
      have hcases := evalAssignedLit_cases curAssign hlit
      have hmem_ext : toLiteral dlits[i] ∈
          toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate := by
        rw [CNF.Clause.mem_append]; right
        rw [CNF.Clause.mem_erase_iff]
        refine ⟨fun heq => hnp (toLiteral_inj.mp (by rw [toLiteral_neg hpiv]; exact heq.symm)), ?_⟩
        rw [← CNF.Clause.mem_literals_iff, literals_toClause]
        exact List.mem_map_of_mem (List.getElem_mem hlt)
      cases hneg : (evalAssignedLit (assignByte curAssign (toLiteral dlits[i]).1) dlits[i]).slt 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let eval := evalAssignedLit (assignByte curAssign (toLiteral dlits[i]).1) dlits[i]
        cases hpos : (0 : BitVec 64).slt eval <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · cases hfull : (trailLen == mv + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [show (bvAbs dlits[i]).toNat = (toLiteral (-dlits[i])).1 by
                  simp [toLiteral, bvAbs_neg hlit],
                assignBytes_set_insert mv curAssign (isValidLit_neg hlit)]
            refine ratExtendPure_loop_sound hpiv hdlits rem (i + 1)
              (curAssign.insert (toLiteral (-dlits[i])).1 (toLiteral (-dlits[i])).2)
              (trailLen + 1) hlt (by omega) ?_
            intro a hF hnsat
            have hcur := hinv a hF hnsat
            rw [Assignment.sat_toCNF_iff] at hcur ⊢
            intro atom pol hget
            by_cases ha : (toLiteral (-dlits[i])).1 = atom
            · subst ha
              rw [Assignment.get?_insert_of_eq rfl] at hget
              obtain rfl : pol = (toLiteral (-dlits[i])).2 := (Option.some.inj hget).symm
              rw [toLiteral_neg hlit]
              exact Classical.byContradiction fun heqa =>
                hnsat (CNF.Clause.sat_of_mem_of_eq hmem_ext (by
                  cases hb : (toLiteral dlits[i]).2 <;> simp_all))
            · rw [Assignment.get?_insert_of_ne ha] at hget
              exact hcur atom pol hget
          · exact ⟨(fun h => nomatch h), fun _ _ h => nomatch h⟩
        · have hget_pos := hcases.2.1 ⟨hneg, hpos⟩
          refine ⟨fun _ => ?_, fun _ _ h => nomatch h⟩
          rw [CNF.entails_clause_def]; intro a hF
          exact Classical.byContradiction fun hnsat =>
            hnsat (CNF.Clause.sat_of_mem_of_eq hmem_ext
              ((Assignment.sat_toCNF_iff a).mp (hinv a hF hnsat) _ _ hget_pos))
      · simp only [↓reduceIte]
        exact ratExtendPure_loop_sound hpiv hdlits rem (i + 1) curAssign trailLen hlt
          (by omega) hinv

private theorem ratSubRupAux_sound {mv cap : Nat} {table : List (Option (List (BitVec 64)))}
    {F : CNF Nat} {extAssign : Assignment}
    (htable : ∀ aid < cap, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) :
    ∀ (fuel : Nat) (curAssign : Assignment) (trailLen : Nat) (bs bs_out : List UInt8),
      CNF.Entails (F ++ extAssign.toCNF) (F ++ curAssign.toCNF) →
      ratSubRupAux fuel mv cap table (assignBytes mv curAssign) trailLen bs = some bs_out →
      CNF.Unsat (F ++ extAssign.toCNF)
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, curAssign, trailLen, bs, bs_out, hent, h => by
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩ <;>
      rw [ratSubRupAux_succ, hleb] at h
    · nomatch h
    · nomatch h
    · dsimp only at h
      cases hodd : ((u_pred + 1) % 2 != 0) <;> simp only [hodd, Bool.false_eq_true, ↓reduceIte] at h
      · by_cases haid : (u_pred + 1) / 2 < cap <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          obtain ⟨halits_valid, halits_ent⟩ := htable ((u_pred + 1) / 2) haid alits htbl
          rcases hinner : rupInnerPure mv alits 0 (assignBytes mv curAssign) trailLen with
            _ | ⟨unit, vals', trailLen'⟩
          · rw [hinner] at h; nomatch h
          rw [hinner] at h; dsimp only at h
          rcases rupInnerPure_loop_sound halits_valid halits_ent hent alits.length 0 0 curAssign
              trailLen unit vals' trailLen' (Nat.zero_le _) (by simp)
              (innerSt_init mv alits curAssign)
              (by simpa using hinner) with ⟨_, hunsat⟩ | ⟨hu_t, assign', rfl, hent'⟩
          · exact hunsat
          · simp only [hu_t, ↓reduceIte] at h
            exact ratSubRupAux_sound htable fuel assign' trailLen' bs' bs_out hent' h
        · cases h
      · cases h

private theorem entailsClause_of_ratBranch {F : CNF Nat} {c : CNF.Clause Nat}
    {extAssign : Assignment}
    (hinv : ∀ a, F.Sat a → ¬ c.Sat a → extAssign.toCNF.Sat a)
    (hunsat : CNF.Unsat (F ++ extAssign.toCNF)) : CNF.EntailsClause F c := by
  rw [CNF.entails_clause_def]; intro a hF
  exact Classical.byContradiction fun hnc =>
    (CNF.unsat_iff_not_sat.mp hunsat) a (CNF.sat_append.mpr ⟨hF, hinv a hF hnc⟩)

private theorem ratLoopAux_sound {mv cap : Nat} {pivot : BitVec 64}
    {clits : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {F : CNF Nat} {initAssign baseAssign : Assignment}
    (hpiv : IsValidLit mv pivot)
    (hinit : ∀ x : Literal Nat, x ∈ toClause clits ↔ initAssign.get? x.1 = some !x.2)
    (hbase_ent : CNF.Entails (F ++ initAssign.toCNF) (F ++ baseAssign.toCNF))
    (htable : ∀ aid < cap, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) :
    ∀ (fuel : Nat) (baseTrailLen : Nat) (bsStart bs bs_out : List UInt8),
      ratLoopAux fuel mv cap pivot table (assignBytes mv baseAssign) baseTrailLen bsStart bs =
        some bs_out →
      ratExhaustivePure cap (-pivot) table bsStart = true ∧
      ∀ k < cap, hintHasNegPure (2 * k + 1) bs = true →
        ∃ dlits, table[k]? = some (some dlits) ∧
          CNF.EntailsClause F (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate)
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, btl, bsStart, bs, bs_out, h => by
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩ <;>
      rw [ratLoopAux_succ, hleb] at h
    · nomatch h
    · by_cases hexh : ratExhaustivePure cap (-pivot) table bsStart = true <;>
        simp only [hexh, Bool.false_eq_true, ↓reduceIte] at h
      · refine ⟨hexh, fun k _ hh => by rw [hintHasNegPure_of_read_zero hleb] at hh; cases hh⟩
      · cases h
    · by_cases heven : ((u_pred + 1) % 2 == 0) = true <;>
        simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
      · split at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          obtain ⟨hexh, htail⟩ := ratLoopAux_sound hpiv hinit hbase_ent htable fuel btl bsStart bs'
            bs_out h
          refine ⟨hexh, fun k hkcap hmem => ?_⟩
          have hne : u_pred + 1 ≠ 2 * k + 1 := by
            simp only [beq_iff_eq] at heven; omega
          rw [hintHasNegPure_step hleb (Nat.succ_ne_zero _) hne] at hmem
          exact htail k hkcap hmem
        · cases h
      · by_cases hrid : (u_pred + 1) / 2 < cap <;> simp only [hrid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | dlits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          obtain ⟨hdlits, _⟩ := htable ((u_pred + 1) / 2) hrid dlits htbl
          have hext_s := ratExtendPure_loop_sound hpiv hdlits dlits.length 0 baseAssign btl
            (Nat.zero_le _) (by simp) (assign_sat_of_entails_base hinit hbase_ent)
          rw [List.drop_zero] at hext_s
          have hrid_ent : CNF.EntailsClause F
              (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate) ∧
              ∃ bs_next, (ratLoopAux fuel mv cap pivot table (assignBytes mv baseAssign)
                  btl bsStart bs_next = some bs_out) ∧
                (∀ k, hintHasNegPure (2 * k + 1) bs' =
                  hintHasNegPure (2 * k + 1) bs_next) := by
            cases hext : ratExtendPure mv (-pivot) dlits (assignBytes mv baseAssign) btl <;>
              rw [hext] at h <;> dsimp only at h
            · cases h
            · exact ⟨hext_s.1 hext, bs', h, fun _ => rfl⟩
            · obtain ⟨extAssign, rfl, hinv'⟩ := hext_s.2 _ _ hext
              rcases hsub : ratSubRupAux (bs'.length + 1) mv cap table
                  (assignBytes mv extAssign) _ bs' with _ | bs''
              · rw [hsub] at h; cases h
              · rw [hsub] at h; dsimp only at h
                have hunsat := ratSubRupAux_sound htable (bs'.length + 1) extAssign _ bs' bs''
                  (CNF.entails_refl _) hsub
                exact ⟨entailsClause_of_ratBranch hinv' hunsat, bs'', h,
                  fun k => ratSubRupAux_preserves_odd_hint hsub⟩
          obtain ⟨hcur_ent, bs_next, hrec, hpres⟩ := hrid_ent
          obtain ⟨hexh, htail⟩ :=
            ratLoopAux_sound hpiv hinit hbase_ent htable fuel btl bsStart bs_next bs_out hrec
          refine ⟨hexh, fun k hkcap hmem => ?_⟩
          by_cases heq_u : u_pred + 1 = 2 * k + 1
          · obtain rfl : k = (u_pred + 1) / 2 := by omega
            exact ⟨dlits, htbl, hcur_ent⟩
          · rw [hintHasNegPure_step hleb (Nat.succ_ne_zero _) heq_u, hpres] at hmem
            exact htail k hkcap hmem
        · cases h

private theorem exists_sat_add_of_rat_check {mv : Nat} {pivot : BitVec 64}
    {clits : List (BitVec 64)} {table : List (Option (List (BitVec 64)))} {F : CNF Nat}
    {bsStart : List UInt8}
    (hpiv_valid : IsValidLit mv pivot)
    (hpiv_mem : pivot ∈ clits)
    (ht0 : ∀ alits, table[0]? ≠ some (some alits))
    (hmemF : ∀ c' ∈ F, ∃ aid < table.length, ∃ dlits,
      table[aid]? = some (some dlits) ∧ toClause dlits = c')
    (hexh : ratExhaustivePure table.length (-pivot) table bsStart = true)
    (hall : ∀ k < table.length, hintHasNegPure (2 * k + 1) bsStart = true →
      ∃ dlits, table[k]? = some (some dlits) ∧
        CNF.EntailsClause F (toClause clits ++ (toClause dlits).erase (toLiteral pivot).negate)) :
    ∀ a, F.Sat a → ∃ a', (F.add (toClause clits)).Sat a' := by
  refine CNF.exists_sat_add_of_rat (l := toLiteral pivot) ?_ ?_
  · rw [← CNF.Clause.mem_literals_iff, literals_toClause]
    exact List.mem_map_of_mem hpiv_mem
  · intro c' hc' hneg
    obtain ⟨aid, haid_lt, dlits, htbl, rfl⟩ := hmemF c' hc'
    have hpos : 1 ≤ aid := by
      rcases Nat.eq_zero_or_pos aid with rfl | hpos
      · exact absurd htbl (ht0 dlits)
      · exact hpos
    have hmem_neg : -pivot ∈ dlits := by
      rw [← CNF.Clause.mem_literals_iff, literals_toClause, List.mem_map] at hneg
      obtain ⟨x, hx, hxeq⟩ := hneg
      have hlit_eq : toLiteral x = toLiteral (-pivot) := by
        rw [hxeq]; simp [Literal.negate, toLiteral_neg hpiv_valid]
      exact (toLiteral_inj.mp hlit_eq) ▸ hx
    have hhint := ratExhaustivePure_sound hexh aid hpos haid_lt dlits htbl hmem_neg
    obtain ⟨dlits', htbl', hent⟩ := hall aid haid_lt hhint
    rw [htbl] at htbl'; cases htbl'; exact hent

private theorem clausePhase2Aux_sound {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {F : CNF Nat} {initAssign : Assignment}
    (hclits : ∀ x ∈ clits, IsValidLit mv x)
    (hinit : ∀ x : Literal Nat, x ∈ toClause clits ↔ initAssign.get? x.1 = some !x.2)
    (ht0 : ∀ alits, table[0]? ≠ some (some alits))
    (htable : ∀ aid < table.length, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits))
    (hmemF : ∀ c' ∈ F, ∃ aid < table.length, ∃ dlits,
      table[aid]? = some (some dlits) ∧ toClause dlits = c')
    (hid : id ≤ table.length) :
    ∀ (fuel : Nat) (curAssign : Assignment) (trailLen : Nat) (allowEmpty : Bool)
      (bs bs_out : List UInt8),
      CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF) →
      clausePhase2Aux fuel mv id clits table (assignBytes mv curAssign) trailLen allowEmpty bs =
        some bs_out →
      ∀ a, F.Sat a → ∃ a', (F.add (toClause clits)).Sat a'
  | 0, _, _, _, _, _, _, hp2 => nomatch hp2
  | fuel + 1, curAssign, trailLen, allowEmpty, bs, bs_out, hent, hp2 => by
    have sat_of_rup : CNF.Unsat (F ++ initAssign.toCNF) →
        ∀ a, F.Sat a → ∃ a', (F.add (toClause clits)).Sat a' := by
      intro hunsat a ha
      have hent_cl := entailsClause_of_unsat_of_iff_falsified hinit hunsat
      have hsat_cl := CNF.entails_clause_def.mp hent_cl a ha
      exact ⟨a, by simp [CNF.sat_def, CNF.eval_add,
        (CNF.sat_def a F).mp ha, (CNF.Clause.sat_def a (toClause clits)).mp hsat_cl]⟩
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩ <;>
      rw [clausePhase2Aux_succ, hleb] at hp2
    · nomatch hp2
    · cases allowEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp2
      · cases hp2
      · cases clits with
        | nil => cases hp2
        | cons pivot tl =>
          by_cases hexh : ratExhaustivePure table.length (-pivot) table bs = true <;>
            simp only [hexh, Bool.false_eq_true, ↓reduceIte] at hp2
          · refine exists_sat_add_of_rat_check (hclits pivot (List.mem_cons_self))
              List.mem_cons_self ht0 hmemF hexh (fun k _ hh => by
                rw [hintHasNegPure_of_read_zero hleb] at hh; cases hh)
          · cases hp2
    · by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;>
        simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hp2
      · cases clits with
        | nil => cases hp2
        | cons pivot tl =>
          obtain ⟨hexh, hall⟩ := ratLoopAux_sound (hclits pivot (List.mem_cons_self)) hinit hent
            htable (bs.length + 1) trailLen bs bs bs_out hp2
          exact exists_sat_add_of_rat_check (hclits pivot (List.mem_cons_self))
            List.mem_cons_self ht0 hmemF hexh hall
      · by_cases haid : (u_pred + 1) / 2 < id <;> simp only [haid, ↓reduceIte] at hp2
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at hp2 <;> first | cases hp2 | dsimp only at hp2
          obtain ⟨halits_valid, halits_ent⟩ :=
            htable ((u_pred + 1) / 2) (Nat.lt_of_lt_of_le haid hid) alits htbl
          rcases hinner : rupInnerPure mv alits 0 (assignBytes mv curAssign) trailLen with
            _ | ⟨unit, vals', trailLen'⟩
          · rw [hinner] at hp2; nomatch hp2
          rw [hinner] at hp2; dsimp only at hp2
          rcases rupInnerPure_loop_sound halits_valid halits_ent hent alits.length 0 0 curAssign
              trailLen unit vals' trailLen' (Nat.zero_le _) (by simp)
              (innerSt_init mv alits curAssign)
              (by simpa using hinner) with ⟨_, hunsat⟩ | ⟨hu_t, assign', rfl, hent'⟩
          · exact sat_of_rup hunsat
          · simp only [hu_t, ↓reduceIte] at hp2
            exact clausePhase2Aux_sound hclits hinit ht0 htable hmemF hid fuel assign' trailLen'
              false bs' bs_out hent' hp2
        · cases hp2

public abbrev ClauseSoundHyp : Prop :=
  ∀ {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8} {F : CNF Nat},
    mv < dimacsBound → id ≤ table.length → (∀ x ∈ clits, IsValidLit mv x) →
    (∀ alits, table[0]? ≠ some (some alits)) →
    (∀ aid < table.length, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) →
    (∀ c' ∈ F, ∃ aid < table.length, ∃ dlits,
      table[aid]? = some (some dlits) ∧ toClause dlits = c') →
    clauseCheckPure mv id clits table bs = some bs' →
    ∀ a, F.Sat a → ∃ a', (F.add (toClause clits)).Sat a'

public theorem clauseCheckPure_sound : ClauseSoundHyp := by
  intro mv id clits table bs bs' F _hmv hid hclits ht0 htable hmemF hchk
  rw [clauseCheckPure, ← assignBytes_empty mv] at hchk
  have hp1_sound := rupPhase1Pure_loop_sound hclits clits.length 0 Assignment.empty 0
    (Nat.zero_le _) (by simp) (by simp)
  rw [List.drop_zero] at hp1_sound
  cases hp1 : rupPhase1Pure mv clits (assignBytes mv Assignment.empty) 0 with
  | fail => rw [hp1] at hchk; nomatch hchk
  | taut =>
    intro a ha
    have hsat_cl := CNF.entails_clause_def.mp (entailsClause_of_tautology (hp1_sound.1 hp1)) a ha
    exact ⟨a, by simp [CNF.sat_def, CNF.eval_add,
      (CNF.sat_def a F).mp ha, (CNF.Clause.sat_def a (toClause clits)).mp hsat_cl]⟩
  | ok vals trailLen =>
    rw [hp1] at hchk; dsimp only at hchk
    obtain ⟨initAssign, rfl, hiff⟩ := hp1_sound.2 vals trailLen hp1
    exact clausePhase2Aux_sound hclits hiff ht0 htable hmemF hid (bs.length + 1) initAssign
      trailLen true bs bs' (CNF.entails_refl _) hchk

end LeanQbe.T.Examples.LratBytes
