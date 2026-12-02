/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsRoundTrip
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound

/-!
# Pure LRAT Checker Stream Bounds & Soundness (`LratBytes.Proofs.Lib.CheckSound`)

Proves stream-length/fuel-irrelevance helpers, `RupSoundHyp`, `runLratCheckBytes_sound_of`,
and `runLratCheckBytes_sound` for full LRAT (RUP + RAT + deletion).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test

/-! ## 1. Pure stream-length, fuel-invariance, and literal-validity lemmas -/

public theorem readLeb128Pure_props {bs : List UInt8} {u : Nat} {bs' : List UInt8}
    (h : readLeb128Pure bs = some (u, bs')) :
    u < 2 ^ 28 ∧ bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  obtain ⟨hu, hlt, k, _, hkle, rfl⟩ := readLeb128Pure_some h; grind

public theorem drop_trans_len {full bs' : List UInt8} {idx : Nat} (hidx : idx ≤ full.length)
    (h : bs' = (full.drop idx).drop ((full.drop idx).length - bs'.length))
    (hlen : bs'.length ≤ (full.drop idx).length) :
    bs' = full.drop (full.length - bs'.length) ∧ full.length - bs'.length ≤ full.length := by
  have hfl : (full.drop idx).length = full.length - idx := List.length_drop
  rw [List.drop_drop] at h; grind

public theorem runLratCheckBytes_lt128 {cnfBytes prfBytes : List UInt8} {work_len : Nat}
    (h : work_len < 128) : runLratCheckBytes cnfBytes prfBytes work_len = false := by
  unfold runLratCheckBytes; simp only [h, ↓reduceIte]

public theorem runLratCheckBytes_hdr_none {cnfBytes prfBytes : List UInt8} {work_len : Nat}
    (h128 : ¬ (work_len < 128)) (hhdr : parseHeader cnfBytes = none) :
    runLratCheckBytes cnfBytes prfBytes work_len = false := by
  unfold runLratCheckBytes; simp only [h128, ↓reduceIte, hhdr]

private theorem readAddLitsAux_lt {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs : List UInt8} {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (h : readAddLitsAux fuel mv poolRem acc bs = some (clits, poolRem', bs')) :
    bs'.length < bs.length := by
  induction fuel generalizing poolRem acc bs with
  | zero => rw [readAddLitsAux.eq_1] at h; nomatch h
  | succ fuel ih =>
    rw [readAddLitsAux.eq_2] at h; split at h; · nomatch h
    split at h
    · nomatch h
    · cases h; exact (readLeb128Pure_props ‹readLeb128Pure bs = some _›).2.1
    · have hlt1 := (readLeb128Pure_props ‹readLeb128Pure bs = some _›).2.1
      dsimp only at h; split at h; · nomatch h
      exact Nat.lt_trans (ih h) hlt1

public theorem readAddLitsPure_lt {mv poolRem : Nat} {bs : List UInt8}
    {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (h : readAddLitsPure mv poolRem bs = some (clits, poolRem', bs')) :
    bs'.length < bs.length := readAddLitsAux_lt h

private theorem consumeHintsAux_lt {fuel id : Nat} {table : List (Option (List (BitVec 64)))}
    {bs bs' : List UInt8} (h : consumeHintsAux fuel id table bs = some bs') :
    bs'.length < bs.length := by
  induction fuel generalizing bs with
  | zero => rw [consumeHintsAux.eq_1] at h; nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [consumeHintsAux.eq_2, hleb] at h
    · nomatch h
    · cases h; exact (readLeb128Pure_props hleb).2.1
    · dsimp only at h; have hlt1 := (readLeb128Pure_props hleb).2.1
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases haid : (u_pred + 1) / 2 < id <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | exact Nat.lt_trans (ih h) hlt1
        · cases h

private theorem rupPhase2Aux_lt {fuel mv id : Nat} {table : List (Option (List (BitVec 64)))}
    {vals : List (BitVec 64)} {tl : Nat} {bs bs' : List UInt8}
    (h : rupPhase2Aux fuel mv id table vals tl bs = some bs') : bs'.length < bs.length := by
  induction fuel generalizing vals tl bs with
  | zero => rw [rupPhase2Aux.eq_1] at h; nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [rupPhase2Aux.eq_2, hleb] at h
    · nomatch h
    · nomatch h
    · dsimp only at h; have hlt1 := (readLeb128Pure_props hleb).2.1
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases haid : (u_pred + 1) / 2 < id <;> simp only [haid, ↓reduceIte] at h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          rcases hin : rupInnerPure mv alits 0 vals tl with _ | ⟨unit, vals', tl'⟩ <;>
            rw [hin] at h <;> first | cases h | dsimp only at h
          by_cases hu : (unit != 0) = true <;> simp only [hu, ↓reduceIte] at h
          · exact Nat.lt_trans (ih h) hlt1
          · exact Nat.lt_trans (consumeHintsAux_lt h) hlt1
        · cases h

public theorem rupCheckPure_lt {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8}
    (h : rupCheckPure mv id clits table bs = some bs') : bs'.length < bs.length := by
  unfold rupCheckPure at h
  cases hp : rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 <;> rw [hp] at h
  · nomatch h
  · exact consumeHintsAux_lt h
  · exact rupPhase2Aux_lt h

public theorem delLoopAux_props {fuel cap : Nat} {table : List (Option (List (BitVec 64)))}
    {bs : List UInt8} {table' : List (Option (List (BitVec 64)))} {bs' : List UInt8}
    (h : delLoopAux fuel cap table bs = some (table', bs')) :
    bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  induction fuel generalizing table bs with
  | zero => rw [delLoopAux.eq_1] at h; nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [delLoopAux.eq_2, hleb] at h
    · nomatch h
    · cases h; exact (readLeb128Pure_props hleb).2
    · dsimp only at h; obtain ⟨_, hlt1, hdrop1⟩ := readLeb128Pure_props hleb
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases hbad : ((u_pred + 1) / 2 == 0 || !decide ((u_pred + 1) / 2 < cap)) = true <;>
          simp only [hbad, ↓reduceIte] at h
        · cases h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | alits <;>
            rw [htbl] at h <;> first | cases h | dsimp only at h
          obtain ⟨hlt2, hdrop2⟩ := ih h
          rw [hdrop1] at hdrop2
          exact ⟨by omega, (drop_trans_len (by omega) hdrop2 (by rw [← hdrop1]; omega)).1⟩

public theorem delLoopAux_fuel_irrel {f1 f2 cap : Nat} {table : List (Option (List (BitVec 64)))}
    {bs : List UInt8} (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    delLoopAux f1 cap table bs = delLoopAux f2 cap table bs := by
  induction f1 generalizing f2 table bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      rcases heq : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
        rw [delLoopAux.eq_2, delLoopAux.eq_2, heq]
      · rfl
      · dsimp only; have hlt1 := (readLeb128Pure_props heq).2.1
        by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;>
          simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : ((u_pred + 1) / 2 == 0 || !decide ((u_pred + 1) / 2 < cap)) = true <;>
          simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        rcases table[(u_pred + 1) / 2]? with _ | _ | _ <;>
          first | rfl | exact ih (by omega) (by omega)

public theorem checkPrfAux_fuel_irrel {f1 f2 mv nc poolRem : Nat}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8}
    (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    checkPrfAux f1 mv nc poolRem table bs = checkPrfAux f2 mv nc poolRem table bs := by
  induction f1 generalizing f2 poolRem table bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases bs with
      | nil => rw [checkPrfAux.eq_2, checkPrfAux.eq_2] <;> omega
      | cons tag bs1 =>
        have hbs1 : bs1.length < f1 ∧ bs1.length < f2 := by simp at hf1 hf2; omega
        rw [checkPrfAux.eq_3, checkPrfAux.eq_3]
        by_cases h97 : (tag == 97) = true <;> simp only [h97, Bool.false_eq_true, ↓reduceIte]
        · rcases heq1 : readLeb128Pure bs1 with _ | ⟨uid, bs2⟩; · rfl
          dsimp only; have hlt1 := (readLeb128Pure_props heq1).2.1
          split; · rfl
          split; · rfl
          rcases table[uid / 2]? with _ | _ | _ <;> try rfl
          dsimp only; rcases heq2 : readAddLitsPure mv poolRem bs2 with _ | ⟨clits, poolRem', bs3⟩
          · rfl
          dsimp only; have hlt2 := readAddLitsPure_lt heq2
          rcases heq3 : clauseCheckPure mv (uid / 2) clits table bs3 with _ | bs4; · rfl
          dsimp only; have hlt3 := clauseCheckPure_lt heq3
          split <;> first | rfl | exact ih (by omega) (by omega)
        · by_cases h100 : (tag == 100) = true <;>
            simp only [h100, Bool.false_eq_true, ↓reduceIte]
          rcases heqd : delLoopAux (bs1.length + 1) table.length table bs1 with _ | ⟨table', bs2⟩
          · rfl
          dsimp only; obtain ⟨hltd, _⟩ := delLoopAux_props heqd; exact ih (by omega) (by omega)

private theorem readAddLitsAux_valid {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs : List UInt8} {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (hmv : mv < dimacsBound) (hacc : ∀ x ∈ acc, IsValidLit mv x)
    (h : readAddLitsAux fuel mv poolRem acc bs = some (clits, poolRem', bs')) :
    ∀ x ∈ clits, IsValidLit mv x := by
  induction fuel generalizing poolRem acc bs with
  | zero => rw [readAddLitsAux.eq_1] at h; nomatch h
  | succ fuel ih =>
    cases hpool : (poolRem == 0)
    · rcases heq : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
        simp only [readAddLitsAux.eq_2, hpool, heq, Bool.false_eq_true, ↓reduceIte] at h
      · nomatch h
      · obtain ⟨rfl, _, _⟩ := Option.some.inj h; exact fun x hx => hacc x (List.mem_reverse.mp hx)
      · obtain ⟨hu, _, _⟩ := readLeb128Pure_props heq
        cases hbad : ((u_pred + 1) / 2 == 0 || mv < (u_pred + 1) / 2)
        · rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hbad
          have hv_valid := isValidLit_decodeZigZag hu (by omega) (by omega) hmv
          exact ih (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hv_valid; exact hacc x hx) h
        · rw [hbad] at h; nomatch h
    · rw [readAddLitsAux.eq_2, hpool] at h; nomatch h

private theorem readAddLitsPure_valid {mv poolRem : Nat} {bs : List UInt8}
    {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (hmv : mv < dimacsBound) (h : readAddLitsPure mv poolRem bs = some (clits, poolRem', bs')) :
    ∀ x ∈ clits, IsValidLit mv x := readAddLitsAux_valid hmv (by simp) h

/-! ## 2. Pure LRAT proof soundness (`runLratCheckBytes_sound_of`, `runLratCheckBytes_sound`) -/

private abbrev TableSound (mv : Nat) (F : CNF Nat)
    (table : List (Option (List (BitVec 64)))) : Prop :=
  ∀ (i : Nat) (lits : List (BitVec 64)), table[i]? = some (some lits) →
    (∀ x ∈ lits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause lits)

private theorem entailsClause_add_mono {F : CNF Nat} {c d : CNF.Clause Nat}
    (h : CNF.EntailsClause F d) : CNF.EntailsClause (F.add c) d := by
  rw [CNF.entails_clause_def] at h ⊢; intro a ha
  rw [CNF.sat_def, CNF.eval_add, Bool.and_eq_true] at ha; exact h a ((CNF.sat_def a F).mpr ha.2)

private theorem entailsClause_add_self (F : CNF Nat) (c : CNF.Clause Nat) :
    CNF.EntailsClause (F.add c) c := by
  rw [CNF.entails_clause_def]; intro a ha
  rw [CNF.sat_def, CNF.eval_add, Bool.and_eq_true] at ha
  exact (CNF.Clause.sat_def a c).mpr ha.1

private theorem foldl_add_entails {clauses : List (List (BitVec 64))} {F : CNF Nat}
    {c : CNF.Clause Nat} (hc : CNF.EntailsClause F c) :
    CNF.EntailsClause (clauses.foldl (fun acc lits => acc.add (toClause lits)) F) c := by
  induction clauses generalizing F with
  | nil => exact hc
  | cons _ _ ih => exact ih (entailsClause_add_mono hc)

private theorem foldl_mem_entails {clauses : List (List (BitVec 64))} {F : CNF Nat}
    {lits : List (BitVec 64)} (hmem : lits ∈ clauses) :
    CNF.EntailsClause (clauses.foldl (fun acc ls => acc.add (toClause ls)) F) (toClause lits) := by
  induction clauses generalizing F with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact @foldl_add_entails tl (F.add (toClause lits)) (toClause lits)
        (entailsClause_add_self F (toClause lits))
    · exact ih htl

private abbrev TableValid (mv : Nat) (table : List (Option (List (BitVec 64)))) : Prop :=
  (∀ alits, table[0]? ≠ some (some alits)) ∧
  ∀ (i : Nat) (lits : List (BitVec 64)), table[i]? = some (some lits) →
    ∀ x ∈ lits, IsValidLit mv x

private theorem tableValid_set_none {mv : Nat} {table : List (Option (List (BitVec 64)))}
    (ht : TableValid mv table) (did : Nat) : TableValid mv (table.set did none) := by
  refine ⟨fun alits h0 => ?_, fun i lits hi => ?_⟩
  · by_cases hz : 0 = did
    · subst hz; by_cases hlt : 0 < table.length <;> simp_all
    · rw [List.getElem?_set_ne (Ne.symm hz)] at h0; exact ht.1 alits h0
  · by_cases h : i = did
    · subst h; by_cases hlt : i < table.length <;> simp_all
    · rw [List.getElem?_set_ne (Ne.symm h)] at hi; exact ht.2 i lits hi

private theorem tableValid_set_some {mv : Nat} {table : List (Option (List (BitVec 64)))}
    (ht : TableValid mv table) {id : Nat} (hid_pos : 0 < id)
    {clits : List (BitVec 64)} (hval : ∀ x ∈ clits, IsValidLit mv x) :
    TableValid mv (table.set id (some clits)) := by
  refine ⟨fun alits h0 => ?_, fun i lits hi => ?_⟩
  · rw [List.getElem?_set_ne (by omega)] at h0; exact ht.1 alits h0
  · by_cases h : i = id
    · subst h; by_cases hlt : i < table.length
      · rw [List.getElem?_set_self hlt] at hi; cases hi; exact hval
      · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hi; nomatch hi
    · rw [List.getElem?_set_ne (Ne.symm h)] at hi; exact ht.2 i lits hi

private theorem initClauseTable_valid {mv cap : Nat} {clauses : List (List (BitVec 64))}
    (hvalid : ∀ cl ∈ clauses, ∀ x ∈ cl, IsValidLit mv x) :
    TableValid mv (initClauseTable cap clauses) := by
  refine ⟨fun alits h0 => by simp [initClauseTable] at h0, fun i lits hget => ?_⟩
  unfold initClauseTable at hget
  cases i with
  | zero => simp at hget
  | succ j =>
    simp only [List.cons_append, List.getElem?_cons_succ] at hget
    by_cases hj : j < (clauses.map some).length
    · rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, List.getElem_map] at hget
      simp only [Option.some.injEq] at hget; subst hget
      exact hvalid _ (List.getElem_mem (by simpa using hj))
    · grind

private theorem delLoopAux_valid_entails {fuel cap mv : Nat}
    {table table' : List (Option (List (BitVec 64)))} {bs bs' : List UInt8}
    (ht : TableValid mv table) (h : delLoopAux fuel cap table bs = some (table', bs')) :
    TableValid mv table' ∧ (tableToCnf table).Entails (tableToCnf table') := by
  induction fuel generalizing table bs with
  | zero => rw [delLoopAux.eq_1] at h; nomatch h
  | succ fuel ih =>
    rw [delLoopAux.eq_2] at h; split at h; · contradiction
    · cases h; exact ⟨ht, CNF.entails_refl _⟩
    · split at h <;> try contradiction
      dsimp only at h; split at h <;> try contradiction
      split at h <;> try contradiction
      obtain ⟨ht', hent'⟩ := ih (tableValid_set_none ht _) h
      exact ⟨ht', CNF.entails_trans (tableToCnf_set_none_entails table _) hent'⟩

private theorem unsat_of_forall_sat_add_empty {cnf₀ F : CNF Nat}
    (hsat : ∀ a, cnf₀.Sat a → ∃ a', (F.add (toClause [])).Sat a') : cnf₀.Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro a ha
  obtain ⟨a', ha'⟩ := hsat a ha
  rw [CNF.sat_def, CNF.eval_add, Bool.and_eq_true] at ha'
  have hev : CNF.Clause.eval a' (toClause []) = false := by
    rw [show toClause [] = CNF.Clause.empty from CNF.Clause.ext (by simp [toClause])]
    exact CNF.Clause.eval_empty a'
  grind

public abbrev RupSoundHyp : Prop :=
  ∀ {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8} {F : CNF Nat},
    mv < dimacsBound → (∀ x ∈ clits, IsValidLit mv x) →
    (∀ aid < id, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) →
    rupCheckPure mv id clits table bs = some bs' → CNF.EntailsClause F (toClause clits)

private theorem checkPrfAux_sound_of (hclause_sound : ClauseSoundHyp)
    {fuel mv nc poolRem : Nat} {table : List (Option (List (BitVec 64)))} {bs : List UInt8}
    {cnf₀ : CNF Nat} (hmv : mv < dimacsBound)
    (hequi : ∀ a, cnf₀.Sat a → ∃ a', (tableToCnf table).Sat a')
    (htable : TableValid mv table) (hchk : checkPrfAux fuel mv nc poolRem table bs = true) :
    cnf₀.Unsat := by
  induction fuel generalizing poolRem table bs with
  | zero => rw [checkPrfAux.eq_1] at hchk; cases hchk
  | succ fuel ih =>
    cases bs with
    | nil => simp [checkPrfAux] at hchk
    | cons tag bs1 =>
      rw [checkPrfAux.eq_3] at hchk
      by_cases h97 : (tag == 97) = true <;> simp only [h97, Bool.false_eq_true, ↓reduceIte] at hchk
      · rcases heq_uid : readLeb128Pure bs1 with _ | ⟨uid, bs2⟩; · rw [heq_uid] at hchk; cases hchk
        rw [heq_uid] at hchk; dsimp only at hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        have hid_gt : nc < uid / 2 := by grind
        have hid_lt : uid / 2 < table.length := by grind
        rcases htbl : table[uid / 2]? with _ | _ | _ <;> rw [htbl] at hchk <;>
          first | cases hchk | dsimp only at hchk
        rcases hread : readAddLitsPure mv poolRem bs2 with _ | ⟨clits, poolRem', bs3⟩
        · rw [hread] at hchk; cases hchk
        rw [hread] at hchk; dsimp only at hchk
        have hclits := readAddLitsPure_valid hmv hread
        rcases hrup : clauseCheckPure mv (uid / 2) clits table bs3 with _ | bs4
        · rw [hrup] at hchk; cases hchk
        rw [hrup] at hchk; dsimp only at hchk
        have hadd_sat : ∀ a, (tableToCnf table).Sat a →
            ∃ a', ((tableToCnf table).add (toClause clits)).Sat a' := by
          refine hclause_sound hmv (Nat.le_of_lt hid_lt) hclits htable.1 ?_ ?_ hrup
          · intro aid _ alits hget
            exact ⟨htable.2 aid alits hget, tableToCnf_entailsClause hget⟩
          · intro c' hc'
            obtain ⟨dlits, hmem, rfl⟩ := mem_tableToCnf_iff.mp hc'
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
            have hj' : j < table.length := by simpa using hj
            exact ⟨j, hj', dlits, by simp [List.getElem?_eq_getElem hj', hj_eq], rfl⟩
        have hequi_add : ∀ a, cnf₀.Sat a →
            ∃ a', ((tableToCnf table).add (toClause clits)).Sat a' := by
          intro a ha
          obtain ⟨a1, ha1⟩ := hequi a ha
          exact hadd_sat a1 ha1
        by_cases hemp : clits.isEmpty = true <;>
          simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
        · exact unsat_of_forall_sat_add_empty (List.isEmpty_iff.mp hemp ▸ hequi_add)
        · refine ih (fun a ha => ?_) (tableValid_set_some htable (by omega) hclits) hchk
          obtain ⟨a', ha'⟩ := hequi_add a ha
          exact ⟨a', (CNF.entails_def _ _).mp (tableToCnf_set_some_entails (uid / 2) clits) a' ha'⟩
      · by_cases h100 : (tag == 100) = true <;>
          simp only [h100, Bool.false_eq_true, ↓reduceIte] at hchk
        rcases hdel : delLoopAux (bs1.length + 1) table.length table bs1 with _ | ⟨table', bs2⟩
        · rw [hdel] at hchk; cases hchk
        rw [hdel] at hchk; dsimp only at hchk
        obtain ⟨htval', hent'⟩ := delLoopAux_valid_entails htable hdel
        exact ih
          (fun a ha => let ⟨a', ha'⟩ := hequi a ha; ⟨a', (CNF.entails_def _ _).mp hent' a' ha'⟩)
          htval' hchk

private theorem parseHeader_bounds {bs : List UInt8} {mv nc : Nat} {rest : List UInt8}
    (h : parseHeader bs = some (mv, nc, rest)) : mv < dimacsBound ∧ nc < dimacsBound := by
  unfold parseHeader at h; simp only [bind, Option.bind] at h
  split at h <;> try cases h
  rcases h2 : skipWs1 _ with _ | bs2 <;> rw [h2] at h; · cases h
  dsimp only at h; split at h <;> try cases h
  rcases h3 : skipWs1 _ with _ | bs4 <;> rw [h3] at h; · cases h
  dsimp only at h; rcases hmv : parseNat bs4 with _ | ⟨mv', bs5⟩ <;> rw [hmv] at h; · cases h
  dsimp only at h; rcases h4 : skipWs1 bs5 with _ | bs6 <;> rw [h4] at h; · cases h
  dsimp only at h; rcases hnc : parseNat bs6 with _ | ⟨nc', bs7⟩ <;> rw [hnc] at h; · cases h
  rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨parseNat_lt_bound hmv, parseNat_lt_bound hnc⟩

/-- Pure soundness of `runLratCheckBytes` from `parseBodyPure_sound` and `clauseCheckPure_sound`. -/
public theorem runLratCheckBytes_sound_of
    (hbody_sound : ∀ {cnfBytes bodyRest : List UInt8} {mv nc poolInts poolRem' : Nat}
      {clauses : List (List (BitVec 64))},
      parseHeader cnfBytes = some (mv, nc, bodyRest) → mv < dimacsBound →
      parseBodyPure mv nc poolInts [] bodyRest = some (clauses, poolRem') →
      parseDimacs cnfBytes =
        some (clauses.foldl (fun c lits => c.add (toClause lits)) CNF.empty) ∧
      clauses.length = nc ∧ (∀ cl ∈ clauses, ∀ x ∈ cl, IsValidLit mv x))
    (hclause_sound : ClauseSoundHyp) {cnfBytes prfBytes : List UInt8} {work_len : Nat}
    (hrun : runLratCheckBytes cnfBytes prfBytes work_len = true) :
    ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat := by
  unfold runLratCheckBytes at hrun; split at hrun; · cases hrun
  rcases hhdr : parseHeader cnfBytes with _ | ⟨mv, nc, bodyRest⟩; · rw [hhdr] at hrun; cases hrun
  rw [hhdr] at hrun; dsimp only at hrun; have hmv := (parseHeader_bounds hhdr).1
  by_cases hlt_f : work_len < 80 + (mv + 8) / 8 * 8 + (4 * (mv + 1) + 7) / 8 * 8 <;>
    simp only [hlt_f, ↓reduceIte] at hrun; · cases hrun
  by_cases hcap :
      ((if (work_len - (80 + (mv + 8) / 8 * 8 + (4 * (mv + 1) + 7) / 8 * 8)) / 16 <
            nc + prfBytes.length % 268435456 + 32 then
          (work_len - (80 + (mv + 8) / 8 * 8 + (4 * (mv + 1) + 7) / 8 * 8)) / 16
        else nc + prfBytes.length % 268435456 + 32) ≤ nc) <;>
    simp only [hcap, ↓reduceIte] at hrun; · cases hrun
  rcases hbody : parseBodyPure mv nc _ [] bodyRest with _ | ⟨clauses, pool_ints'⟩ <;>
    rw [hbody] at hrun; · cases hrun
  dsimp only at hrun
  obtain ⟨hdimacs, _, hcl_valid⟩ := hbody_sound hhdr hmv hbody
  refine ⟨_, hdimacs, checkPrfAux_sound_of hclause_sound hmv (fun a ha => ?_)
    (initClauseTable_valid hcl_valid) hrun⟩
  exact ⟨a, (CNF.entails_def _ _).mp (initClauseTable_entails _ clauses) a ha⟩

/-- Pure soundness of `runLratCheckBytes`. -/
public theorem runLratCheckBytes_sound {cnfBytes prfBytes : List UInt8} {work_len : Nat}
    (hrun : runLratCheckBytes cnfBytes prfBytes work_len = true) :
    ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat :=
  runLratCheckBytes_sound_of (@parseBodyPure_sound) (@clauseCheckPure_sound) hrun

end LeanQbe.T.Examples.LratBytes
