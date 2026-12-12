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

Proves stream-length/fuel-irrelevance helpers, `runLratCheckBytes_sound_of`,
and `runLratCheckBytes_sound` for full LRAT (RUP + RAT + deletion).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test

/-! ## 1. `rfl` step equations & stream-length / fuel-irrelevance lemmas -/

private theorem readAddLitsAux_succ (fuel mv poolRem : Nat) (acc : List (BitVec 64))
    (bs : List UInt8) :
    readAddLitsAux (fuel + 1) mv poolRem acc bs =
      if poolRem == 0 then none
      else match readLeb128Pure bs with
      | none => none
      | some (0, bs') => some (acc.reverse, poolRem - 1, bs')
      | some (u, bs') =>
        if u / 2 == 0 || mv < u / 2 then none
        else readAddLitsAux fuel mv (poolRem - 1) (decodeZigZag u :: acc) bs' := rfl

private theorem delLoopAux_succ (fuel cap : Nat) (table : List (Option (List (BitVec 64))))
    (bs : List UInt8) :
    delLoopAux (fuel + 1) cap table bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') => some (table, bs')
      | some (u, bs') =>
        if u % 2 != 0 then none
        else if u / 2 == 0 || !(u / 2 < cap) then none
        else match table[u / 2]? with
        | some (some _) => delLoopAux fuel cap (table.set (u / 2) none) bs'
        | _ => none := rfl

private theorem checkPrfAux_nil (fuel mv nc poolRem : Nat)
    (table : List (Option (List (BitVec 64)))) :
    checkPrfAux (fuel + 1) mv nc poolRem table [] = false := rfl

private theorem checkPrfAux_cons (fuel mv nc poolRem : Nat)
    (table : List (Option (List (BitVec 64)))) (tag : UInt8) (bs1 : List UInt8) :
    checkPrfAux (fuel + 1) mv nc poolRem table (tag :: bs1) =
      let cap := table.length
      if tag == 97 then
        match readLeb128Pure bs1 with
        | none => false
        | some (uid, bs2) =>
          if uid % 2 != 0 then false
          else
            let id := uid / 2
            if !(nc < id) || !(id < cap) then false
            else match table[id]? with
            | some none =>
              match readAddLitsPure mv poolRem bs2 with
              | none => false
              | some (clits, poolRem', bs3) =>
                match clauseCheckPure mv id clits table bs3 with
                | none => false
                | some bs4 =>
                  if clits.isEmpty then true
                  else checkPrfAux fuel mv nc poolRem' (table.set id (some clits)) bs4
            | _ => false
      else if tag == 100 then
        match delLoopAux (bs1.length + 1) cap table bs1 with
        | none => false
        | some (table', bs2) => checkPrfAux fuel mv nc poolRem table' bs2
      else false := rfl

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
  | zero => nomatch h
  | succ fuel ih =>
    rw [readAddLitsAux_succ] at h; split at h; · nomatch h
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;> rw [hleb] at h
    · nomatch h
    · cases h; exact (readLeb128Pure_some hleb).2.1
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      change (if (u_pred + 1) / 2 == 0 || mv < (u_pred + 1) / 2 then none
        else readAddLitsAux fuel mv (poolRem - 1) (decodeZigZag (u_pred + 1) :: acc) bs1) = _ at h
      by_cases hbad : ((u_pred + 1) / 2 == 0 || mv < (u_pred + 1) / 2) = true <;>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      · nomatch h
      · exact Nat.lt_trans (ih h) hlt1

public theorem readAddLitsPure_lt {mv poolRem : Nat} {bs : List UInt8}
    {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (h : readAddLitsPure mv poolRem bs = some (clits, poolRem', bs')) :
    bs'.length < bs.length := readAddLitsAux_lt h

private theorem delLoopAux_lt {fuel cap : Nat} {table : List (Option (List (BitVec 64)))}
    {bs : List UInt8} {table' : List (Option (List (BitVec 64)))} {bs' : List UInt8}
    (h : delLoopAux fuel cap table bs = some (table', bs')) :
    bs'.length < bs.length := by
  induction fuel generalizing table bs with
  | zero => nomatch h
  | succ fuel ih =>
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
      rw [delLoopAux_succ, hleb] at h
    · nomatch h
    · cases h; exact (readLeb128Pure_some hleb).2.1
    · have hlt1 := (readLeb128Pure_some hleb).2.1
      by_cases hodd : ((u_pred + 1) % 2 != 0) = true <;> simp only [hodd, ↓reduceIte] at h
      · cases h
      · by_cases hbad : ((u_pred + 1) / 2 == 0 || !decide ((u_pred + 1) / 2 < cap)) = true <;>
          simp only [hbad, ↓reduceIte] at h
        · cases h
        · rcases htbl : table[(u_pred + 1) / 2]? with _ | _ | _ <;>
            rw [htbl] at h <;> first | cases h | exact Nat.lt_trans (ih h) hlt1

public theorem delLoopAux_fuel_irrel {f1 f2 cap : Nat} {table : List (Option (List (BitVec 64)))}
    {bs : List UInt8} (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    delLoopAux f1 cap table bs = delLoopAux f2 cap table bs := by
  induction f1 generalizing f2 table bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      rw [delLoopAux_succ, delLoopAux_succ]
      rcases heq : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩
      · rfl
      · rfl
      · have hlt1 := (readLeb128Pure_some heq).2.1
        change (if (u_pred + 1) % 2 != 0 then none
          else if (u_pred + 1) / 2 == 0 || !((u_pred + 1) / 2 < cap) then none
          else match table[(u_pred + 1) / 2]? with
            | some (some _) => delLoopAux f1 cap (table.set ((u_pred + 1) / 2) none) bs1
            | _ => none) = _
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
      | nil => rw [checkPrfAux_nil, checkPrfAux_nil]
      | cons tag bs1 =>
        have hbs1 : bs1.length < f1 ∧ bs1.length < f2 := by simp at hf1 hf2; omega
        rw [checkPrfAux_cons, checkPrfAux_cons]
        by_cases h97 : (tag == 97) = true <;> simp only [h97, Bool.false_eq_true, ↓reduceIte]
        · rcases heq1 : readLeb128Pure bs1 with _ | ⟨uid, bs2⟩; · rfl
          dsimp only; have hlt1 := (readLeb128Pure_some heq1).2.1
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
          dsimp only; have hltd := delLoopAux_lt heqd; exact ih (by omega) (by omega)

private theorem readAddLitsAux_valid {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs : List UInt8} {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (hmv : mv < dimacsBound) (hacc : ∀ x ∈ acc, IsValidLit mv x)
    (h : readAddLitsAux fuel mv poolRem acc bs = some (clits, poolRem', bs')) :
    ∀ x ∈ clits, IsValidLit mv x := by
  induction fuel generalizing poolRem acc bs with
  | zero => nomatch h
  | succ fuel ih =>
    cases hpool : (poolRem == 0)
    · rcases heq : readLeb128Pure bs with _ | ⟨_ | u_pred, bs1⟩ <;>
        rw [readAddLitsAux_succ] at h <;>
        simp only [hpool, heq, Bool.false_eq_true, ↓reduceIte] at h
      · nomatch h
      · obtain ⟨rfl, _, _⟩ := Option.some.inj h; exact fun x hx => hacc x (List.mem_reverse.mp hx)
      · have hu := (readLeb128Pure_some heq).1
        cases hbad : ((u_pred + 1) / 2 == 0 || mv < (u_pred + 1) / 2)
        · rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hbad
          have hv_valid := isValidLit_decodeZigZag hu (by omega) (by omega) hmv
          exact ih (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hv_valid; exact hacc x hx) h
        · rw [hbad] at h; nomatch h
    · rw [readAddLitsAux_succ, hpool] at h; nomatch h

private theorem readAddLitsPure_valid {mv poolRem : Nat} {bs : List UInt8}
    {clits : List (BitVec 64)} {poolRem' : Nat} {bs' : List UInt8}
    (hmv : mv < dimacsBound) (h : readAddLitsPure mv poolRem bs = some (clits, poolRem', bs')) :
    ∀ x ∈ clits, IsValidLit mv x := readAddLitsAux_valid hmv (by simp) h

/-! ## 2. Pure LRAT proof soundness (`runLratCheckBytes_sound_of`, `runLratCheckBytes_sound`) -/

private abbrev TableValid (mv : Nat) (table : List (Option (List (BitVec 64)))) : Prop :=
  (∀ alits, table[0]? ≠ some (some alits)) ∧
  ∀ (i : Nat) (lits : List (BitVec 64)), table[i]? = some (some lits) →
    ∀ x ∈ lits, IsValidLit mv x

private theorem tableValid_set_none {mv : Nat} {table : List (Option (List (BitVec 64)))}
    (ht : TableValid mv table) (did : Nat) : TableValid mv (table.set did none) := by
  refine ⟨fun alits h0 => ?_, fun i lits hi => ?_⟩
  · rw [List.getElem?_set] at h0
    by_cases heq : did = 0
    · simp [heq] at h0
    · simp only [heq, ↓reduceIte] at h0; exact ht.1 alits h0
  · rw [List.getElem?_set] at hi
    by_cases heq : did = i
    · simp [heq] at hi
    · simp only [heq, ↓reduceIte] at hi; exact ht.2 i lits hi

private theorem tableValid_set_some {mv : Nat} {table : List (Option (List (BitVec 64)))}
    (ht : TableValid mv table) {id : Nat} (hid_pos : 0 < id)
    {clits : List (BitVec 64)} (hval : ∀ x ∈ clits, IsValidLit mv x) :
    TableValid mv (table.set id (some clits)) := by
  refine ⟨fun alits h0 => ?_, fun i lits hi => ?_⟩
  · rw [List.getElem?_set] at h0
    simp only [Nat.ne_of_gt hid_pos, ↓reduceIte] at h0
    exact ht.1 alits h0
  · rw [List.getElem?_set] at hi
    by_cases heq : id = i
    · simp [heq] at hi; rcases hi with ⟨_, rfl⟩; exact hval
    · simp only [heq, ↓reduceIte] at hi; exact ht.2 i lits hi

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
    · rw [List.getElem?_append_right (Nat.not_lt.mp hj), List.getElem?_replicate] at hget
      split at hget <;> cases hget

private theorem delLoopAux_valid_entails {fuel cap mv : Nat}
    {table table' : List (Option (List (BitVec 64)))} {bs bs' : List UInt8}
    (ht : TableValid mv table) (h : delLoopAux fuel cap table bs = some (table', bs')) :
    TableValid mv table' ∧ (tableToCnf table).Entails (tableToCnf table') := by
  induction fuel generalizing table bs with
  | zero => nomatch h
  | succ fuel ih =>
    rw [delLoopAux_succ] at h; split at h; · contradiction
    · cases h; exact ⟨ht, CNF.entails_refl _⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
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
  rw [hev] at ha'; cases ha'.1

private theorem checkPrfAux_sound_of (hclause_sound : ClauseSoundHyp)
    {fuel mv nc poolRem : Nat} {table : List (Option (List (BitVec 64)))} {bs : List UInt8}
    {cnf₀ : CNF Nat} (hmv : mv < dimacsBound)
    (hequi : ∀ a, cnf₀.Sat a → ∃ a', (tableToCnf table).Sat a')
    (htable : TableValid mv table) (hchk : checkPrfAux fuel mv nc poolRem table bs = true) :
    cnf₀.Unsat := by
  induction fuel generalizing poolRem table bs with
  | zero => nomatch hchk
  | succ fuel ih =>
    cases bs with
    | nil => rw [checkPrfAux_nil] at hchk; cases hchk
    | cons tag bs1 =>
      rw [checkPrfAux_cons] at hchk
      by_cases h97 : (tag == 97) = true <;> simp only [h97, Bool.false_eq_true, ↓reduceIte] at hchk
      · rcases heq_uid : readLeb128Pure bs1 with _ | ⟨uid, bs2⟩; · rw [heq_uid] at hchk; cases hchk
        rw [heq_uid] at hchk; dsimp only at hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        rename_i hbnd
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
          Classical.not_not] at hbnd
        obtain ⟨hid_gt, hid_lt⟩ := hbnd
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
  rw [hhdr] at hrun; dsimp only at hrun; have hmv := (Dimacs.parseHeader_bounds hhdr).1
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
