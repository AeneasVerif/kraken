/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure RUP Soundness (`LratBytes.Proofs.Lib.RupSound`)

Proves `assignBytes_getD` and `rupCheckPure_sound` via Kraken's Bedrock2 RUP proof library.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Internal.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open scoped LeanQbe.T.FC.Wnf

local fc_simp_set! rupCond := [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]

public theorem assignBytes_getD {mv : Nat} (assign : Assignment) {lit : BitVec 64}
    (hlit : IsValidLit mv lit) :
    (assignBytes mv assign).getD (bvAbs lit).toNat 0 = assignByte assign (toLiteral lit).1 := by
  have hi : (bvAbs lit).toNat < mv + 1 := by have := hlit.2.2.1; wnf_omega
  have hi' : (bvAbs lit).toNat < (assignBytes mv assign).length := by simpa using hi
  simp [List.getD, List.getElem?_eq_getElem hi', getElem_assignBytes mv assign hi, toLiteral]

public noncomputable def InnerSt (mv : Nat) (clits : List (BitVec 64)) (curAssign : Assignment)
    (i : Nat) (unit : BitVec 64) (assign : Assignment) : Prop :=
  (unit = 0 ∧ assign = curAssign ∧
      ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral → curAssign.get? x.1 = some !x.2) ∨
  (unit ≠ 0 ∧ IsValidLit mv unit ∧ assign.get? (toLiteral unit).1 = some (toLiteral unit).2 ∧
      ((curAssign.get? (toLiteral unit).1 = none ∧
        assign = curAssign.insert (toLiteral unit).1 (toLiteral unit).2) ∨ assign = curAssign) ∧
      ∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral →
        x = toLiteral unit ∨ curAssign.get? x.1 = some !x.2)

public theorem innerSt_init (mv : Nat) (clits : List (BitVec 64)) (curAssign : Assignment) :
    InnerSt mv clits curAssign 0 0 curAssign :=
  Or.inl ⟨rfl, rfl, by simp⟩

private theorem innerSt_step_falsified {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign)
    (hfals : assign.get? (toLiteral clits[i]).1 = some !(toLiteral clits[i]).2)
    (hne : unit ≠ -clits[i]) : InnerSt mv clits curAssign (i + 1) unit assign := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu, huv, hus, hrel, hinv⟩
  · exact Or.inl ⟨rfl, rfl, phase2_inner_falsified_unit0 hlt hinv hfals⟩
  · exact Or.inr ⟨hu, huv, hus, hrel,
      phase2_inner_falsified_unit_ne0 hlt hlit hus hrel hinv hfals hne⟩

private theorem innerSt_step_unassigned {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign)
    (hu : unit = 0 ∨ unit = clits[i]) (hun : assign.get? (toLiteral clits[i]).1 = none) :
    unit = 0 ∧ assign = curAssign ∧
      InnerSt mv clits curAssign (i + 1) clits[i]
        (curAssign.insert (toLiteral clits[i]).1 (toLiteral clits[i]).2) := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu', _, hus, _, _⟩
  · exact ⟨rfl, rfl, Or.inr ⟨hlit.2.1, hlit, Assignment.get?_insert_of_eq rfl,
      Or.inl ⟨hun, rfl⟩, phase2_inner_new_unit hlt hinv⟩⟩
  · rcases hu with rfl | rfl
    · exact absurd rfl hu'
    · rw [hun] at hus; nomatch hus

private theorem innerSt_step_satisfied {mv : Nat} {clits : List (BitVec 64)}
    {curAssign : Assignment} {i : Nat} {unit : BitVec 64} {assign : Assignment}
    (hlt : i < clits.length) (hlit : IsValidLit mv clits[i])
    (hst : InnerSt mv clits curAssign i unit assign) (hu : unit = 0 ∨ unit = clits[i])
    (hsat : assign.get? (toLiteral clits[i]).1 = some (toLiteral clits[i]).2) :
    InnerSt mv clits curAssign (i + 1) clits[i] assign := by
  rcases hst with ⟨rfl, rfl, hinv⟩ | ⟨hu', huv, hus, hrel, hinv⟩
  · exact Or.inr ⟨hlit.2.1, hlit, hsat, Or.inr rfl, phase2_inner_new_unit hlt hinv⟩
  · rcases hu with rfl | rfl
    · exact absurd rfl hu'
    · exact Or.inr ⟨hu', huv, hus, hrel, phase2_inner_dup_unit hlt rfl hinv⟩

private theorem cnf_append_left {f1 f2 g : CNF Nat} (h : CNF.Entails f1 f2) :
    CNF.Entails (f1 ++ g) (f2 ++ g) :=
  CNF.entails_append_of_entails (CNF.entails_trans CNF.append_entails_left h)
    CNF.append_entails_right

private theorem entails_add_of_entailsClause {F : CNF Nat} {initAssign curAssign : Assignment}
    {c : CNF.Clause Nat} (hc : CNF.EntailsClause F c)
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF)) :
    CNF.Entails F (F.add c) ∧ CNF.Entails (F.add c) F ∧
      CNF.Entails (F.add c ++ initAssign.toCNF) (F.add c ++ curAssign.toCNF) := by
  have hF_add := CNF.entails_add_iff.mpr ⟨CNF.entails_refl F, hc⟩
  have hadd_F := (CNF.entails_add_iff.mp (CNF.entails_refl (F.add c))).1
  exact ⟨hF_add, hadd_F,
    CNF.entails_trans (cnf_append_left hadd_F) (CNF.entails_trans hent (cnf_append_left hF_add))⟩

private theorem unsat_of_entailsClause_all_falsified {F : CNF Nat}
    {initAssign curAssign : Assignment} {c : CNF.Clause Nat} (hc : CNF.EntailsClause F c)
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, curAssign.get? lit.1 = some !lit.2) :
    CNF.Unsat (F ++ initAssign.toCNF) := by
  obtain ⟨hF_add, _, hent'⟩ := entails_add_of_entailsClause hc hent
  exact CNF.unsat_of_entails_unsat
    (unsat_of_all_falsified (CNF.mem_add.mpr (Or.inl rfl)) hent' hall) (cnf_append_left hF_add)

private theorem entails_insert_of_entailsClause_unit_prop {F : CNF Nat}
    {initAssign curAssign : Assignment} {c : CNF.Clause Nat} {unit : Literal Nat}
    (hc : CNF.EntailsClause F c) (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF))
    (hall : ∀ lit ∈ c, lit = unit ∨ curAssign.get? lit.1 = some !lit.2) :
    CNF.Entails (F ++ initAssign.toCNF) (F ++ (curAssign.insert unit.1 unit.2).toCNF) := by
  obtain ⟨hF_add, hadd_F, hent'⟩ := entails_add_of_entailsClause hc hent
  exact CNF.entails_trans (cnf_append_left hF_add)
    (CNF.entails_trans (entails_insert_of_unit_prop (CNF.mem_add.mpr (Or.inl rfl)) hent' hall)
      (cnf_append_left hadd_F))

public theorem rupPhase1Pure_loop_sound {mv : Nat} {clits : List (BitVec 64)}
    (hvalid : ∀ x ∈ clits, IsValidLit mv x) :
    ∀ (rem i : Nat) (assign : Assignment) (trailLen : Nat),
      i ≤ clits.length → rem = clits.length - i →
      (∀ x : Literal Nat, x ∈ (clits.take i).map toLiteral ↔ assign.get? x.1 = some !x.2) →
      (rupPhase1Pure mv (clits.drop i) (assignBytes mv assign) trailLen = .taut →
        ∃ atom pol, (atom, pol) ∈ toClause clits ∧ (atom, !pol) ∈ toClause clits) ∧
      (∀ vals' trailLen',
        rupPhase1Pure mv (clits.drop i) (assignBytes mv assign) trailLen = .ok vals' trailLen' →
        ∃ assign', vals' = assignBytes mv assign' ∧
          ∀ x : Literal Nat, x ∈ toClause clits ↔ assign'.get? x.1 = some !x.2)
  | 0, i, assign, trailLen, hi, hrem, hinv => by
    obtain rfl : i = clits.length := by wnf_omega
    rw [List.drop_length, rupPhase1Pure.eq_1]
    refine ⟨fun h => (nomatch h), fun vals' trailLen' h => ?_⟩
    injection h with hvals _; subst hvals; rw [List.take_length] at hinv
    exact ⟨assign, rfl, fun x => by rw [← CNF.Clause.mem_literals_iff, literals_toClause, hinv x]⟩
  | rem + 1, i, assign, trailLen, _, hrem, hinv => by
    have hlt : i < clits.length := by wnf_omega
    have hlit : IsValidLit mv clits[i] := hvalid clits[i] (List.getElem_mem hlt)
    have hcases := evalAssignedLit_cases assign hlit
    rw [List.drop_eq_getElem_cons hlt, rupPhase1Pure.eq_2]; dsimp only
    rw [assignBytes_getD assign hlit]
    cases hneg : (evalAssignedLit (assignByte assign (toLiteral clits[i]).1) clits[i]).slt 0
    · fsimp [rupCond]
      let eval := evalAssignedLit (assignByte assign (toLiteral clits[i]).1) clits[i]
      cases hpos : (0 : BitVec 64).slt eval <;> fsimp [rupCond]
      · cases hfull : (trailLen == mv + 1) <;> fsimp [rupCond]
        · rw [show (bvAbs clits[i]).toNat = (toLiteral (-clits[i])).1 by
              simp [toLiteral, bvAbs_neg hlit],
            assignBytes_set_insert mv assign (isValidLit_neg hlit)]
          exact rupPhase1Pure_loop_sound hvalid rem (i + 1)
            (assign.insert (toLiteral (-clits[i])).1 (toLiteral (-clits[i])).2)
            (trailLen + 1) hlt (by wnf_omega)
            (phase1_step_insert hlt hlit hinv (hcases.2.2 ⟨hneg, hpos⟩).1)
        · exact ⟨(fun h => nomatch h), fun _ _ h => nomatch h⟩
      · exact ⟨fun _ => phase1_step_tautology hlt hinv (hcases.2.1 ⟨hneg, hpos⟩),
          fun _ _ h => (nomatch h)⟩
    · simp only [↓reduceIte]
      exact rupPhase1Pure_loop_sound hvalid rem (i + 1) assign trailLen hlt (by wnf_omega)
        (phase1_step_already_falsified hlt hinv (hcases.1 hneg))

public theorem rupInnerPure_loop_sound {mv : Nat} {alits : List (BitVec 64)} {F : CNF Nat}
    {initAssign curAssign : Assignment} (hvalid : ∀ x ∈ alits, IsValidLit mv x)
    (hcl : CNF.EntailsClause F (toClause alits))
    (hent : CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF)) :
    ∀ (rem i : Nat) (unit : BitVec 64) (assign : Assignment) (trailLen : Nat)
      (unit' : BitVec 64) (vals' : List (BitVec 64)) (trailLen' : Nat),
      i ≤ alits.length → rem = alits.length - i → InnerSt mv alits curAssign i unit assign →
      rupInnerPure mv (alits.drop i) unit (assignBytes mv assign) trailLen =
        some (unit', vals', trailLen') →
      ((unit' != 0) = false ∧ CNF.Unsat (F ++ initAssign.toCNF)) ∨
      ((unit' != 0) = true ∧ ∃ assign', vals' = assignBytes mv assign' ∧
        CNF.Entails (F ++ initAssign.toCNF) (F ++ assign'.toCNF))
  | 0, i, unit, assign, trailLen, unit', vals', trailLen', hi, hrem, hst, hres => by
    obtain rfl : i = alits.length := by wnf_omega
    rw [List.drop_length, rupInnerPure.eq_1] at hres
    cases hres; rw [InnerSt, List.take_length] at hst
    rcases hst with ⟨rfl, rfl, hall⟩ | ⟨hu, _, _, hrel, hinv⟩
    · refine Or.inl ⟨by decide, unsat_of_entailsClause_all_falsified hcl hent fun x hx => ?_⟩
      rw [← CNF.Clause.mem_literals_iff, literals_toClause] at hx; exact hall x hx
    · refine Or.inr ⟨bne_iff_ne.mpr hu, assign, rfl, ?_⟩
      rcases hrel with ⟨_, rfl⟩ | rfl
      · exact entails_insert_of_entailsClause_unit_prop hcl hent fun x hx => by
          rw [← CNF.Clause.mem_literals_iff, literals_toClause] at hx; exact hinv x hx
      · exact hent
  | rem + 1, i, unit, assign, trailLen, unit', vals', trailLen', _, hrem, hst, hres => by
    have hlt : i < alits.length := by wnf_omega
    have hlit : IsValidLit mv alits[i] := hvalid alits[i] (List.getElem_mem hlt)
    have hcases := evalAssignedLit_cases assign hlit
    rw [List.drop_eq_getElem_cons hlt, rupInnerPure.eq_2] at hres; dsimp only at hres
    rw [assignBytes_getD assign hlit] at hres
    cases hneg : (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]).slt 0 <;>
      simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hres
    · let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
        if evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] == 0 then
          if trailLen == mv + 1 then none
          else rupInnerPure mv (alits.drop (i + 1)) alits[i]
            ((assignBytes mv assign).set (bvAbs alits[i]).toNat (bvSignByte alits[i]))
            (trailLen + 1)
        else rupInnerPure mv (alits.drop (i + 1)) alits[i] (assignBytes mv assign) trailLen
      obtain ⟨hu_cases, hres_su⟩ :
          (unit = 0 ∨ unit = alits[i]) ∧ stepUnit = some (unit', vals', trailLen') := by
        rcases hst with ⟨rfl, _⟩ | ⟨hu, _, _⟩
        · exact ⟨Or.inl rfl, hres⟩
        · rw [bne_iff_ne.mpr hu] at hres
          cases heq : (unit == alits[i]) <;>
            simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres
          · nomatch hres
          · exact ⟨Or.inr (eq_of_beq heq), hres⟩
      dsimp only [stepUnit] at hres_su
      cases hvz : (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] == 0) <;>
        simp only [hvz, Bool.false_eq_true, ↓reduceIte] at hres_su
      · have hpos : (0 : BitVec 64).slt
            (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]) = true := by
          cases hp : (0 : BitVec 64).slt
            (evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i])
          · exact absurd (hcases.2.2 ⟨hneg, hp⟩).2 (beq_eq_false_iff_ne.mp hvz)
          · rfl
        exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) alits[i] assign trailLen
          unit' vals' trailLen' hlt (by wnf_omega)
          (innerSt_step_satisfied hlt hlit hst hu_cases (hcases.2.1 ⟨hneg, hpos⟩)) hres_su
      · have hv0 : evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i] = 0 :=
          eq_of_beq hvz
        have hun : assign.get? (toLiteral alits[i]).1 = none :=
          (hcases.2.2 ⟨hneg, by rw [hv0]; decide⟩).1
        cases hfull : (trailLen == mv + 1)
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hres_su
          obtain ⟨rfl, rfl, hst'⟩ := innerSt_step_unassigned hlt hlit hst hu_cases hun
          have hidx_pos : (bvAbs alits[i]).toNat = (toLiteral alits[i]).1 := rfl
          rw [hidx_pos, assignBytes_set_insert mv assign hlit] at hres_su
          exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) alits[i]
            (assign.insert (toLiteral alits[i]).1 (toLiteral alits[i]).2)
            (trailLen + 1) unit' vals' trailLen' hlt (by wnf_omega) hst' hres_su
        · simp [hfull] at hres_su
    · cases heq : (unit == -alits[i])
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres
        exact rupInnerPure_loop_sound hvalid hcl hent rem (i + 1) unit assign trailLen
          unit' vals' trailLen' hlt (by wnf_omega)
          (innerSt_step_falsified hlt hlit hst (hcases.1 hneg) (beq_eq_false_iff_ne.mp heq)) hres
      · simp [heq] at hres

private theorem rupPhase2Aux_sound {mv id : Nat} {table : List (Option (List (BitVec 64)))}
    {F : CNF Nat} {initAssign : Assignment}
    (htable : ∀ aid < id, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits)) :
    ∀ (fuel : Nat) (curAssign : Assignment) (trailLen : Nat) (bs bs_out : List UInt8),
      CNF.Entails (F ++ initAssign.toCNF) (F ++ curAssign.toCNF) →
      rupPhase2Aux fuel mv id table (assignBytes mv curAssign) trailLen bs = some bs_out →
      CNF.Unsat (F ++ initAssign.toCNF)
  | 0, _, _, _, _, _, hp2 => nomatch hp2
  | fuel + 1, curAssign, trailLen, bs, bs_out, hent, hp2 => by
    rcases hleb : readLeb128Pure bs with _ | ⟨_ | u_pred, bs'⟩
    · rw [rupPhase2Aux.eq_2, hleb] at hp2; nomatch hp2
    · rw [rupPhase2Aux.eq_2, hleb] at hp2; nomatch hp2
    rw [rupPhase2Aux.eq_2, hleb] at hp2
    split at hp2 <;> try contradiction
    all_goals cases ‹some (u_pred + 1, bs') = _›
    cases hodd : ((u_pred + 1) % 2 != 0)
    · rw [hodd] at hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp2
      by_cases haid : (u_pred + 1) / 2 < id
      · simp only [haid, ↓reduceIte] at hp2
        rcases htbl : table[(u_pred + 1) / 2]? with _ | opt <;> rw [htbl] at hp2
        · nomatch hp2
        rcases opt with _ | alits
        · nomatch hp2
        dsimp only at hp2
        obtain ⟨halits_valid, halits_ent⟩ := htable ((u_pred + 1) / 2) haid alits htbl
        rcases hinner : rupInnerPure mv alits 0 (assignBytes mv curAssign) trailLen with
          _ | ⟨unit, vals', trailLen'⟩
        · rw [hinner] at hp2; nomatch hp2
        rw [hinner] at hp2; dsimp only at hp2
        rcases rupInnerPure_loop_sound halits_valid halits_ent hent alits.length 0 0 curAssign
            trailLen unit vals' trailLen' (Nat.zero_le _) (by simp) (Or.inl ⟨rfl, rfl, by simp⟩)
            (by simpa using hinner) with ⟨_, hunsat⟩ | ⟨hu_t, assign', rfl, hent'⟩
        · exact hunsat
        · simp only [hu_t, ↓reduceIte] at hp2
          exact rupPhase2Aux_sound htable fuel assign' trailLen' bs' bs_out hent' hp2
      · simp [haid] at hp2
    · rw [hodd] at hp2; nomatch hp2

public theorem rupCheckPure_sound {mv id : Nat} {clits : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {bs bs' : List UInt8} {F : CNF Nat}
    (_hmv : mv < dimacsBound) (hclits : ∀ x ∈ clits, IsValidLit mv x)
    (htable : ∀ aid < id, ∀ alits, table[aid]? = some (some alits) →
      (∀ x ∈ alits, IsValidLit mv x) ∧ CNF.EntailsClause F (toClause alits))
    (hrup : rupCheckPure mv id clits table bs = some bs') :
    CNF.EntailsClause F (toClause clits) := by
  rw [rupCheckPure, ← assignBytes_empty mv] at hrup
  have hp1_sound := rupPhase1Pure_loop_sound hclits clits.length 0 Assignment.empty 0
    (Nat.zero_le _) (by simp) (by simp)
  rw [List.drop_zero] at hp1_sound
  cases hp1 : rupPhase1Pure mv clits (assignBytes mv Assignment.empty) 0 with
  | fail => rw [hp1] at hrup; nomatch hrup
  | taut => exact entailsClause_of_tautology (hp1_sound.1 hp1)
  | ok vals trailLen =>
    rw [hp1] at hrup; dsimp only at hrup
    obtain ⟨initAssign, rfl, hiff⟩ := hp1_sound.2 vals trailLen hp1
    exact entailsClause_of_unsat_of_iff_falsified hiff
      (rupPhase2Aux_sound htable (bs.length + 1) initAssign trailLen bs bs'
        (CNF.entails_refl _) hrup)

end LeanQbe.T.Examples.LratBytes
