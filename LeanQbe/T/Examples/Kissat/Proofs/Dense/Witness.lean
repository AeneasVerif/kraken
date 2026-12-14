/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

/-!
# CNF Resolution & Witness Invariant Helpers (`Proofs.Dense.Witness`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 4. CNF Resolution, `Level0WitnessInv` & `CoreWitnessInv` Helpers -/

public theorem dense_vals_true_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hlt : l < 2 * h.cur_vars.toNat) (htrue : vs.values[l]?.getD 0#8 = 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l]) :=
  hw.vals_level0_sound l hlt htrue

public theorem dense_vals_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hlt : l < 2 * h.cur_vars.toNat) (hfalse : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) :=
  hw.vals_level0_sound _ (by have := nat_xor1_div2 l; omega) ((hw.vals_neg_iff l hlt).mp hfalse)

public theorem dense_resolve_bin_unit {F : CNF Nat} {l a b : Nat}
    (hbin : F.EntailsClause (cnfClause [a, b])) (heq : a = l ∨ b = l)
    (hneg : F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.EntailsClause (cnfClause [if a = l then b else a]) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hbin α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hneg α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2 ⊢
  have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
    simpa [litNeg] using evalLitVal_litNeg α l
  rw [hnl] at s2
  rcases heq with rfl | rfl
  · cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all
  · by_cases hal : a = b
    · subst hal; cases ha : evalLitVal α a <;> simp_all
    · simp only [hal, ↓reduceIte]
      cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all

public theorem dense_unsat_of_lit_neg {F : CNF Nat} {l : Nat}
    (hp : F.EntailsClause (cnfClause [l])) (hn : F.EntailsClause (cnfClause [l ^^^ 1])) :
    F.Unsat := by
  refine unsat_of_entails_nil (CNF.entails_clause_def.mpr fun α hα => ?_)
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hp α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hn α hα)
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s1 s2
  have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
    simpa [litNeg] using evalLitVal_litNeg α l
  rw [hnl, s1] at s2; simp at s2

public theorem dense_clause_all_false_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {cl : List Nat} (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hlts : ∀ l ∈ cl, l < 2 * h.cur_vars.toNat)
    (hvals : ∀ l ∈ cl, vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat :=
  unsat_of_entails_nil (entails_of_mem_or_false hent fun l hl =>
    Or.inr (dense_vals_false_entails hw (hlts l hl) (hvals l hl)))

public theorem dense_clause_one_unass_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {cl : List Nat} (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hlts : ∀ l ∈ cl, l < 2 * h.cur_vars.toNat) {u : Nat}
    (hother : ∀ l ∈ cl, l ≠ u → vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [u]) :=
  entails_of_mem_or_false hent fun l hl => by
    by_cases hlu : l = u
    · subst hlu; exact Or.inl List.mem_cons_self
    · exact Or.inr (dense_vals_false_entails hw (hlts l hl) (hother l hl hlu))

public theorem level0WitnessInv_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem coreWitnessInv_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem level0WitnessInv_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hdv
  have ht := hw.trail_vals_true i hi
  rcases (litVar_eq_iff _ l).mp hdv with h1 | h2
  · rw [h1, hz] at ht; cases ht
  · simp only [litNeg] at h2
    have hff := (hw.vals_neg_iff l hl).mpr (by rwa [← h2])
    rw [hz] at hff; cases hff

public theorem level0WitnessInv_trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega) (by omega)
    (level0WitnessInv_vals_zero_not_trail hw hl hun)

public theorem level0WitnessInv_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    Level0WitnessInv F0 F_cur (h.set_inconsistent 1#64) vs :=
  { hw with inconsistent_sound := fun _ => huns }

public theorem level0WitnessInv_unsat_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) (huns : F0.Unsat) :
    Level0WitnessInv F0 ([] :: F_cur) (h.set_inconsistent 1#64) vs := by
  have hnil_uns : (cnfOfClauses ([] :: F_cur)).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat
    have h0 := (clause_sat_cnfClause_iff α []).mp (hsat [] List.mem_cons_self)
    rcases h0 with ⟨_, hmem, _⟩; exact nomatch hmem
  have hent : (cnfOfClauses ([] :: F_cur)).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; intro α hsat
    exfalso; exact (CNF.unsat_iff_not_sat.mp hnil_uns) α hsat
  exact
    { cur_level_zero := hw.cur_level_zero
      ext_sound := ⟨fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hmem
        · exact fun _ hx => nomatch hx
        · exact hw.ext_sound.1 cl hmem, fun _ => huns⟩
      inconsistent_sound := fun _ => hnil_uns
      arena :=
        { len_ok := hw.arena.len_ok, refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term, lits_lt := hw.arena.lits_lt
          entails := fun r hr hng => CNF.entails_clause_trans hent (hw.arena.entails r hr hng) }
      watches := modeWatchesInv_mono hent hw.watches
      trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain, vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true, vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := fun l hl h1 =>
        CNF.entails_clause_trans hent (hw.vals_level0_sound l hl h1)
      trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hw.srch_ok }

public theorem coreWitnessInv_unsat_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (huns : F0.Unsat) :
    CoreWitnessInv F0 ([] :: F_cur) (h.set_inconsistent 1#64) vs := by
  have hnil_uns : (cnfOfClauses ([] :: F_cur)).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat
    have h0 := (clause_sat_cnfClause_iff α []).mp (hsat [] List.mem_cons_self)
    rcases h0 with ⟨_, hmem, _⟩; exact nomatch hmem
  have hent : (cnfOfClauses ([] :: F_cur)).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; intro α hsat
    exfalso; exact (CNF.unsat_iff_not_sat.mp hnil_uns) α hsat
  exact
    { ext_sound := ⟨fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hmem
        · exact fun _ hx => nomatch hx
        · exact hw.ext_sound.1 cl hmem, fun _ => huns⟩
      inconsistent_sound := fun _ => hnil_uns
      arena :=
        { len_ok := hw.arena.len_ok, refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term, lits_lt := hw.arena.lits_lt
          entails := fun r hr hng => CNF.entails_clause_trans hent (hw.arena.entails r hr hng) }
      watches := modeWatchesInv_mono hent hw.watches
      cur_level_le := hw.cur_level_le, trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup, vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff, trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := hw.vals_pos_on_trail, vals_lvl_le := hw.vals_lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      vals_level0_sound := fun l hl h1 hl0 =>
        CNF.entails_clause_trans hent (hw.vals_level0_sound l hl h1 hl0)
      trail_pos_inv := hw.trail_pos_inv, vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := fun idx hidx hrs => by
        have h := hw.reason_inv idx hidx hrs
        dsimp only at h ⊢
        split at h <;> split
        · exact ⟨h.1, CNF.entails_clause_trans hent h.2.1, h.2.2⟩
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · exact h
      reason_lit_mem := hw.reason_lit_mem
      srch_ok := hw.srch_ok }

public theorem level0WitnessInv_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hw : Level0WitnessInv F0 F_cur h vs) {cref : Nat}
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    let vs' := { vs with arena := ar' }
    let h' := h.set_arena_garbage ag'
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    Level0WitnessInv F0 F_cur h' vs' ∧
    (ArenaVarsNodup h.arena_len.toNat vs.arena → ArenaVarsNodup h.arena_len.toNat ar') := by
  intro ar' vs' h'
  obtain ⟨hrefs, ha', hnd', _, _⟩ := arenaClausesInv_markGarb halen hw.arena href
  have hsrch' := arenaLargeSrchOk_markGarb halen hw.arena href hw.srch_ok
  exact ⟨hrefs,
    { hw with
      arena := ha'
      watches := modeWatchesInv_with_refs hw.watches (fun r hr => hrefs ▸ hr)
      srch_ok := hsrch' },
    hnd'⟩

public theorem coreWitnessInv_markGarb_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (ag' ni' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    let vs' := { vs with arena := ar' }
    let h' := (h.set_arena_garbage ag').set_num_irred ni'
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    CoreWitnessInv F0 F_cur h' vs' ∧
    (ArenaVarsNodup h.arena_len.toNat vs.arena → ArenaVarsNodup h.arena_len.toNat ar') ∧
    (LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned →
      LastLearnedWf h.arena_len.toNat ar' vs.last_learned) ∧
    (FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena →
      FirstReducibleOk h.arena_len.toNat h'.first_reducible ar') := by
  intro ar' vs' h'
  obtain ⟨hrefs, ha', hnd', hll', _⟩ := arenaClausesInv_markGarb halen hw.arena href
  have hsrch' := arenaLargeSrchOk_markGarb halen hw.arena href hw.srch_ok
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hnone : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => hw.level0_rsn_none idx hi (Nat.le_zero.mp (hcl0 ▸ hw.lvl_le idx hi))
  exact ⟨hrefs,
    { hw with
      arena := ha'
      watches := modeWatchesInv_with_refs hw.watches (fun r hr => hrefs ▸ hr)
      reason_inv := fun idx hi hne => absurd (hnone idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone idx hi) hne
      srch_ok := hsrch' },
    hnd', hll' vs.last_learned, firstReducibleOk_of_refs hrefs⟩

public theorem level0WitnessInv_assignLvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h densePropArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat)
    (hph_len : phases'.length = h.max_vars.toNat)
    (unass' unfl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    DenseHdrBounds h' ∧ ArrLensOk h' densePropArrs vs' ∧ Level0WitnessInv F0 F_cur h' vs' := by
  intro v h' vs'
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hw hlit hun
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v :=
    level0WitnessInv_vals_zero_not_trail hw hlit hun
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hcv_le := hb.cur_vars_le
  have hmv32 : h.max_vars.toNat < 2 ^ 32 := by
    have hm := hb.max_vars_lt; unfold dimacsBound at hm; omega
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_add : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    have : h.trail_end.toNat < 2 ^ 32 := by omega
    bv_omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hb' : DenseHdrBounds h' :=
    { hb with
      trail_end_le := by
        change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat
        rw [hte_add]; omega
      propagated_le := by
        change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat
        rw [hte_add]; have := hb.propagated_le; omega }
  have hlen' : ArrLensOk h' densePropArrs vs' := fun a ha => by
    have ha0 := hlen a ha
    cases a with
    | values =>
      change ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8).length =
        2 * h.max_vars.toNat
      simp [hvals_len]
    | flags => exact hfl_len
    | level => change (vs.level.set v 0#32).length = h.max_vars.toNat; simp [hlvl_len]
    | reason => change (vs.reason.set v 0xFFFFFFFF#32).length = h.max_vars.toNat; simp [hrsn_len]
    | trail =>
      change (vs.trail.set h.trail_end.toNat lit).length = h.max_vars.toNat; simp [htrl_len]
    | trail_pos =>
      change (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)).length = h.max_vars.toNat
      simp [htp_len]
    | phases => exact hph_len
    | watch_vec => exact ha0
    | arena => exact ha0
    | watch_stk => exact ha0
    | q_prev | q_next | q_stamp | heap | pos | score => exact ha0
    | _ => exact absurd ha (by decide)
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      (vs'.trail[i]?.getD 0#32).toNat =
        if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := fun i _ => by
    by_cases he : i = h.trail_end.toNat
    · subst he; simp [vs', List.getElem?_set_self (by rw [htrl_len]; exact hte_max)]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
        else vs.values[l]?.getD 0#8 := fun l hl => by
    by_cases hn : l = lit.toNat ^^^ 1
    · subst hn; simp only [↓reduceIte]; dsimp only [vs']
      rw [List.getElem?_set_self (by rw [List.length_set, hvals_len]; omega)]; rfl
    · simp only [hn, ↓reduceIte]
      by_cases hp : l = lit.toNat
      · subst hp; simp only [↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_self (by rw [hvals_len]; omega)]
        rfl
      · simp only [hp, ↓reduceIte]; dsimp only [vs']
        rw [List.getElem?_set_ne (Ne.symm hn), List.getElem?_set_ne (Ne.symm hp)]
  refine ⟨hb', hlen', ?_⟩
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      trail_lits_lt := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; split
        · exact hlit
        · exact hw.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        change i < (h.trail_end + 1#64).toNat at hi; change j < (h.trail_end + 1#64).toNat at hj
        rw [hte_add] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv
        by_cases hie : i = h.trail_end.toNat
        · by_cases hje : j = h.trail_end.toNat
          · exact hie.trans hje.symm
          · simp [hie, hje] at hdv; exact absurd hdv.symm (hnot_var j (by omega))
        · by_cases hje : j = h.trail_end.toNat
          · simp [hie, hje] at hdv; exact absurd hdv (hnot_var i (by omega))
          · simp [hie, hje] at hdv; exact hw.trail_vars_nodup i j (by omega) (by omega) hdv
      vals_domain := fun l hl => by
        rw [hvals_get l hl]
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          by_cases hp : l = lit.toNat
          · simp [hp]
          · simp only [hp, ↓reduceIte]; exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by
        have hl' : l < 2 * h.cur_vars.toNat := hl
        have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hl'
        rw [hvals_get l hl', hvals_get (l ^^^ 1) hl1]
        by_cases hln : l = lit.toNat ^^^ 1
        · subst hln; simp [nat_xor1_xor1, hne_lit.symm]
        · by_cases hlp : l = lit.toNat
          · subst hlp; simp [hne_lit.symm]
          · have h1n : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun h => hlp (by
              have := congrArg (· ^^^ 1) h; rwa [nat_xor1_xor1, nat_xor1_xor1] at this)
            have h1p : l ^^^ 1 ≠ lit.toNat := fun h => hln (by
              have := congrArg (· ^^^ 1) h; rwa [nat_xor1_xor1] at this)
            simp only [hln, hlp, h1n, h1p, ↓reduceIte]
            exact hw.vals_neg_iff l hl
      trail_vals_true := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; rw [hvals_get _ hlit]; simp [hne_lit.symm]
        · simp only [hie, ↓reduceIte]
          have hi0 : i < h.trail_end.toNat := by omega
          have hl_lt := hw.trail_lits_lt i hi0
          have hnv : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := hnot_var i hi0
          have h1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun h =>
            hnv (by rw [h, nat_xor1_div2])
          have h2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun h => hnv (by rw [h])
          rw [hvals_get _ hl_lt]; simp only [h1, h2, ↓reduceIte]
          exact hw.trail_vals_true i hi0
      vals_lvl_zero := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; dsimp only [vs', v]
            rw [List.getElem?_set_self (by rw [hlvl_len]; exact hv_lt)]; rfl
          · simp only [hp, ↓reduceIte] at h1
            have hne_v : l / 2 ≠ v := fun hdv => by
              rcases (litVar_eq_iff l lit.toNat).mp hdv with rfl | rfl <;> contradiction
            dsimp only [vs']
            rw [List.getElem?_set_ne (Ne.symm hne_v)]
            exact hw.vals_lvl_zero l hl h1
      vals_level0_sound := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; exact hent
          · simp only [hp, ↓reduceIte] at h1
            exact hw.vals_level0_sound l hl h1
      trail_pos_inv := fun i hi => by
        change i < (h.trail_end + 1#64).toNat at hi; rw [hte_add] at hi
        rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte]; dsimp only [vs', v]
          rw [List.getElem?_set_self (by rw [htp_len]; exact hv_lt), Option.getD_some,
            bv32_ofNat_toNat (by omega)]
        · simp only [hie, ↓reduceIte]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
          exact hw.trail_pos_inv i (by omega)
      vals_level0_rsn_none := fun l hl h1 => by
        rw [hvals_get l hl] at h1
        by_cases hn : l = lit.toNat ^^^ 1
        · simp [hn] at h1
        · simp only [hn, ↓reduceIte] at h1
          by_cases hp : l = lit.toNat
          · subst hp; dsimp only [vs', v]
            rw [List.getElem?_set_self (by rw [hrsn_len]; exact hv_lt)]; rfl
          · simp only [hp, ↓reduceIte] at h1
            have hne_v : l / 2 ≠ v := fun hdv => by
              rcases (litVar_eq_iff l lit.toNat).mp hdv with rfl | rfl <;> contradiction
            dsimp only [vs']
            rw [List.getElem?_set_ne (Ne.symm hne_v)]
            exact hw.vals_level0_rsn_none l hl h1
      srch_ok := hw.srch_ok }

/-- Variant of `level0WitnessInv_assignLvl0` for `Backtrack.assignAtLevelSpec` (`alvl = 0`)
with VMTF/VSIDS deactivation arrays (`q_prev, q_next, heap, pos`) and header cursors. -/
public theorem level0WitnessInv_assignLvl0_deact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h densePropArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat) (hph_len : phases'.length = h.max_vars.toNat)
    (hqp_len : qp'.length = h.max_vars.toNat) (hqn_len : qn'.length = h.max_vars.toNat)
    (hhp_len : hp'.length = h.max_vars.toNat) (hps_len : ps'.length = h.max_vars.toNat)
    (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
      unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
      ql').set_heap_len hl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs.level.set v 0#32, reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
    DenseHdrBounds h' ∧ ArrLensOk h' densePropArrs vs' ∧ Level0WitnessInv F0 F_cur h' vs' := by
  intro v h' vs'
  obtain ⟨hb0, hlen0, hw0⟩ :=
    level0WitnessInv_assignLvl0 hb hlen hw hlit hun hent hfl_len hph_len unass' unfl'
  refine ⟨{ hb0 with }, fun a ha => ?_, { hw0 with cur_level_zero := hw0.cur_level_zero }⟩
  have hcfg : (((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
      unfl').CfgEq h' := rfl
  change (vs'.get a).length = expectedArrLen h' a
  rw [expectedArrLen_congr_hdr hcfg]
  cases a with
  | q_prev => exact hqp_len
  | q_next => exact hqn_len
  | heap => exact hhp_len
  | pos => exact hps_len
  | _ => exact hlen0 _ ha


end LeanQbe.T.Examples.Kissat.Proofs.Dense
