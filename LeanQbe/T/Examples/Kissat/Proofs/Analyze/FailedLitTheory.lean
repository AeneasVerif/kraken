/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Pure Failed-Literal Resolution Theory (`Proofs.Analyze.FailedLitTheory`)

Small-footprint failed-literal trail implication (`fl_trail_imp`, `failedLit_not_failed_of_confl`),
marked-trail lists (`flIdxs`, `flLits`), resolution step (`fl_resolve_step`), state invariant
(`FailedStateOk`), and post-loop OTFS/sparse bridges over `Spec.Analyze.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure SAT / Resolution Helpers -/

public theorem fl_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l := litNeg_litNeg l

public theorem fl_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_div_two, Nat.testBit_xor]
  have h1 : (1 : Nat).testBit (i + 1) = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : 1 / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (by
      have := Nat.one_le_two_pow (n := i); rw [Nat.pow_succ]; omega)
    simp [this]
  rw [h1, Bool.xor_false]

public theorem fl_sat_false_of_xor1 {α : Nat → Bool} {q : Nat} (hq : (cnfClause [q]).Sat α) :
    ¬ (cnfClause [q ^^^ 1]).Sat α :=
  fun hqf => (sat_cnfClause_litNeg_iff α q).mp hqf hq

public theorem fl_sat_taut {α : Nat → Bool} (x : Nat) : (cnfClause [x ^^^ 1, x]).Sat α := by
  rw [clause_sat_cnfClause_iff]
  by_cases hx : (cnfClause [x]).Sat α
  · exact ⟨x, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
      (sat_cnfClause_singleton α x).mp hx⟩
  · exact ⟨x ^^^ 1, List.mem_cons_self,
      (sat_cnfClause_singleton α _).mp ((sat_cnfClause_litNeg_iff α x).mpr hx)⟩

public theorem fl_sat_not_pair {α : Nat → Bool} {a b : Nat}
    (hb : ¬ (cnfClause [b]).Sat α) (hab : (cnfClause [a, b]).Sat α) :
    (cnfClause [a]).Sat α := by
  obtain ⟨l, hl, hlt⟩ := (clause_sat_cnfClause_iff α [a, b]).mp hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact (sat_cnfClause_singleton α _).mpr hlt
  · exact absurd ((sat_cnfClause_singleton α _).mpr hlt) hb

public theorem fl_sat_not_pair_snd {α : Nat → Bool} {a b : Nat}
    (ha : ¬ (cnfClause [a]).Sat α) (hab : (cnfClause [a, b]).Sat α) :
    (cnfClause [b]).Sat α := by
  obtain ⟨l, hl, hlt⟩ := (clause_sat_cnfClause_iff α [a, b]).mp hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact absurd ((sat_cnfClause_singleton α _).mpr hlt) ha
  · exact (sat_cnfClause_singleton α _).mpr hlt

public theorem fl_entails_weakening {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [b])) : F.EntailsClause (cnfClause [a, b]) := by
  rw [CNF.entails_clause_def]; intro α hα
  rw [clause_sat_cnfClause_iff]
  exact ⟨b, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
    (sat_cnfClause_singleton α b).mp (CNF.entails_clause_def.mp h α hα)⟩

public theorem fl_entails_of_clause {F_cur : List (List Nat)} {C L : List Nat}
    (hC : (cnfOfClauses F_cur).EntailsClause (cnfClause C))
    (hIn : ∀ q ∈ C, (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨ q ∈ L) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause L) := by
  rw [CNF.entails_clause_def]; intro α hα
  obtain ⟨q, hqm, hqt⟩ := (clause_sat_cnfClause_iff α C).mp (CNF.entails_clause_def.mp hC α hα)
  rcases hIn q hqm with hq0 | hql
  · have hnf := fl_sat_false_of_xor1 (CNF.entails_clause_def.mp hq0 α hα)
    rw [fl_xor1_xor1] at hnf
    exact absurd ((sat_cnfClause_singleton α q).mpr hqt) hnf
  · exact (clause_sat_cnfClause_iff α L).mpr ⟨q, hql, hqt⟩

public theorem fl_take_succ_list {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (P : α → Prop) (hpre : ∀ q ∈ xs.take i, P q) (hiP : P (xs[i]'hi)) :
    ∀ q ∈ xs.take (i + 1), P q := by
  intro q hq
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hpre q hq
  · exact hiP

/-! ## 2. Trail Implication & Failed-Literal Soundness -/

public theorem fl_trail_imp {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hcl1 : h.cur_level.toNat = 1) {failed : Nat}
    (hval : vs.values[failed]?.getD 0#8 = 1#8) (hf_lt : failed < 2 * h.cur_vars.toNat)
    (hlvl : (vs.level[failed / 2]?.getD 0#32).toNat = 1)
    (hrsn : vs.reason[failed / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    ∀ j < cut, (cnfOfClauses F_cur).EntailsClause
      (cnfClause [failed ^^^ 1, (vs.trail[j]?.getD 0#32).toNat]) := by
  obtain ⟨idx_d, hid_lt, hid_eq⟩ := hw.vals_pos_on_trail failed hf_lt hval (by rw [hlvl]; omega)
  intro j
  refine @Nat.strongRecOn (fun j => j < cut → (cnfOfClauses F_cur).EntailsClause
    (cnfClause [failed ^^^ 1, (vs.trail[j]?.getD 0#32).toNat])) j fun j ih hj => by
    have hj_te : j < h.trail_end.toNat := Nat.lt_of_lt_of_le hj hw.cut_le
    let p := (vs.trail[j]?.getD 0#32).toNat
    by_cases hl0 : (vs.level[p / 2]?.getD 0#32).toNat = 0
    · exact fl_entails_weakening (hw.vals_level0_sound p (hw.trail_lits_lt j hj_te)
        (hw.trail_vals_true j hj_te) hl0)
    · have hl_pos : 0 < (vs.level[p / 2]?.getD 0#32).toNat := Nat.pos_of_ne_zero hl0
      have hl_1 : (vs.level[p / 2]?.getD 0#32).toNat = 1 := by
        have hle := hw.vals_lvl_le p (hw.trail_lits_lt j hj_te) (hw.trail_vals_true j hj_te)
        rw [hcl1] at hle; exact Nat.le_antisymm hle hl_pos
      by_cases hrsn_none : vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · have hle1 := hw.dec_earliest j idx_d hj_te hid_lt
          (by rw [hid_eq]; exact hl_1.trans hlvl.symm)
          ⟨by rw [hid_eq, hlvl]; omega, by rw [hid_eq]; exact hrsn⟩
        have hle2 := hw.dec_earliest idx_d j hid_lt hj_te
          (by rw [hid_eq]; exact hlvl.trans hl_1.symm) ⟨hl_pos, hrsn_none⟩
        have hji : j = idx_d := by omega
        have hp_eq : p = failed := by dsimp only [p]; rw [hji, hid_eq]
        rw [show (vs.trail[j]?.getD 0#32).toNat = p from rfl, hp_eq]
        rw [CNF.entails_clause_def]; intro α _; exact fl_sat_taut failed
      · have hr := hw.reason_inv_cut j hj hrsn_none
        dsimp only at hr
        by_cases hbin : (vs.reason[p / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hr
          obtain ⟨hot_lt, hent_bin, ⟨hl0_ot, hf_ot⟩ | ⟨m, hm_j, hm_eq, _⟩⟩ := hr
          · rw [CNF.entails_clause_def]; intro α hα
            have hot_neg_lt :
                (vs.reason[p / 2]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat ^^^ 1 <
                  2 * h.cur_vars.toNat := by
              dsimp only [p]
              have := fl_xor1_div2
                (vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                  0x7FFFFFFF#32).toNat
              omega
            have hent_ot := hw.vals_level0_sound _ hot_neg_lt
              ((hw.vals_neg_iff _ hot_lt).mp hf_ot) (by rw [fl_xor1_div2]; exact hl0_ot)
            have hot_false := fl_sat_false_of_xor1 (CNF.entails_clause_def.mp hent_ot α hα)
            rw [fl_xor1_xor1] at hot_false
            exact (clause_sat_cnfClause_iff α _).mpr
              ⟨p, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
                (sat_cnfClause_singleton α p).mp
                  (fl_sat_not_pair hot_false (CNF.entails_clause_def.mp hent_bin α hα))⟩
          · have hm_imp := ih m hm_j (by omega)
            rw [CNF.entails_clause_def]; intro α hα
            by_cases hfn : (cnfClause [failed ^^^ 1]).Sat α
            · exact (clause_sat_cnfClause_iff α _).mpr ⟨failed ^^^ 1, List.mem_cons_self,
                (sat_cnfClause_singleton α _).mp hfn⟩
            · have hot_neg := fl_sat_not_pair_snd hfn (CNF.entails_clause_def.mp hm_imp α hα)
              rw [hm_eq] at hot_neg
              have hot_false := fl_sat_false_of_xor1 hot_neg
              rw [fl_xor1_xor1] at hot_false
              exact (clause_sat_cnfClause_iff α _).mpr
                ⟨p, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
                  (sat_cnfClause_singleton α p).mp
                    (fl_sat_not_pair hot_false (CNF.entails_clause_def.mp hent_bin α hα))⟩
        · rw [ite_eq_right hbin] at hr
          obtain ⟨href, hng, hall⟩ := hr
          have hent_lg := hw.arena.entails _ href hng
          rw [CNF.entails_clause_def]; intro α hα
          by_cases hfn : (cnfClause [failed ^^^ 1]).Sat α
          · exact (clause_sat_cnfClause_iff α _).mpr ⟨failed ^^^ 1, List.mem_cons_self,
              (sat_cnfClause_singleton α _).mp hfn⟩
          · obtain ⟨q, hqm, hqt⟩ :=
              (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent_lg α hα)
            rcases hall q hqm with hqp | ⟨hl0_q, hf_q⟩ | ⟨m, hm_j, hm_eq, _⟩
            · exact (clause_sat_cnfClause_iff α _).mpr
                ⟨p, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
                  by dsimp only [p]; rw [← hqp]; exact hqt⟩
            · have hq_lt := hw.arena.lits_lt _ href hng q hqm
              have hq_neg_lt : q ^^^ 1 < 2 * h.cur_vars.toNat := by
                have := fl_xor1_div2 q; omega
              have hqn := CNF.entails_clause_def.mp
                (hw.vals_level0_sound _ hq_neg_lt ((hw.vals_neg_iff q hq_lt).mp hf_q)
                  (by rw [fl_xor1_div2]; exact hl0_q)) α hα
              have hqf := fl_sat_false_of_xor1 hqn
              rw [fl_xor1_xor1] at hqf
              exact absurd ((sat_cnfClause_singleton α q).mpr hqt) hqf
            · have hm_imp := ih m hm_j (by omega)
              have hqn := fl_sat_not_pair_snd hfn (CNF.entails_clause_def.mp hm_imp α hα)
              rw [hm_eq] at hqn
              have hqf := fl_sat_false_of_xor1 hqn
              rw [fl_xor1_xor1] at hqf
              exact absurd ((sat_cnfClause_singleton α q).mpr hqt) hqf

private theorem fl_falsified_not_failed_false {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hcl1 : h.cur_level.toNat = 1) {failed l : Nat}
    (himp : ∀ j < cut, (cnfOfClauses F_cur).EntailsClause
      (cnfClause [failed ^^^ 1, (vs.trail[j]?.getD 0#32).toNat]))
    (hl_lt : l < 2 * h.cur_vars.toNat) (hfals : vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcut_m : (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1)
    {α : Nat → Bool} (hα : (cnfOfClauses F_cur).Sat α)
    (hnf : ¬ (cnfClause [failed ^^^ 1]).Sat α) :
    (cnfClause [l]).Sat α → False := fun hl_sat => by
  have hl_div : (l ^^^ 1) / 2 = l / 2 := fl_xor1_div2 l
  have hl_neg_lt : l ^^^ 1 < 2 * h.cur_vars.toNat := by omega
  have hval_opp := (hw.vals_neg_iff l hl_lt).mp hfals
  by_cases hl0 : (vs.level[l / 2]?.getD 0#32).toNat = 0
  · have hent_op := hw.vals_level0_sound _ hl_neg_lt hval_opp (by rw [hl_div]; exact hl0)
    exact fl_sat_false_of_xor1 hl_sat (CNF.entails_clause_def.mp hent_op α hα)
  · obtain ⟨i, hi_te, hi_eq⟩ := hw.vals_pos_on_trail (l ^^^ 1) hl_neg_lt hval_opp
      (by rw [hl_div]; exact Nat.pos_of_ne_zero hl0)
    have hl_cl : (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat := by
      have hi_lvl := hw.vals_lvl_le _ (hw.trail_lits_lt i hi_te) (hw.trail_vals_true i hi_te)
      rw [hi_eq, hl_div, hcl1] at hi_lvl; rw [hcl1]; omega
    obtain ⟨m, hm_cut, hm_eq⟩ := hcut_m hl_cl
    have hsat_neg := fl_sat_not_pair_snd hnf (CNF.entails_clause_def.mp (himp m hm_cut) α hα)
    rw [hm_eq] at hsat_neg
    exact fl_sat_false_of_xor1 hl_sat hsat_neg

public theorem failedLit_not_failed_of_confl {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hcl1 : h.cur_level.toNat = 1) (hc : LearnConflictOkCut F_cur cut h vs) {failed : Nat}
    (himp : ∀ j < cut, (cnfOfClauses F_cur).EntailsClause
      (cnfClause [failed ^^^ 1, (vs.trail[j]?.getD 0#32).toNat])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [failed ^^^ 1]) := by
  rw [CNF.entails_clause_def]; intro α hα
  by_cases hnf : (cnfClause [failed ^^^ 1]).Sat α
  · exact hnf
  · exfalso
    rcases hc with ⟨hcw, hcc⟩
    by_cases hct : h.confl_type = 1#64
    · rw [ite_eq_left hct] at hcc
      rcases hcw with ⟨_, h0lt, h1lt, hf0, hf1, hent⟩ | ⟨hne, _⟩
      · obtain ⟨l, hl_mem, hl_t⟩ :=
          (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hα)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_mem
        rcases hl_mem with rfl | rfl
        · exact fl_falsified_not_failed_false hw hcl1 himp h0lt hf0 hcc.1 hα hnf
            ((sat_cnfClause_singleton α _).mpr hl_t)
        · exact fl_falsified_not_failed_false hw hcl1 himp h1lt hf1 hcc.2 hα hnf
            ((sat_cnfClause_singleton α _).mpr hl_t)
      · exact absurd hct (by rw [hne]; decide)
    · rw [ite_eq_right hct] at hcc
      rcases hcw with ⟨h1, _⟩ | ⟨_, href, hng, hfals⟩
      · exact absurd h1 hct
      · obtain ⟨l, hl_mem, hl_t⟩ :=
          (clause_sat_cnfClause_iff α _).mp
            (CNF.entails_clause_def.mp (hw.arena.entails _ href hng) α hα)
        exact fl_falsified_not_failed_false hw hcl1 himp (hw.arena.lits_lt _ href hng l hl_mem)
          (hfals l hl_mem) (hcc l hl_mem) hα hnf ((sat_cnfClause_singleton α _).mpr hl_t)

/-! ## 3. Marked-Trail Lists (`flIdxs`, `flLits`) & Resolution Step -/

@[expose] public def flIdxs (mrk : List (BitVec 8)) (trl : List (BitVec 32)) : Nat → List Nat
  | 0 => []
  | t + 1 =>
    if mrk[(trl[t]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 then t :: flIdxs mrk trl t
    else flIdxs mrk trl t

@[expose] public def flLits (mrk : List (BitVec 8)) (trl : List (BitVec 32)) (t : Nat) : List Nat :=
  (flIdxs mrk trl t).map fun j => (trl[j]?.getD 0#32).toNat ^^^ 1

public theorem flIdxs_succ_marked {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t : Nat}
    (hm : mrk[(trl[t]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) :
    flIdxs mrk trl (t + 1) = t :: flIdxs mrk trl t := by
  rw [flIdxs, ite_eq_left hm]

public theorem flIdxs_succ_unmarked {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t : Nat}
    (hm : mrk[(trl[t]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8) :
    flIdxs mrk trl (t + 1) = flIdxs mrk trl t := by
  rw [flIdxs, ite_eq_right (fun hn => hn hm)]

public theorem flIdxs_length_le (mrk : List (BitVec 8)) (trl : List (BitVec 32)) (t : Nat) :
    (flIdxs mrk trl t).length ≤ t := by
  induction t with
  | zero => simp [flIdxs]
  | succ i ih =>
    rw [flIdxs]
    by_cases hm : mrk[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8
    · rw [ite_eq_left hm, List.length_cons]; omega
    · rw [ite_eq_right hm]; omega

public theorem flIdxs_eq_nil_of_zero {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t : Nat}
    (hz : ∀ j < t, mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8) :
    flIdxs mrk trl t = [] := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [flIdxs_succ_unmarked (hz i (Nat.lt_succ_self i))]
    exact ih (fun j hj => hz j (Nat.lt_succ_of_lt hj))

public theorem flIdxs_congr {mrk1 mrk2 : List (BitVec 8)} {trl : List (BitVec 32)} {t : Nat}
    (heq : ∀ j < t, mrk1[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 =
      mrk2[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8) :
    flIdxs mrk1 trl t = flIdxs mrk2 trl t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [flIdxs, flIdxs, heq i (Nat.lt_succ_self i), ih (fun j hj => heq j (Nat.lt_succ_of_lt hj))]

public theorem flIdxs_eq_of_unmarked_above {mrk : List (BitVec 8)} {trl : List (BitVec 32)}
    {t1 t2 : Nat} (hle : t1 ≤ t2)
    (hun : ∀ j, t1 ≤ j → j < t2 → mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8) :
    flIdxs mrk trl t2 = flIdxs mrk trl t1 := by
  induction t2 with
  | zero =>
    obtain rfl : t1 = 0 := by omega
    rfl
  | succ i ih =>
    by_cases heq : t1 = i + 1
    · subst heq; rfl
    · rw [flIdxs_succ_unmarked (hun i (by omega) (Nat.lt_succ_self i))]
      exact ih (by omega) (fun j h1 h2 => hun j h1 (Nat.lt_succ_of_lt h2))

public theorem flLits_congr_idxs {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t1 t2 : Nat}
    (h : flIdxs mrk trl t1 = flIdxs mrk trl t2) : flLits mrk trl t1 = flLits mrk trl t2 := by
  unfold flLits; rw [h]

public theorem flLits_succ_marked {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t' : Nat}
    (hm : mrk[(trl[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) :
    flLits mrk trl (t' + 1) = ((trl[t']?.getD 0#32).toNat ^^^ 1) :: flLits mrk trl t' := by
  unfold flLits; rw [flIdxs_succ_marked hm, List.map_cons]

public theorem flLits_eq_singleton_of_len1 {mrk : List (BitVec 8)} {trl : List (BitVec 32)}
    {t' : Nat} (hm : mrk[(trl[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (h1 : (flIdxs mrk trl (t' + 1)).length = 1) :
    flLits mrk trl (t' + 1) = [(trl[t']?.getD 0#32).toNat ^^^ 1] := by
  have hlen0 : (flIdxs mrk trl t').length = 0 := by
    rw [flIdxs_succ_marked hm, List.length_cons] at h1; omega
  have hnil : flIdxs mrk trl t' = [] := List.length_eq_zero_iff.mp hlen0
  rw [flLits_succ_marked hm, show flLits mrk trl t' = [] from by unfold flLits; rw [hnil]; rfl]

public theorem flIdxs_mem_iff {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t j : Nat} :
    j ∈ flIdxs mrk trl t ↔ j < t ∧ mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 := by
  induction t with
  | zero => simp [flIdxs]
  | succ i ih =>
    rw [flIdxs]
    by_cases hm : mrk[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8
    · rw [ite_eq_left hm, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hj, hjm⟩)
        · exact ⟨Nat.lt_succ_self _, hm⟩
        · exact ⟨Nat.lt_succ_of_lt hj, hjm⟩
      · rintro ⟨hj, hjm⟩
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨by omega, hjm⟩
    · rw [ite_eq_right hm, ih]
      constructor
      · rintro ⟨hj, hjm⟩; exact ⟨Nat.lt_succ_of_lt hj, hjm⟩
      · rintro ⟨hj, hjm⟩
        have hne : j ≠ i := fun hji => hm (by rw [← hji]; exact hjm)
        exact ⟨by omega, hjm⟩

public theorem flLits_mem_already_marked {mrk : List (BitVec 8)} {trl : List (BitVec 32)}
    {t m : Nat} (hm : m < t)
    (hmrk : mrk[(trl[m]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) :
    ((trl[m]?.getD 0#32).toNat ^^^ 1) ∈ flLits mrk trl t := by
  unfold flLits; rw [List.mem_map]
  exact ⟨m, flIdxs_mem_iff.mpr ⟨hm, hmrk⟩, rfl⟩

public theorem flIdxs_set_of_ne {mrk : List (BitVec 8)} {trl : List (BitVec 32)} {t ov : Nat}
    (hmiss : ∀ j < t, (trl[j]?.getD 0#32).toNat / 2 ≠ ov) :
    flIdxs (mrk.set ov 1#8) trl t = flIdxs mrk trl t :=
  flIdxs_congr fun j hj => by rw [List.getElem?_set_ne (Ne.symm (hmiss j hj))]

public theorem flIdxs_set_marked {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    {mrk : List (BitVec 8)} {t ov : Nat} (ht : t ≤ h.trail_end.toNat) (hov_len : ov < mrk.length)
    (hmrk0 : mrk[ov]?.getD 0#8 = 0#8)
    (hm : ∃ m < t, (vs.trail[m]?.getD 0#32).toNat / 2 = ov) :
    (flIdxs (mrk.set ov 1#8) vs.trail t).length = (flIdxs mrk vs.trail t).length + 1 ∧
    (∀ j ∈ flIdxs mrk vs.trail t, j ∈ flIdxs (mrk.set ov 1#8) vs.trail t) ∧
    (∀ l ∈ flLits mrk vs.trail t, l ∈ flLits (mrk.set ov 1#8) vs.trail t) ∧
    (∀ m < t, (vs.trail[m]?.getD 0#32).toNat / 2 = ov →
      ((vs.trail[m]?.getD 0#32).toNat ^^^ 1) ∈ flLits (mrk.set ov 1#8) vs.trail t) := by
  have hlen_set : (flIdxs (mrk.set ov 1#8) vs.trail t).length =
      (flIdxs mrk vs.trail t).length + 1 := by
    induction t with
    | zero => obtain ⟨m, hm0, _⟩ := hm; omega
    | succ t' ih =>
      rw [flIdxs, flIdxs]
      have ht'_lt : t' < h.trail_end.toNat := by omega
      by_cases hov : (vs.trail[t']?.getD 0#32).toNat / 2 = ov
      · have hmiss : ∀ j < t', (vs.trail[j]?.getD 0#32).toNat / 2 ≠ ov := fun j hj heq => by
          have hij := hw.trail_vars_nodup t' j ht'_lt (by omega) (hov.trans heq.symm); omega
        have hm_set : (mrk.set ov 1#8)[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 := by
          rw [hov, List.getElem?_set_self hov_len]; decide
        have hm_old : mrk[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 := by
          rw [hov]; exact hmrk0
        rw [ite_eq_left hm_set, ite_eq_right (fun hn => absurd hm_old hn), List.length_cons,
          flIdxs_set_of_ne hmiss]
      · obtain ⟨m, hm_lt, hm_eq⟩ := hm
        have hm_t' : m < t' := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hlt | rfl
          · exact hlt
          · exact absurd hm_eq hov
        have hmrk_eq : (mrk.set ov 1#8)[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 =
            mrk[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 := by
          rw [List.getElem?_set_ne (Ne.symm hov)]
        have ih_t' := ih (by omega) ⟨m, hm_t', hm_eq⟩
        by_cases hm_old : mrk[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8
        · have hm_new : (mrk.set ov 1#8)[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 := by
            rw [hmrk_eq]; exact hm_old
          rw [ite_eq_left hm_new, ite_eq_left hm_old, List.length_cons, List.length_cons, ih_t']
        · have hm_new : ¬ (mrk.set ov 1#8)[(vs.trail[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠
              0#8 := by rw [hmrk_eq]; exact hm_old
          rw [ite_eq_right hm_new, ite_eq_right hm_old, ih_t']
  have hmem_pres : ∀ j ∈ flIdxs mrk vs.trail t, j ∈ flIdxs (mrk.set ov 1#8) vs.trail t :=
    fun j hj => by
    obtain ⟨hj_lt, hj_nz⟩ := flIdxs_mem_iff.mp hj
    refine flIdxs_mem_iff.mpr ⟨hj_lt, ?_⟩
    by_cases heq : (vs.trail[j]?.getD 0#32).toNat / 2 = ov
    · rw [heq, List.getElem?_set_self hov_len]; decide
    · rwa [List.getElem?_set_ne (Ne.symm heq)]
  refine ⟨hlen_set, hmem_pres, fun l hl => ?_, fun m hm_lt hm_eq => ?_⟩
  · unfold flLits at hl ⊢; rw [List.mem_map] at hl ⊢
    obtain ⟨j, hj, rfl⟩ := hl
    exact ⟨j, hmem_pres j hj, rfl⟩
  · refine flLits_mem_already_marked hm_lt ?_
    rw [hm_eq, List.getElem?_set_self hov_len]; decide

public theorem fl_resolve_step {F_cur : List (List Nat)} {trl : List (BitVec 32)}
    {mrk mrk' : List (BitVec 8)} {t' : Nat} {R_lits : List Nat}
    (hPop : mrk[(trl[t']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits mrk trl (t' + 1))))
    (hPres : ∀ l ∈ flLits mrk trl t', l ∈ flLits mrk' trl t')
    (hRsnEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause R_lits))
    (hRsnIn : ∀ q ∈ R_lits,
      q = (trl[t']?.getD 0#32).toNat ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
      q ∈ flLits mrk' trl t') :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits mrk' trl t')) := by
  rw [CNF.entails_clause_def]; intro α hα
  by_cases hp : (cnfClause [(trl[t']?.getD 0#32).toNat ^^^ 1]).Sat α
  · have hpf : ¬ (cnfClause [(trl[t']?.getD 0#32).toNat]).Sat α := by
      simpa only [fl_xor1_xor1] using fl_sat_false_of_xor1 hp
    obtain ⟨q, hqm, hqt⟩ :=
      (clause_sat_cnfClause_iff α R_lits).mp (CNF.entails_clause_def.mp hRsnEnt α hα)
    rcases hRsnIn q hqm with hqp | hq0 | hq_in
    · rw [hqp] at hqt; exact absurd ((sat_cnfClause_singleton α _).mpr hqt) hpf
    · have hnf := fl_sat_false_of_xor1 (CNF.entails_clause_def.mp hq0 α hα)
      rw [fl_xor1_xor1] at hnf
      exact absurd ((sat_cnfClause_singleton α q).mpr hqt) hnf
    · exact (clause_sat_cnfClause_iff α _).mpr ⟨q, hq_in, hqt⟩
  · have hfl := CNF.entails_clause_def.mp hEnt α hα
    rw [flLits_succ_marked hPop, clause_sat_cnfClause_iff] at hfl
    obtain ⟨l, hl_mem, hlt⟩ := hfl
    rw [List.mem_cons] at hl_mem
    rcases hl_mem with rfl | hl_tail
    · exact absurd ((sat_cnfClause_singleton α _).mpr hlt) hp
    · exact (clause_sat_cnfClause_iff α _).mpr ⟨l, hPres l hl_tail, hlt⟩

public theorem fl_entails_step_falsified {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    {mrk : List (BitVec 8)} {t q : Nat} (_ht_le : t ≤ h.trail_end.toNat)
    (hq_lvl0 : (vs.level[q / 2]?.getD 0#32).toNat = 0 →
      ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1)
    (hq_pos : 0 < (vs.level[q / 2]?.getD 0#32).toNat →
      mrk[q / 2]?.getD 0#8 ≠ 0#8 ∧ ∃ m < t, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨ q ∈ flLits mrk vs.trail t := by
  by_cases hl0 : (vs.level[q / 2]?.getD 0#32).toNat = 0
  · left
    obtain ⟨m, hm_te, hm_eq⟩ := hq_lvl0 hl0
    have hm_lt := hw.trail_lits_lt m hm_te
    have hl0m : (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      rw [hm_eq, fl_xor1_div2]; exact hl0
    simpa [hm_eq] using hw.vals_level0_sound _ hm_lt (hw.trail_vals_true m hm_te) hl0m
  · right
    obtain ⟨hmrk, m, hm_t, hm_eq⟩ := hq_pos (Nat.pos_of_ne_zero hl0)
    have hmrk' : mrk[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 := by
      rw [hm_eq, fl_xor1_div2]; exact hmrk
    have hmem := flLits_mem_already_marked hm_t hmrk'
    rwa [hm_eq, fl_xor1_xor1] at hmem

/-! ## 4. Failed-Literal Analysis State Invariant (`FailedStateOk`) & Bridges -/

public noncomputable abbrev flUpdHdr (h : FullHdr) (mcl tl : BitVec 64) : FullHdr :=
  (h.set_min_clr_len mcl).set_tmp_len tl

public abbrev flUpdVs (vs : ArrVals) (mrk : List (BitVec 8))
    (tmp ws1 : List (BitVec 32)) : ArrVals :=
  { vs with mark := mrk, tmp_lits := tmp, work_stk1 := ws1 }

@[expose] public def FailedMarkedCut (h : FullHdr) (vs : ArrVals) (mrk : List (BitVec 8))
    (cut : Nat) : Prop :=
  ∀ v < h.cur_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
    (vs.level[v]?.getD 0#32).toNat = 1 ∧
    ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat / 2 = v

public theorem fl_mb_empty {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)} {cut : Nat}
    (hz : ∀ v < h.cur_vars.toNat, mrk[v]?.getD 0#8 = 0#8) : FailedMarkedCut h vs mrk cut :=
  fun v hv hnz => absurd (hz v hv) hnz

public structure FailedStateOk (h h1 : FullHdr) (vs vs1 : ArrVals) (cut : Nat) : Prop where
  len : FailedLitLengthsOk h1 vs1
  hdr : h1 = flUpdHdr h h1.min_clr_len h1.tmp_len
  vals : vs1 = flUpdVs vs vs1.mark vs1.tmp_lits vs1.work_stk1
  cov : AnaMarksCov h1 vs1.mark vs1.work_stk1
  mb : FailedMarkedCut h vs vs1.mark cut

public theorem failedLitLengthsOk_upd {h : FullHdr} {vs : ArrVals}
    (hl : FailedLitLengthsOk h vs) {mcl tl : BitVec 64}
    {mrk : List (BitVec 8)} {tmp ws1 : List (BitVec 32)}
    (hmcl : mcl.toNat ≤ h.max_vars.toNat) (htl : tl.toNat ≤ h.max_vars.toNat)
    (hmrk : mrk.length = h.max_vars.toNat) (htmp : tmp.length = h.max_vars.toNat)
    (hws1 : ws1.length = 2 * h.max_vars.toNat) :
    FailedLitLengthsOk (flUpdHdr h mcl tl) (flUpdVs vs mrk tmp ws1) :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    tmp_len_le := htl
    min_clr_len_le := hmcl
    values_len := hl.values_len
    mark_len := hmrk
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    tmp_lits_len := htmp
    repr_len := hl.repr_len
    arena_len_arr := hl.arena_len_arr
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    q_prev_len := hl.q_prev_len
    q_next_len := hl.q_next_len
    q_stamp_len := hl.q_stamp_len
    wsort_len := hl.wsort_len
    work_stk1_len := hws1
    score_len := hl.score_len
    scratch_buf_len := hl.scratch_buf_len
    trail_end_le := hl.trail_end_le
    propagated_le := hl.propagated_le
    trail_len := hl.trail_len
    trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len
    frame_dec_len := hl.frame_dec_len
    phases_len := hl.phases_len
    phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len }

public theorem fl_stateOk_init {h : FullHdr} {vs : ArrVals} {cut : Nat}
    (hl : FailedLitLengthsOk h vs) (hmz : MrkZero h vs.mark) :
    FailedStateOk h (h.set_min_clr_len 0#64) vs vs cut := by
  have heq : h.set_min_clr_len 0#64 = flUpdHdr h 0#64 h.tmp_len := by cases h; rfl
  refine ⟨?_, heq, by cases vs; rfl, anaMarksCov_empty hmz rfl,
    fl_mb_empty (fun v hv => hmz v (Nat.lt_of_lt_of_le hv hl.cur_vars_le))⟩
  rw [heq]
  exact failedLitLengthsOk_upd hl (by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _)
    hl.tmp_len_le hl.mark_len hl.tmp_lits_len hl.work_stk1_len

public theorem fl_stateOk_set_tmp {h h1 : FullHdr} {vs vs1 : ArrVals} {cut : Nat}
    (hok : FailedStateOk h h1 vs vs1 cut) {tmp' : List (BitVec 32)}
    (htlen : tmp'.length = h.max_vars.toNat) :
    FailedStateOk h h1 vs { vs1 with tmp_lits := tmp' } cut := by
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  refine ⟨{ hok.len with tmp_lits_len := hmv ▸ htlen }, hok.hdr, ?_, hok.cov, hok.mb⟩
  rw [hok.vals]

public theorem fl_stateOk_set_tmp_len {h h1 : FullHdr} {vs vs1 : ArrVals} {cut : Nat}
    (hok : FailedStateOk h h1 vs vs1 cut) {tmp' : List (BitVec 32)} {tl' : BitVec 64}
    (htlen : tmp'.length = h.max_vars.toNat) (htl' : tl'.toNat ≤ h.max_vars.toNat) :
    FailedStateOk h (h1.set_tmp_len tl') vs { vs1 with tmp_lits := tmp' } cut := by
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  have hhdr : h1.set_tmp_len tl' = flUpdHdr h h1.min_clr_len tl' := by
    rw [hok.hdr]; cases h; rfl
  refine ⟨{ hok.len with tmp_len_le := hmv ▸ htl', tmp_lits_len := hmv ▸ htlen },
    hhdr, by rw [hok.vals], anaMarksCov_congr_hdr rfl rfl rfl hok.cov, hok.mb⟩

public theorem fl_stateOk_clear {h h1 : FullHdr} {vs vs1 : ArrVals} {cut : Nat}
    (hok : FailedStateOk h h1 vs vs1 cut) {mrk' : List (BitVec 8)}
    (hml : mrk'.length = h.max_vars.toNat) (hmz : MrkZero h mrk') :
    FailedStateOk h (h1.set_min_clr_len 0#64) vs { vs1 with mark := mrk' } cut := by
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  have hcv : h1.cur_vars = h.cur_vars := by rw [hok.hdr]; rfl
  have hhdr : h1.set_min_clr_len 0#64 = flUpdHdr h 0#64 h1.tmp_len := by
    rw [hok.hdr]; cases h; rfl
  refine ⟨{ hok.len with
      mark_len := hmv ▸ hml
      min_clr_len_le := by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _ },
    hhdr, by rw [hok.vals],
    anaMarksCov_empty (h := h1.set_min_clr_len 0#64) (fun v hv => hmz v (hmv ▸ hv)) rfl,
    fl_mb_empty (fun v hv => hmz v (Nat.lt_of_lt_of_le hv (hcv ▸ hmv ▸ hok.len.cur_vars_le)))⟩

public theorem fl_push_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t : Nat}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {q : BitVec 32}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (hcl1 : h.cur_level.toNat = 1)
    (hok : FailedStateOk h h1 vs vs1 cut) (ht_le : t ≤ h.trail_end.toNat)
    (hq_lt : q.toNat < 2 * h.cur_vars.toNat)
    (hmrk0 : vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8)
    (hlvl_pos : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat)
    (hq_t : ∃ m < t, (vs.trail[m]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hq_cut : ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = q.toNat ^^^ 1) :
    let ov := q.toNat / 2
    let h2 := h1.set_min_clr_len (h1.min_clr_len + 1#64)
    let vs2 := { vs1 with mark := vs1.mark.set ov 1#8,
                          work_stk1 := vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1#32) }
    h1.min_clr_len.toNat < h.cur_vars.toNat ∧
    FailedStateOk h h2 vs vs2 cut ∧
    (flIdxs vs2.mark vs.trail t).length = (flIdxs vs1.mark vs.trail t).length + 1 ∧
    (∀ l ∈ flLits vs1.mark vs.trail t, l ∈ flLits vs2.mark vs.trail t) ∧
    ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
      q.toNat ∈ flLits vs2.mark vs.trail t) := by
  intro ov h2 vs2
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  have hcv : h1.cur_vars = h.cur_vars := by rw [hok.hdr]; rfl
  have hov_lt : ov < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hq_lt
  have hpush := anaMarksCov_push hok.len.max_vars_lt hok.len.cur_vars_le hok.len.mark_len
    hok.len.work_stk1_len hok.cov (hcv ▸ hov_lt) hmrk0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt : h1.min_clr_len.toNat < h.cur_vars.toNat := hcv ▸ hpush.1
  have hov_eq : BitVec.ofNat 32 ov = q >>> 1#32 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, bv32_lshr1_toNat, Nat.mod_eq_of_lt (by have := q.isLt; omega)])
  have hcov2 : AnaMarksCov h2 vs2.mark vs2.work_stk1 := by
    have h2' := hpush.2; rw [hov_eq] at h2'; exact h2'
  obtain ⟨mc, hmc_cut, hmc_eq⟩ := hq_cut
  obtain ⟨mt, hmt_t, hmt_eq⟩ := hq_t
  have hmc_te : mc < h.trail_end.toNat := Nat.lt_of_lt_of_le hmc_cut hw.cut_le
  have hlvl1 : (vs.level[ov]?.getD 0#32).toNat = 1 := by
    have hlv_le := hw.vals_lvl_le _ (hw.trail_lits_lt mc hmc_te) (hw.trail_vals_true mc hmc_te)
    rw [hmc_eq, fl_xor1_div2, hcl1] at hlv_le
    exact Nat.le_antisymm hlv_le hlvl_pos
  have hmb2 : FailedMarkedCut h vs vs2.mark cut := fun v hv hnz => by
    by_cases hv_ov : v = ov
    · subst hv_ov; exact ⟨hlvl1, mc, hmc_cut, by rw [hmc_eq, fl_xor1_div2]⟩
    · rw [show vs2.mark = vs1.mark.set ov 1#8 from rfl, List.getElem?_set_ne (Ne.symm hv_ov)] at hnz
      exact hok.mb v hv hnz
  have hhdr2 : h2 = flUpdHdr h (h1.min_clr_len + 1#64) h1.tmp_len := by
    dsimp only [h2]; rw [hok.hdr]; cases h; rfl
  have hok2 : FailedStateOk h h2 vs vs2 cut :=
    ⟨{ hok.len with
        mark_len := by dsimp only [vs2, h2]; rw [List.length_set]; exact hok.len.mark_len
        work_stk1_len := by
          dsimp only [vs2, h2]; rw [List.length_set]; exact hok.len.work_stk1_len
        min_clr_len_le := Nat.le_trans hcov2.1 hok.len.cur_vars_le },
     hhdr2, by dsimp only [vs2]; rw [hok.vals], hcov2, hmb2⟩
  have hov_mrk : ov < vs1.mark.length := by
    rw [hok.len.mark_len, hmv]; exact Nat.lt_of_lt_of_le hov_lt (hcv ▸ hmv ▸ hok.len.cur_vars_le)
  have hidx := flIdxs_set_marked hw ht_le hov_mrk hmrk0 ⟨mt, hmt_t, by rw [hmt_eq, fl_xor1_div2]⟩
  have hmem := hidx.2.2.2 mt hmt_t (by rw [hmt_eq, fl_xor1_div2])
  rw [hmt_eq, fl_xor1_xor1] at hmem
  exact ⟨hmcl_lt, hok2, hidx.1, hidx.2.2.1, Or.inr hmem⟩

public theorem fl_otfsCoreInvW_of_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h1 : FullHdr} {vs vs1 : ArrVals}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (hok : FailedStateOk h h1 vs vs1 cut) :
    FailedLitOtfsCoreInvW F0 F_cur h1 vs1 := by
  rw [hok.hdr, hok.vals]
  refine { hw.toFailedLitOtfsCoreInvW with
    arena := arenaClausesInv_congr_hdr (h := h)
      (h' := flUpdHdr h h1.min_clr_len h1.tmp_len) rfl rfl hw.arena
    reason_inv_below := ?_ }
  intro idx hidx; dsimp only
  have hr1 := hw.reason_inv_below idx hidx; dsimp only at hr1
  intro hlv hne
  have hr2 := hr1 hlv hne
  by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hbin] at hr2 ⊢; exact hr2
  · rw [ite_eq_right hbin] at hr2 ⊢
    have hrefs : arenaClauseRefs (flUpdHdr h h1.min_clr_len h1.tmp_len) vs.arena =
        arenaClauseRefs h vs.arena := by unfold arenaClauseRefs; rfl
    rw [hrefs]; exact hr2

public theorem fl_post_bump_clear_otfs {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h_t h_b : FullHdr} {ext ext_b : List (BitVec 64)}
    {vs vs_t vs_b : ArrVals} {mrk_c : List (BitVec 8)}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hok_t : FailedStateOk h h_t vs vs_t cut)
    (hbp : BumpPost false hp h_t h_b ext ext_b vs_t vs_b ExtRel)
    (hlen_b : FailedLitLengthsOk h_b vs_b)
    (htrl_b : vs_b.trail = vs_t.trail) (htp_b : vs_b.trail_pos = vs_t.trail_pos)
    (hft_b : vs_b.frame_trail = vs_t.frame_trail) (hfd_b : vs_b.frame_dec = vs_t.frame_dec)
    (hml_c : mrk_c.length = h_b.max_vars.toNat) :
    let h_c := h_b.set_min_clr_len 0#64
    let vs_c : ArrVals := { vs_b with mark := mrk_c }
    FailedLitLengthsOk h_c vs_c ∧ FailedLitOtfsCoreInvW F0 F_cur h_c vs_c ∧
    h.CfgEq h_c ∧ h_c.cur_level = h.cur_level ∧ h_c.cur_vars = h.cur_vars ∧
    h_c.arena_len = h.arena_len ∧ h_c.wlen = h.wlen ∧ h_c.fuel = h.fuel ∧
    h_c.probing = h.probing ∧ h_c.dense_mode = h.dense_mode ∧ h_c.oom = h.oom ∧
    h_c.extend_len = h.extend_len ∧ vs_c.arena = vs.arena ∧ vs_c.frame_dec = vs.frame_dec ∧
    vs_c.tmp_lits = vs_t.tmp_lits := by
  intro h_c vs_c
  have hfr_tc : RestoreBumpHdrFrame h_t h_c := RestoreBumpHdrFrame.trans hbp.hdr ⟨rfl, rfl, rfl⟩
  have hcfg : h.CfgEq h_c := FullHdr.CfgEq.trans (by rw [hok_t.hdr]; rfl) hfr_tc.cfg
  have hext : h_c.extend_len = h.extend_len := hfr_tc.extend_len.trans (by rw [hok_t.hdr]; rfl)
  have hcv : h_c.cur_vars = h.cur_vars :=
    (congrArg CoreHdrExceptMcl.cur_vars hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hte : h_c.trail_end = h.trail_end :=
    (congrArg CoreHdrExceptMcl.trail_end hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hcl : h_c.cur_level = h.cur_level :=
    (congrArg CoreHdrExceptMcl.cur_level hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hal : h_c.arena_len = h.arena_len :=
    (congrArg CoreHdrExceptMcl.arena_len hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hwl : h_c.wlen = h.wlen :=
    (congrArg CoreHdrExceptMcl.wlen hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hfu : h_c.fuel = h.fuel :=
    (congrArg CoreHdrExceptMcl.fuel hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hpb : h_c.probing = h.probing :=
    (congrArg CoreHdrExceptMcl.probing hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hdm : h_c.dense_mode = h.dense_mode :=
    (congrArg CoreHdrExceptMcl.dense_mode hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hoom : h_c.oom = h.oom :=
    (congrArg CoreHdrExceptMcl.oom hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have hinc : h_c.inconsistent = h.inconsistent :=
    (congrArg CoreHdrExceptMcl.inconsistent hfr_tc.core).trans (by rw [hok_t.hdr]; rfl)
  have htrl : vs_c.trail = vs.trail := htrl_b.trans (by rw [hok_t.vals])
  have htp : vs_c.trail_pos = vs.trail_pos := htp_b.trans (by rw [hok_t.vals])
  have hft : vs_c.frame_trail = vs.frame_trail := hft_b.trans (by rw [hok_t.vals])
  have hfd : vs_c.frame_dec = vs.frame_dec := hfd_b.trans (by rw [hok_t.vals])
  have hvals_eq : vs_c.values = vs.values := hbp.values_eq.trans (by rw [hok_t.vals])
  have hlvl_eq : vs_c.level = vs.level := hbp.level_eq.trans (by rw [hok_t.vals])
  have hrsn_eq : vs_c.reason = vs.reason := hbp.reason_eq.trans (by rw [hok_t.vals])
  have har_eq : vs_c.arena = vs.arena := hbp.arena_eq.trans (by rw [hok_t.vals])
  have hlen_c : FailedLitLengthsOk h_c vs_c :=
    { hlen_b with
      min_clr_len_le := by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _
      mark_len := hml_c }
  have hotfs_c : FailedLitOtfsCoreInvW F0 F_cur h_c vs_c :=
    { ext_sound := by rw [hcv]; exact hw.ext_sound
      inconsistent_sound := by rw [hinc]; exact hw.inconsistent_sound
      dense_zero := hdm.trans hw.dense_zero
      arena := har_eq ▸ arenaClausesInv_congr_hdr (h := h) (h' := h_c) hcv hal hw.arena
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, htrl, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte, htrl]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv, hvals_eq]; exact hw.vals_domain
      vals_neg_iff := by rw [hcv, hvals_eq]; exact hw.vals_neg_iff
      trail_vals_true := by rw [hte, htrl, hvals_eq]; exact hw.trail_vals_true
      vals_pos_on_trail := by rw [hcv, hvals_eq, hlvl_eq, hte, htrl]; exact hw.vals_pos_on_trail
      vals_lvl_le := by rw [hcv, hvals_eq, hlvl_eq, hcl]; exact hw.vals_lvl_le
      dec_earliest := by rw [hte, htrl, hlvl_eq, hrsn_eq]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte, htrl, hlvl_eq]; exact hw.levels_inhabited
      vals_level0_sound := by rw [hcv, hvals_eq, hlvl_eq]; exact hw.vals_level0_sound
      trail_pos_inv := by rw [hte, htrl, htp]; exact hw.trail_pos_inv
      vals_level0_rsn_none := by rw [hcv, hvals_eq, hlvl_eq, hrsn_eq]; exact hw.vals_level0_rsn_none
      frame_trail_lt := by rw [hcl, hft, hte]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl, hft]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl, hft, htrl, hlvl_eq]; exact hw.frame_trail_before_lt
      reason_inv_below := by
        intro idx hidx; dsimp only; rw [hte] at hidx
        rw [htrl, hrsn_eq, hlvl_eq, hcl, har_eq, hvals_eq]
        have h1 := hw.reason_inv_below idx hidx; dsimp only at h1
        intro hlv hne
        have h2 := h1 hlv hne
        by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at h2 ⊢; rw [hcv]; exact h2
        · rw [ite_eq_right hbin] at h2 ⊢
          have hrefs : arenaClauseRefs h_c vs.arena = arenaClauseRefs h vs.arena := by
            unfold arenaClauseRefs; rw [hal]
          rw [hrefs]; exact h2
      reason_lit_mem_below := by
        intro idx hidx; dsimp only; rw [hte] at hidx
        rw [htrl, hrsn_eq, hlvl_eq, hcl, har_eq]
        exact hw.reason_lit_mem_below idx hidx }
  exact ⟨hlen_c, hotfs_c, hcfg, hcl, hcv, hal, hwl, hfu, hpb, hdm, hoom, hext,
    har_eq, hfd, hbp.tmp_lits_eq⟩

/-- Deactivation-aware wrapper around `fl_assign0_preserves_failedLitSparse`. -/
public theorem fl_assign0_deact_preserves_failedLitSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hlen : FailedLitLengthsOk h vs)
    (hc : FailedLitSparseCoreInvW F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {lit : BitVec 32} (hlt : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    (hfll : flags'.length = h.max_vars.toNat) (hphl : phases'.length = h.max_vars.toNat)
    (hqpl : qp'.length = h.max_vars.toNat) (hqnl : qn'.length = h.max_vars.toNat)
    (hhpl : hp'.length = h.max_vars.toNat) (hpsl : ps'.length = h.max_vars.toNat) :
    let v := lit.toNat / 2
    let h' : FullHdr :=
      { h with trail_end := h.trail_end + 1#64, unassigned := unass',
               unflushed := unfl', q_search_idx := qsi', q_search_stamp := qss',
               q_first := qf', q_last := ql', heap_len := hl' }
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
        phases := phases'
        q_prev := qp'
        q_next := qn'
        heap := hp'
        pos := ps' }
    FailedLitLengthsOk h' vs' ∧ FailedLitSparseCoreInvW F0 F_cur h' vs' := by
  obtain ⟨hlen0, hsp0⟩ := fl_assign0_preserves_failedLitSparse hlen hc hl0 hlt hun hent hfll hphl
    (unass' := unass')
  exact ⟨{ hlen0 with
      heap_len_arr := hhpl, pos_len := hpsl, q_prev_len := hqpl, q_next_len := hqnl },
    { ext_sound := hsp0.ext_sound
      inconsistent_sound := hsp0.inconsistent_sound
      dense_zero := hsp0.dense_zero
      arena := ⟨hsp0.arena.len_ok, hsp0.arena.refs_wf, hsp0.arena.shrk_term,
        hsp0.arena.lits_lt, hsp0.arena.entails⟩
      cur_level_le := hsp0.cur_level_le
      trail_lits_lt := hsp0.trail_lits_lt
      trail_vars_nodup := hsp0.trail_vars_nodup
      vals_domain := hsp0.vals_domain
      vals_neg_iff := hsp0.vals_neg_iff
      trail_vals_true := hsp0.trail_vals_true
      vals_pos_on_trail := hsp0.vals_pos_on_trail
      vals_lvl_le := hsp0.vals_lvl_le
      dec_earliest := hsp0.dec_earliest
      levels_inhabited := hsp0.levels_inhabited
      vals_level0_sound := hsp0.vals_level0_sound
      trail_pos_inv := hsp0.trail_pos_inv
      vals_level0_rsn_none := hsp0.vals_level0_rsn_none
      frame_trail_lt := hsp0.frame_trail_lt
      frame_trail_mono := hsp0.frame_trail_mono
      frame_trail_before_lt := hsp0.frame_trail_before_lt
      reason_inv_below := hsp0.reason_inv_below
      reason_lit_mem_below := hsp0.reason_lit_mem_below
      reason_inv := hsp0.reason_inv
      reason_lit_mem := hsp0.reason_lit_mem }⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
