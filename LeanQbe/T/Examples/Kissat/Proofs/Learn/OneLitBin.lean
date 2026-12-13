/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitCtx
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Binary-Conflict Branch for `kissat_one_literal_on_conflict_level` (`Proofs.Learn.OneLitBin`)

FrameCalc WP soundness proof of `Src.Learn.kissat_one_literal_on_conflict_level_body` when
`h.confl_type = 1#64`, including binary `jumpreasons` (`jr_ol`) via `bin_resolve`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem bin_jr_ret1_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2 : BitVec 64}
    {vs vs1 vs2 : ArrVals} {cut1 clvl : Nat} {forced jr : BitVec 32}
    {jlvlv nlvl unass3 unfl3 qsi3 qss3 qf3 ql3 hl3 : BitVec 64}
    {flags3 qp3 qn3 hp3 ps3 : List (BitVec 32)} {phases3 : List (BitVec 8)}
    (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvl)
    (hjl_le : jlvlv.toNat ≤ nlvl.toNat) (hnl_lt : nlvl.toNat < clvl)
    (hbt : BacktrackPost F0 F_cur h1 (backtrackHdr h1 te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2)
      vs1 vs2 nlvl)
    (hforced_lt : forced.toNat < 2 * h1.cur_vars.toNat)
    (hforced_lvl : (vs1.level[forced.toNat / 2]?.getD 0#32).toNat = clvl)
    (hjr_ne : jr ≠ 0xFFFFFFFF#32) (hjr_hi : (jr &&& 0x80000000#32) ≠ 0#32)
    (hot_lt : (jr &&& 0x7FFFFFFF#32).toNat < 2 * h1.cur_vars.toNat)
    (hent_j : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [forced.toNat, (jr &&& 0x7FFFFFFF#32).toNat]))
    (hot_f : vs2.values[(jr &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8)
    (hot_lv : (vs2.level[(jr &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat ≤ jlvlv.toNat)
    (hfl3 : flags3.length = h1.max_vars.toNat) (hph3 : phases3.length = h1.max_vars.toNat)
    (hqp3 : qp3.length = h1.max_vars.toNat) (hqn3 : qn3.length = h1.max_vars.toNat)
    (hhp3 : hp3.length = h1.max_vars.toNat) (hps3 : ps3.length = h1.max_vars.toNat) :
    let h2 := backtrackHdr h1 te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2
    let alvl := jlvlv.setWidth 32
    let h3 := assignLvlDeactHdr h2 unass3 unfl3 qsi3 qss3 qf3 ql3 hl3
    let vs3 := assignLvlDeactArrVals h2 vs2 forced jr alvl flags3 qp3 qn3 hp3 ps3 phases3
    (¬ (h2.cur_vars.toNat ≤ forced.toNat / 2 ∨ h2.max_vars.toNat ≤ h2.trail_end.toNat ∨
      vs2.values[forced.toNat]?.getD 0#8 ≠ 0#8)) ∧
    OneLitConflPost F0 F_cur h h3 vs vs3 1#64 := by
  intro h2 alvl h3 vs3
  have hmv := hobt.len1.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hobt.len1.cur_vars_le
  have hcl2 : h2.cur_level.toNat = nlvl.toNat := by rw [hbt.cur_level_eq, hobt.cl1_eq]; omega
  have hlen2 : OneLitLengthsOk h2 vs2 := oneLitLengths_of_backtrack hobt.len1 hbt
  have hw2 : LearnSparseCoreInvW F0 F_cur h2 vs2 :=
    hbt.sparse_of_otfs (by rw [hobt.cl1_eq]; exact hnl_lt)
  have har2 : vs2.arena = vs1.arena := hbt.unowned_eq .arena (by decide)
  have hf_un : vs2.values[forced.toNat]?.getD 0#8 = 0#8 := by
    rw [hbt.vals_eq _ hforced_lt, ite_eq_right (by rw [hforced_lvl]; omega)]
  have hte2_lt : h2.trail_end.toNat < h2.cur_vars.toNat :=
    learnOtfs_trail_end_lt_of_unassigned hw2.toLearnOtfsCoreInvW hforced_lt hf_un
  have hng : ¬ (h2.cur_vars.toNat ≤ forced.toNat / 2 ∨ h2.max_vars.toNat ≤ h2.trail_end.toNat ∨
      vs2.values[forced.toNat]?.getD 0#8 ≠ 0#8) :=
    not_or.mpr ⟨Nat.not_le.mpr (Nat.div_lt_of_lt_mul hforced_lt),
      not_or.mpr ⟨Nat.not_le.mpr (Nat.lt_of_lt_of_le hte2_lt hlen2.cur_vars_le),
        fun hc => hc hf_un⟩⟩
  have hcl_lt32 : clvl < 2 ^ 32 := by
    have := hobt.cl1_eq; have := hobt.hw1.cur_level_le; have := hobt.len1.trail_end_le; omega
  have halvl_eq : alvl.toNat = jlvlv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hl0 : alvl = 0#32 → (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat]) := by
    intro ha0
    have hj0 : jlvlv.toNat = 0 := by rw [← halvl_eq, ha0]; rfl
    have hot0 : (vs2.level[(jr &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      omega
    have hot_s := hw2.vals_level0_sound _ (nat_xor1_lt hot_lt)
      ((hw2.vals_neg_iff _ hot_lt).mp hot_f) (by rw [nat_xor1_div2]; exact hot0)
    exact entails_of_mem_or_false hent_j fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      exact hl.elim (fun he => he ▸ Or.inl List.mem_cons_self) fun he => Or.inr (he ▸ hot_s)
  have hrsn2 : 0 < alvl.toNat → jr ≠ 0xFFFFFFFF#32 →
      if (jr &&& 0x80000000#32) ≠ 0#32 then
        let ot := (jr &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h2.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat, ot]) ∧
        (((vs2.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs2.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h2.trail_end.toNat, (vs2.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs2.level[ot / 2]?.getD 0#32).toNat ≤ alvl.toNat)
      else
        jr.toNat ∈ arenaClauseRefs h2 vs2.arena ∧
        arenaClauseGarb vs2.arena jr.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs2.arena jr.toNat,
          q = forced.toNat ∨
          ((vs2.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs2.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h2.trail_end.toNat, (vs2.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs2.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat := fun _ _ => by
    rw [ite_eq_left hjr_hi, halvl_eq]
    refine ⟨hot_lt, hent_j, ?_⟩
    rcases Nat.eq_zero_or_pos (vs2.level[(jr &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat with
      hz | hp
    · exact Or.inl ⟨hz, hot_f⟩
    · obtain ⟨m, hm, hmeq⟩ := hw2.vals_pos_on_trail _ (nat_xor1_lt hot_lt)
        ((hw2.vals_neg_iff _ hot_lt).mp hot_f) (by rwa [nat_xor1_div2])
      exact Or.inr ⟨m, hm, hmeq, hot_lv⟩
  have hw3 : LearnSparseCoreInvW F0 F_cur h3 vs3 :=
    learnSparse_of_assignLvlDeact
      (chronoAssign_preserves_learnSparse hw2 (OneLitLengthsOk.toAssignLvl hlen2) hforced_lt hf_un
        (by rw [halvl_eq, hcl2]; exact hjl_le) (fun _ => hjr_ne) hl0 hrsn2
        (fun _ _ hlg => absurd hlg hjr_hi))
  have hrefs3 : arenaClauseRefs h3 vs3.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs
    rw [show h3.arena_len = h.arena_len from hobt.al_eq,
      show vs3.arena = vs.arena from har2.trans hobt.ar_eq]
  exact ⟨hng,
    { cfg_eq := hobt.cfg_eq
      lengths := oneLitLengths_of_assignLvl hlen2 hte2_lt hfl3 hph3 hqp3 hqn3 hhp3 hps3
      ret_cases := Or.inr (Or.inl rfl)
      cur_vars_eq := hobt.cv_eq
      arena_len_eq := hobt.al_eq
      fuel_eq := hobt.fuel_eq
      probing_eq := hobt.prob_eq
      tmp_len_eq := hobt.tl_eq
      min_clr_len_eq := hobt.mcl_eq
      extend_len_eq := hobt.el_eq
      cur_level_le := by
        change h2.cur_level.toNat ≤ h.cur_level.toNat; rw [hcl2]; have := hobt.cl_le; omega
      arena_refs_eq := hrefs3
      first_reducible_eq := hobt.fr_eq
      on_20 := fun hc => by cases hc
      on_1 := fun _ => ⟨hw3, by
        change h2.cur_level.toNat < h.cur_level.toNat; rw [hcl2]; have := hobt.cl_le; omega⟩
      on_2 := fun hc => by cases hc
      on_0 := fun hc => by cases hc }⟩

private theorem bin_jr_jump_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h2 : FullHdr} {vs2 : ArrVals} {forced other nr_ol : BitVec 32} {jlvl : Nat}
    (hw2 : LearnSparseCoreInvW F0 F_cur h2 vs2)
    (hother_lt2 : other.toNat < 2 * h2.cur_vars.toNat)
    (hother_f2 : vs2.values[other.toNat]?.getD 0#8 = 0xFF#8)
    (hother_lvl2 : (vs2.level[other.toNat / 2]?.getD 0#32).toNat = jlvl)
    (hent_fo : (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat, other.toNat]))
    (hnr_get : vs2.reason[other.toNat / 2]?.getD 0xFFFFFFFF#32 = nr_ol)
    (hnr_ne : nr_ol ≠ 0xFFFFFFFF#32) (hnr_hi : (nr_ol &&& 0x80000000#32) ≠ 0#32) :
    let ot := (nr_ol &&& 0x7FFFFFFF#32).toNat
    ot < 2 * h2.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat, ot]) ∧
    vs2.values[ot]?.getD 0#8 = 0xFF#8 ∧ (vs2.level[ot / 2]?.getD 0#32).toNat ≤ jlvl := by
  have h0_ne : (vs2.level[other.toNat / 2]?.getD 0#32).toNat ≠ 0 := fun hz => by
    have hr0 := hw2.vals_level0_rsn_none _ (nat_xor1_lt hother_lt2)
      ((hw2.vals_neg_iff _ hother_lt2).mp hother_f2) (by rw [nat_xor1_div2]; exact hz)
    rw [nat_xor1_div2, hnr_get] at hr0
    exact hnr_ne hr0
  obtain ⟨m_o, hm_o, hm_oeq⟩ := hw2.vals_pos_on_trail _ (nat_xor1_lt hother_lt2)
    ((hw2.vals_neg_iff _ hother_lt2).mp hother_f2)
    (by rw [nat_xor1_div2]; exact Nat.pos_of_ne_zero h0_ne)
  have hvar_o : (vs2.trail[m_o]?.getD 0#32).toNat / 2 = other.toNat / 2 := by
    rw [hm_oeq, nat_xor1_div2]
  have hrsn_o : vs2.reason[(vs2.trail[m_o]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = nr_ol := by
    rw [hvar_o, hnr_get]
  have hinv := hw2.reason_inv m_o hm_o (hrsn_o.symm ▸ hnr_ne)
  dsimp only at hinv; rw [hrsn_o, ite_eq_left hnr_hi] at hinv
  obtain ⟨hot_lt, hent_ot, hdisj⟩ := hinv
  have hfl_lv : vs2.values[(nr_ol &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      (vs2.level[(nr_ol &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl := by
    rcases hdisj with ⟨h0, hf⟩ | ⟨m_t, hm_t, hmt_eq, hot_lv⟩
    · exact ⟨hf, by rw [h0]; exact Nat.zero_le _⟩
    · refine ⟨(hw2.vals_neg_iff _ hot_lt).mpr ?_, by rw [← hother_lvl2, ← hvar_o]; exact hot_lv⟩
      have ht := hw2.trail_vals_true m_t (Nat.lt_trans hm_t hm_o)
      rwa [← hmt_eq]
  have hent_neg : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [other.toNat ^^^ 1, (nr_ol &&& 0x7FFFFFFF#32).toNat]) := by rwa [← hm_oeq]
  have hent_swap : (cnfOfClauses F_cur).EntailsClause (cnfClause [other.toNat, forced.toNat]) :=
    entails_of_mem_or_false hent_fo fun l hl => Or.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl)
  exact ⟨hot_lt, bin_resolve hent_neg hent_swap, hfl_lv.1, hfl_lv.2⟩

/-- FrameCalc WP proof for the binary-conflict branch (`h.confl_type = 1#64`) of
`kissat_one_literal_on_conflict_level`. -/
private theorem oneLit_bin_ret20_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hunsat : F0.Unsat) :
    OneLitConflPost F0 F_cur h h vs vs 20#64 :=
  { cfg_eq := rfl, lengths := hlen, ret_cases := Or.inr (Or.inr (Or.inr rfl)),
    cur_vars_eq := rfl, arena_len_eq := rfl, fuel_eq := rfl, probing_eq := rfl,
    tmp_len_eq := rfl, min_clr_len_eq := rfl, extend_len_eq := rfl,
    cur_level_le := Nat.le_refl _, arena_refs_eq := rfl, first_reducible_eq := rfl,
    on_20 := fun _ => ⟨hunsat, hw.toLearnOtfsCoreInvW, rfl⟩,
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun hc => by cases hc }

private theorem oneLit_bin_ret0_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {cut1 clvl : Nat}
    (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvl)
    (hcl_pos : 0 < clvl) (hcl_le : clvl ≤ h.cur_level.toNat) :
    OneLitConflPost F0 F_cur h h1 vs vs1 0#64 :=
  { cfg_eq := hobt.cfg_eq, lengths := hobt.len1, ret_cases := Or.inl rfl,
    cur_vars_eq := hobt.cv_eq, arena_len_eq := hobt.al_eq,
    fuel_eq := hobt.fuel_eq, probing_eq := hobt.prob_eq,
    tmp_len_eq := hobt.tl_eq, min_clr_len_eq := hobt.mcl_eq,
    extend_len_eq := hobt.el_eq, cur_level_le := hobt.cl1_eq.symm ▸ hcl_le,
    arena_refs_eq := by unfold arenaClauseRefs; rw [hobt.al_eq, hobt.ar_eq],
    first_reducible_eq := hobt.fr_eq,
    on_20 := fun hc => by cases hc
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun _ => ⟨cut1, hobt.hw1.cut_le, hobt.hw1,
      hobt.cl1_eq.symm ▸ hcl_pos, hobt.confl1,
      fun hlp => SparseWatchLargePairs0.congr hobt.cv_eq hobt.al_eq hobt.dm_eq
        hobt.ar_eq hobt.wv_eq hobt.ws_eq hlp⟩ }

public theorem oneLit_bin_branch_wp (Γ : Env) (F : OneLitExtraFrame)
    (hDet : ∀ args m Q X, oneLitDetSpecWith F args m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] args m Q X)
    (hBt : ∀ args m Q X, oneLitBtSpecWith F args m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] args m Q X)
    (hAss : ∀ args m Q X, oneLitAsgnSpecWith F args m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] args m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hconfl : LearnConflictOkCut F_cur cut h vs) (hbin : h.confl_type = 1#64)
    (hm : (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    Func.wp Γ kissat_one_literal_on_conflict_level_body (hp, ()) m Q X := by
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hlen.cur_vars_le
  have hcf_bin : h.confl_lit0.toNat < 2 * h.cur_vars.toNat ∧
      h.confl_lit1.toNat < 2 * h.cur_vars.toNat ∧
      vs.values[h.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 ∧
      vs.values[h.confl_lit1.toNat]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [h.confl_lit0.toNat, h.confl_lit1.toNat]) := by
    rcases hconfl.1 with ⟨_, h0, h1, hf0, hf1, he⟩ | ⟨h2, _⟩
    · exact ⟨h0, h1, hf0, hf1, he⟩
    · rw [hbin] at h2; cases h2
  obtain ⟨h0_lt, h1_lt, hf0, hf1, hent⟩ := hcf_bin
  let a : BitVec 32 := h.confl_lit0.setWidth 32
  let b : BitVec 32 := h.confl_lit1.setWidth 32
  have ha_eq : a.toNat = h.confl_lit0.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hb_eq : b.toNat = h.confl_lit1.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have ha_lvl : a.toNat / 2 < vs.level.length := by rw [hlen.level_len]; omega
  have hb_lvl : b.toNat / 2 < vs.level.length := by rw [hlen.level_len]; omega
  have hla_le : (vs.level[a.toNat / 2]'ha_lvl).toNat ≤ h.cur_level.toNat := by
    have hl := hw.vals_lvl_le _ (nat_xor1_lt h0_lt) ((hw.vals_neg_iff _ h0_lt).mp hf0)
    rw [nat_xor1_div2, ← ha_eq, List.getElem?_eq_getElem ha_lvl, Option.getD_some] at hl
    exact hl
  have hlb_le : (vs.level[b.toNat / 2]'hb_lvl).toNat ≤ h.cur_level.toNat := by
    have hl := hw.vals_lvl_le _ (nat_xor1_lt h1_lt) ((hw.vals_neg_iff _ h1_lt).mp hf1)
    rw [nat_xor1_div2, ← hb_eq, List.getElem?_eq_getElem hb_lvl, Option.getD_some] at hl
    exact hl
  replace hm := oneLitMem_extract_level hm
  have ha_idx : ((a >>> 1#32).setWidth 64).toNat = a.toNat / 2 := bv32_zext64_lshr_1 a
  have hb_idx : ((b >>> 1#32).setWidth 64).toNat = b.toNat / 2 := bv32_zext64_lshr_1 b
  have ha_bd : ((a >>> 1#32).setWidth 64).toNat < vs.level.length := by rw [ha_idx]; exact ha_lvl
  have hb_bd : ((b >>> 1#32).setWidth 64).toNat < vs.level.length := by rw [hb_idx]; exact hb_lvl
  let la := vs.level[a.toNat / 2]'ha_lvl
  let lb := vs.level[b.toNat / 2]'hb_lvl
  have hla_le' : la.toNat ≤ h.cur_level.toNat := hla_le
  have hlb_le' : lb.toNat ≤ h.cur_level.toNat := hlb_le
  let la_raw := vs.level[(BitVec.setWidth 32 h.confl_lit0 >>> (1 : Nat)).toNat]'(by
    change (a >>> 1#32).toNat < vs.level.length; rw [bv32_lshr_1]; exact ha_lvl)
  let lb_raw := vs.level[(BitVec.setWidth 32 h.confl_lit1 >>> (1 : Nat)).toNat]'(by
    change (b >>> 1#32).toNat < vs.level.length; rw [bv32_lshr_1]; exact hb_lvl)
  have hla_r2 : la_raw = la := getElem_congr_idx (bv32_lshr_1 a)
  have hlb_r2 : lb_raw = lb := getElem_congr_idx (bv32_lshr_1 b)
  unfold Func.wp kissat_one_literal_on_conflict_level_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i64) (fun clvlv : BitVec 64 => clvlv)
        (fun clvlv m0 => m0 = m ∧ clvlv.toNat = max la.toNat lb.toNat) ?_ ?_
      · intro _ clvlv m0 ⟨hm0, hmax⟩
        rcases hm0.symm with rfl; rw [Blocks.get_here]
        have hcl_le : clvlv.toNat ≤ h.cur_level.toNat := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcl0 : clvlv = 0#64 := by assumption
              have hcl0n : clvlv.toNat = 0 := by rw [hcl0]; rfl
              have hla0 : (vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = 0 := by
                rw [← ha_eq, List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                change la.toNat = 0; omega
              have hlb0 : (vs.level[h.confl_lit1.toNat / 2]?.getD 0#32).toNat = 0 := by
                rw [← hb_eq, List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                change lb.toNat = 0; omega
              have hunsat := unsat_of_level0_bin_conflict hw.toLearnOtfsCoreInvW
                h0_lt h1_lt hla0 hlb0 hf0 hf1 hent
              exact hQ 20#64 h vs m (oneLit_bin_ret20_post hlen hw hunsat)
                (oneLitMem_repack_level hm)
          · ftactic =>
              have hcl_pos : 0 < clvlv.toNat := by
                have hne : clvlv ≠ 0#64 := by assumption
                exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
              refine wp_join_state0 (fun st : FullHdr × ArrVals × Nat => fun m1 =>
                OneLitBtInv F0 F_cur h st.1 vs st.2.1 st.2.2 clvlv.toNat ∧
                (OneLitMem hp st.1 st.2.1 ⋆ (F hp st.1 ⋆ R)) m1) ?_ ?_
              · intro _ ⟨h1, vs1, cut1⟩ m1 ⟨hobt, hm1⟩
                dsimp only at hobt hm1
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 0#64 h1 vs1 m1 (oneLit_bin_ret0_post hobt hcl_pos hcl_le) hm1
                  · ftactic =>
                      have hne_l : la ≠ lb := by
                        intro heq
                        have hnot : ¬ la_raw = lb_raw := by assumption
                        rw [hla_r2, hlb_r2] at hnot; exact hnot heq
                      let forced := if lb.toNat < la.toNat then a else b
                      let other := if lb.toNat < la.toNat then b else a
                      let jlvlv : BitVec 64 :=
                        if lb.toNat < la.toNat then lb.setWidth 64 else la.setWidth 64
                      have hjlt : jlvlv.toNat < clvlv.toNat := by
                        dsimp only [jlvlv]; split
                        · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lb.isLt
                            (by decide))]; omega
                        · have h2 : la.toNat ≠ lb.toNat := fun he =>
                            hne_l (BitVec.eq_of_toNat_eq he)
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans la.isLt
                            (by decide))]; omega
                      refine wp_join_state1 (t := i32) (fun f : BitVec 32 => f)
                        (fun f m_f => m_f = m1 ∧ f = forced) ?_ ?_
                      · intro _ f m_f ⟨hm_f, hf_eq⟩
                        rcases hm_f.symm with rfl; subst hf_eq; rw [Blocks.get_here]
                        refine wp_join_state1 (t := i32) (fun o : BitVec 32 => o)
                          (fun o m_o => m_o = m1 ∧ o = other) ?_ ?_
                        · intro _ o m_o ⟨hm_o, ho_eq⟩
                          rcases hm_o.symm with rfl; subst ho_eq; rw [Blocks.get_here]
                          refine wp_join_state1 (t := i64) (fun jv : BitVec 64 => jv)
                            (fun jv m_j => m_j = m1 ∧ jv = jlvlv) ?_ ?_
                          · intro _ jv m_j ⟨hm_j, hj_eq⟩
                            rcases hm_j.symm with rfl; subst hj_eq; rw [Blocks.get_here]
                            apply wp_call_of_spec; apply hDet
                            dsimp only [vals, Arg.val]
                            refine ⟨h1, vs1, R, hobt.len1, hm1, fun nlvl m1' _ hnlvl_bds hm1' => ?_⟩
                            obtain ⟨hjl_le_nl, hnl_lt⟩ := hnlvl_bds
                              (hobt.cl1_eq.symm ▸ hcl_pos) (hobt.cl1_eq.symm ▸ hjlt)
                            rw [hobt.cl1_eq] at hnl_lt
                            apply wp_call_of_spec; apply hBt
                            dsimp only [vals, Arg.val]
                            refine ⟨F0, F_cur, h1, vs1, R, hobt.len1,
                              hobt.hw1.toLearnOtfsCoreInvW,
                              fun hlt => by
                                have := hobt.hw1.cur_level_le; have := hobt.len1.trail_end_le
                                have hmv1 := hobt.len1.max_vars_lt
                                have hcv1 := hobt.len1.cur_vars_le
                                unfold dimacsBound at hmv1; omega,
                              hm1',
                              fun te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2 vs2 m2 hbt2 hm2 =>
                                ?_⟩
                            dsimp only [Arg.val] at hbt2 hm2 ⊢
                            let h2 := backtrackHdr h1 te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2
                            change (OneLitMem hp h2 vs2 ⋆ (F hp h2 ⋆ R)) m2 at hm2
                            have hcv2n : h2.cur_vars.toNat = h1.cur_vars.toNat := rfl
                            have hw2 : LearnSparseCoreInvW F0 F_cur h2 vs2 :=
                              hbt2.sparse_of_otfs (by rw [hobt.cl1_eq]; exact hnl_lt)
                            have hlen2 : OneLitLengthsOk h2 vs2 :=
                              oneLitLengths_of_backtrack hobt.len1 hbt2
                            have hforced_lt : forced.toNat < 2 * h1.cur_vars.toNat := by
                              rw [hobt.cv_eq]; dsimp only [forced]; split <;> omega
                            have hother_lt : other.toNat < 2 * h1.cur_vars.toNat := by
                              rw [hobt.cv_eq]; dsimp only [other]; split <;> omega
                            have hforced_lvl : (vs1.level[forced.toNat / 2]?.getD 0#32).toNat =
                                clvlv.toNat := by
                              dsimp only [forced]; split
                              · rw [hobt.lvl_keep _ (ha_eq.symm ▸ h0_lt) (ha_eq.symm ▸ hf0)
                                  (by rw [List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                                      change la.toNat ≤ _; omega),
                                  List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                                change la.toNat = _; omega
                              · rw [hobt.lvl_keep _ (hb_eq.symm ▸ h1_lt) (hb_eq.symm ▸ hf1)
                                  (by rw [List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                                      change lb.toNat ≤ _; omega),
                                  List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                                change lb.toNat = _; omega
                            have hother_lvl1 : (vs1.level[other.toNat / 2]?.getD 0#32).toNat =
                                jlvlv.toNat := by
                              dsimp only [other, jlvlv]; split
                              · rw [hobt.lvl_keep _ (hb_eq.symm ▸ h1_lt) (hb_eq.symm ▸ hf1)
                                  (by rw [List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                                      change lb.toNat ≤ _; omega),
                                  List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                                change lb.toNat = (lb.setWidth 64).toNat
                                rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans lb.isLt (by decide))]
                              · rw [hobt.lvl_keep _ (ha_eq.symm ▸ h0_lt) (ha_eq.symm ▸ hf0)
                                  (by rw [List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                                      change la.toNat ≤ _; omega),
                                  List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                                change la.toNat = (la.setWidth 64).toNat
                                rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans la.isLt (by decide))]
                            have hother_f1 : vs1.values[other.toNat]?.getD 0#8 = 0xFF#8 := by
                              dsimp only [other]; split
                              · rw [hobt.vals_keep _ (hb_eq.symm ▸ h1_lt)
                                  (by rw [List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                                      change lb.toNat ≤ _; omega), hb_eq]; exact hf1
                              · rw [hobt.vals_keep _ (ha_eq.symm ▸ h0_lt)
                                  (by rw [List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                                      change la.toNat ≤ _; omega), ha_eq]; exact hf0
                            have hother_f2 : vs2.values[other.toNat]?.getD 0#8 = 0xFF#8 := by
                              rw [hbt2.vals_eq _ hother_lt, hother_lvl1,
                                ite_eq_left hjl_le_nl, hother_f1]
                            have hother_lvl2 : (vs2.level[other.toNat / 2]?.getD 0#32).toNat =
                                jlvlv.toNat := by
                              have hlv := hbt2.lvl_keep (other.toNat / 2) (by omega)
                                (by rw [hother_lvl1]; exact hjl_le_nl)
                              have heq := congrArg BitVec.toNat hlv
                              simpa [hother_lvl1] using heq
                            have hent_fo : (cnfOfClauses F_cur).EntailsClause
                                (cnfClause [forced.toNat, other.toNat]) := by
                              dsimp only [forced, other]; split
                              · rwa [ha_eq, hb_eq]
                              · rw [ha_eq, hb_eq]
                                exact entails_of_mem_or_false hent fun l hl => Or.inl (by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
                                  rcases hl with rfl | rfl <;> simp)
                            let jr0 := (other &&& 0x7FFFFFFF#32) ||| 0x80000000#32
                            have hbp := bin_rsn_mask_props (l := other) (by
                              have hmv1 := hobt.len1.max_vars_lt
                              have hcv1 := hobt.len1.cur_vars_le
                              unfold dimacsBound at hmv1; omega)
                            have hjr0_ok : jr0 ≠ 0xFFFFFFFF#32 ∧ (jr0 &&& 0x80000000#32) ≠ 0#32 ∧
                                (jr0 &&& 0x7FFFFFFF#32).toNat < 2 * h2.cur_vars.toNat ∧
                                (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause [forced.toNat, (jr0 &&& 0x7FFFFFFF#32).toNat]) ∧
                                vs2.values[(jr0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8 ∧
                                (vs2.level[(jr0 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat ≤
                                  jlvlv.toNat := by
                              refine ⟨hbp.1, hbp.2.1, ?_⟩
                              rw [hbp.2.2]
                              exact ⟨hother_lt, hent_fo, hother_f2, Nat.le_of_eq hother_lvl2⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (t := i32) (fun jr : BitVec 32 => jr)
                                  (fun jr m_jr => m_jr = m2 ∧ jr ≠ 0xFFFFFFFF#32 ∧
                                    (jr &&& 0x80000000#32) ≠ 0#32 ∧
                                    let ot := (jr &&& 0x7FFFFFFF#32).toNat
                                    ot < 2 * h2.cur_vars.toNat ∧
                                    (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [forced.toNat, ot]) ∧
                                    vs2.values[ot]?.getD 0#8 = 0xFF#8 ∧
                                    (vs2.level[ot / 2]?.getD 0#32).toNat ≤ jlvlv.toNat) ?_ ?_
                                · intro _ jr m_jr ⟨hm_jr, hjr_ne, hjr_hi, hot_lt, hent_j, hot_f,
                                      hot_lv⟩
                                  rcases hm_jr.symm with rfl; rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hAss
                                      dsimp only [vals, Arg.val]
                                      refine ⟨h2, vs2, R, hlen2, hm2, ?_⟩
                                      dsimp only [Arg.val]
                                      have hng : ¬ (h2.cur_vars.toNat ≤ forced.toNat / 2 ∨
                                          h2.max_vars.toNat ≤ h2.trail_end.toNat ∨
                                          vs2.values[forced.toNat]?.getD 0#8 ≠ 0#8) :=
                                        (bin_jr_ret1_post hobt hjl_le_nl hnl_lt hbt2 hforced_lt
                                          hforced_lvl hjr_ne hjr_hi hot_lt hent_j hot_f hot_lv
                                          (flags3 := vs2.flags) (qp3 := vs2.q_prev)
                                          (qn3 := vs2.q_next) (hp3 := vs2.heap) (ps3 := vs2.pos)
                                          (phases3 := vs2.phases) (unass3 := h2.unassigned)
                                          (unfl3 := h2.unflushed) (qsi3 := h2.q_search_idx)
                                          (qss3 := h2.q_search_stamp) (qf3 := h2.q_first)
                                          (ql3 := h2.q_last) (hl3 := h2.heap_len)
                                          hlen2.flags_len hlen2.phases_len hlen2.q_prev_len
                                          hlen2.q_next_len hlen2.heap_len_arr hlen2.pos_len).1
                                      simp only [hng, ↓reduceIte]
                                      intro unass3 unfl3 qsi3 qss3 qf3 ql3 hl3 flags3 qp3 qn3
                                        hp3 ps3 phases3 m3 hfl3 hph3 hqp3 hqn3 hhp3 hps3 _ hm3
                                      have hpost := (bin_jr_ret1_post hobt hjl_le_nl hnl_lt hbt2
                                        hforced_lt hforced_lvl hjr_ne hjr_hi hot_lt hent_j hot_f
                                        hot_lv (unass3 := unass3) (unfl3 := unfl3) (qsi3 := qsi3)
                                        (qss3 := qss3) (qf3 := qf3) (ql3 := ql3) (hl3 := hl3)
                                        hfl3 hph3 hqp3 hqn3 hhp3 hps3).2
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => exact hQ 1#64 _ _ m3 hpost hm3
                                · intro Jol hJol
                                  replace hm2 := oneLitMem_extract_reason hm2
                                  have ho_rsn : ((other >>> 1#32).setWidth 64).toNat <
                                      vs2.reason.length := by
                                    rw [BitVec.toNat_setWidth,
                                      Nat.mod_eq_of_lt (Nat.lt_trans (other >>> 1#32).isLt
                                        (by decide)),
                                      bv32_lshr_1, hlen2.reason_len]
                                    have := hlen2.cur_vars_le; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_state1 (t := i32)
                                          (fun jr : BitVec 32 => jr)
                                          (fun jr m_jr => m_jr = m2 ∧ jr ≠ 0xFFFFFFFF#32 ∧
                                            (jr &&& 0x80000000#32) ≠ 0#32 ∧
                                            let ot := (jr &&& 0x7FFFFFFF#32).toNat
                                            ot < 2 * h2.cur_vars.toNat ∧
                                            (cnfOfClauses F_cur).EntailsClause
                                              (cnfClause [forced.toNat, ot]) ∧
                                            vs2.values[ot]?.getD 0#8 = 0xFF#8 ∧
                                            (vs2.level[ot / 2]?.getD 0#32).toNat ≤ jlvlv.toNat)
                                          ?_ ?_
                                        · intro _ jr m_jr hok
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact hok
                                        · intro Js hJs
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have ho_idx : (other >>> 1#32).toNat <
                                                    vs2.reason.length := by
                                                  rw [bv32_lshr_1, hlen2.reason_len]
                                                  have := hlen2.cur_vars_le; omega
                                                have hnr_ne : vs2.reason[(other >>> 1#32).toNat]'
                                                    ho_idx ≠ 0xFFFFFFFF#32 := by assumption
                                                have hnr_hi : (vs2.reason[(other >>> 1#32).toNat]'
                                                    ho_idx &&& 0x80000000#32) ≠ 0#32 := by
                                                  assumption
                                                have hnr_get : vs2.reason[other.toNat / 2]?.getD
                                                    0xFFFFFFFF#32 = vs2.reason[(other >>>
                                                      1#32).toNat]'ho_idx := by
                                                  rw [List.getElem?_eq_getElem
                                                    (by rw [hlen2.reason_len]
                                                        have := hlen2.cur_vars_le; omega),
                                                    Option.getD_some]
                                                  exact getElem_congr_idx (bv32_lshr_1 other).symm
                                                exact ⟨rfl, hnr_ne, hnr_hi,
                                                  bin_jr_jump_ok hw2 hother_lt hother_f2
                                                    hother_lvl2 hent_fo hnr_get hnr_ne hnr_hi⟩
                                            · ftactic => exact ⟨rfl, hjr0_ok⟩
                                            · ftactic => exact ⟨rfl, hjr0_ok⟩
                                    · ftactic => exact ⟨rfl, hjr0_ok⟩
                          · intro Jj hJj
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h1 : lb_raw.toNat < la_raw.toNat := by assumption
                                  rw [hla_r2, hlb_r2] at h1
                                  change m1 = m1 ∧ lb_raw.setWidth 64 = jlvlv
                                  rw [hlb_r2]
                                  exact ⟨rfl, by dsimp only [jlvlv]; rw [ite_eq_left h1]⟩
                              · ftactic =>
                                  have h1 : ¬ lb_raw.toNat < la_raw.toNat := by assumption
                                  rw [hla_r2, hlb_r2] at h1
                                  change m1 = m1 ∧ la_raw.setWidth 64 = jlvlv
                                  rw [hla_r2]
                                  exact ⟨rfl, by dsimp only [jlvlv]; rw [ite_eq_right h1]⟩
                        · intro Jo hJo
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have h1 : lb_raw.toNat < la_raw.toNat := by assumption
                                rw [hla_r2, hlb_r2] at h1
                                exact ⟨rfl, by dsimp only [other, b]; rw [ite_eq_left h1]⟩
                            · ftactic =>
                                have h1 : ¬ lb_raw.toNat < la_raw.toNat := by assumption
                                rw [hla_r2, hlb_r2] at h1
                                exact ⟨rfl, by dsimp only [other, a]; rw [ite_eq_right h1]⟩
                      · intro Jf hJf
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have h1 : lb_raw.toNat < la_raw.toNat := by assumption
                              rw [hla_r2, hlb_r2] at h1
                              exact ⟨rfl, by dsimp only [forced, a]; rw [ite_eq_left h1]⟩
                          · ftactic =>
                              have h1 : ¬ lb_raw.toNat < la_raw.toNat := by assumption
                              rw [hla_r2, hlb_r2] at h1
                              exact ⟨rfl, by dsimp only [forced, b]; rw [ite_eq_right h1]⟩
              · intro Jbt hJbt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt_cl : clvlv.toNat < h.cur_level.toNat := by assumption
                      apply wp_call_of_spec; apply hBt
                      dsimp only [vals, Arg.val]
                      refine ⟨F0, F_cur, h, vs, R, hlen, hw.toLearnOtfsCoreInvW,
                        fun _ => by
                          have := hw.cur_level_le; have := hlen.trail_end_le; omega,
                        oneLitMem_repack_level hm,
                        fun te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1 vs1 m1 hbt1 hm1_c => ?_⟩
                      have hbt_lt : ∀ l,
                          (h.confl_type = 1#64 ∧ (l = h.confl_lit0.toNat ∨
                            l = h.confl_lit1.toNat)) ∨
                          (h.confl_type ≠ 1#64 ∧ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat) →
                          (vs.level[l / 2]?.getD 0#32).toNat ≤ clvlv.toNat := fun l hl => by
                        rcases hl with ⟨_, rfl | rfl⟩ | ⟨hne, _⟩
                        · rw [← ha_eq, List.getElem?_eq_getElem ha_lvl, Option.getD_some]
                          change la.toNat ≤ _; omega
                        · rw [← hb_eq, List.getElem?_eq_getElem hb_lvl, Option.getD_some]
                          change lb.toNat ≤ _; omega
                        · exact absurd hbin hne
                      obtain ⟨cut1, hobt⟩ := oneLit_after_bt_call hlen hw hconfl rfl hcl_pos
                        hlt_cl hbt_lt hbt1
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hJbt (_, vs1, cut1) m1 ⟨hobt, hm1_c⟩
                  · ftactic =>
                      have hle_cl : h.cur_level.toNat ≤ clvlv.toNat := by
                        have hnot : ¬ clvlv.toNat < h.cur_level.toNat := by assumption
                        omega
                      obtain ⟨cut1, hobt⟩ := oneLit_after_bt_keep hlen hw hconfl hcl_pos hcl_le
                        hle_cl
                      exact hJbt (h, vs, cut1) m ⟨hobt, oneLitMem_repack_level hm⟩
      · intro Jc hJc
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h1 : lb_raw.toNat ≤ la_raw.toNat := by assumption
              rw [hla_r2, hlb_r2] at h1
              change m = m ∧ (la_raw.setWidth 64).toNat = max la.toNat lb.toNat
              rw [hla_r2]
              exact ⟨rfl, by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans la.isLt (by decide))]; omega⟩
          · ftactic =>
              have h1 : ¬ lb_raw.toNat ≤ la_raw.toNat := by assumption
              rw [hla_r2, hlb_r2] at h1
              change m = m ∧ (lb_raw.setWidth 64).toNat = max la.toNat lb.toNat
              rw [hlb_r2]
              exact ⟨rfl, by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans lb.isLt (by decide))]; omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
