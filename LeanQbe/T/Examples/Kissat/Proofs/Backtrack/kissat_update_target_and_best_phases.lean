/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_update_target_and_best_phases`

(`Proofs/Backtrack/kissat_update_target_and_best_phases.lean`, `set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack

private structure PhaseLoopInv (cv : Nat) (vals orig cur : List (BitVec 8)) (k : BitVec 64) :
    Prop where
  k_le : k.toNat ≤ cv
  len_eq : cur.length = orig.length
  entries : ∀ i < orig.length,
    cur[i]? = if i < k.toNat ∧ vals[2 * i]?.getD 0#8 ≠ 0#8 then vals[2 * i]? else orig[i]?

private theorem phaseLoopInv_base {cv : Nat} {vals orig : List (BitVec 8)} :
    PhaseLoopInv cv vals orig orig 0#64 :=
  ⟨Nat.zero_le _, rfl, fun _ _ => by simp⟩

private theorem phaseLoopInv_step_write {cv : Nat} {vals orig cur : List (BitVec 8)}
    {k : BitVec 64} (hi : PhaseLoopInv cv vals orig cur k)
    (hk : k.toNat < cv) (hcv_lt : cv < 2 ^ 31) (hcv_len : cv ≤ orig.length)
    (hvals_len : 2 * cv ≤ vals.length)
    (hne : vals[(k <<< 1#64).toNat]?.getD 0#8 ≠ 0#8) :
    PhaseLoopInv cv vals orig
      (cur.set k.toNat (vals[(k <<< 1#64).toNat]?.getD 0#8)) (k + 1#64) := by
  have hshl : (k <<< 1#64).toNat = 2 * k.toNat := bv64_shl1_toNat (by omega)
  have hadd : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
  have hk_cur : k.toNat < cur.length := by rw [hi.len_eq]; omega
  have h2k_vals : 2 * k.toNat < vals.length := by omega
  refine ⟨by rw [hadd]; omega, by rw [List.length_set, hi.len_eq], fun i hio => ?_⟩
  rw [hadd]
  by_cases hik : i = k.toNat
  · subst hik
    rw [List.getElem?_set_self hk_cur, hshl]
    have hne' : vals[2 * k.toNat]?.getD 0#8 ≠ 0#8 := by rwa [hshl] at hne
    have hk_lt : k.toNat < k.toNat + 1 := Nat.lt_succ_self _
    rw [ite_eq_left]
    · rw [list_getD_eq_getElem h2k_vals, List.getElem?_eq_getElem h2k_vals]
    · exact ⟨hk_lt, hne'⟩
  · rw [List.getElem?_set_ne (Ne.symm hik), hi.entries i hio]
    have hiff : i < k.toNat + 1 ↔ i < k.toNat := by omega
    simp only [hiff]

private theorem phaseLoopInv_step_skip {cv : Nat} {vals orig cur : List (BitVec 8)}
    {k : BitVec 64} (hi : PhaseLoopInv cv vals orig cur k)
    (hk : k.toNat < cv) (hcv_lt : cv < 2 ^ 31)
    (hz : vals[(k <<< 1#64).toNat]?.getD 0#8 = 0#8) :
    PhaseLoopInv cv vals orig cur (k + 1#64) := by
  have hshl : (k <<< 1#64).toNat = 2 * k.toNat := bv64_shl1_toNat (by omega)
  have hadd : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
  refine ⟨by rw [hadd]; omega, hi.len_eq, fun i hio => ?_⟩
  rw [hadd, hi.entries i hio]
  by_cases hik : i = k.toNat
  · subst hik
    have hz' : vals[2 * k.toNat]?.getD 0#8 = 0#8 := by rwa [hshl] at hz
    simp [hz']
  · have hiff : i < k.toNat + 1 ↔ i < k.toNat := by omega
    simp [hiff]

private theorem phaseLoopInv_finish {cv : Nat} {vals orig cur : List (BitVec 8)}
    {k : BitVec 64} (hi : PhaseLoopInv cv vals orig cur k) (hge : cv ≤ k.toNat) :
    SavePhasesArrPost cv true vals orig cur := by
  have hkeq : k.toNat = cv := Nat.le_antisymm hi.k_le hge
  refine ⟨hi.len_eq, fun i hio => ?_⟩
  rw [hi.entries i hio, hkeq]

private structure PhaseLoopSt (cv : Nat) (vals orig : List (BitVec 8)) where
  k : BitVec 64
  cur : List (BitVec 8)
  inv : PhaseLoopInv cv vals orig cur k

private theorem cfg_tgt (h : FullHdr) (x : BitVec 64) : (h.set_target_assigned x).cfg = h.cfg := by
  cases h; rfl
private theorem cv_tgt (h : FullHdr) (x : BitVec 64) :
    (h.set_target_assigned x).cur_vars = h.cur_vars := by cases h; rfl
private theorem best_tgt (h : FullHdr) (x : BitVec 64) :
    (h.set_target_assigned x).best_assigned = h.best_assigned := by cases h; rfl
private theorem cfg_bst (h : FullHdr) (x : BitVec 64) : (h.set_best_assigned x).cfg = h.cfg := by
  cases h; rfl

private theorem bv8_signExtend32_eq_zero {x : BitVec 8}
    (h : BitVec.signExtend 32 x = 0#32) : x = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun b => b.getLsbD i) h
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_zero] at h1
  simp only [hi, show i < 32 from by omega, decide_true, Bool.true_and, ↓reduceIte] at h1
  rw [BitVec.getLsbD_zero]
  exact h1

private theorem list_getElem_congr8 {xs : List (BitVec 8)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) : xs[i] = xs[j] := by
  subst hij; rfl

private theorem bv64_shl1_nat_div1 (k : BitVec 64) :
    (k <<< (1 : Nat)).toNat / 1 = (k <<< 1#64).toNat := by
  simp [BitVec.toNat_shiftLeft]

private theorem savePhasesMem_split {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ptgt pbst : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SavePhasesMem p h1 vals ptgt pbst ⋆ R) m) :
    (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases_target ptgt ⋆
      (array (t := i8) h2.phases_best pbst ⋆ R)))) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have ht := congrArg FullHdrCfg.phases_target hcfg
  have hb := congrArg FullHdrCfg.phases_best hcfg
  dsimp only [FullHdr.cfg] at hv ht hb
  unfold SavePhasesMem at hm
  dsimp only [FullHdr.At] at hm
  rw [hv, ht, hb] at hm
  exact sep_ac hm

private theorem savePhasesMem_repack {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ptgt pbst : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases_target ptgt ⋆
      (array (t := i8) h2.phases_best pbst ⋆ R)))) m) :
    (SavePhasesMem p h1 vals ptgt pbst ⋆ R) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have ht := congrArg FullHdrCfg.phases_target hcfg
  have hb := congrArg FullHdrCfg.phases_best hcfg
  dsimp only [FullHdr.cfg] at hv ht hb
  unfold SavePhasesMem
  dsimp only [FullHdr.At]
  rw [hv, ht, hb]
  exact sep_ac hm

private theorem savePhasesArrPost_noop (cv : Nat) (vals orig : List (BitVec 8)) :
    SavePhasesArrPost cv false vals orig orig :=
  ⟨rfl, rfl⟩

/-- WP soundness proof for `kissat_update_target_and_best_phases`. -/
public theorem kissat_update_target_and_best_phases_wp (Γ : Env) :
    ∀ a m Q X, updateTargetAndBestPhasesSpec a m Q X →
      Func.wp Γ kissat_update_target_and_best_phases_body a m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨h, vals, ptgt, pbst, R, hok, hm, hPost⟩
  unfold kissat_update_target_and_best_phases_body
  dsimp only [Func.wp]
  have hcv_lt : h.cur_vars.toNat < 2 ^ 31 := hok.cur_vars_lt
  have hvals_len : 2 * h.cur_vars.toNat ≤ vals.length := hok.vals_len
  have hptgt_len : h.cur_vars.toNat ≤ ptgt.length := hok.ptgt_len
  have hpbst_len : h.cur_vars.toNat ≤ pbst.length := hok.pbst_len
  have hm0 := savePhasesMem_split rfl hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnoop : h.probing ≠ 0#64 ∨ h.stable = 0#64 := Or.inl hc
        have hnsave : ¬(h.probing = 0#64 ∧ h.stable ≠ 0#64) := fun hs =>
          hnoop.elim (fun hp => hp hs.1) (fun hst => hs.2 hst)
        simp only [savePhasesHdrSet, hnoop, hnsave, false_and, decide_false, ↓reduceIte] at hPost
        exact hPost ptgt pbst m (savePhasesArrPost_noop _ _ _)
          (savePhasesArrPost_noop _ _ _) (savePhasesMem_repack rfl hm0)
    · ftactic =>
        have hnoop : h.probing ≠ 0#64 ∨ h.stable = 0#64 := Or.inr hc
        have hnsave : ¬(h.probing = 0#64 ∧ h.stable ≠ 0#64) := fun hs =>
          hnoop.elim (fun hp => hp hs.1) (fun hst => hs.2 hst)
        simp only [savePhasesHdrSet, hnoop, hnsave, false_and, decide_false, ↓reduceIte] at hPost
        exact hPost ptgt pbst m (savePhasesArrPost_noop _ _ _)
          (savePhasesArrPost_noop _ _ _) (savePhasesMem_repack rfl hm0)
    · ftactic =>
        rename_i hpr
        have hpr0 : h.probing = 0#64 := hpr
        have hnot_noop : ¬(h.probing ≠ 0#64 ∨ h.stable = 0#64) :=
          not_or.mpr ⟨fun hbad => hbad hpr0, hc⟩
        refine wp_join_group (ts := [i64]) (fun res m_a =>
          res = (savePhasesAssigned h, ()) ∧
          (SavePhasesMem p h vals ptgt pbst ⋆ R) m_a) ?_ ?_
        · rintro _ ⟨ass, ⟨⟩⟩ m_a ⟨hass, hm_a⟩
          simp only [Prod.mk.injEq, and_true] at hass
          have hm_a' := savePhasesMem_split rfl hm_a
          clear hm_a
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := []) (fun _ m1 =>
                  ∃ (h1 : FullHdr) (ptgt1 : List (BitVec 8)),
                    h1 = (if h.target_assigned.toNat < ass.toNat
                          then h.set_target_assigned ass else h) ∧
                    SavePhasesArrPost h.cur_vars.toNat
                      (decide (h.target_assigned.toNat < ass.toNat)) vals ptgt ptgt1 ∧
                    (SavePhasesMem p h1 vals ptgt1 pbst ⋆ R) m1) ?_ ?_
                · rintro _ ⟨⟩ m1 ⟨h1, ptgt1, hh1, hptgt1, hm1⟩
                  have hcfg1 : h1.cfg = h.cfg := by rw [hh1]; split <;> simp [cfg_tgt]
                  have hbst1 : h1.best_assigned = h.best_assigned := by
                    rw [hh1]; split <;> simp [best_tgt]
                  have hcfg2 : (h1.set_best_assigned ass).cfg = h.cfg := by
                    rw [cfg_bst, hcfg1]
                  have hm1' := savePhasesMem_split hcfg1 hm1
                  clear hm1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := []) (fun _ m2 =>
                          ∃ (h2 : FullHdr) (pbst2 : List (BitVec 8)),
                            h2 = (if h.best_assigned.toNat < ass.toNat
                                  then h1.set_best_assigned ass else h1) ∧
                            SavePhasesArrPost h.cur_vars.toNat
                              (decide (h.best_assigned.toNat < ass.toNat)) vals pbst pbst2 ∧
                            (SavePhasesMem p h2 vals ptgt1 pbst2 ⋆ R) m2) ?_ ?_
                        · rintro _ ⟨⟩ m2 ⟨h2, pbst2, hh2, hpbst2, hm2⟩
                          have hsave : h.probing = 0#64 ∧ h.stable ≠ 0#64 :=
                            ⟨hpr0, (not_or.mp hnot_noop).2⟩
                          simp only [savePhasesHdrSet] at hPost
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_noop)] at hPost
                          simp only [hsave, true_and] at hPost
                          rw [← hass, ← hh1, ← hh2] at hPost
                          exact hPost ptgt1 pbst2 m2 hptgt1 hpbst2 hm2
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i m_s hm_s
                                have hlt_b : h.best_assigned.toNat < ass.toNat := by
                                  rw [hbst1] at hc; exact hc
                                refine wp_while_state
                                  (fun st : PhaseLoopSt h.cur_vars.toNat vals pbst => (st.k, ()))
                                  (fun st => h.cur_vars.toNat - st.k.toNat)
                                  (fun st mw =>
                                    (Eq ((h1.set_best_assigned ass).toBytes.At p) ⋆
                                      (array (t := i8) h.values vals ⋆
                                      (array (t := i8) h.phases_target ptgt1 ⋆
                                      (array (t := i8) h.phases_best st.cur ⋆ R)))) mw)
                                  ?_ ?_
                                · intro Jw hJw
                                  dsimp only [wp]
                                  exact hJw ⟨0#64, pbst, phaseLoopInv_base⟩ m_s hm_s
                                · rintro Jw st1 mw1 hmw1 hstep
                                  rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk_lt : st1.k.toNat < h.cur_vars.toNat := hc
                                        have hk_len : st1.k.toNat < st1.cur.length := by
                                          rw [st1.inv.len_eq]; omega
                                        have hk2_lt : (st1.k <<< 1#64).toNat < vals.length := by
                                          rw [bv64_shl1_toNat (by omega)]; omega
                                        have hshl_nat :
                                            (st1.k <<< (1 : Nat)).toNat / 1 =
                                              (st1.k <<< 1#64).toNat :=
                                          bv64_shl1_nat_div1 st1.k
                                        have hk2_nat :
                                            (st1.k <<< (1 : Nat)).toNat / 1 < vals.length := by
                                          rw [hshl_nat]; exact hk2_lt
                                        have hget_eq :
                                            vals[(st1.k <<< (1 : Nat)).toNat / 1] =
                                              vals[(st1.k <<< 1#64).toNat] :=
                                          list_getElem_congr8 hk2_nat hk2_lt hshl_nat
                                        refine wp_join_group (ts := []) (fun _ m_in =>
                                          ∃ cur' : List (BitVec 8),
                                            PhaseLoopInv h.cur_vars.toNat vals pbst cur'
                                              (st1.k + 1#64) ∧
                                            (Eq ((h1.set_best_assigned ass).toBytes.At p) ⋆
                                              (array (t := i8) h.values vals ⋆
                                              (array (t := i8) h.phases_target ptgt1 ⋆
                                              (array (t := i8) h.phases_best cur' ⋆ R))))
                                              m_in) ?_ ?_
                                        · rintro _ ⟨⟩ m_in ⟨cur', hinv', hm_in⟩
                                          rw [Blocks.get_here]
                                          have hdec : h.cur_vars.toNat - (st1.k + 1#64).toNat <
                                              h.cur_vars.toNat - st1.k.toNat := by
                                            rw [bv64_add1_toNat (by omega)]; omega
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hstep ⟨st1.k + 1#64, cur', hinv'⟩
                                                  _ hdec hm_in
                                        · intro Jg hJg
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i _ pk pk_h _ hm_w
                                                have hne0 : vals[(st1.k <<< 1#64).toNat]?.getD 0#8 ≠
                                                    0#8 := by
                                                  rw [list_getD_eq_getElem hk2_lt, ← hget_eq]
                                                  intro hb; apply hc; rw [hb]; rfl
                                                have hinv' := phaseLoopInv_step_write st1.inv hk_lt
                                                  hcv_lt hpbst_len hvals_len hne0
                                                rw [pk_h, Nat.div_one, hget_eq] at hm_w
                                                rw [list_getD_eq_getElem hk2_lt] at hinv'
                                                exact ⟨_, hinv', hm_w⟩
                                            · ftactic =>
                                                have hz0 : vals[(st1.k <<< 1#64).toNat]?.getD 0#8 =
                                                    0#8 := by
                                                  rw [list_getD_eq_getElem hk2_lt, ← hget_eq]
                                                  exact bv8_signExtend32_eq_zero hc
                                                exact ⟨st1.cur,
                                                  phaseLoopInv_step_skip st1.inv hk_lt hcv_lt hz0,
                                                  hmw1⟩
                                    · ftactic =>
                                        have hge : h.cur_vars.toNat ≤ st1.k.toNat :=
                                          Nat.le_of_not_lt hc
                                        refine ⟨h1.set_best_assigned ass, st1.cur,
                                          by simp only [hlt_b, ↓reduceIte],
                                          (by simp only [hlt_b, decide_true]
                                              exact phaseLoopInv_finish st1.inv hge),
                                          savePhasesMem_repack hcfg2 hmw1⟩
                            · ftactic =>
                                have hge_b : ¬h.best_assigned.toNat < ass.toNat := by
                                  rw [hbst1] at hc; exact hc
                                refine ⟨h1, pbst, by simp only [hge_b, ↓reduceIte],
                                  (by simp only [hge_b, decide_false]
                                      exact savePhasesArrPost_noop _ _ _),
                                  savePhasesMem_repack hcfg1 hm1'⟩
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m_s hm_s
                        have hlt_t : h.target_assigned.toNat < ass.toNat := hc
                        refine wp_while_state
                          (fun st : PhaseLoopSt h.cur_vars.toNat vals ptgt => (st.k, ()))
                          (fun st => h.cur_vars.toNat - st.k.toNat)
                          (fun st mw =>
                            (Eq ((h.set_target_assigned ass).toBytes.At p) ⋆
                              (array (t := i8) h.values vals ⋆
                              (array (t := i8) h.phases_target st.cur ⋆
                              (array (t := i8) h.phases_best pbst ⋆ R)))) mw)
                          ?_ ?_
                        · intro Jw hJw
                          dsimp only [wp]
                          exact hJw ⟨0#64, ptgt, phaseLoopInv_base⟩ m_s hm_s
                        · rintro Jw st1 mw1 hmw1 hstep
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hk_lt : st1.k.toNat < h.cur_vars.toNat := hc
                                have hk_len : st1.k.toNat < st1.cur.length := by
                                  rw [st1.inv.len_eq]; omega
                                have hk2_lt : (st1.k <<< 1#64).toNat < vals.length := by
                                  rw [bv64_shl1_toNat (by omega)]; omega
                                have hshl_nat :
                                    (st1.k <<< (1 : Nat)).toNat / 1 =
                                      (st1.k <<< 1#64).toNat :=
                                  bv64_shl1_nat_div1 st1.k
                                have hk2_nat :
                                    (st1.k <<< (1 : Nat)).toNat / 1 < vals.length := by
                                  rw [hshl_nat]; exact hk2_lt
                                have hget_eq :
                                    vals[(st1.k <<< (1 : Nat)).toNat / 1] =
                                      vals[(st1.k <<< 1#64).toNat] :=
                                  list_getElem_congr8 hk2_nat hk2_lt hshl_nat
                                refine wp_join_group (ts := []) (fun _ m_in =>
                                  ∃ cur' : List (BitVec 8),
                                    PhaseLoopInv h.cur_vars.toNat vals ptgt cur'
                                      (st1.k + 1#64) ∧
                                    (Eq ((h.set_target_assigned ass).toBytes.At p) ⋆
                                      (array (t := i8) h.values vals ⋆
                                      (array (t := i8) h.phases_target cur' ⋆
                                      (array (t := i8) h.phases_best pbst ⋆ R)))) m_in) ?_ ?_
                                · rintro _ ⟨⟩ m_in ⟨cur', hinv', hm_in⟩
                                  rw [Blocks.get_here]
                                  have hdec : h.cur_vars.toNat - (st1.k + 1#64).toNat <
                                      h.cur_vars.toNat - st1.k.toNat := by
                                    rw [bv64_add1_toNat (by omega)]; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hstep ⟨st1.k + 1#64, cur', hinv'⟩ _ hdec hm_in
                                · intro Jg hJg
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i _ pk pk_h _ hm_w
                                        have hne0 : vals[(st1.k <<< 1#64).toNat]?.getD 0#8 ≠
                                            0#8 := by
                                          rw [list_getD_eq_getElem hk2_lt, ← hget_eq]
                                          intro hb; apply hc; rw [hb]; rfl
                                        have hinv' := phaseLoopInv_step_write st1.inv hk_lt
                                          hcv_lt hptgt_len hvals_len hne0
                                        rw [pk_h, Nat.div_one, hget_eq] at hm_w
                                        rw [list_getD_eq_getElem hk2_lt] at hinv'
                                        exact ⟨_, hinv', hm_w⟩
                                    · ftactic =>
                                        have hz0 : vals[(st1.k <<< 1#64).toNat]?.getD 0#8 =
                                            0#8 := by
                                          rw [list_getD_eq_getElem hk2_lt, ← hget_eq]
                                          exact bv8_signExtend32_eq_zero hc
                                        exact ⟨st1.cur,
                                          phaseLoopInv_step_skip st1.inv hk_lt hcv_lt hz0, hmw1⟩
                            · ftactic =>
                                have hge : h.cur_vars.toNat ≤ st1.k.toNat := Nat.le_of_not_lt hc
                                refine ⟨h.set_target_assigned ass, st1.cur,
                                  by simp only [hlt_t, ↓reduceIte],
                                  (by simp only [hlt_t, decide_true]
                                      exact phaseLoopInv_finish st1.inv hge),
                                  savePhasesMem_repack (cfg_tgt h ass) hmw1⟩
                    · ftactic =>
                        have hge_t : ¬h.target_assigned.toNat < ass.toNat := hc
                        refine ⟨h, ptgt, by simp only [hge_t, ↓reduceIte],
                          (by simp only [hge_t, decide_false]; exact savePhasesArrPost_noop _ _ _),
                          savePhasesMem_repack rfl hm_a'⟩
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨congrArg (·, ()) ?_, savePhasesMem_repack rfl hm0⟩
                simp only [savePhasesAssigned, hc, ↓reduceIte]
            · ftactic =>
                refine ⟨congrArg (·, ()) ?_, savePhasesMem_repack rfl hm0⟩
                simp only [savePhasesAssigned, hc, ↓reduceIte]
                rfl

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
