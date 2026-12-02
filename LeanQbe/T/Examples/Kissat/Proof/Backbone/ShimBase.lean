/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Inv
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Standalone Shims & Invariant Bridges for `Proof.Backbone.Shim` (`Proof.Backbone.ShimBase`)

Provides:
1. `ArrSet` / `FullMem` carving helpers and invariant bridges (`fullArenaVarsNodup_of_perm`,
   `bbTrailInv_*`, `probeSeg_*`, `bbWatchesOk_of_legacy`, `bbTrailInv_unwind`).
2. Standalone Row `1–5` shims (`sched_legacy_le`, `keep_legacy_le`, `unwind_legacy_le`,
   `prop_legacy_le`, `analyze_legacy_le`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Backbone
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
open LeanQbe.T.Examples.Kissat.Proof.Backbone
open LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec

/-! ## 1. Memory Carving & Invariant Bridges -/

private abbrev bbRest (sub : List ArrayFieldTag) : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ sub)

private theorem carve_mem {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {R : Mem 64 → Prop} {m : Mem 64} :
    (FullMem c s ⋆ R) m ↔
      (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
        (ArrSet (toFullHdr c s) (bbRest sub) (toArrVals s) ⋆ c.pad ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s sub hnd]
  constructor <;> intro hm <;> framecalc using hm

private theorem carve_to_dense {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (bbRest sub) (toArrVals s) ⋆ c.pad ⋆ R)) m :=
  (carve_mem hnd).mp hm

private theorem carve_of_dense {c : FullCfg} {s s' : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) (hcfg : (toFullHdr c s).CfgEq (toFullHdr c s'))
    (hout : ∀ a, a ∉ sub → (toArrVals s') a = (toArrVals s) a)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') sub (toArrVals s') ⋆
      (ArrSet (toFullHdr c s) (bbRest sub) (toArrVals s) ⋆ c.pad ⋆ R)) m) :
    (FullMem c s' ⋆ R) m := by
  have heq : ArrSet (toFullHdr c s) (bbRest sub) (toArrVals s) =
      ArrSet (toFullHdr c s') (bbRest sub) (toArrVals s') := by
    rw [ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    have hna : a ∉ sub := (List.mem_filter.mp ha).2 |> of_decide_eq_true
    exact (hout a hna).symm
  rw [heq] at hm
  exact (carve_mem hnd).mpr hm

public theorem fullArenaVarsNodup_of_perm {s s' : FullState}
    (hperm : FullArenaPermEq s.core s'.core) (hnd : FullArenaVarsNodup s) :
    FullArenaVarsNodup s' := fun r hr hng => by
  have hr' : r ∈ fullArenaClauseRefs s := by
    change r ∈ fullArenaClauseRefsCore s.core
    rw [← hperm.2.1]; exact hr
  have hg : fullArenaClauseGarb s r = false := by
    change fullArenaClauseGarbCore s.core r = false
    rw [← (hperm.2.2 r hr').2.1]; exact hng
  change (List.map (· / 2) (fullArenaClauseLitsCore s'.core r)).Nodup
  exact ((hperm.2.2 r hr').2.2.symm.map (· / 2)).nodup_iff.mp (hnd r hr' hg)

private theorem bbTrailInv_to_canon {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl : Nat}
    (hsp0 : FullSparseInvW c F0 F_cur s0)
    (hbt : Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl) :
    Spec.Backbone.BbTrailInv F_cur s0.core.cur_vars saved0 max_lvl
      s0.core.vals s0.core.lvl s0.core.rsns s0.core.trl
      st.core.trail_end st.core.cur_level st.core.vals st.core.lvl st.core.rsns st.core.trl := by
  have hw0 := hsp0.2.1
  refine
    { saved0_le := hbt.saved0_le
      cur_le_max := hbt.cur_le_max
      lvl0_zero := fun i hi => by
        have h1 := hw0.lvl_le i (hbt.saved0_eq ▸ hi)
        rw [hbt.s0_l0] at h1; omega
      vals0_nz := fun l hl hnz => by
        rcases hw0.vals_domain l hl with hz | h1 | hff
        · exact absurd hz hnz
        · obtain ⟨i, hi, heq⟩ := (hw0.vals_true_iff l hl).mp h1
          exact ⟨i, hbt.saved0_eq ▸ hi, Or.inl heq⟩
        · obtain ⟨i, hi, heq⟩ := (hw0.vals_false_iff l hl).mp hff
          exact ⟨i, hbt.saved0_eq ▸ hi, Or.inr heq⟩
      trl_prefix := hbt.trl_prefix
      vals_prefix := hbt.vals_prefix
      vals_hi := hbt.vals_hi
      lvl_prefix := hbt.lvl_prefix
      trl_lits_lt := hbt.trl_lits_lt
      trl_vars_nodup := hbt.trl_vars_nodup
      trl_vals_ok := hbt.trl_vals_ok
      vals_dom := hbt.vals_dom
      vals_true_trl := hbt.vals_true_trl
      vals_false_trl := hbt.vals_false_trl
      lvl_le_max := hbt.lvl_le_max
      l0_entails := hbt.l0_entails }

private theorem bbTrailInv_from_canon {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl : Nat}
    (hs0_l0 : s0.core.cur_level = 0) (hsav0 : saved0 = s0.core.trail_end)
    (hlen : st.LengthsOk c)
    (hcore : st.core = { s0.core with
      trail_end := st.core.trail_end, cur_level := st.core.cur_level,
      confl_lit0 := st.core.confl_lit0, confl_lit1 := st.core.confl_lit1,
      vals := st.core.vals, lvl := st.core.lvl, rsns := st.core.rsns, trl := st.core.trl })
    (hscr : st.scratch = { s0.scratch with
      ant_sz := st.scratch.ant_sz, res_sz := st.scratch.res_sz,
      work_stk1 := st.scratch.work_stk1, work_stk2 := st.scratch.work_stk2 })
    (hbt : Spec.Backbone.BbTrailInv F_cur s0.core.cur_vars saved0 max_lvl
      s0.core.vals s0.core.lvl s0.core.rsns s0.core.trl
      st.core.trail_end st.core.cur_level st.core.vals st.core.lvl st.core.rsns st.core.trl) :
    Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl :=
  { len_ok := hlen, s0_l0 := hs0_l0, same_core := hcore, same_scratch := hscr
    saved0_eq := hsav0, saved0_le := hbt.saved0_le, cur_le_max := hbt.cur_le_max
    trl_prefix := hbt.trl_prefix, vals_prefix := hbt.vals_prefix, vals_hi := hbt.vals_hi
    lvl_prefix := hbt.lvl_prefix, trl_lits_lt := hbt.trl_lits_lt
    trl_vars_nodup := hbt.trl_vars_nodup, trl_vals_ok := hbt.trl_vals_ok
    vals_dom := hbt.vals_dom, vals_true_trl := hbt.vals_true_trl
    vals_false_trl := hbt.vals_false_trl, lvl_le_max := hbt.lvl_le_max
    l0_entails := hbt.l0_entails }

private theorem probeSeg_to_canon {F_cur : List (List Nat)} {st : FullState} {saved tl : Nat}
    (h : Proof.Backbone.BackboneProbeSeg F_cur st saved tl) :
    Spec.Backbone.BackboneProbeSeg F_cur st.core.cur_vars st.core.trail_end
      st.core.lvl st.core.rsns st.core.trl saved tl := h

private theorem probeSeg_from_canon {F_cur : List (List Nat)} {st : FullState} {saved tl : Nat}
    (h : Spec.Backbone.BackboneProbeSeg F_cur st.core.cur_vars st.core.trail_end
      st.core.lvl st.core.rsns st.core.trl saved tl) :
    Proof.Backbone.BackboneProbeSeg F_cur st saved tl := h

private theorem bbWatchesOk_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s) :
    BbWatchesOk F_cur s.core.cur_vars s.core.wlen s.core.wvec s.core.wstk := by
  have hcw := coreWitnessInv_of_legacy hsp.1 hsp.2.1
  have hcur := hdr_cur_toNat_eqs c s hsp.1
  have hcap := hdr_cap_toNat_eqs c s
  have hw := Proofs.Backbone.CoreWitnessInv.to_bbWatchesOk hcw hsp.2.2.2.2.2
    (by rw [hcur.2.2.1, hcap.2.2.1]; exact hsp.1.core_ok.wlen_le)
    (by rw [hcap.2.2.1]; exact hsp.1.core_ok.wstk_len_arr)
  simpa only [hcur.1, hcur.2.2.1, toArrVals] using hw

private theorem bbTrailInv_unwind {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl : Nat} {saved target_lvl : BitVec 64}
    {vals' : List (BitVec 8)}
    (hsp0 : FullSparseInvW c F0 F_cur s0)
    (hbt : Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl)
    (hs0_le : saved0 ≤ saved.toNat) (hs_le : saved.toNat ≤ st.core.trail_end)
    (hlvl : ∀ i < saved.toNat,
      (st.core.lvl[(st.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat)
    (hunw : BbUnwindValsEq saved.toNat st.core.trail_end st.core.trl st.core.vals vals') :
    let st' : FullState :=
      { st with core := { st.core with
        vals := vals', trail_end := saved.toNat, cur_level := target_lvl.toNat } }
    Proof.Backbone.BbTrailInv c F0 F_cur s0 st' saved0 target_lvl.toNat := by
  intro st'
  have hcl := hbt.len_ok.core_ok
  have hte_le : saved.toNat ≤ st.core.cur_vars := Nat.le_trans hs_le hcl.trail_end_le
  have hpr_le : st.core.propagated ≤ saved.toNat := by
    have hp0 : st.core.propagated = s0.core.propagated := by rw [hbt.same_core]
    have hle0 := hsp0.1.core_ok.propagated_le
    rw [hp0]; rw [← hbt.saved0_eq] at hle0; exact Nat.le_trans hle0 hs0_le
  have hnot_trl : ∀ l,
      (∀ i, saved.toNat ≤ i → i < st.core.trail_end →
        l ≠ (st.core.trl[i]?.getD 0#32).toNat ∧
        l ≠ (st.core.trl[i]?.getD 0#32).toNat ^^^ 1) ∨
      (∃ i, saved.toNat ≤ i ∧ i < st.core.trail_end ∧
        ((st.core.trl[i]?.getD 0#32).toNat = l ∨
         (st.core.trl[i]?.getD 0#32).toNat = l ^^^ 1)) := by
    intro l
    by_cases hex : ∃ i, saved.toNat ≤ i ∧ i < st.core.trail_end ∧
        ((st.core.trl[i]?.getD 0#32).toNat = l ∨
         (st.core.trl[i]?.getD 0#32).toNat = l ^^^ 1)
    · exact Or.inr hex
    · left; intro i hi1 hi2
      exact ⟨fun h => hex ⟨i, hi1, hi2, Or.inl h.symm⟩,
        fun h => hex ⟨i, hi1, hi2, Or.inr (by rw [h, nat_xor1_xor1])⟩⟩
  have hclear : ∀ l, (∃ i, saved.toNat ≤ i ∧ i < st.core.trail_end ∧
      ((st.core.trl[i]?.getD 0#32).toNat = l ∨
       (st.core.trl[i]?.getD 0#32).toNat = l ^^^ 1)) →
      vals'[l]?.getD 0#8 = 0#8 := by
    rintro l ⟨i, hi1, hi2, hcase⟩
    obtain ⟨h0, h1⟩ := hunw.2.1 i hi1 hi2
    rcases hcase with rfl | hcase
    · exact h0
    · have hl : l = (st.core.trl[i]?.getD 0#32).toNat ^^^ 1 := by
        rw [hcase, nat_xor1_xor1]
      rw [hl]; exact h1
  have hmiss_s0 : ∀ l < 2 * s0.core.cur_vars, s0.core.vals[l]?.getD 0#8 ≠ 0#8 →
      ∀ i, saved.toNat ≤ i → i < st.core.trail_end →
        l ≠ (st.core.trl[i]?.getD 0#32).toNat ∧
        l ≠ (st.core.trl[i]?.getD 0#32).toNat ^^^ 1 := by
    intro l hl hnz i hi1 hi2
    have hpre := hbt.vals_prefix l hl hnz
    rcases hbt.vals_dom l hl with hz | hv1 | hvff
    · exact absurd (hpre.symm.trans hz) hnz
    · obtain ⟨j, hj, hj_eq⟩ := hbt.vals_true_trl l hl hv1
      have hj0 : j < saved.toNat := by
        rcases hsp0.2.1.vals_domain l hl with hz0 | hv10 | hvff0
        · exact absurd hz0 hnz
        · obtain ⟨k, hk, hk_eq⟩ := (hsp0.2.1.vals_true_iff l hl).mp hv10
          have hkt : st.core.trl[k]? = s0.core.trl[k]? :=
            hbt.trl_prefix k (hbt.saved0_eq ▸ hk)
          have hk_lt : k < st.core.trail_end :=
            Nat.lt_of_lt_of_le (hbt.saved0_eq ▸ hk) hbt.saved0_le
          have hkj := hbt.trl_vars_nodup k j hk_lt hj (by
            change (st.core.trl[k]?.getD 0#32).toNat / 2 = (st.core.trl[j]?.getD 0#32).toNat / 2
            rw [hkt, hk_eq, hj_eq])
          have hk_s : k < saved.toNat := Nat.lt_of_lt_of_le (hbt.saved0_eq ▸ hk) hs0_le
          omega
        · rw [hpre] at hv1; rw [hvff0] at hv1; cases hv1
      exact ⟨fun h => by have := hbt.trl_vars_nodup i j hi2 hj (by rw [← h, hj_eq]); omega,
        fun h => by
          have := hbt.trl_vars_nodup i j hi2 hj
            (by simp only [hj_eq, h, nat_xor1_div2]); omega⟩
    · obtain ⟨j, hj, hj_eq⟩ := hbt.vals_false_trl l hl hvff
      have hj0 : j < saved.toNat := by
        rcases hsp0.2.1.vals_domain l hl with hz0 | hv10 | hvff0
        · exact absurd hz0 hnz
        · rw [hpre] at hvff; rw [hv10] at hvff; cases hvff
        · obtain ⟨k, hk, hk_eq⟩ := (hsp0.2.1.vals_false_iff l hl).mp hvff0
          have hkt : st.core.trl[k]? = s0.core.trl[k]? :=
            hbt.trl_prefix k (hbt.saved0_eq ▸ hk)
          have hk_lt : k < st.core.trail_end :=
            Nat.lt_of_lt_of_le (hbt.saved0_eq ▸ hk) hbt.saved0_le
          have hkj := hbt.trl_vars_nodup k j hk_lt hj (by
            change (st.core.trl[k]?.getD 0#32).toNat / 2 = (st.core.trl[j]?.getD 0#32).toNat / 2
            rw [hkt, hk_eq, hj_eq])
          have hk_s : k < saved.toNat := Nat.lt_of_lt_of_le (hbt.saved0_eq ▸ hk) hs0_le
          omega
      exact ⟨fun h => by
          have := hbt.trl_vars_nodup i j hi2 hj
            (by rw [← h, hj_eq, nat_xor1_div2]); omega,
        fun h => by
          have := hbt.trl_vars_nodup i j hi2 hj
            (by simp only [hj_eq, h, nat_xor1_div2]); omega⟩
  refine
    { len_ok := ⟨{ hcl with
        vals_len := by change vals'.length = 2 * c.max_vars; exact hunw.1.trans hcl.vals_len
        trail_end_le := hte_le
        propagated_le := hpr_le }, hbt.len_ok.scratch_ok⟩
      s0_l0 := hbt.s0_l0
      same_core := by dsimp only [st']; rw [hbt.same_core]
      same_scratch := hbt.same_scratch
      saved0_eq := hbt.saved0_eq
      saved0_le := hs0_le
      cur_le_max := Nat.le_refl _
      trl_prefix := hbt.trl_prefix
      vals_prefix := fun l hl hnz => by
        dsimp only [st']
        rw [hunw.2.2 l (hmiss_s0 l hl hnz)]
        exact hbt.vals_prefix l hl hnz
      vals_hi := fun l hl => by
        dsimp only [st']
        rw [hunw.2.2 l fun i _ hi2 => by
          have hlt := hbt.trl_lits_lt i hi2
          have hlt2 := Proofs.Backbone.litNeg_lt_two_mul hlt
          exact ⟨by omega, by omega⟩]
        exact hbt.vals_hi l hl
      lvl_prefix := hbt.lvl_prefix
      trl_lits_lt := fun i hi => hbt.trl_lits_lt i (by dsimp only [st'] at hi; omega)
      trl_vars_nodup := fun i j hi hj heq =>
        hbt.trl_vars_nodup i j (by dsimp only [st'] at hi; omega)
          (by dsimp only [st'] at hj; omega) heq
      trl_vals_ok := fun i hi => by
        dsimp only [st'] at hi ⊢
        have hkeep1 : ∀ l, l / 2 = (st.core.trl[i]?.getD 0#32).toNat / 2 →
            ∀ j, saved.toNat ≤ j → j < st.core.trail_end →
              l ≠ (st.core.trl[j]?.getD 0#32).toNat ∧
              l ≠ (st.core.trl[j]?.getD 0#32).toNat ^^^ 1 := fun l hlv j hj1 hj2 =>
          ⟨fun h => by
            have := hbt.trl_vars_nodup i j (by omega) hj2 (by rw [← hlv, h]); omega,
           fun h => by
            have := hbt.trl_vars_nodup i j (by omega) hj2
              (by rw [← hlv, h, nat_xor1_div2]); omega⟩
        rw [hunw.2.2 _ (hkeep1 _ rfl), hunw.2.2 _ (hkeep1 _ (nat_xor1_div2 _))]
        exact hbt.trl_vals_ok i (by omega)
      vals_dom := fun l hl => by
        dsimp only [st']
        rcases hnot_trl l with hfree | hhit
        · rw [hunw.2.2 l hfree]; exact hbt.vals_dom l hl
        · exact Or.inl (hclear l hhit)
      vals_true_trl := fun l hl hv1 => by
        dsimp only [st'] at hv1 ⊢
        rcases hnot_trl l with hfree | hhit
        · rw [hunw.2.2 l hfree] at hv1
          obtain ⟨j, hj, hj_eq⟩ := hbt.vals_true_trl l hl hv1
          have hj_lt : j < saved.toNat := Classical.byContradiction fun hge => by
            have hge' : saved.toNat ≤ j := by omega
            exact (hfree j hge' hj).1 hj_eq.symm
          exact ⟨j, hj_lt, hj_eq⟩
        · rw [hclear l hhit] at hv1; cases hv1
      vals_false_trl := fun l hl hvff => by
        dsimp only [st'] at hvff ⊢
        rcases hnot_trl l with hfree | hhit
        · rw [hunw.2.2 l hfree] at hvff
          obtain ⟨j, hj, hj_eq⟩ := hbt.vals_false_trl l hl hvff
          have hj_lt : j < saved.toNat := Classical.byContradiction fun hge => by
            have hge' : saved.toNat ≤ j := by omega
            exact (hfree j hge' hj).2 (by rw [hj_eq, nat_xor1_xor1])
          exact ⟨j, hj_lt, hj_eq⟩
        · rw [hclear l hhit] at hvff; cases hvff
      lvl_le_max := fun i hi => hlvl i (by dsimp only [st'] at hi; omega)
      l0_entails := fun i hi hlv0 => hbt.l0_entails i (by dsimp only [st'] at hi; omega) hlv0 }

/-! ## 2. Standalone Shims (Rows 1–5) -/

/-- Row 1: `kissat_schedule_backbone_candidates` (`fullBackboneSchedM6Spec.Le`). -/
public theorem sched_legacy_le :
    fullBackboneSchedM6Spec.Le scheduleBackboneCandidatesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hm, hQ⟩
  have hcl := hsp.1.core_ok
  have hscl := hsp.1.scratch_ok
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcv := hcl.cur_vars_le
  have hcur := hdr_cur_toNat_eqs c s hsp.1
  have hm' := carve_to_dense bbSchedArrs_nodup hm
  rw [arrSet_bbSched] at hm'
  refine ⟨toFullHdr c s, s.core.flags, s.core.vals, s.scratch.work_stk1,
    ArrSet (toFullHdr c s) (bbRest bbSchedArrs) (toArrVals s) ⋆ c.pad ⋆ R,
    { cur_vars_lt := by rw [hcur.1]; omega
      fl_len := by rw [hcur.1, hcl.flags_len]; exact hcv
      fl_lt := by rw [hcl.flags_len]; omega
      vals_len := by rw [hcur.1, hcl.vals_len]; omega
      vals_lt := by rw [hcl.vals_len]; omega
      ws1_len := by rw [hcur.1, hscl.work_stk1_len]; omega
      ws1_lt := by rw [hscl.work_stk1_len]; omega },
    by framecalc using hm', fun cand_n ws1' m' hcn hws1' hlt' hm_out => ?_⟩
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hlen_ws1 : ws1'.length = 2 * c.max_vars := hws1'.trans hscl.work_stk1_len
  have hm_out' : (Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') bbSchedArrs
      (toArrVals s') ⋆ (ArrSet (toFullHdr c s) (bbRest bbSchedArrs) (toArrVals s) ⋆
      c.pad ⋆ R)) m' := by
    rw [arrSet_bbSched]; framecalc using hm_out
  have hm_full := carve_of_dense (s := s) (s' := s') bbSchedArrs_nodup rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_out'
  exact hQ cand_n s.core.flags ws1' m' (bb_sparseW_with_ws1 hsp hlen_ws1)
    (by rwa [← hcur.1]) (fun i hi => by rw [← hcur.1]; exact hlt' i hi) hm_full

/-- Row 2: `kissat_keep_backbone_candidates` (`fullBackboneKeepM6Spec.Le`). -/
public theorem keep_legacy_le :
    fullBackboneKeepM6Spec.Le keepBackboneCandidatesSpec := by
  rintro ⟨hp, cand_n, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hcn, hlt, hm, hQ⟩
  have hcl := hsp.1.core_ok
  have hscl := hsp.1.scratch_ok
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcv := hcl.cur_vars_le
  have hm' := carve_to_dense bbKeepArrs_nodup hm
  rw [arrSet_bbKeep] at hm'
  refine ⟨toFullHdr c s, s.core.flags, s.scratch.work_stk1,
    ArrSet (toFullHdr c s) (bbRest bbKeepArrs) (toArrVals s) ⋆ c.pad ⋆ R,
    { cand_le := by rw [hscl.work_stk1_len]; omega
      ws1_lt := by rw [hscl.work_stk1_len]; omega
      fl_lt := by rw [hcl.flags_len]; omega
      cands_lt := fun i hi => by
        rw [hcl.flags_len]; have := hlt i hi; omega },
    by framecalc using hm', fun fl' m' hfl' hm_out => ?_⟩
  let s' : FullState := { s with core := { s.core with flags := fl' } }
  have hlen_fl : fl'.length = c.max_vars := hfl'.trans hcl.flags_len
  have hm_out' : (Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') bbKeepArrs
      (toArrVals s') ⋆ (ArrSet (toFullHdr c s) (bbRest bbKeepArrs) (toArrVals s) ⋆
      c.pad ⋆ R)) m' := by
    rw [arrSet_bbKeep]; framecalc using hm_out
  have hm_full := carve_of_dense (s := s) (s' := s') bbKeepArrs_nodup rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_out'
  exact hQ fl' m' (bb_sparseW_with_flags hsp hlen_fl) hm_full

/-- Row 3: `kissat_backbone_backtrack` (`fullBackboneUnwindM6Spec.Le`). -/
public theorem unwind_legacy_le :
    fullBackboneUnwindM6Spec.Le backboneBacktrackSpec := by
  rintro ⟨hp, saved, target_lvl, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s0, st, saved0, max_lvl, R, rfl, hsp0, hbt, hs0_le, hs_le, htgt_le, hlvl,
      hm, hQ⟩
  have hcl := hbt.len_ok.core_ok
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcur := hdr_cur_toNat_eqs c st hbt.len_ok
  have hm' := carve_to_dense bbUnwindArrs_nodup hm
  rw [arrSet_bbUnwind] at hm'
  refine ⟨toFullHdr c st, st.core.vals, st.core.trl,
    ArrSet (toFullHdr c st) (bbRest bbUnwindArrs) (toArrVals st) ⋆ c.pad ⋆ R,
    { saved_le := by rw [hcur.2.2.2.1]; exact hs_le
      te_le := by
        rw [hcur.2.2.2.1, hcl.trl_len]
        exact Nat.le_trans hcl.trail_end_le hcl.cur_vars_le
      trl_lt := by rw [hcl.trl_len]; omega
      vals_lt := by rw [hcl.vals_len]; omega
      lits_in := fun i _ hi => by
        rw [hcur.2.2.2.1] at hi
        have hlt := hbt.trl_lits_lt i hi
        have hlt2 := Proofs.Backbone.litNeg_lt_two_mul hlt
        have hcv_eq : st.core.cur_vars = s0.core.cur_vars := by rw [hbt.same_core]
        have hcv := hcv_eq ▸ hcl.cur_vars_le
        rw [hcl.vals_len]; omega },
    by framecalc using hm', fun vals' m' hunw hm_out => ?_⟩
  let st' : FullState :=
    { st with core := { st.core with
      vals := vals', trail_end := saved.toNat, cur_level := target_lvl.toNat } }
  have hte_eq : BitVec.ofNat 64 saved.toNat = saved := by simp
  have hcl_eq : BitVec.ofNat 64 target_lvl.toNat = target_lvl := by simp
  have hhdr' :
      toFullHdr c st' = ((toFullHdr c st).set_trail_end saved).set_cur_level target_lvl := by
    dsimp only [st', toFullHdr, FullHdr.set_trail_end, FullHdr.set_cur_level]
    rw [hte_eq, hcl_eq]
  rw [← hhdr'] at hm_out
  have hm_out' : (Eq ((toFullHdr c st').At c.hdr) ⋆ ArrSet (toFullHdr c st') bbUnwindArrs
      (toArrVals st') ⋆ (ArrSet (toFullHdr c st) (bbRest bbUnwindArrs) (toArrVals st) ⋆
      c.pad ⋆ R)) m' := by
    rw [arrSet_bbUnwind]; framecalc using hm_out
  have hm_full := carve_of_dense (s := st) (s' := st') bbUnwindArrs_nodup rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_out'
  have hunw' : BbUnwindValsEq saved.toNat st.core.trail_end st.core.trl st.core.vals vals' := by
    simpa only [hcur.2.2.2.1] using hunw
  exact hQ vals' m' (bbTrailInv_unwind hsp0 hbt hs0_le hs_le hlvl hunw') hm_full

/-- Row 4: `kissat_backbone_propagate` (`fullBackbonePropM6Spec.Le`). -/
public theorem prop_legacy_le :
    fullBackbonePropM6Spec.Le backbonePropagateSpec := by
  rintro ⟨hp, prop_start, stop_early, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s0, st, saved0, max_lvl, R, rfl, hsp0, hbt, hs0_le, hpr_le, hlvl_mode,
      hm, hQ⟩
  have hcl := hbt.len_ok.core_ok
  have hmx := c.hmaxv
  have hwmx := c.hwcap
  unfold dimacsBound at hmx hwmx
  have hcur := hdr_cur_toNat_eqs c st hbt.len_ok
  have hcap := hdr_cap_toNat_eqs c st
  have hcv_eq : st.core.cur_vars = s0.core.cur_vars := by rw [hbt.same_core]
  have hcl_lt64 : st.core.cur_level < 2 ^ 64 := by
    rcases hlvl_mode with ⟨h0, _⟩ | ⟨_, hle⟩
    · rw [h0]; decide
    · omega
  have hcl_nat : (toFullHdr c st).cur_level.toNat = st.core.cur_level := by
    change (BitVec.ofNat 64 st.core.cur_level).toNat = st.core.cur_level
    exact ofNat64_toNat_of_lt hcl_lt64
  have hbt_can : Spec.Backbone.BbTrailInv F_cur (toFullHdr c st).cur_vars.toNat saved0 max_lvl
      s0.core.vals s0.core.lvl s0.core.rsns s0.core.trl
      (toFullHdr c st).trail_end.toNat (toFullHdr c st).cur_level.toNat
      (toArrVals st).values (toArrVals st).level (toArrVals st).reason (toArrVals st).trail := by
    rw [hcur.1, hcur.2.2.2.1, hcl_nat, hcv_eq]
    exact bbTrailInv_to_canon hsp0 hbt
  have hwat_can : BbWatchesOk F_cur (toFullHdr c st).cur_vars.toNat (toFullHdr c st).wlen.toNat
      (toArrVals st).watch_vec (toArrVals st).watch_stk := by
    have hweq : st.core.wvec = s0.core.wvec ∧ st.core.wstk = s0.core.wstk ∧
        st.core.wlen = s0.core.wlen ∧ st.core.cur_vars = s0.core.cur_vars := by
      rw [hbt.same_core]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hcur.1, hcur.2.2.1]
    change BbWatchesOk F_cur st.core.cur_vars st.core.wlen st.core.wvec st.core.wstk
    rw [hweq.1, hweq.2.1, hweq.2.2.1, hweq.2.2.2]
    exact bbWatchesOk_of_legacy hsp0
  have hlvl_can : ((toFullHdr c st).cur_level.toNat = 0 ∧
      ∀ i, prop_start.toNat ≤ i → i < (toFullHdr c st).trail_end.toNat →
        ((toArrVals st).level[((toArrVals st).trail[i]?.getD 0#32).toNat / 2]?.getD
          0#32).toNat = 0) ∨
      (0 < (toFullHdr c st).cur_level.toNat ∧
        (toFullHdr c st).cur_level.toNat ≤ (toFullHdr c st).max_vars.toNat) := by
    simpa only [hcl_nat, hcur.2.2.2.1, hcap.1, toArrVals] using hlvl_mode
  refine ⟨F_cur, toFullHdr c st, toArrVals st, saved0, max_lvl,
    s0.core.vals, s0.core.lvl, s0.core.rsns, s0.core.trl,
    ArrSet (toFullHdr c st) (bbRest bbPropArrs) (toArrVals st) ⋆ c.pad ⋆ R,
    { hdr_ok :=
        { max_vars_lt := hcap.1.symm ▸ hmx
          wcap_lt := hcap.2.2.1.symm ▸ hwmx
          cur_vars_le := by rw [hcur.1, hcap.1]; exact hcl.cur_vars_le
          trail_end_le := by
            rw [hcur.2.2.2.1, hcap.1]; exact Nat.le_trans hcl.trail_end_le hcl.cur_vars_le
          wlen_le := by rw [hcur.2.2.1, hcap.2.2.1]; exact hcl.wlen_le
          arrs_ok := arrLensOk_of_legacy hbt.len_ok (by decide) }
      trail_inv := hbt_can
      watches_ok := hwat_can
      saved0_le := hs0_le
      prop_le := by rw [hcur.2.2.2.1]; exact hpr_le
      lvl_mode := hlvl_can },
    carve_to_dense bbPropArrs_nodup hm, fun ok h' vs' m' hpost hm_out => ?_⟩
  obtain ⟨te', c0', c1', asz', rfl⟩ := hpost.hdr_eq
  obtain ⟨vals', lvl', rsns', trl', hvs_eq⟩ := hpost.arrs_eq
  let st' : FullState :=
    { st with
      core := { st.core with
        vals := vals', lvl := lvl', rsns := rsns', trl := trl',
        trail_end := te'.toNat, confl_lit0 := c0', confl_lit1 := c1' }
      scratch := { st.scratch with ant_sz := asz' } }
  have hte_bv : BitVec.ofNat 64 te'.toNat = te' := by simp
  have hhdr' : toFullHdr c st' =
      ((((toFullHdr c st).set_trail_end te').set_confl_lit0 c0').set_confl_lit1 c1').set_ant_sz
        asz' := by
    dsimp only [st', toFullHdr, FullHdr.set_trail_end, FullHdr.set_confl_lit0,
      FullHdr.set_confl_lit1, FullHdr.set_ant_sz]
    rw [hte_bv]
  have hvs_fields :
      vs'.values = vals' ∧ vs'.level = lvl' ∧ vs'.reason = rsns' ∧ vs'.trail = trl' := by
    rw [hvs_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hvs' : toArrVals st' = vs' := by rw [hvs_eq]; rfl
  have hm_full : (FullMem c st' ⋆ R) m' := by
    rw [← hhdr', ← hvs'] at hm_out
    exact carve_of_dense (s := st) (s' := st') bbPropArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_out
  have hte_st' : (((((toFullHdr c st).set_trail_end te').set_confl_lit0 c0').set_confl_lit1
      c1').set_ant_sz asz').trail_end.toNat = te'.toNat := rfl
  have hlen' : st'.LengthsOk c :=
    have ha := hpost.hdr_ok.arrs_ok
    have hb_te := hpost.hdr_ok.trail_end_le
    have hmv' : (((((toFullHdr c st).set_trail_end te').set_confl_lit0 c0').set_confl_lit1
        c1').set_ant_sz asz').max_vars.toNat = c.max_vars := hcap.1
    ⟨{ hcl with
      vals_len := by
        have h1 := ha .values (by decide)
        simp only [expectedArrLen, ArrVals.get, hmv', hvs_fields.1] at h1
        exact h1
      lvl_len := by
        have h1 := ha .level (by decide)
        simp only [expectedArrLen, ArrVals.get, hmv', hvs_fields.2.1] at h1
        exact h1
      rsns_len := by
        have h1 := ha .reason (by decide)
        simp only [expectedArrLen, ArrVals.get, hmv', hvs_fields.2.2.1] at h1
        exact h1
      trl_len := by
        have h1 := ha .trail (by decide)
        simp only [expectedArrLen, ArrVals.get, hmv', hvs_fields.2.2.2] at h1
        exact h1
      trail_end_le := by
        have htr := hpost.trail_inv
        have hcv_st : (toFullHdr c st).cur_vars.toNat = st.core.cur_vars := hcur.1
        exact pigeonhole_le st.core.cur_vars te'.toNat
          (fun i => (trl'[i]?.getD 0#32).toNat / 2)
          (fun i hi => Nat.div_lt_of_lt_mul (by
            have h2 := htr.trl_lits_lt i (hte_st' ▸ hi)
            rw [hcv_st, hvs_fields.2.2.2] at h2; omega))
          (fun i j hi hj heq => by
            refine htr.trl_vars_nodup i j (hte_st' ▸ hi) (hte_st' ▸ hj) ?_
            rwa [hvs_fields.2.2.2])
      propagated_le := Nat.le_trans hcl.propagated_le (by
        have h2 := hpost.te_mono
        rwa [hcur.2.2.2.1, hte_st'] at h2) }, { hbt.len_ok.scratch_ok with }⟩
  have hbt' : Proof.Backbone.BbTrailInv c F0 F_cur s0 st' saved0 max_lvl := by
    refine bbTrailInv_from_canon hbt.s0_l0 hbt.saved0_eq hlen' ?_ ?_ ?_
    · have hsc := hbt.same_core; dsimp only [st']; rw [hsc]
    · have hss := hbt.same_scratch; dsimp only [st']; rw [hss]
    · have htr := hpost.trail_inv
      rw [hcur.1, hcl_nat, hte_st', hvs_fields.1, hvs_fields.2.1, hvs_fields.2.2.1,
        hvs_fields.2.2.2] at htr
      simpa only [hcv_eq] using htr
  have hte_mono' : st.core.trail_end ≤ te'.toNat := by
    have h1 := hpost.te_mono; rwa [hcur.2.2.2.1, hte_st'] at h1
  have htrl_pre' : ∀ i < st.core.trail_end, trl'[i]? = st.core.trl[i]? := fun i hi => by
    have h1 := hpost.trl_prefix i (by rw [hcur.2.2.2.1]; exact hi)
    simpa only [toArrVals, hvs_fields.2.2.2] using h1
  have hlvl_rsn' : ∀ i < st.core.trail_end,
      let v := (st.core.trl[i]?.getD 0#32).toNat / 2
      lvl'[v]? = st.core.lvl[v]? ∧ rsns'[v]? = st.core.rsns[v]? := fun i hi => by
    have h1 := hpost.lvl_rsn_prefix i (by rw [hcur.2.2.2.1]; exact hi)
    simpa only [toArrVals, hvs_fields.2.1, hvs_fields.2.2.1] using h1
  have hseg' : ∀ saved, saved0 ≤ saved → saved ≤ prop_start.toNat → 0 < st.core.cur_level →
      Proof.Backbone.BackboneProbeSeg F_cur st saved st.core.cur_level →
      Proof.Backbone.BackboneProbeSeg F_cur st' saved st.core.cur_level :=
    fun saved hs1 hs2 hpos hsg => by
      have h1 := hpost.probe_seg_pres saved hs1 hs2 (hcl_nat ▸ hpos)
        (by rw [hcur.1, hcur.2.2.2.1, hcl_nat]; exact probeSeg_to_canon hsg)
      rw [hcur.1, hte_st', hcl_nat, hvs_fields.2.1, hvs_fields.2.2.1, hvs_fields.2.2.2] at h1
      exact probeSeg_from_canon h1
  have hcfl' : ok = false → c0'.toNat < 2 * s0.core.cur_vars ∧
      c1'.toNat < 2 * s0.core.cur_vars ∧
      vals'[c0'.toNat]?.getD 0#8 = 0xFF#8 ∧ vals'[c1'.toNat]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [c0'.toNat, c1'.toNat]) ∧
      ∃ idx0, prop_start.toNat ≤ idx0 ∧ idx0 < te'.toNat ∧
        (trl'[idx0]?.getD 0#32).toNat = c0'.toNat ^^^ 1 := fun hok => by
    have h1 := hpost.on_confl hok
    simpa only [FullHdr.set_trail_end, FullHdr.set_confl_lit0, FullHdr.set_confl_lit1,
      FullHdr.set_ant_sz, hcur.1, hcv_eq, hte_st', hvs_fields.1, hvs_fields.2.2.2] using h1
  exact hQ ok vals' lvl' rsns' trl' te'.toNat c0' c1' asz' m'
    hbt' hte_mono' htrl_pre' hlvl_rsn' hseg' hcfl' hm_full

/-- Row 5: `kissat_backbone_analyze` (`fullBackboneAnalyzeM6Spec.Le`). -/
public theorem analyze_legacy_le :
    fullBackboneAnalyzeM6Spec.Le backboneAnalyzeSpec := by
  rintro ⟨hp, c0, c1, saved, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s0, st, saved0, max_lvl, R, rfl, hsp0, hbt, hcl_pos, hres_eq,
      hs0_sav, hrsn_sav, hseg, hc0_lt, hc1_lt, hc0_ff, hc1_ff, hent_c,
      ⟨idx0, hidx0_ge, hidx0_lt, hidx0_eq⟩, hm, hQ⟩
  have hcl := hbt.len_ok.core_ok
  have hmx := c.hmaxv
  unfold dimacsBound at hmx
  have hcur := hdr_cur_toNat_eqs c st hbt.len_ok
  have hcap := hdr_cap_toNat_eqs c st
  have hcv_eq : st.core.cur_vars = s0.core.cur_vars := by rw [hbt.same_core]
  have hte_eq : (toFullHdr c st).trail_end.toNat = st.core.trail_end := hcur.2.2.2.1
  have hcl_lt32 : st.core.cur_level < 2 ^ 32 := by
    have h := hseg.2.2 saved.toNat (Nat.le_refl _) hseg.1
    rw [← h.1]; exact BitVec.isLt _
  have hcl_nat : (toFullHdr c st).cur_level.toNat = st.core.cur_level := by
    change (BitVec.ofNat 64 st.core.cur_level).toNat = st.core.cur_level
    exact ofNat64_toNat_of_lt (by omega)
  have hsav0_lt64 : saved0 < 2 ^ 64 := by
    have := hbt.saved0_le; have := hcl.trail_end_le; have := hcl.cur_vars_le; omega
  have hrsz_nat : (toFullHdr c st).res_sz.toNat = saved0 := by
    change st.scratch.res_sz.toNat = saved0
    rw [hres_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsav0_lt64]
  have hmrk0 : ∀ v < c.max_vars, st.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    have hm_eq : st.core.mrk = s0.core.mrk := by rw [hbt.same_core]
    rw [hm_eq]; exact hsp0.2.2.1.1 v hv
  obtain ⟨idx1, hidx1_lt, hidx1_eq⟩ := hbt.vals_false_trl c1.toNat hc1_lt hc1_ff
  refine ⟨F_cur, toFullHdr c st, toArrVals st,
    ArrSet (toFullHdr c st) (bbRest bbAnalyzeArrs) (toArrVals st) ⋆ c.pad ⋆ R,
    { hdr_ok :=
        { max_vars_lt := hcap.1.symm ▸ hmx
          cur_vars_le := by rw [hcur.1, hcap.1]; exact hcl.cur_vars_le
          trail_end_le := by
            rw [hte_eq, hcap.1]; exact Nat.le_trans hcl.trail_end_le hcl.cur_vars_le
          arrs_ok := arrLensOk_of_legacy hbt.len_ok (by decide) }
      trail_ok :=
        { mrk_zero := fun v hv => hmrk0 v (hcap.1 ▸ hv)
          saved0_lvl0 := fun i hi => by
            rw [hrsz_nat] at hi
            have hlp := (hbt.lvl_prefix i hi).1
            have htp := hbt.trl_prefix i hi
            have hlv := hsp0.2.1.lvl_le i (hbt.saved0_eq ▸ hi)
            rw [hbt.s0_l0] at hlv
            change (st.core.lvl[(st.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
            rw [htp, hlp]; omega
          trl_lits_lt := fun i hi => by
            rw [hcur.1, hcv_eq]; exact hbt.trl_lits_lt i (hte_eq ▸ hi)
          trl_vars_nodup := fun i j hi hj heq =>
            hbt.trl_vars_nodup i j (hte_eq ▸ hi) (hte_eq ▸ hj) heq
          l0_entails := fun i hi hlv0 => hbt.l0_entails i (hte_eq ▸ hi) hlv0 }
      saved0_le := hrsz_nat ▸ hs0_sav
      cur_level_pos := hcl_nat ▸ hcl_pos
      probe_seg := by rw [hcur.1, hte_eq, hcl_nat]; exact probeSeg_to_canon hseg
      rsn_sav := hrsn_sav
      c0_lt := by rw [hcur.1, hcv_eq]; exact hc0_lt
      c1_lt := by rw [hcur.1, hcv_eq]; exact hc1_lt
      ent_c := hent_c
      idx0_ex := ⟨idx0, hidx0_ge, hte_eq.symm ▸ hidx0_lt, hidx0_eq⟩
      idx1_ex := ⟨idx1, hte_eq.symm ▸ hidx1_lt, hidx1_eq⟩ },
    carve_to_dense bbAnalyzeArrs_nodup hm, fun uip mrk' m' hpost hm_out => ?_⟩
  let st' : FullState := { st with core := { st.core with mrk := mrk' } }
  have hm_full := carve_of_dense (s := st) (s' := st') bbAnalyzeArrs_nodup rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_out
  exact hQ uip mrk' m' (hcap.1 ▸ hpost.mrk_len)
    (fun v hv => hpost.mrk_zero v (hcap.1.symm ▸ hv))
    (fun hne => by
      have h1 := hpost.uip_sound hne
      rwa [hcur.1, hcv_eq] at h1)
    hm_full

end LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim
