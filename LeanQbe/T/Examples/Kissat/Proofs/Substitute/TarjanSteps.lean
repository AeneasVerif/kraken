/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Tarjan SCC DFS Discovery, Pop & Fill Transitions (`Proofs.Substitute.TarjanSteps`)

Proves the node-discovery, non-root pop, root-pop aftermath, empty DFS initialization,
watch-slice preparation, and final `repr`/`tarjan_*` fill transitions used by
`Proofs.Substitute.kissat_determine_representatives` (`set_option framecalc.check true`,
zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat` & `BitVec 32` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h (d_true rfl)
private theorem sub2_lt_sub1 {a : Nat} (h : 1 < a) : a - 2 < a - 1 :=
  Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt (d_true rfl) h) (d_true rfl)
private theorem sub2_add1 {a : Nat} (h : 1 < a) : a - 2 + 1 = a - 1 := by
  have h1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt h); rw [Nat.sub_sub] at h1; exact h1
private theorem add1_lt_sub1_of_lt_sub2 {i a : Nat} (h : 1 < a) (hi : i < a - 2) :
    i + 1 < a - 1 := sub2_add1 h ▸ Nat.add_lt_add_right hi 1
private theorem lt_sub2_of_lt_sub1_ne {i a : Nat} (h : 1 < a) (hi : i < a - 1) (hne : i ≠ a - 2) :
    i < a - 2 := lt_of_lt_succ_ne (sub2_add1 h ▸ hi) hne
private theorem add1_lt_of_lt_sub1 {i a : Nat} (h : 0 < a) (hi : i < a - 1) : i + 1 < a :=
  Nat.sub_add_cancel h ▸ Nat.add_lt_add_right hi 1
private theorem two_mul_lt_u32_m1 {mv : Nat} (h : mv < 2 * dimacsBound) : 2 * mv < 2 ^ 32 - 1 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
private theorem bv32_ne_sent_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 32 - 1) :
    x ≠ 0xFFFFFFFF#32 := fun he =>
  Nat.ne_of_lt h (congrArg BitVec.toNat he : x.toNat = 2 ^ 32 - 1)
private theorem bv32_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem bv32_ofNat_ne_sent {n : Nat} (h : n < 2 ^ 32 - 1) :
    BitVec.ofNat 32 n ≠ 0xFFFFFFFF#32 :=
  bv32_ne_sent_of_lt ((bv32_ofNat_toNat_lt (Nat.lt_trans h (d_true rfl))).symm ▸ h)
private theorem bv64_add1_lt {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem not_add1_lt_self_sub1 {a : Nat} (h : 0 < a) : ¬ (a - 1 + 1 < a) := by
  rw [Nat.sub_add_cancel h]; exact Nat.lt_irrefl a
private theorem lit_lt_two_mv {cv mv l : Nat} (hcv : cv ≤ mv) (hl : l < 2 * cv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)

/-! ## 1. Discovery, Pop, Initialization & Fill Transitions -/

public theorem tarjan_discover_node {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat}
    (hb0 : DenseHdrBounds h0)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) {ot pos1 : BitVec 32}
    (hpos1 : pos1.toNat = (vs.wsort[dsp - 1]?.getD 0#32).toNat + 1)
    (hedge : activeEdge h0 vs0 (vs.work_stk2[dsp - 1]?.getD 0#32).toNat ot.toNat)
    (h0m : (vs.tarjan_mark[ot.toNat]?.getD 0#32).toNat = 0)
    (hslice1 :
      let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat
      let nl := lit ^^^ 1; let off := watchOff vs0.watch_vec nl
      let sz := watchSize vs0.watch_vec nl
      pos1.toNat ≤ sz ∧
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
        nl (off + pos1.toNat) (sz - pos1.toNat) ∧
      ∃ scanned, sliceBinsFrom vs0.watch_stk off sz =
          scanned ++ sliceBinsFrom vs0.watch_stk (off + pos1.toNat) (sz - pos1.toNat) ∧
        ∀ x ∈ scanned, activeLit h0 vs0 x →
          x = ot.toNat ∨
          (1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
            (onScc h vs x →
              (vs.tarjan_reach[lit]?.getD 0#32).toNat ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat))) :
    let reached' := reached + 1; let r32 := BitVec.ofNat 32 reached'
    let h' := h.set_tmp_cnt (h.tmp_cnt + 1#64)
    let vs' : ArrVals :=
      { vs with
        wsort := (vs.wsort.set (dsp - 1) pos1).set dsp 0#32
        tarjan_mark := vs.tarjan_mark.set ot.toNat r32
        tarjan_reach := vs.tarjan_reach.set ot.toNat r32
        work_stk1 := vs.work_stk1.set h.tmp_cnt.toNat ot
        work_stk2 := vs.work_stk2.set dsp ot }
    reached' ≤ 2 * h0.cur_vars.toNat ∧
    TarjanDfsInv F_cur ar h0 h' vs0 vs' root mroot reached' (dsp + 1) ∧
    TarjanDfsInv.measure h0 vs0 vs' reached' (dsp + 1) <
      TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  have h2mv_m1 := two_mul_lt_u32_m1 hb0.max_vars_lt
  have h2cv_le := Nat.mul_le_mul_left 2 hb0.cur_vars_le
  have hmv_eq := tarjanHdrEq_max_vars hd.hdr_eq
  have hact_ot := hedge.2.1; have hreach_lt := hd.reached_lt_of_unvisited hact_ot.1 h0m
  have hr_u32m1 : reached + 1 < 2 ^ 32 - 1 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hreach_lt h2cv_le) h2mv_m1
  have hr32 := bv32_ofNat_toNat_lt (n := reached + 1) (Nat.lt_trans hr_u32m1 (d_true rfl))
  have hscc_l : vs.work_stk1.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hd.len_ok .work_stk1 (d_true rfl)
  have hdv_l : vs.work_stk2.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hd.len_ok .work_stk2 (d_true rfl)
  have hdp_l : vs.wsort.length = 2 * h0.max_vars.toNat := hmv_eq ▸ hd.len_ok .wsort (d_true rfl)
  have htmk_l : vs.tarjan_mark.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hd.len_ok .tarjan_mark (d_true rfl)
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hd.len_ok .tarjan_reach (d_true rfl)
  have hot_lt := lit_lt_two_mv hb0.cur_vars_le hact_ot.1
  have htop_lt := Nat.lt_of_le_of_lt hd.top_le (Nat.lt_of_lt_of_le hreach_lt h2cv_le)
  have hdsp_lt := Nat.lt_of_le_of_lt hd.dsp_le htop_lt
  intro reached' r32 h' vs'
  have heq' := tarjanHdrEq_set_tmp_cnt hd.hdr_eq (h.tmp_cnt + 1#64)
  have htc' : h'.tmp_cnt.toNat = h.tmp_cnt.toNat + 1 :=
    bv64_add1_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htop_lt) h2mv_m1)
      (d_true (p := 2 ^ 32 - 1 < 2 ^ 64) rfl))
  have hdp_set_l : (vs.wsort.set (dsp - 1) pos1).length = 2 * h0.max_vars.toNat :=
    List.length_set.trans hdp_l
  have hdm1_lt := sub1_lt hdsp; have hdm1_add := Nat.sub_add_cancel hdsp
  have htmk_self : vs'.tarjan_mark[ot.toNat]?.getD 0#32 = r32 := by
    dsimp only [vs']; rw [List.getElem?_set_self (htmk_l.symm ▸ hot_lt), Option.getD_some]
  have htrc_self : vs'.tarjan_reach[ot.toNat]?.getD 0#32 = r32 := by
    dsimp only [vs']; rw [List.getElem?_set_self (htrc_l.symm ▸ hot_lt), Option.getD_some]
  have hscc_self : vs'.work_stk1[h.tmp_cnt.toNat]?.getD 0#32 = ot := by
    dsimp only [vs']; rw [List.getElem?_set_self (hscc_l.symm ▸ htop_lt), Option.getD_some]
  have hdv_self : vs'.work_stk2[dsp]?.getD 0#32 = ot := by
    dsimp only [vs']; rw [List.getElem?_set_self (hdv_l.symm ▸ hdsp_lt), Option.getD_some]
  have htmk_ne : ∀ {l}, l ≠ ot.toNat → vs'.tarjan_mark[l]? = vs.tarjan_mark[l]? :=
    fun h => List.getElem?_set_ne (Ne.symm h)
  have htrc_ne : ∀ {l}, l ≠ ot.toNat → vs'.tarjan_reach[l]? = vs.tarjan_reach[l]? :=
    fun h => List.getElem?_set_ne (Ne.symm h)
  have hscc_ne_i : ∀ {i}, i ≠ h.tmp_cnt.toNat → vs'.work_stk1[i]? = vs.work_stk1[i]? :=
    fun h => List.getElem?_set_ne (Ne.symm h)
  have hdv_ne_i : ∀ {i}, i ≠ dsp → vs'.work_stk2[i]? = vs.work_stk2[i]? :=
    fun h => List.getElem?_set_ne (Ne.symm h)
  have hscc_ne : ∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat ≠ ot.toNat :=
    fun j hj heq => by
      have hge := hd.scc_tmk_ge j hj; have h1 := Nat.le_trans hge.1 hge.2
      rw [heq, h0m] at h1; exact Nat.not_lt_zero _ h1
  have hdv_ne : ∀ i < dsp, (vs.work_stk2[i]?.getD 0#32).toNat ≠ ot.toNat := fun i hi => by
    obtain ⟨j, hj, hje⟩ := hd.dv_on_scc i hi; exact hje ▸ hscc_ne j hj
  have htop_pos := Nat.lt_of_lt_of_le hdsp hd.dsp_le; have h0r := hd.dv0_root hdsp
  have hmroot_le : 1 ≤ mroot ∧ mroot ≤ reached := by
    have hge := hd.scc_tmk_ge 0 htop_pos; rw [h0r.2.1] at hge
    exact ⟨hge.1, h0r.2.2.1 ▸ hd.tmk_le root h0r.2.2.2.1⟩
  have hdp1 : vs'.wsort[dsp - 1]?.getD 0#32 = pos1 := by
    dsimp only [vs']; rw [List.getElem?_set_ne (Nat.ne_of_gt hdm1_lt),
      List.getElem?_set_self (hdp_l.symm ▸ Nat.lt_trans hdm1_lt hdsp_lt), Option.getD_some]
  have hws_dsp : vs'.wsort[dsp]?.getD 0#32 = 0#32 := by
    dsimp only [vs']; rw [List.getElem?_set_self (hdp_set_l.symm ▸ hdsp_lt), Option.getD_some]
  have hon_ne : ∀ {x}, x ≠ ot.toNat → (onScc h' vs' x ↔ onScc h vs x) := fun {x} hxo =>
    ⟨fun hsx => by
      obtain ⟨j, hj, hjeq⟩ := hsx; rw [htc'] at hj
      by_cases hjt : j = h.tmp_cnt.toNat
      · subst j; rw [hscc_self] at hjeq; exact absurd hjeq.symm hxo
      · rw [hscc_ne_i hjt] at hjeq; exact ⟨j, lt_of_lt_succ_ne hj hjt, hjeq⟩,
     fun hsx => by
      obtain ⟨j, hj, hjeq⟩ := hsx
      exact ⟨j, htc'.symm ▸ Nat.lt_succ_of_lt hj, by rw [hscc_ne_i (Nat.ne_of_lt hj)]; exact hjeq⟩⟩
  have hpop_old : ∀ u, onScc h' vs' u → ¬ onDv vs' (dsp + 1) u →
      onScc h vs u ∧ u ≠ ot.toNat ∧ ¬ onDv vs dsp u := fun u hsx hnd => by
    obtain ⟨j, hj, hjeq⟩ := hsx; rw [htc'] at hj
    by_cases hjt : j = h.tmp_cnt.toNat
    · subst j; rw [hscc_self] at hjeq
      exact absurd ⟨dsp, Nat.lt_succ_self dsp, hdv_self ▸ hjeq⟩ hnd
    · rw [hscc_ne_i hjt] at hjeq; have hj' := lt_of_lt_succ_ne hj hjt
      exact ⟨⟨j, hj', hjeq⟩, hjeq ▸ hscc_ne j hj', fun hdvu => by
        obtain ⟨i, hi, heq⟩ := hdvu
        exact hnd ⟨i, Nat.lt_succ_of_lt hi, by rw [hdv_ne_i (Nat.ne_of_lt hi)]; exact heq⟩⟩
  have hinv' : TarjanDfsInv F_cur ar h0 h' vs0 vs' root mroot (reached + 1) (dsp + 1) := {
      hdr_eq := heq', flags_eq := hd.flags_eq, wvec_eq := hd.wvec_eq, wstk_eq := hd.wstk_eq
      inc0 := hd.inc0, rsz_le := hd.rsz_le, reached_le := hreach_lt
      partial_repr := hd.partial_repr, units_ok := hd.units_ok
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq heq' hd.len_ok rfl List.length_set List.length_set
        List.length_set List.length_set (List.length_set.trans List.length_set) rfl rfl rfl rfl
      tmk_le := fun l hl => by
        by_cases hlo : l = ot.toNat; · subst hlo; rw [htmk_self, hr32]; exact Nat.le_refl _
        · rw [htmk_ne hlo]; exact Nat.le_trans (hd.tmk_le l hl) (Nat.le_succ reached)
      tmk_inj := fun a b ha hb hpos heq => by
        by_cases hao : a = ot.toNat <;> by_cases hbo : b = ot.toNat
        · exact hao.trans hbo.symm
        · subst hao; rw [htmk_self, hr32, htmk_ne hbo] at heq
          exact False.elim (Nat.not_lt_of_ge (hd.tmk_le b hb) (heq ▸ Nat.lt_succ_self reached))
        · subst hbo; rw [htmk_self, hr32, htmk_ne hao] at heq
          exact False.elim (Nat.not_lt_of_ge (hd.tmk_le a ha) (heq.symm ▸ Nat.lt_succ_self reached))
        · rw [htmk_ne hao] at hpos heq; rw [htmk_ne hbo] at heq; exact hd.tmk_inj a b ha hb hpos heq
      tmk_surj := fun t ht1 ht2 => by
        by_cases htr : t = reached + 1
        · subst htr; exact ⟨ot.toNat, hact_ot.1, by rw [htmk_self, hr32]⟩
        · obtain ⟨l, hl, hlt⟩ := hd.tmk_surj t ht1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ht2 htr))
          have hlo : l ≠ ot.toNat :=
            fun he => by rw [he, h0m] at hlt; exact Nat.not_lt_zero _ (hlt ▸ ht1)
          exact ⟨l, hl, by rw [htmk_ne hlo]; exact hlt⟩
      tmk_active := fun l hl hpos => by
        by_cases hlo : l = ot.toNat; · subst hlo; exact hact_ot
        · rw [htmk_ne hlo] at hpos; exact hd.tmk_active l hl hpos
      top_le := htc'.symm ▸ Nat.add_le_add_right hd.top_le 1
      scc_lt := fun i hi => by
        rw [htc'] at hi; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; rw [hscc_self]; exact hact_ot.1
        · rw [hscc_ne_i hit]; exact hd.scc_lt i (lt_of_lt_succ_ne hi hit)
      scc_tmk_ge := fun i hi => by
        rw [htc'] at hi; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; rw [hscc_self, htmk_self, hr32]
          exact ⟨hmroot_le.1, Nat.le_trans hmroot_le.2 (Nat.le_succ reached)⟩
        · have hi' := lt_of_lt_succ_ne hi hit
          rw [hscc_ne_i hit, htmk_ne (hscc_ne i hi')]; exact hd.scc_tmk_ge i hi'
      scc_tmk_mono := fun i j hij hj => by
        rw [htc'] at hj; have hi' := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)
        have hni := hscc_ne i hi'; by_cases hjt : j = h.tmp_cnt.toNat
        · subst j; rw [hscc_ne_i (Nat.ne_of_lt hi'), htmk_ne hni, hscc_self, htmk_self, hr32]
          exact Nat.lt_succ_of_le (hd.tmk_le _ (hd.scc_lt i hi'))
        · have hj' := lt_of_lt_succ_ne hj hjt
          rw [hscc_ne_i (Nat.ne_of_lt hi'), hscc_ne_i hjt, htmk_ne hni, htmk_ne (hscc_ne j hj')]
          exact hd.scc_tmk_mono i j hij hj'
      scc_iff_trc := fun l hl => by
        by_cases hlo : l = ot.toNat
        · subst hlo; refine ⟨fun _ => ?_, fun _ =>
            ⟨h.tmp_cnt.toNat, htc'.symm ▸ Nat.lt_succ_self _, by rw [hscc_self]⟩⟩
          rw [htmk_self, hr32, htrc_self]; exact ⟨Nat.succ_pos reached, bv32_ofNat_ne_sent hr_u32m1⟩
        · rw [hon_ne hlo, htmk_ne hlo, htrc_ne hlo]; exact hd.scc_iff_trc l hl
      trc_range := fun i hi => by
        rw [htc'] at hi; dsimp only; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; rw [hscc_self, htrc_self, htmk_self, hr32]
          exact ⟨Nat.le_trans hmroot_le.2 (Nat.le_succ reached), Nat.le_refl _⟩
        · have hi' := lt_of_lt_succ_ne hi hit; have hni := hscc_ne i hi'
          rw [hscc_ne_i hit, htrc_ne hni, htmk_ne hni]; exact hd.trc_range i hi'
      trc_witness := fun i hi => by
        rw [htc'] at hi; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; exact ⟨ot.toNat, hact_ot.1,
            ⟨h.tmp_cnt.toNat, htc'.symm ▸ Nat.lt_succ_self _, by rw [hscc_self]⟩,
            by rw [hscc_self, htmk_self, htrc_self], by rw [hscc_self]; exact BinReach.refl _⟩
        · have hi' := lt_of_lt_succ_ne hi hit; have hni := hscc_ne i hi'
          obtain ⟨_, hw_lt, ⟨j, hj, rfl⟩, htw, hbr⟩ := hd.trc_witness i hi'
          exact ⟨_, hw_lt,
            ⟨j, htc'.symm ▸ Nat.lt_succ_of_lt hj, by rw [hscc_ne_i (Nat.ne_of_lt hj)]⟩,
            by rw [hscc_ne_i hit, htmk_ne (hscc_ne j hj), htrc_ne hni]; exact htw,
            by rw [hscc_ne_i hit]; exact hbr⟩
      dsp_le := htc'.symm ▸ Nat.add_le_add_right hd.dsp_le 1
      dv_on_scc := fun i hi => by
        by_cases hid : i = dsp
        · subst i
          exact ⟨h.tmp_cnt.toNat, htc'.symm ▸ Nat.lt_succ_self _, by rw [hscc_self, hdv_self]⟩
        · obtain ⟨j, hj, hjeq⟩ := hd.dv_on_scc i (lt_of_lt_succ_ne hi hid)
          exact ⟨j, htc'.symm ▸ Nat.lt_succ_of_lt hj,
            by rw [hscc_ne_i (Nat.ne_of_lt hj), hdv_ne_i hid]; exact hjeq⟩
      dv_tmk_mono := fun i j hij hj => by
        have hi' := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj); have hni := hdv_ne i hi'
        by_cases hjd : j = dsp
        · subst j; rw [hdv_self, hdv_ne_i (Nat.ne_of_lt hi'), htmk_self, htmk_ne hni, hr32]
          exact Nat.lt_succ_of_le (hd.tmk_le _ (hd.dv_lt hi'))
        · have hj' := lt_of_lt_succ_ne hj hjd
          rw [hdv_ne_i (Nat.ne_of_lt hi'), hdv_ne_i hjd, htmk_ne hni, htmk_ne (hdv_ne j hj')]
          exact hd.dv_tmk_mono i j hij hj'
      dv0_root := fun _ => by
        rw [hdv_ne_i (Nat.ne_of_lt hdsp), hscc_ne_i (Nat.ne_of_lt htop_pos),
          htmk_ne (h0r.1 ▸ hdv_ne 0 hdsp)]; exact h0r
      dv_edges := fun i hi => by
        by_cases hid : i + 1 = dsp
        · rw [show i = dsp - 1 by rw [← hid, Nat.add_sub_cancel], hdm1_add,
            hdv_ne_i (Nat.ne_of_lt hdm1_lt), hdv_self]; exact hedge
        · have hi1_lt := lt_of_lt_succ_ne hi hid
          rw [hdv_ne_i (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self i) hi1_lt)), hdv_ne_i hid]
          exact hd.dv_edges i hi1_lt
      dpos_slice := fun i hi => by
        by_cases hid : i = dsp
        · subst i; dsimp only
          rw [hdv_self, hws_dsp, show (0#32 : BitVec 32).toNat = 0 from rfl,
            Nat.add_zero, Nat.sub_zero]
          exact ⟨Nat.zero_le _, hwat.slices _ (litNeg_lt_two_mul hact_ot.1), [], rfl,
            fun _ hm => False.elim (List.not_mem_nil hm)⟩
        · have hi_lt := lt_of_lt_succ_ne hi hid; rw [hdv_ne_i hid]
          by_cases hip : i = dsp - 1
          · subst i; rw [hdp1]; obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hslice1
            refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
            by_cases hxo : x = ot.toNat
            · subst hxo
              have hot_dv : ot.toNat = (vs'.work_stk2[dsp - 1 + 1]?.getD 0#32).toNat := by
                rw [hdm1_add, hdv_self]
              exact ⟨by rw [htmk_self, hr32]; exact Nat.succ_pos reached,
                fun _ hne => absurd hot_dv (hne (hdm1_add.symm ▸ Nat.lt_succ_self dsp)),
                fun _ => Or.inl hot_dv⟩
            · obtain ⟨hx_vis, hx_trc⟩ := (hsok x hx hax).elim (fun he => absurd he hxo) id
              exact ⟨by rw [htmk_ne hxo]; exact hx_vis,
                fun hsx _ => by
                  rw [htrc_ne (hdv_ne (dsp - 1) hdm1_lt), htrc_ne hxo]
                  exact hx_trc ((hon_ne hxo).mp hsx),
                fun _ => Or.inr (by
                  rw [hdm1_add, hdv_self, htmk_ne hxo, htmk_self, hr32]
                  exact Nat.lt_succ_of_le (hd.tmk_le x hax.1))⟩
          · have hi1_lt := add1_lt_of_lt_sub1 hdsp (lt_of_lt_succ_ne (hdm1_add ▸ hi_lt) hip)
            have hdp_i : vs'.wsort[i]? = vs.wsort[i]? := by
              dsimp only [vs']
              rw [List.getElem?_set_ne (Ne.symm hid), List.getElem?_set_ne (Ne.symm hip)]
            rw [hdp_i]; obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i hi_lt
            refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
            obtain ⟨hx_vis, hx_trc, hx_ord⟩ := hsok x hx hax
            have hxo : x ≠ ot.toNat :=
              fun he => by rw [he, h0m] at hx_vis; exact Nat.not_lt_zero _ hx_vis
            exact ⟨by rw [htmk_ne hxo]; exact hx_vis,
              fun hsx hne => by
                rw [htrc_ne (hdv_ne i hi_lt), htrc_ne hxo]
                exact hx_trc ((hon_ne hxo).mp hsx) fun _ hbad =>
                  hne (Nat.lt_succ_of_lt hi1_lt)
                    (by rw [hdv_ne_i (Nat.ne_of_lt hi1_lt)]; exact hbad),
              fun _ => by
                rw [hdv_ne_i (Nat.ne_of_lt hi1_lt), htmk_ne (hdv_ne (i + 1) hi1_lt), htmk_ne hxo]
                exact hx_ord hi1_lt⟩
      pop_trc_lt := fun u hu hnd => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        rw [htrc_ne hneu, htmk_ne hneu]; exact hd.pop_trc_lt u hu0 hnd0
      pop_edges_vis := fun u v hu hnd huv => by
        obtain ⟨hu0, _, hnd0⟩ := hpop_old u hu hnd
        by_cases hvo : v = ot.toNat; · subst hvo; rw [htmk_self, hr32]; exact Nat.succ_pos reached
        · rw [htmk_ne hvo]; exact hd.pop_edges_vis u v hu0 hnd0 huv
      pop_trc_fwd := fun u v hu hnd huv hvs htlt => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        have hv_vis := hd.pop_edges_vis u v hu0 hnd0 huv
        have hnev : v ≠ ot.toNat :=
          fun he => by rw [he, h0m] at hv_vis; exact Nat.not_lt_zero _ hv_vis
        rw [htmk_ne hneu, htmk_ne hnev] at htlt; rw [htrc_ne hneu, htrc_ne hnev]
        exact hd.pop_trc_fwd u v hu0 hnd0 huv ((hon_ne hnev).mp hvs) htlt
      pop_dv_order := fun u i hu hnd hi huv => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        by_cases hid : i = dsp
        · subst i; rw [hdv_self] at huv
          have hv := hd.pop_edges_vis u ot.toNat hu0 hnd0 huv; rw [h0m] at hv
          exact False.elim (Nat.not_lt_zero _ hv)
        · have hi' := lt_of_lt_succ_ne hi hid; rw [hdv_ne_i hid] at huv ⊢
          rw [htmk_ne (hdv_ne i hi'), htmk_ne hneu]; exact hd.pop_dv_order u i hu0 hnd0 hi' huv
      scc_parent_ge := fun j hj d hdt hlt => by
        rw [htc'] at hj; by_cases hdd : d = dsp
        · subst d; rw [hdv_self, htmk_self, hr32] at hlt
          by_cases hjt : j = h.tmp_cnt.toNat
          · subst j; rw [hscc_self, htmk_self, hr32] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
          · have hj' := lt_of_lt_succ_ne hj hjt
            rw [hscc_ne_i hjt, htmk_ne (hscc_ne j hj')] at hlt
            exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (hd.tmk_le _ (hd.scc_lt j hj'))
              (Nat.le_succ reached)) hlt)
        · have hd' := lt_of_lt_succ_ne hdt hdd; have hnd := hdv_ne d hd'
          by_cases hjt : j = h.tmp_cnt.toNat
          · subst j; obtain ⟨i, hi_lt, hi_eq⟩ := hd.dv_on_scc (dsp - 1) hdm1_lt
            have hle : (vs.tarjan_mark[(vs.work_stk2[d]?.getD 0#32).toNat]?.getD 0#32).toNat ≤
                (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat := by
              rw [hi_eq]; by_cases hd1 : d = dsp - 1; · subst d; exact Nat.le_refl _
              · exact Nat.le_of_lt (hd.dv_tmk_mono d (dsp - 1)
                  (lt_of_lt_succ_ne (hdm1_add ▸ hd') hd1) hdm1_lt)
            exact ⟨i, hi_lt, by
              rw [hdv_ne_i hdd, hscc_ne_i (Nat.ne_of_lt hi_lt), htmk_ne hnd,
                htmk_ne (hscc_ne i hi_lt)]; exact hle,
              by rw [hscc_ne_i (Nat.ne_of_lt hi_lt), hscc_self, hi_eq]; exact hedge⟩
          · have hj' := lt_of_lt_succ_ne hj hjt
            rw [hdv_ne_i hdd, hscc_ne_i hjt, htmk_ne hnd, htmk_ne (hscc_ne j hj')] at hlt
            obtain ⟨i, hij, hge, he⟩ := hd.scc_parent_ge j hj' d hd' hlt
            have hi' := Nat.lt_trans hij hj'
            exact ⟨i, hij, by
              rw [hdv_ne_i hdd, hscc_ne_i (Nat.ne_of_lt hi'), htmk_ne hnd,
                htmk_ne (hscc_ne i hi')]; exact hge,
              by rw [hscc_ne_i (Nat.ne_of_lt hi'), hscc_ne_i hjt]; exact he⟩
      mroot_reach := fun _ l hl hge => by
        by_cases hlo : l = ot.toNat
        · subst hlo; obtain ⟨j, hj, hjeq⟩ := hd.dv_on_scc (dsp - 1) hdm1_lt
          have hlit_ge := (hd.scc_tmk_ge j hj).2; rw [hjeq] at hlit_ge
          exact binReach_trans (hd.mroot_reach hdsp _ (hd.dv_lt hdm1_lt) hlit_ge)
            (BinReach.step (activeEdge_binEdge hwat hedge) (BinReach.refl _))
        · rw [htmk_ne hlo] at hge; exact hd.mroot_reach hdsp l hl hge }
  refine ⟨hreach_lt, hinv', ?_⟩; unfold TarjanDfsInv.measure
  have hsum1 : dvWorkSum vs0 vs' (dsp + 1) =
      dvWorkSum vs0 vs' dsp + (watchSize vs0.watch_vec (ot.toNat ^^^ 1) + 1) := by
    rw [dvWorkSum_split (vs0 := vs0) (vs := vs') (Nat.succ_pos dsp), Nat.succ_sub_one, hdv_self,
      hws_dsp, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero]
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun i hi => by
      have hi_lt := Nat.lt_trans hi hdm1_lt
      exact ⟨hdv_ne_i (Nat.ne_of_lt hi_lt), by
        dsimp only [vs']
        rw [List.getElem?_set_ne (Nat.ne_of_gt hi_lt), List.getElem?_set_ne (Nat.ne_of_gt hi)]⟩
  have hsum2 : dvWorkSum vs0 vs' dsp ≤ dvWorkSum vs0 vs dsp := by
    rw [dvWorkSum_split (vs := vs') hdsp, dvWorkSum_split (vs := vs) hdsp, hcongr,
      hdv_ne_i (Nat.ne_of_lt hdm1_lt), hdp1, hpos1]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.le_succ _) _) 1) _
  have hsz_le : watchSize vs0.watch_vec (ot.toNat ^^^ 1) ≤ h0.wcap.toNat :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
      (hwat.layout.bounds (ot.toNat ^^^ 1) (litNeg_lt_two_mul hact_ot.1))) hb0.wlen_le
  have hmul : (2 * h0.cur_vars.toNat - reached) * (h0.wcap.toNat + 2) =
      (2 * h0.cur_vars.toNat - (reached + 1)) * (h0.wcap.toNat + 2) + (h0.wcap.toNat + 2) := by
    have hsub : 2 * h0.cur_vars.toNat - reached = (2 * h0.cur_vars.toNat - (reached + 1)) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hreach_lt)]
    rw [hsub, Nat.add_mul, Nat.one_mul]
  dsimp only [reached']
  rw [hsum1, hmul, Nat.add_assoc _ (h0.wcap.toNat + 2), Nat.add_comm (h0.wcap.toNat + 2)]
  exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsum2 _)
    (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsz_le 1)
      (Nat.lt_succ_self _)) _)) _

public theorem tarjan_pop_nonroot {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat}
    (hb0 : DenseHdrBounds h0)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) {rlit : BitVec 32}
    (hr_eq : rlit = vs.tarjan_reach[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32)
    (hpos_ge : watchSize vs0.watch_vec ((vs.work_stk2[dsp - 1]?.getD 0#32).toNat ^^^ 1) ≤
      (vs.wsort[dsp - 1]?.getD 0#32).toNat)
    (hne_tmk : rlit.toNat ≠
      (vs.tarjan_mark[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32).toNat) :
    1 < dsp ∧
    ∀ (upd_par : Bool),
      let par := (vs.work_stk2[dsp - 2]?.getD 0#32).toNat
      (upd_par = true → rlit.toNat < (vs.tarjan_reach[par]?.getD 0#32).toNat) →
      (upd_par = false → (vs.tarjan_reach[par]?.getD 0#32).toNat ≤ rlit.toNat) →
      let vs' : ArrVals :=
        if upd_par then { vs with tarjan_reach := vs.tarjan_reach.set par rlit } else vs
      TarjanDfsInv F_cur ar h0 h vs0 vs' root mroot reached (dsp - 1) ∧
      TarjanDfsInv.measure h0 vs0 vs' reached (dsp - 1) <
        TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat
  have h2mv_m1 := two_mul_lt_u32_m1 hb0.max_vars_lt
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hd.len_ok .tarjan_reach (d_true rfl)
  have hdm1_lt := sub1_lt hdsp; have hlit_lt := hd.dv_lt hdm1_lt
  obtain ⟨jlit, hjlit, hjliteq⟩ := hd.dv_on_scc (dsp - 1) hdm1_lt
  have hlit_rng := hd.trc_range jlit hjlit
  dsimp only at hlit_rng; rw [hjliteq, ← hr_eq] at hlit_rng
  have hr_ge : mroot ≤ rlit.toNat := hlit_rng.1
  have hr_lt : rlit.toNat < (vs.tarjan_mark[lit]?.getD 0#32).toNat :=
    Nat.lt_of_le_of_ne hlit_rng.2 hne_tmk
  have hdsp_gt1 : 1 < dsp := Nat.lt_of_not_ge fun hle => by
    have h1 : dsp = 1 := Nat.le_antisymm hle hdsp
    have h0r := hd.dv0_root hdsp; have hl : lit = root := by dsimp only [lit]; rw [h1]; exact h0r.1
    rw [hl, h0r.2.2.1] at hr_lt; exact Nat.not_lt_of_ge hr_ge hr_lt
  refine ⟨hdsp_gt1, fun upd_par => ?_⟩
  intro par hupT hupF vs'
  have hdm2_lt1 := sub2_lt_sub1 hdsp_gt1; have hdm2_lt := Nat.lt_trans hdm2_lt1 hdm1_lt
  have hdm2_add := sub2_add1 hdsp_gt1; have hpar_lt := hd.dv_lt hdm2_lt
  have hpar_trc : par < vs.tarjan_reach.length :=
    htrc_l.symm ▸ lit_lt_two_mv hb0.cur_vars_le hpar_lt
  obtain ⟨jpar, hjpar, hjpareq⟩ := hd.dv_on_scc (dsp - 2) hdm2_lt
  have hpar_rng := hd.trc_range jpar hjpar; rw [hjpareq] at hpar_rng
  have hedge_pl : activeEdge h0 vs0 par lit := by
    have he := hd.dv_edges (dsp - 2) (hdm2_add.symm ▸ hdm1_lt); rwa [hdm2_add] at he
  obtain ⟨w_lit, hw_lt, hw_scc, hw_tmk, hw_br⟩ := hd.trc_witness jlit hjlit
  rw [hjliteq] at hw_tmk hw_br; rw [← hr_eq] at hw_tmk
  have hw_br_par :=
    binReach_trans (BinReach.step (activeEdge_binEdge hwat hedge_pl) (.refl _)) hw_br
  have htrc_le_old : ∀ x, (vs'.tarjan_reach[x]?.getD 0#32).toNat ≤
      (vs.tarjan_reach[x]?.getD 0#32).toNat := fun x => by
    dsimp only [vs']; cases upd_par; · exact Nat.le_refl _
    · by_cases hxp : x = par
      · subst hxp; simp only [↓reduceIte]
        rw [List.getElem?_set_self hpar_trc, Option.getD_some]; exact Nat.le_of_lt (hupT rfl)
      · simp only [↓reduceIte]; rw [List.getElem?_set_ne (Ne.symm hxp)]; exact Nat.le_refl _
  have htrc_par_le_r : (vs'.tarjan_reach[par]?.getD 0#32).toNat ≤ rlit.toNat := by
    dsimp only [vs']; cases upd_par; · exact hupF rfl
    · simp only [↓reduceIte]; rw [List.getElem?_set_self hpar_trc, Option.getD_some]
      exact Nat.le_refl _
  have htrc_eq_of_ne_par : ∀ x, x ≠ par → vs'.tarjan_reach[x]? = vs.tarjan_reach[x]? :=
    fun x hne => by
      dsimp only [vs']; cases upd_par
      · rfl
      · exact List.getElem?_set_ne (Ne.symm hne)
  obtain ⟨_, _, sc_lit, hseq_lit, hsok_lit⟩ := hd.dpos_slice (dsp - 1) hdm1_lt
  rw [Nat.sub_eq_zero_of_le hpos_ge, show sliceBinsFrom vs0.watch_stk _ 0 = [] from rfl,
    List.append_nil] at hseq_lit
  have hlit_vis : ∀ v, activeEdge h0 vs0 lit v → 1 ≤ (vs.tarjan_mark[v]?.getD 0#32).toNat :=
    fun v hv => (hsok_lit v (hseq_lit ▸ hv.2.2) hv.2.1).1
  have hlit_fwd : ∀ v, activeEdge h0 vs0 lit v → onScc h vs v →
      rlit.toNat ≤ (vs.tarjan_reach[v]?.getD 0#32).toNat := fun v hv hvo =>
    hr_eq.symm ▸ (hsok_lit v (hseq_lit ▸ hv.2.2) hv.2.1).2.1 hvo
      (fun h => absurd h (not_add1_lt_self_sub1 hdsp))
  have hr_ne_ff : rlit ≠ 0xFFFFFFFF#32 :=
    bv32_ne_sent_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hr_lt
      (Nat.le_trans (hd.tmk_le lit hlit_lt) (Nat.le_trans hd.reached_le
        (Nat.mul_le_mul_left 2 hb0.cur_vars_le)))) h2mv_m1)
  have hbase_same : vs'.tarjan_mark = vs.tarjan_mark ∧ vs'.work_stk1 = vs.work_stk1 ∧
      vs'.work_stk2 = vs.work_stk2 ∧ vs'.wsort = vs.wsort ∧ vs'.repr = vs.repr ∧
      vs'.shrink_stk = vs.shrink_stk ∧ vs'.flags = vs.flags ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk := by
    dsimp only [vs']; cases upd_par <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hndv_old : ∀ u, u ≠ lit → ¬ onDv vs' (dsp - 1) u → ¬ onDv vs dsp u :=
    fun u hne hnd hdvu => by
      obtain ⟨i, hi, heq⟩ := hdvu; by_cases hid : i = dsp - 1; · subst i; exact hne heq.symm
      · exact hnd ⟨i, lt_of_lt_succ_ne (Nat.sub_add_cancel hdsp ▸ hi) hid,
          by rw [hbase_same.2.2.1]; exact heq⟩
  have htrc_len' : vs'.tarjan_reach.length = vs.tarjan_reach.length := by
    dsimp only [vs']; cases upd_par <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_set]
  have hon_eq : ∀ u, onScc h vs' u ↔ onScc h vs u := fun u => by simp only [onScc, hbase_same.2.1]
  refine ⟨{ hd with
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq hd.hdr_eq hd.len_ok (by rw [hbase_same.2.2.2.2.1])
        (by rw [hbase_same.1]) htrc_len' (by rw [hbase_same.2.1]) (by rw [hbase_same.2.2.1])
        (by rw [hbase_same.2.2.2.1]) (by rw [hbase_same.2.2.2.2.2.1])
        hbase_same.2.2.2.2.2.2.1 hbase_same.2.2.2.2.2.2.2.1 hbase_same.2.2.2.2.2.2.2.2
      flags_eq := hbase_same.2.2.2.2.2.2.1.trans hd.flags_eq
      wvec_eq := hbase_same.2.2.2.2.2.2.2.1.trans hd.wvec_eq
      wstk_eq := hbase_same.2.2.2.2.2.2.2.2.trans hd.wstk_eq
      partial_repr := hbase_same.2.2.2.2.1.symm ▸ hd.partial_repr
      units_ok := hbase_same.2.2.2.2.2.1.symm ▸ hd.units_ok
      tmk_le := hbase_same.1.symm ▸ hd.tmk_le, tmk_inj := hbase_same.1.symm ▸ hd.tmk_inj
      tmk_surj := hbase_same.1.symm ▸ hd.tmk_surj, tmk_active := hbase_same.1.symm ▸ hd.tmk_active
      scc_lt := hbase_same.2.1.symm ▸ hd.scc_lt
      scc_tmk_ge := by simp only [hbase_same.1, hbase_same.2.1]; exact hd.scc_tmk_ge
      scc_tmk_mono := by simp only [hbase_same.1, hbase_same.2.1]; exact hd.scc_tmk_mono
      scc_iff_trc := fun l hl => by
        rw [hon_eq, hbase_same.1]; by_cases hlp : l = par
        · subst hlp; have honp : onScc h vs par := ⟨jpar, hjpar, hjpareq⟩
          refine ⟨fun _ => ⟨((hd.scc_iff_trc par hl).mp honp).1, fun heq => ?_⟩, fun _ => honp⟩
          dsimp only [vs'] at heq; cases upd_par; · exact ((hd.scc_iff_trc par hl).mp honp).2 heq
          · simp only [↓reduceIte] at heq
            rw [List.getElem?_set_self hpar_trc, Option.getD_some] at heq; exact hr_ne_ff heq
        · rw [htrc_eq_of_ne_par l hlp]; exact hd.scc_iff_trc l hl
      trc_range := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.1]
        by_cases hxp : (vs.work_stk1[i]?.getD 0#32).toNat = par
        · rw [hxp]; dsimp only [vs']; cases upd_par; · rw [← hxp]; exact hd.trc_range i hi
          · simp only [↓reduceIte]; rw [List.getElem?_set_self hpar_trc, Option.getD_some]
            exact ⟨hr_ge, Nat.le_trans (Nat.le_of_lt (hupT rfl)) hpar_rng.2⟩
        · rw [htrc_eq_of_ne_par _ hxp]; exact hd.trc_range i hi
      trc_witness := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.1]
        by_cases hxp : (vs.work_stk1[i]?.getD 0#32).toNat = par
        · rw [hxp]; dsimp only [vs']; cases upd_par
          · rw [← hxp]; obtain ⟨w, h1, h2, h3, h4⟩ := hd.trc_witness i hi
            exact ⟨w, h1, (hon_eq w).mpr h2, h3, h4⟩
          · simp only [↓reduceIte]; rw [List.getElem?_set_self hpar_trc, Option.getD_some]
            exact ⟨w_lit, hw_lt, (hon_eq w_lit).mpr hw_scc, hw_tmk, hw_br_par⟩
        · rw [htrc_eq_of_ne_par _ hxp]; obtain ⟨w, h1, h2, h3, h4⟩ := hd.trc_witness i hi
          exact ⟨w, h1, (hon_eq w).mpr h2, h3, h4⟩
      dsp_le := Nat.le_trans (Nat.sub_le dsp 1) hd.dsp_le
      dv_on_scc := fun i hi => by
        rw [hon_eq, hbase_same.2.2.1]; exact hd.dv_on_scc i (Nat.lt_trans hi hdm1_lt)
      dv_tmk_mono := fun i j hij hj => by
        simp only [hbase_same.1, hbase_same.2.2.1]
        exact hd.dv_tmk_mono i j hij (Nat.lt_trans hj hdm1_lt)
      dv0_root := fun _ => by
        simp only [hbase_same.1, hbase_same.2.1, hbase_same.2.2.1]; exact hd.dv0_root hdsp
      dv_edges := fun i hi => by
        simp only [hbase_same.2.2.1]; exact hd.dv_edges i (Nat.lt_trans hi hdm1_lt)
      dpos_slice := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.2.1, hbase_same.2.2.2.1, hon_eq]
        obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i (Nat.lt_trans hi hdm1_lt)
        refine ⟨hle, hslc, sc, hseq, fun ot hot haot => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hsok ot hot haot
        refine ⟨h1, fun hsot hne => ?_, fun hi' => h3 (Nat.lt_trans hi' hdm1_lt)⟩
        by_cases hid2 : i = dsp - 2
        · subst hid2; change (vs'.tarjan_reach[par]?.getD 0#32).toNat ≤ _
          by_cases hotp : ot = par; · subst hotp; exact Nat.le_refl _
          · rw [htrc_eq_of_ne_par ot hotp]; by_cases hotl : ot = lit
            · subst hotl; rw [← hr_eq]; exact htrc_par_le_r
            · exact Nat.le_trans (htrc_le_old par)
                (h2 hsot fun _ he => hotl (by rw [hdm2_add] at he; exact he))
        · have hi_lt2 := lt_sub2_of_lt_sub1_ne hdsp_gt1 hi hid2
          have hdv_ne_p : (vs.work_stk2[i]?.getD 0#32).toNat ≠ par := fun he =>
            Nat.lt_irrefl _ (he ▸ hd.dv_tmk_mono i (dsp - 2) hi_lt2 hdm2_lt)
          have hot_ne_p : ot ≠ par := by
            by_cases hid3 : i + 1 = dsp - 2
            · exact fun he => hne (hid3.symm ▸ hdm2_lt1) (he.trans (by rw [hid3]))
            · have hi1_lt2 :=
                lt_of_lt_succ_ne (hdm2_add ▸ add1_lt_sub1_of_lt_sub2 hdsp_gt1 hi_lt2) hid3
              have hlt := hd.dv_tmk_mono (i + 1) (dsp - 2) hi1_lt2 hdm2_lt
              rcases h3 (Nat.lt_trans (Nat.lt_trans hi1_lt2 hdm2_lt1) hdm1_lt) with rfl | hlt_ot
              · exact fun he => Nat.lt_irrefl _ (he ▸ hlt)
              · exact fun he => by
                  dsimp only [par] at he; rw [he] at hlt_ot
                  exact Nat.lt_irrefl _ (Nat.lt_trans hlt hlt_ot)
          rw [htrc_eq_of_ne_par _ hdv_ne_p, htrc_eq_of_ne_par _ hot_ne_p]
          exact h2 hsot (fun _ => hne (add1_lt_sub1_of_lt_sub2 hdsp_gt1 hi_lt2))
      pop_trc_lt := fun u hu hnd => by
        rw [hon_eq] at hu; rw [hbase_same.1]
        have hu_ne_par : u ≠ par := fun he =>
          hnd ⟨dsp - 2, hdm2_lt1, by rw [hbase_same.2.2.1]; exact he.symm⟩
        rw [htrc_eq_of_ne_par u hu_ne_par]; by_cases hul : u = lit
        · subst hul; rwa [← hr_eq]
        · exact hd.pop_trc_lt u hu (hndv_old u hul hnd)
      pop_edges_vis := fun u v hu hnd huv => by
        rw [hon_eq] at hu; rw [hbase_same.1]; by_cases hul : u = lit
        · subst hul; exact hlit_vis v huv
        · exact hd.pop_edges_vis u v hu (hndv_old u hul hnd) huv
      pop_trc_fwd := fun u v hu hnd huv hv htlt => by
        rw [hon_eq] at hu hv; rw [hbase_same.1] at htlt
        have hu_ne_par : u ≠ par := fun he =>
          hnd ⟨dsp - 2, hdm2_lt1, by rw [hbase_same.2.2.1]; exact he.symm⟩
        rw [htrc_eq_of_ne_par u hu_ne_par]; by_cases hul : u = lit
        · subst hul
          have hnvp : v ≠ par := fun he => by
            dsimp only [par] at he; rw [he] at htlt
            exact Nat.lt_irrefl _
              (Nat.lt_trans (hd.dv_tmk_mono (dsp - 2) (dsp - 1) hdm2_lt1 hdm1_lt) htlt)
          rw [htrc_eq_of_ne_par v hnvp, ← hr_eq]; exact hlit_fwd v huv hv
        · have hnd0 := hndv_old u hul hnd
          have hnvp : v ≠ par := fun he => by
            dsimp only [par] at he; rw [he] at huv htlt
            exact Nat.lt_irrefl _
              (Nat.lt_trans (hd.pop_dv_order u (dsp - 2) hu hnd0 hdm2_lt huv) htlt)
          rw [htrc_eq_of_ne_par v hnvp]; exact hd.pop_trc_fwd u v hu hnd0 huv hv htlt
      pop_dv_order := fun u i hu hnd hi huv => by
        rw [hon_eq] at hu; simp only [hbase_same.1, hbase_same.2.2.1] at huv ⊢
        by_cases hul : u = lit
        · subst hul; exact hd.dv_tmk_mono i (dsp - 1) hi hdm1_lt
        · exact hd.pop_dv_order u i hu (hndv_old u hul hnd) (Nat.lt_trans hi hdm1_lt) huv
      scc_parent_ge := fun j hj d hdt hlt => by
        simp only [hbase_same.1, hbase_same.2.1, hbase_same.2.2.1] at hlt ⊢
        exact hd.scc_parent_ge j hj d (Nat.lt_trans hdt hdm1_lt) hlt
      mroot_reach := fun _ => by simp only [hbase_same.1]; exact hd.mroot_reach hdsp }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun _ _ => ⟨by rw [hbase_same.2.2.1], by rw [hbase_same.2.2.2.1]⟩
  unfold TarjanDfsInv.measure; rw [dvWorkSum_split (vs := vs) hdsp, hcongr, ← Nat.add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

public theorem tarjan_pop_root_after {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals} {root mroot reached dsp k0 : Nat}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hk0_lt : k0 < h.tmp_cnt.toNat)
    (hk0_eq : (vs.work_stk1[k0]?.getD 0#32).toNat = (vs.work_stk2[dsp - 1]?.getD 0#32).toNat)
    (heq' : TarjanHdrEq h0 h') (htop' : h'.tmp_cnt.toNat = k0)
    (hlen' : ArrLensOk h' tarjanSccArrs vs') (hinc0' : h'.inconsistent = 0#64)
    (hrsz' : h'.res_sz.toNat ≤ h0.max_vars.toNat)
    (hpr' : PartialReprInv F_cur h0.cur_vars.toNat vs'.repr)
    (hus' : UnitsSoundInv F_cur h0.cur_vars.toNat vs'.shrink_stk h'.res_sz.toNat)
    (htmk_eq : vs'.tarjan_mark = vs.tarjan_mark) (hscc_eq : vs'.work_stk1 = vs.work_stk1)
    (hdv_eq : vs'.work_stk2 = vs.work_stk2) (hdp_eq : vs'.wsort = vs.wsort)
    (hfl_eq : vs'.flags = vs.flags) (hwv_eq : vs'.watch_vec = vs.watch_vec)
    (hws_eq : vs'.watch_stk = vs.watch_stk)
    (hpop_set : ∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
      vs'.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]?.getD 0#32 = 0xFFFFFFFF#32)
    (hpop_keep : ∀ l < 2 * h0.cur_vars.toNat,
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → (vs.work_stk1[j]?.getD 0#32).toNat ≠ l) →
      vs'.tarjan_reach[l]? = vs.tarjan_reach[l]?) :
    TarjanDfsInv F_cur ar h0 h' vs0 vs' root mroot reached (dsp - 1) ∧
    TarjanDfsInv.measure h0 vs0 vs' reached (dsp - 1) <
      TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  have hdm1_lt : dsp - 1 < dsp := sub1_lt hdsp
  have hkeep : ∀ j < k0, vs'.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]? =
      vs.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]? := fun j hj =>
    hpop_keep _ (hd.scc_lt j (Nat.lt_trans hj hk0_lt)) fun j2 h1 h2 heq =>
      Nat.lt_irrefl _ (heq ▸ hd.scc_tmk_mono j j2 (Nat.lt_of_lt_of_le hj h1) h2)
  have hdv_k0 : ∀ i < dsp - 1, ∃ j < k0, (vs.work_stk1[j]?.getD 0#32).toNat =
      (vs.work_stk2[i]?.getD 0#32).toNat := fun i hi => by
    obtain ⟨j, hj, hje⟩ := hd.dv_on_scc i (Nat.lt_trans hi hdm1_lt)
    have hlt := hd.dv_tmk_mono i (dsp - 1) hi hdm1_lt; rw [← hje, ← hk0_eq] at hlt
    exact ⟨j, Nat.lt_of_not_ge fun hge => by
      rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · exact Nat.lt_irrefl _ hlt
      · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hd.scc_tmk_mono k0 j hgt hj)), hje⟩
  have hdsp_le' : dsp - 1 ≤ k0 := Nat.le_of_not_lt fun hgt => by
    let idx : Nat → Nat := fun i => if hi : i < dsp - 1 then (hdv_k0 i hi).choose else 0
    have hinj : ∀ a b, a < dsp - 1 → b < dsp - 1 → idx a = idx b → a = b := fun a b ha hb heq => by
      have ha_s := (hdv_k0 a ha).choose_spec.2; have hb_s := (hdv_k0 b hb).choose_spec.2
      simp only [idx, ha, hb, ↓reduceDIte] at heq; rw [heq] at ha_s
      have hdv_ab : (vs.work_stk2[a]?.getD 0#32).toNat = (vs.work_stk2[b]?.getD 0#32).toNat :=
        ha_s.symm.trans hb_s
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
        · exact Nat.lt_irrefl _ (hdv_ab ▸ hd.dv_tmk_mono a b hlt (Nat.lt_trans hb hdm1_lt))
        · exact Nat.lt_irrefl _ (hdv_ab ▸ hd.dv_tmk_mono b a hgt' (Nat.lt_trans ha hdm1_lt))
    have hlt_k0 := tarjan_inj_lt_of_missing (k := dsp - 1) (n := k0 + 1) (v := k0) idx hinj
      (fun i hi => by
        simp only [idx, hi, ↓reduceDIte]; exact Nat.lt_succ_of_lt (hdv_k0 i hi).choose_spec.1)
      (Nat.lt_succ_self k0) (fun i hi heq => by
        simp only [idx, hi, ↓reduceDIte] at heq
        exact Nat.ne_of_lt (hdv_k0 i hi).choose_spec.1 heq)
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hlt_k0) hgt
  have hon_sub : ∀ u, onScc h' vs' u → onScc h vs u := fun _ hs => by
    obtain ⟨j, hj, hje⟩ := hs
    exact ⟨j, Nat.lt_trans (htop' ▸ hj) hk0_lt, hscc_eq ▸ hje⟩
  have hndv_sub : ∀ u, onScc h' vs' u → ¬ onDv vs' (dsp - 1) u → ¬ onDv vs dsp u :=
    fun u hs hnd hdvu => by
      obtain ⟨j, hj, hje⟩ := hs; obtain ⟨i, hi, hie⟩ := hdvu
      rw [htop'] at hj; rw [hscc_eq] at hje
      by_cases hid : i = dsp - 1
      · subst i; have hlt := hd.scc_tmk_mono j k0 hj hk0_lt
        rw [hje, hk0_eq, ← hie] at hlt; exact Nat.lt_irrefl _ hlt
      · exact hnd ⟨i, lt_of_lt_succ_ne (Nat.sub_add_cancel hdsp ▸ hi) hid,
          by rw [hdv_eq]; exact hie⟩
  refine ⟨{
      hdr_eq := heq', len_ok := hlen'
      flags_eq := hfl_eq.trans hd.flags_eq, wvec_eq := hwv_eq.trans hd.wvec_eq
      wstk_eq := hws_eq.trans hd.wstk_eq, inc0 := hinc0', rsz_le := hrsz'
      partial_repr := hpr', units_ok := hus', reached_le := hd.reached_le
      tmk_le := htmk_eq.symm ▸ hd.tmk_le, tmk_inj := htmk_eq.symm ▸ hd.tmk_inj
      tmk_surj := htmk_eq.symm ▸ hd.tmk_surj, tmk_active := htmk_eq.symm ▸ hd.tmk_active
      top_le := htop'.symm ▸ Nat.le_trans (Nat.le_of_lt hk0_lt) hd.top_le
      scc_lt := fun i hi => by
        rw [htop'] at hi; rw [hscc_eq]; exact hd.scc_lt i (Nat.lt_trans hi hk0_lt)
      scc_tmk_ge := fun i hi => by
        rw [htop'] at hi; rw [htmk_eq, hscc_eq]; exact hd.scc_tmk_ge i (Nat.lt_trans hi hk0_lt)
      scc_tmk_mono := fun i j hij hj => by
        rw [htop'] at hj; rw [htmk_eq, hscc_eq]
        exact hd.scc_tmk_mono i j hij (Nat.lt_trans hj hk0_lt)
      scc_iff_trc := fun l hl => by
        simp only [htmk_eq]; constructor
        · intro hs; obtain ⟨j, hj, hje⟩ := hs; rw [htop'] at hj; simp only [hscc_eq] at hje
          rw [← hje, hkeep j hj, hje]
          exact (hd.scc_iff_trc l hl).mp ⟨j, Nat.lt_trans hj hk0_lt, hje⟩
        · intro htr; obtain ⟨hpos, hne⟩ := htr
          by_cases hin : ∃ j, k0 ≤ j ∧ j < h.tmp_cnt.toNat ∧
              (vs.work_stk1[j]?.getD 0#32).toNat = l
          · obtain ⟨j, h1, h2, hje⟩ := hin; exact absurd (hje ▸ hpop_set j h1 h2) hne
          · rw [hpop_keep l hl fun j h1 h2 heq => hin ⟨j, h1, h2, heq⟩] at hne
            obtain ⟨j, hj, hje⟩ := (hd.scc_iff_trc l hl).mpr ⟨hpos, hne⟩
            have hjlt : j < k0 := Nat.lt_of_not_ge fun hge => hin ⟨j, hge, hj, hje⟩
            exact ⟨j, htop'.symm ▸ hjlt, by simp only [hscc_eq]; exact hje⟩
      trc_range := fun i hi => by
        rw [htop'] at hi; simp only [htmk_eq, hscc_eq]; rw [hkeep i hi]
        exact hd.trc_range i (Nat.lt_trans hi hk0_lt)
      trc_witness := fun i hi => by
        rw [htop'] at hi; simp only [hscc_eq]; rw [hkeep i hi]
        obtain ⟨_, hw_lt, ⟨jw, hjw, rfl⟩, htw, hbr⟩ := hd.trc_witness i (Nat.lt_trans hi hk0_lt)
        have hjw_lt : jw < k0 := Nat.lt_of_not_ge fun hge => by
          have h1 := (hd.trc_range i (Nat.lt_trans hi hk0_lt)).2
          have h2 := hd.scc_tmk_mono i k0 hi hk0_lt
          rcases Nat.eq_or_lt_of_le hge with rfl | hgt
          · exact Nat.not_lt_of_ge h1 (htw ▸ h2)
          · exact Nat.not_lt_of_ge h1 (htw ▸ Nat.lt_trans h2 (hd.scc_tmk_mono k0 jw hgt hjw))
        exact ⟨_, hw_lt, ⟨jw, htop'.symm ▸ hjw_lt, by simp only [hscc_eq]⟩,
          by simp only [htmk_eq]; exact htw, hbr⟩
      dsp_le := htop'.symm ▸ hdsp_le'
      dv_on_scc := fun i hi => by
        obtain ⟨j, hj, hje⟩ := hdv_k0 i hi
        exact ⟨j, htop'.symm ▸ hj, by rw [hscc_eq, hdv_eq]; exact hje⟩
      dv_tmk_mono := fun i j hij hj => by
        rw [htmk_eq, hdv_eq]; exact hd.dv_tmk_mono i j hij (Nat.lt_trans hj hdm1_lt)
      dv0_root := fun _ => by rw [htmk_eq, hscc_eq, hdv_eq]; exact hd.dv0_root hdsp
      dv_edges := fun i hi => by rw [hdv_eq]; exact hd.dv_edges i (Nat.lt_trans hi hdm1_lt)
      dpos_slice := fun i hi => by
        simp only [htmk_eq, hdv_eq, hdp_eq]
        obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i (Nat.lt_trans hi hdm1_lt)
        refine ⟨hle, hslc, sc, hseq, fun ot hot haot => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hsok ot hot haot
        refine ⟨h1, fun hsot hne => ?_, fun hi' => h3 (Nat.lt_trans hi' hdm1_lt)⟩
        obtain ⟨j_i, hj_i, hjeq_i⟩ := hdv_k0 i hi
        obtain ⟨j_ot, hj_ot, hjeq_ot⟩ := hsot; rw [htop'] at hj_ot; simp only [hscc_eq] at hjeq_ot
        rw [← hjeq_i, hkeep j_i hj_i, ← hjeq_ot, hkeep j_ot hj_ot, hjeq_i, hjeq_ot]
        exact h2 (hon_sub ot ⟨j_ot, htop'.symm ▸ hj_ot, by simp only [hscc_eq]; exact hjeq_ot⟩)
          fun _ heq => by
            by_cases hi1 : i + 1 < dsp - 1
            · exact hne hi1 heq
            · have hi1_eq : i + 1 = dsp - 1 := Nat.le_antisymm hi (Nat.le_of_not_lt hi1)
              have hlt_m := hd.scc_tmk_mono j_ot k0 hj_ot hk0_lt
              rw [hi1_eq] at heq; rw [hjeq_ot, hk0_eq, ← heq] at hlt_m; exact Nat.lt_irrefl _ hlt_m
      pop_trc_lt := fun u hu hnd => by
        obtain ⟨j, hj, hje⟩ := hu; rw [htop'] at hj; simp only [hscc_eq] at hje
        simp only [htmk_eq]; rw [← hje, hkeep j hj, hje]
        exact hd.pop_trc_lt u ⟨j, Nat.lt_trans hj hk0_lt, hje⟩
          (hndv_sub u ⟨j, htop'.symm ▸ hj, by simp only [hscc_eq]; exact hje⟩ hnd)
      pop_edges_vis := fun u v hu hnd huv =>
        htmk_eq.symm ▸ hd.pop_edges_vis u v (hon_sub u hu) (hndv_sub u hu hnd) huv
      pop_trc_fwd := fun u v hu hnd huv hv htlt => by
        obtain ⟨ju, hju, hjue⟩ := hu; rw [htop'] at hju; rw [hscc_eq] at hjue
        obtain ⟨jv, hjv, hjve⟩ := hv; rw [htop'] at hjv; rw [hscc_eq] at hjve
        rw [htmk_eq] at htlt; rw [← hjue, hkeep ju hju, ← hjve, hkeep jv hjv, hjue, hjve]
        exact hd.pop_trc_fwd u v ⟨ju, Nat.lt_trans hju hk0_lt, hjue⟩
          (hndv_sub u ⟨ju, htop'.symm ▸ hju, hscc_eq.symm ▸ hjue⟩ hnd)
          huv ⟨jv, Nat.lt_trans hjv hk0_lt, hjve⟩ htlt
      pop_dv_order := fun u i hu hnd hi huv => by
        rw [htmk_eq, hdv_eq]; exact hd.pop_dv_order u i (hon_sub u hu) (hndv_sub u hu hnd)
          (Nat.lt_trans hi hdm1_lt) (hdv_eq ▸ huv)
      scc_parent_ge := fun j hj d hdt hlt => by
        rw [htop'] at hj; rw [htmk_eq, hscc_eq, hdv_eq] at hlt ⊢
        exact hd.scc_parent_ge j (Nat.lt_trans hj hk0_lt) d (Nat.lt_trans hdt hdm1_lt) hlt
      mroot_reach := fun _ => htmk_eq.symm ▸ hd.mroot_reach hdsp }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun _ _ => ⟨by rw [hdv_eq], by rw [hdp_eq]⟩
  unfold TarjanDfsInv.measure; rw [dvWorkSum_split (vs := vs) hdsp, hcongr, ← Nat.add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

public theorem tarjan_init_step {h0 : FullHdr} {vs : ArrVals}
    (hb0 : DenseHdrBounds h0) (hlen : ArrLensOk h0 tarjanSccArrs vs)
    {i : Nat} (hi_lt : i < 2 * h0.cur_vars.toNat)
    (hinit : ∀ l < i,
      vs.repr[l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      (vs.tarjan_mark[l]?.getD 0#32).toNat = 0 ∧
      (vs.tarjan_reach[l]?.getD 0#32).toNat = 0) :
    let vs1 : ArrVals :=
      { vs with
        repr := vs.repr.set i 0xFFFFFFFF#32
        tarjan_mark := vs.tarjan_mark.set i 0#32
        tarjan_reach := vs.tarjan_reach.set i 0#32 }
    ArrLensOk h0 tarjanSccArrs vs1 ∧
    ∀ l < i + 1,
      vs1.repr[l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      (vs1.tarjan_mark[l]?.getD 0#32).toNat = 0 ∧
      (vs1.tarjan_reach[l]?.getD 0#32).toNat = 0 := by
  have h1_lt : vs.repr.length = 2 * h0.max_vars.toNat ∧
      vs.tarjan_mark.length = 2 * h0.max_vars.toNat ∧
      vs.tarjan_reach.length = 2 * h0.max_vars.toNat :=
    ⟨hlen .repr (d_true rfl), hlen .tarjan_mark (d_true rfl), hlen .tarjan_reach (d_true rfl)⟩
  have hi_mv := lit_lt_two_mv hb0.cur_vars_le hi_lt; intro vs1
  refine ⟨tarjan_arrLensOk_upd (tarjanHdrEq_refl h0) (tarjanHdrEq_refl h0) hlen
      List.length_set List.length_set List.length_set rfl rfl rfl rfl rfl rfl rfl, fun l hl => ?_⟩
  by_cases hli : l = i
  · subst hli; dsimp only [vs1]
    rw [List.getElem?_set_self (h1_lt.1.symm ▸ hi_mv),
      List.getElem?_set_self (h1_lt.2.1.symm ▸ hi_mv),
      List.getElem?_set_self (h1_lt.2.2.symm ▸ hi_mv)]; exact ⟨rfl, rfl, rfl⟩
  · dsimp only [vs1]
    rw [List.getElem?_set_ne (Ne.symm hli), List.getElem?_set_ne (Ne.symm hli),
      List.getElem?_set_ne (Ne.symm hli)]; exact hinit l (lt_of_lt_succ_ne hl hli)

public theorem tarjan_empty_dfs_inv {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vs : ArrVals}
    (hlen : ArrLensOk h0 tarjanSccArrs vs)
    (hfl : vs.flags = vs0.flags) (hwv : vs.watch_vec = vs0.watch_vec)
    (hws : vs.watch_stk = vs0.watch_stk)
    (hinc_u : h0.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hinit : ∀ l < 2 * h0.cur_vars.toNat,
      vs.repr[l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      (vs.tarjan_mark[l]?.getD 0#32).toNat = 0 ∧
      (vs.tarjan_reach[l]?.getD 0#32).toNat = 0) :
    let h1 := (h0.set_tmp_cnt 0#64).set_res_sz 0#64
    TarjanLoopBase F_cur h0 h1 vs0 vs ∧
    (h1.inconsistent = 0#64 →
      h1.tmp_cnt.toNat = 0 ∧ TarjanDfsInv F_cur ar h0 h1 vs0 vs 0 1 0 0) := by
  intro h1
  have heq1 : TarjanHdrEq h0 h1 :=
    tarjanHdrEq_set_res_sz (tarjanHdrEq_set_tmp_cnt (tarjanHdrEq_refl h0) 0#64) 0#64
  have hlen1 : ArrLensOk h1 tarjanSccArrs vs :=
    tarjan_arrLensOk_upd (tarjanHdrEq_refl h0) heq1 hlen rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hpr1 : PartialReprInv F_cur h0.cur_vars.toNat vs.repr := fun l hl hne =>
    absurd (hinit l hl).1 hne
  have htc1 : h1.tmp_cnt.toNat = 0 := rfl; have hrsz1 : h1.res_sz.toNat = 0 := rfl
  have z0 : ∀ {P : Prop} {n}, n < 0 → P := fun h => False.elim (Nat.not_lt_zero _ h)
  have hnot_scc : ∀ {u}, ¬ onScc h1 vs u := fun hs => by obtain ⟨_, h, _⟩ := hs; exact z0 (htc1 ▸ h)
  refine ⟨⟨heq1, hlen1, hfl, hwv, hws, hrsz1.symm ▸ Nat.zero_le _, hpr1,
      fun _ h => z0 (hrsz1 ▸ h), hinc_u⟩, fun h0i => ⟨htc1, {
      hdr_eq := heq1, len_ok := hlen1, flags_eq := hfl, wvec_eq := hwv, wstk_eq := hws
      inc0 := h0i, rsz_le := hrsz1.symm ▸ Nat.zero_le _, partial_repr := hpr1
      units_ok := fun _ h => z0 (hrsz1 ▸ h), reached_le := Nat.zero_le _
      top_le := htc1.symm ▸ Nat.le_refl 0
      tmk_le := fun l hl => (hinit l hl).2.1.symm ▸ Nat.le_refl 0
      tmk_inj := fun a _ ha _ hp => z0 ((hinit a ha).2.1 ▸ hp)
      tmk_surj := fun _ h1 h2 => z0 (Nat.lt_of_lt_of_le h1 h2)
      tmk_active := fun l hl hp => z0 ((hinit l hl).2.1 ▸ hp)
      scc_lt := fun _ h => z0 (htc1 ▸ h), scc_tmk_ge := fun _ h => z0 (htc1 ▸ h)
      scc_tmk_mono := fun _ _ _ h => z0 (htc1 ▸ h)
      scc_iff_trc := fun l hl => ⟨fun hs => False.elim (hnot_scc hs),
        fun hp => z0 ((hinit l hl).2.1 ▸ hp.1)⟩
      trc_range := fun _ h => z0 (htc1 ▸ h), trc_witness := fun _ h => z0 (htc1 ▸ h)
      dsp_le := Nat.zero_le _, dv_on_scc := fun _ h => z0 h, dv_tmk_mono := fun _ _ _ h => z0 h
      dv0_root := fun h => z0 h, dv_edges := fun _ h => z0 h, dpos_slice := fun _ h => z0 h
      scc_parent_ge := fun _ h => z0 (htc1 ▸ h), mroot_reach := fun h => z0 h
      pop_trc_lt := fun _ hs => False.elim (hnot_scc hs)
      pop_edges_vis := fun _ _ hs => False.elim (hnot_scc hs)
      pop_trc_fwd := fun _ _ hs => False.elim (hnot_scc hs)
      pop_dv_order := fun _ _ hs => False.elim (hnot_scc hs) }⟩⟩

public theorem tarjan_fill_set_repr {F_cur : List (List Nat)} {h0 h : FullHdr} {vs : ArrVals}
    {idx : Nat} (hb0 : DenseHdrBounds h0) (heq : TarjanHdrEq h0 h)
    (hlen : ArrLensOk h tarjanSccArrs vs)
    (hpr : PartialReprInv F_cur h0.cur_vars.toNat vs.repr)
    (hfill : ∀ l < idx, vs.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hidx_lt : idx < 2 * h0.cur_vars.toNat) :
    let vs1 : ArrVals := { vs with repr := vs.repr.set idx (BitVec.ofNat 32 idx) }
    ArrLensOk h tarjanSccArrs vs1 ∧
    PartialReprInv F_cur h0.cur_vars.toNat vs1.repr ∧
    vs1.repr[idx]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
    ∀ l < idx, vs1.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
  have h2mv_m1 := two_mul_lt_u32_m1 hb0.max_vars_lt
  have hidx_mv := lit_lt_two_mv hb0.cur_vars_le hidx_lt
  have hidx_m1 := Nat.lt_trans hidx_mv h2mv_m1
  have hrp : vs.repr.length = 2 * h0.max_vars.toNat :=
    tarjanHdrEq_max_vars heq ▸ hlen .repr (d_true rfl)
  intro vs1
  refine ⟨tarjan_arrLensOk_upd heq heq hlen List.length_set rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    fun l hl hne => by
      dsimp only [vs1] at hne ⊢; by_cases hli : l = idx
      · subst hli; rw [List.getElem?_set_self (hrp.symm ▸ hidx_mv), Option.getD_some,
          bv32_ofNat_toNat_lt (Nat.lt_trans hidx_m1 (d_true rfl))]; exact ⟨hl, LitEquiv.refl _ _⟩
      · rw [List.getElem?_set_ne (Ne.symm hli)] at hne ⊢; exact hpr l hl hne,
    by dsimp only [vs1]; rw [List.getElem?_set_self (hrp.symm ▸ hidx_mv), Option.getD_some]
       exact bv32_ofNat_ne_sent hidx_m1,
    fun l hl => by dsimp only [vs1]; rw [List.getElem?_set_ne (Nat.ne_of_gt hl)]; exact hfill l hl⟩

public theorem tarjan_fill_zero_step {h0 h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hb0 : DenseHdrBounds h0) (heq : TarjanHdrEq h0 h) (hlen : ArrLensOk h tarjanSccArrs vs)
    (hfill_i : vs.repr[idx]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hfill_prev : ∀ l < idx, vs.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      vs.tarjan_mark[l]?.getD 0#32 = 0#32 ∧ vs.tarjan_reach[l]?.getD 0#32 = 0#32)
    (hidx_lt : idx < 2 * h0.cur_vars.toNat) :
    let vs1 : ArrVals :=
      { vs with
        tarjan_mark := vs.tarjan_mark.set idx 0#32
        tarjan_reach := vs.tarjan_reach.set idx 0#32 }
    ArrLensOk h tarjanSccArrs vs1 ∧
    ∀ l < idx + 1, vs1.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      vs1.tarjan_mark[l]?.getD 0#32 = 0#32 ∧ vs1.tarjan_reach[l]?.getD 0#32 = 0#32 := by
  have hidx_mv := lit_lt_two_mv hb0.cur_vars_le hidx_lt; have hmv_eq := tarjanHdrEq_max_vars heq
  have htmk : vs.tarjan_mark.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hlen .tarjan_mark (d_true rfl)
  have htrc : vs.tarjan_reach.length = 2 * h0.max_vars.toNat :=
    hmv_eq ▸ hlen .tarjan_reach (d_true rfl)
  intro vs1
  refine ⟨tarjan_arrLensOk_upd heq heq hlen rfl List.length_set List.length_set rfl rfl rfl rfl
      rfl rfl rfl, fun l hl => ?_⟩
  by_cases hli : l = idx
  · subst hli; dsimp only [vs1]
    exact ⟨hfill_i, by rw [List.getElem?_set_self (htmk.symm ▸ hidx_mv), Option.getD_some],
      by rw [List.getElem?_set_self (htrc.symm ▸ hidx_mv), Option.getD_some]⟩
  · dsimp only [vs1]; rw [List.getElem?_set_ne (Ne.symm hli), List.getElem?_set_ne (Ne.symm hli)]
    exact hfill_prev l (lt_of_lt_succ_ne hl hli)

public theorem tarjan_fill_to_reprEquiv {F_cur : List (List Nat)} {h0 : FullHdr}
    {repr : List (BitVec 32)} (hb0 : DenseHdrBounds h0)
    (hrp : repr.length = 2 * h0.max_vars.toNat)
    (hpr : PartialReprInv F_cur h0.cur_vars.toNat repr)
    (hne : ∀ l < 2 * h0.cur_vars.toNat, repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    ReprEquiv F_cur h0.cur_vars.toNat repr := fun l hl => by
  have hget : repr[l]?.getD 0#32 = repr[l]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (hrp.symm ▸ lit_lt_two_mv hb0.cur_vars_le hl)]; rfl
  obtain ⟨hr_lt, h1, h2⟩ := hpr l hl (hne l hl); rw [hget]; exact ⟨hr_lt, h2, h1⟩

private theorem tarjan_dpos_slice_neg {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat} {lit pos32 : BitVec 32}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hpos_get : pos32 = vs.wsort[dsp - 1]?.getD 0#32) :
    WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      (lit.toNat ^^^ 1) (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat)
      (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - pos32.toNat) ∧
    ∃ sc, sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1))
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1)) =
      sc ++ sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat)
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - pos32.toNat) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[(lit.toNat ^^^ 1) ^^^ 1]?.getD 0#32).toNat ≤
            (vs.tarjan_reach[x]?.getD 0#32).toNat) := by
  have hslc := hd.dpos_slice (dsp - 1) (sub1_lt hdsp); rw [← hlit_get, ← hpos_get] at hslc
  obtain ⟨_, hws, sc, hseq, hsok⟩ := hslc
  exact ⟨hws, sc, hseq, fun x hx hax => ⟨(hsok x hx hax).1, fun hso => by
    rw [show (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat from litNeg_litNeg lit.toNat]
    exact (hsok x hx hax).2.1 hso (fun h => absurd h (not_add1_lt_self_sub1 hdsp))⟩⟩

public theorem tarjan_nb_slice_prep {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat} {lit pos32 : BitVec 32}
    (hb0 : DenseHdrBounds h0)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hpos_get : pos32 = vs.wsort[dsp - 1]?.getD 0#32)
    (hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1))
    (hflag0 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
      pos32.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32)
    (hp2 : (pos32 + 2#32).toNat = pos32.toNat + 2) :
    let vs1 : ArrVals := { vs with wsort := vs.wsort.set (dsp - 1) (pos32 + 2#32) }
    TarjanDfsInv F_cur ar h0 h vs0 vs1 root mroot reached dsp ∧
    TarjanDfsInv.measure h0 vs0 vs1 reached dsp < TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  obtain ⟨hws, hsc_nb⟩ := tarjan_dpos_slice_neg hd hdsp hlit_get hpos_get
  have hslc_nb := dpos_step_nonbin hpos_lt hp2 hws hflag0 hsc_nb
  exact tarjan_advance_dpos (pos' := pos32 + 2#32) hb0 hd hdsp
    (by rw [← hpos_get, hp2]; exact Nat.lt_add_of_pos_right (d_true rfl)) (by
      rw [← hlit_get]; obtain ⟨sc, hseq, hsok⟩ := hslc_nb.2.2
      exact ⟨hslc_nb.1, hslc_nb.2.1, sc, hseq, fun x hx hax => ⟨(hsok x hx hax).1, fun hso => by
        have h := (hsok x hx hax).2 hso
        rwa [show (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat from litNeg_litNeg lit.toNat] at h⟩⟩)

public theorem tarjan_bin_slice_prep {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat} {lit pos32 : BitVec 32}
    (hb0 : DenseHdrBounds h0)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hpos_get : pos32 = vs.wsort[dsp - 1]?.getD 0#32)
    (hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1))
    (hflag1 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
      pos32.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hp1 : (pos32 + 1#32).toNat = pos32.toNat + 1) :
    ∃ w0, vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat]? = some w0 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat ∧
      (w0 &&& 0x7FFFFFFF#32).toNat ∈ sliceBinsFrom vs0.watch_stk
        (watchOff vs0.watch_vec (lit.toNat ^^^ 1))
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1)) ∧
      ((¬ activeLit h0 vs0 (w0 &&& 0x7FFFFFFF#32).toNat ∨
          (1 ≤ (vs.tarjan_mark[(w0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#32).toNat ∧
            (vs.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
              (vs.tarjan_reach[(w0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#32).toNat)) →
        let vs1 : ArrVals := { vs with wsort := vs.wsort.set (dsp - 1) (pos32 + 1#32) }
        TarjanDfsInv F_cur ar h0 h vs0 vs1 root mroot reached dsp ∧
        TarjanDfsInv.measure h0 vs0 vs1 reached dsp < TarjanDfsInv.measure h0 vs0 vs reached dsp) ∧
      ((pos32 + 1#32).toNat ≤ watchSize vs0.watch_vec (lit.toNat ^^^ 1) ∧
        WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
          (lit.toNat ^^^ 1)
          (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + (pos32 + 1#32).toNat)
          (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - (pos32 + 1#32).toNat) ∧
        ∃ sc, sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1))
            (watchSize vs0.watch_vec (lit.toNat ^^^ 1)) =
          sc ++ sliceBinsFrom vs0.watch_stk
            (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + (pos32 + 1#32).toNat)
            (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - (pos32 + 1#32).toNat) ∧
          ∀ x ∈ sc, activeLit h0 vs0 x →
            x = (w0 &&& 0x7FFFFFFF#32).toNat ∨
            (1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
              (onScc h vs x →
                (vs.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
                  (vs.tarjan_reach[x]?.getD 0#32).toNat))) := by
  obtain ⟨hws, hsc_b1⟩ := tarjan_dpos_slice_neg hd hdsp hlit_get hpos_get
  obtain ⟨w0, hw0_eq, hot_lt, hbins_ot, hslc_b1_raw⟩ :=
    dpos_step_bin hpos_lt hp1 hws hflag1 hsc_b1
  obtain ⟨sc, hseq, hsok_raw⟩ := hslc_b1_raw.2.2
  have hsok : ∀ x ∈ sc, activeLit h0 vs0 x → x = (w0 &&& 0x7FFFFFFF#32).toNat ∨
      (1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧ (onScc h vs x →
        (vs.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat)) :=
    fun x hx hax => (hsok_raw x hx hax).elim Or.inl fun hs => Or.inr ⟨hs.1, fun hso => by
      have h := hs.2 hso; rwa [show (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat from
        litNeg_litNeg lit.toNat] at h⟩
  refine ⟨w0, hw0_eq, hot_lt, hbins_ot, fun hsk => ?_,
    hslc_b1_raw.1, hslc_b1_raw.2.1, sc, hseq, hsok⟩
  exact tarjan_advance_dpos (pos' := pos32 + 1#32) hb0 hd hdsp
    (by rw [← hpos_get, hp1]; exact Nat.lt_succ_self _)
    (by rw [← hlit_get]; refine ⟨hslc_b1_raw.1, hslc_b1_raw.2.1, sc, hseq, fun x hx hax => ?_⟩
        rcases hsok x hx hax with rfl | hpos
        · exact hsk.elim (fun hna => absurd hax hna) fun hp => ⟨hp.1, fun _ => hp.2⟩
        · exact hpos)

public theorem tarjan_pop_scan_done {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat} {lit : BitVec 32}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤ (vs.wsort[dsp - 1]?.getD 0#32).toNat) :
    ∀ v, activeEdge h0 vs0 lit.toNat v → onScc h vs v →
      (vs.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤ (vs.tarjan_reach[v]?.getD 0#32).toNat := by
  have hslc := hd.dpos_slice (dsp - 1) (sub1_lt hdsp); rw [← hlit_get] at hslc
  intro v hv hov; obtain ⟨_, _, sc, hseq, hsok⟩ := hslc
  rw [Nat.sub_eq_zero_of_le hpos_ge, show sliceBinsFrom vs0.watch_stk _ 0 = [] from rfl,
    List.append_nil] at hseq
  exact (hsok v (hseq ▸ hv.2.2) hv.2.1).2.1 hov (fun h => absurd h (not_add1_lt_self_sub1 hdsp))

public theorem tarjan_root_call_facts {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root : BitVec 64} {reached rch lit rlit : BitVec 32}
    {dsp : Nat} (hb0 : DenseHdrBounds h0)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root.toNat (reached.toNat + 1) rch.toNat dsp)
    (hdsp : 0 < dsp) (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat)
    (hr1_nat : (reached + 1#32).toNat = reached.toNat + 1)
    (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hrlit_eq : rlit = vs.tarjan_reach[lit.toNat]?.getD 0#32)
    (hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤ (vs.wsort[dsp - 1]?.getD 0#32).toNat)
    (hr_eq_bv : rlit = vs.tarjan_mark[lit.toNat]?.getD 0#32) :
    ∃ k0, k0 < h.tmp_cnt.toNat ∧
      vs.work_stk1[k0]?.getD 0#32 = vs.work_stk2[dsp - 1]?.getD 0#32 ∧
      (∀ j, k0 < j → j < h.tmp_cnt.toNat →
        vs.work_stk1[j]?.getD 0#32 ≠ vs.work_stk2[dsp - 1]?.getD 0#32) ∧
      (dsp = 1 → k0 = 0) ∧
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → LitEquiv (cnfOfClauses F_cur)
        (vs.work_stk1[j]?.getD 0#32).toNat (vs.work_stk2[dsp - 1]?.getD 0#32).toNat) ∧
      (reached + 1#32 ≠ 0xFFFFFFFF#32 →
        (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → BinReach (cnfOfClauses F_cur)
          (BitVec.setWidth 32 root).toNat (vs.work_stk1[j]?.getD 0#32).toNat) ∧
        (∀ l < 2 * h0.cur_vars.toNat,
          (reached + 1#32).toNat ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat →
          BinReach (cnfOfClauses F_cur) (BitVec.setWidth 32 root).toNat l)) := by
  have hscan := tarjan_pop_scan_done hd hdsp hlit_get hpos_ge
  have hr_eq := congrArg BitVec.toNat hr_eq_bv
  obtain ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv⟩ :=
    hd.scc_pop_equiv hwat hdsp (by rw [← hlit_get, ← hrlit_eq, ← hr_eq])
      (by rw [← hlit_get]; exact fun v hv hov =>
        Nat.le_trans (Nat.le_of_eq (hr_eq ▸ hrlit_eq ▸ rfl)) (hscan v hv hov))
  refine ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv, fun _ => ?_⟩
  rw [hr1_nat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans
    (lit_lt_two_mv hb0.cur_vars_le hrt_lt) (two_mul_lt_u32_m1 hb0.max_vars_lt)) (d_true rfl))]
  exact ⟨fun j _ hj => hd.mroot_reach hdsp _ (hd.scc_lt j hj) (hd.scc_tmk_ge j hj).2,
    fun l hl hge => hd.mroot_reach hdsp l hl hge⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
