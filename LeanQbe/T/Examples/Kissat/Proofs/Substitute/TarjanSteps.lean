/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic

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

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

attribute [local grind =] List.getElem?_set_self List.getElem?_set_ne Option.getD_some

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
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have hact_ot := hedge.2.1; have hreach_lt := hd.reached_lt_of_unvisited hact_ot.1 h0m
  have hr32 : (BitVec.ofNat 32 (reached + 1)).toNat = reached + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hscc_l : vs.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .work_stk1 (by decide)
  have hdv_l : vs.work_stk2.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .work_stk2 (by decide)
  have hdp_l : vs.wsort.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .wsort (by decide)
  have htmk_l : vs.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_mark (by decide)
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_reach (by decide)
  have hot_lt : ot.toNat < 2 * h0.max_vars.toNat := by have := hact_ot.1; omega
  have htop_lt : h.tmp_cnt.toNat < 2 * h0.max_vars.toNat := by have := hd.top_le; omega
  have hdsp_lt : dsp < 2 * h0.max_vars.toNat := by have := hd.dsp_le; omega
  intro reached' r32 h' vs'
  have heq' : TarjanHdrEq h0 h' := tarjanHdrEq_set_tmp_cnt hd.hdr_eq (h.tmp_cnt + 1#64)
  have htc' : h'.tmp_cnt.toNat = h.tmp_cnt.toNat + 1 := bv64_add1_toNat (by omega)
  have hdp_set_l : (vs.wsort.set (dsp - 1) pos1).length = 2 * h0.max_vars.toNat := by simp [hdp_l]
  have hscc_ne : ∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat ≠ ot.toNat :=
    fun j hj heq => by have := hd.scc_tmk_ge j hj; rw [heq, h0m] at this; omega
  have hdv_ne : ∀ i < dsp, (vs.work_stk2[i]?.getD 0#32).toNat ≠ ot.toNat := fun i hi =>
    let ⟨j, hj, hje⟩ := hd.dv_on_scc i hi; hje ▸ hscc_ne j hj
  have h0r := hd.dv0_root hdsp
  have hmroot_le : 1 ≤ mroot ∧ mroot ≤ reached := by
    have := hd.scc_tmk_ge 0 (by have := hd.dsp_le; omega)
    rw [h0r.2.1] at this; exact ⟨this.1, h0r.2.2.1 ▸ hd.tmk_le root h0r.2.2.2.1⟩
  have hndv_old : ∀ u, ¬ onDv vs' (dsp + 1) u → ¬ onDv vs dsp u := fun u hnd ⟨i, hi, heq⟩ =>
    hnd ⟨i, by omega, by dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; exact heq⟩
  have hpop_old : ∀ u, onScc h' vs' u → ¬ onDv vs' (dsp + 1) u →
      onScc h vs u ∧ u ≠ ot.toNat ∧ ¬ onDv vs dsp u := by
    rintro u ⟨j, hj, hjeq⟩ hnd; rw [htc'] at hj; dsimp only [vs'] at hjeq
    by_cases hjt : j = h.tmp_cnt.toNat
    · subst j; rw [List.getElem?_set_self (by omega), Option.getD_some] at hjeq
      exact absurd ⟨dsp, by omega, by
        dsimp only [vs']; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hjeq⟩ hnd
    · rw [List.getElem?_set_ne (Ne.symm hjt)] at hjeq
      exact ⟨⟨j, by omega, hjeq⟩, hjeq ▸ hscc_ne j (by omega), hndv_old u hnd⟩
  have hinv' : TarjanDfsInv F_cur ar h0 h' vs0 vs' root mroot (reached + 1) (dsp + 1) := {
      hdr_eq := heq'
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq heq' hd.len_ok rfl (by simp [vs']) (by simp [vs'])
        (by simp [vs']) (by simp [vs']) (by simp [vs']) rfl rfl rfl rfl
      flags_eq := hd.flags_eq, wvec_eq := hd.wvec_eq, wstk_eq := hd.wstk_eq
      inc0 := hd.inc0, rsz_le := hd.rsz_le, reached_le := by omega
      partial_repr := hd.partial_repr, units_ok := hd.units_ok
      tmk_le := fun l hl => by
        dsimp only [vs']; by_cases hlo : l = ot.toNat; · subst hlo; grind
        · have := hd.tmk_le l hl; grind
      tmk_inj := fun a b ha hb hpos heq => by
        dsimp only [vs'] at hpos heq; by_cases hao : a = ot.toNat <;> by_cases hbo : b = ot.toNat
        · omega
        · subst hao; have := hd.tmk_le b hb; grind
        · subst hbo; have := hd.tmk_le a ha; grind
        · rw [List.getElem?_set_ne (Ne.symm hao)] at hpos heq
          rw [List.getElem?_set_ne (Ne.symm hbo)] at heq; exact hd.tmk_inj a b ha hb hpos heq
      tmk_surj := fun t ht1 ht2 => by
        dsimp only [vs']; by_cases htr : t = reached + 1
        · subst htr; exact ⟨ot.toNat, hact_ot.1, by grind⟩
        · obtain ⟨l, hl, hlt⟩ := hd.tmk_surj t ht1 (by omega)
          exact ⟨l, hl, by rw [List.getElem?_set_ne (fun he => by subst he; omega)]; exact hlt⟩
      tmk_active := fun l hl hpos => by
        dsimp only [vs'] at hpos; by_cases hlo : l = ot.toNat; · subst hlo; exact hact_ot
        · rw [List.getElem?_set_ne (Ne.symm hlo)] at hpos; exact hd.tmk_active l hl hpos
      top_le := by rw [htc']; have := hd.top_le; omega
      scc_lt := fun i hi => by
        rw [htc'] at hi; dsimp only [vs']; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; have := hact_ot.1; grind
        · have := hd.scc_lt i (by omega); grind
      scc_tmk_ge := fun i hi => by
        rw [htc'] at hi; dsimp only [vs']; by_cases hit : i = h.tmp_cnt.toNat; · subst i; grind
        · have := hscc_ne i (by omega); have := hd.scc_tmk_ge i (by omega); grind
      scc_tmk_mono := fun i j hij hj => by
        rw [htc'] at hj; dsimp only [vs']; have hni := hscc_ne i (by omega)
        by_cases hjt : j = h.tmp_cnt.toNat
        · subst j; have := hd.tmk_le _ (hd.scc_lt i (by omega)); grind
        · have hnj := hscc_ne j (by omega); have := hd.scc_tmk_mono i j hij (by omega); grind
      scc_iff_trc := fun l hl => by
        by_cases hlo : l = ot.toNat
        · subst hlo; constructor
          · intro _; dsimp only [vs']; refine ⟨by grind, fun heq => ?_⟩
            rw [List.getElem?_set_self (by omega), Option.getD_some] at heq
            have := congrArg BitVec.toNat heq; rw [hr32] at this; revert this; simp; omega
          · intro _; exact ⟨h.tmp_cnt.toNat, by rw [htc']; omega, by dsimp only [vs']; grind⟩
        · have hon : onScc h' vs' l ↔ onScc h vs l :=
            ⟨fun ⟨j, hj, hjeq⟩ => by
               rw [htc'] at hj; dsimp only [vs'] at hjeq; by_cases hjt : j = h.tmp_cnt.toNat
               · subst j; grind
               · exact ⟨j, by omega, by grind⟩,
             fun ⟨j, hj, hjeq⟩ => ⟨j, by rw [htc']; omega, by dsimp only [vs']; grind⟩⟩
          rw [hon]; dsimp only [vs']
          rw [List.getElem?_set_ne (Ne.symm hlo), List.getElem?_set_ne (Ne.symm hlo)]
          exact hd.scc_iff_trc l hl
      trc_range := fun i hi => by
        rw [htc'] at hi; dsimp only [vs']; by_cases hit : i = h.tmp_cnt.toNat; · subst i; grind
        · have := hscc_ne i (by omega); have := hd.trc_range i (by omega); grind
      trc_witness := fun i hi => by
        rw [htc'] at hi; dsimp only [vs']; by_cases hit : i = h.tmp_cnt.toNat
        · subst i; refine ⟨ot.toNat, hact_ot.1,
            ⟨h.tmp_cnt.toNat, by rw [htc']; omega, by dsimp only [vs']; grind⟩, by grind, ?_⟩
          rw [List.getElem?_set_self (by omega), Option.getD_some]; exact BinReach.refl _
        · have hni := hscc_ne i (by omega)
          obtain ⟨_, hw_lt, ⟨j, hj, rfl⟩, htw, hbr⟩ := hd.trc_witness i (by omega)
          have hnj := hscc_ne j hj
          refine ⟨_, hw_lt, ⟨j, by rw [htc']; omega, by dsimp only [vs']; grind⟩, by grind, ?_⟩
          rw [List.getElem?_set_ne (Ne.symm hit)]; exact hbr
      dsp_le := by rw [htc']; have := hd.dsp_le; omega
      dv_on_scc := fun i hi => by
        by_cases hid : i = dsp
        · subst i; exact ⟨h.tmp_cnt.toNat, by rw [htc']; omega, by dsimp only [vs']; grind⟩
        · obtain ⟨j, hj, hjeq⟩ := hd.dv_on_scc i (by omega)
          exact ⟨j, by rw [htc']; omega, by dsimp only [vs']; grind⟩
      dv_tmk_mono := fun i j hij hj => by
        dsimp only [vs']; have hni := hdv_ne i (by omega)
        by_cases hjd : j = dsp
        · subst j
          have h1 : (vs.work_stk2.set dsp ot)[dsp]? = some ot :=
            List.getElem?_set_self (by rw [hdv_l]; exact hdsp_lt)
          have h2 : (vs.work_stk2.set dsp ot)[i]? = vs.work_stk2[i]? :=
            List.getElem?_set_ne (by omega)
          have h3 : (vs.tarjan_mark.set ot.toNat r32)[ot.toNat]? = some r32 :=
            List.getElem?_set_self (by rw [htmk_l]; exact hot_lt)
          have h4 : (vs.tarjan_mark.set ot.toNat r32)[(vs.work_stk2[i]?.getD 0#32).toNat]? =
              vs.tarjan_mark[(vs.work_stk2[i]?.getD 0#32).toNat]? :=
            List.getElem?_set_ne hni.symm
          rw [h1, h2, Option.getD_some, h3, h4, Option.getD_some, hr32]
          have := hd.tmk_le _ (hd.dv_lt (by omega)); omega
        · have hnj := hdv_ne j (by omega); have := hd.dv_tmk_mono i j hij (by omega); grind
      dv0_root := fun _ => by
        have htop_pos : 0 < h.tmp_cnt.toNat := by have := hd.dsp_le; omega
        dsimp only [vs']; refine ⟨by grind, by grind, by grind, h0r.2.2.2⟩
      dv_edges := fun i hi => by
        dsimp only [vs']
        by_cases hid : i + 1 = dsp
        · rw [show i = dsp - 1 by omega, show dsp - 1 + 1 = dsp by omega,
            List.getElem?_set_ne (by omega : dsp ≠ dsp - 1),
            List.getElem?_set_self (by rw [hdv_l]; exact hdsp_lt), Option.getD_some]
          exact hedge
        · rw [List.getElem?_set_ne (by omega : dsp ≠ i),
            List.getElem?_set_ne (by omega : dsp ≠ i + 1)]
          exact hd.dv_edges i (by omega)
      dpos_slice := fun i hi => by
        by_cases hid : i = dsp
        · subst i; dsimp only [vs']
          have hw2 : (vs.work_stk2.set dsp ot)[dsp]? = some ot :=
            List.getElem?_set_self (by rw [hdv_l]; exact hdsp_lt)
          have hws : ((vs.wsort.set (dsp - 1) pos1).set dsp 0#32)[dsp]? = some 0#32 :=
            List.getElem?_set_self (by rw [hdp_set_l]; exact hdsp_lt)
          rw [hw2, hws, Option.getD_some, Option.getD_some]
          simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, Nat.sub_zero]
          exact ⟨Nat.zero_le _, hwat.slices _ (litNeg_lt_two_mul hact_ot.1), [], by simp,
            fun _ hm => nomatch hm⟩
        · have hdv_i : (vs'.work_stk2[i]?.getD 0#32).toNat =
              (vs.work_stk2[i]?.getD 0#32).toNat := by dsimp only [vs']; grind
          rw [hdv_i]; by_cases hip : i = dsp - 1
          · subst i
            have hdp1 : (vs'.wsort[dsp - 1]?.getD 0#32).toNat = pos1.toNat := by
              dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; grind
            rw [hdp1]; obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hslice1
            refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
            by_cases hxo : x = ot.toNat
            · subst hxo
              have hot_dv : ot.toNat = (vs'.work_stk2[dsp - 1 + 1]?.getD 0#32).toNat := by
                dsimp only [vs']
                rw [show dsp - 1 + 1 = dsp by omega,
                  List.getElem?_set_self (by rw [hdv_l]; exact hdsp_lt), Option.getD_some]
              refine ⟨by dsimp only [vs']; grind, ?_, fun _ => Or.inl hot_dv⟩
              intro _ hne; exfalso; exact hne (by omega) hot_dv
            · obtain ⟨hx_vis, hx_trc⟩ := (hsok x hx hax).elim (fun he => absurd he hxo) id
              have hlt_reach : (vs.tarjan_mark[x]?.getD 0#32).toNat ≤ reached := hd.tmk_le x hax.1
              have hlit_ne : (vs.work_stk2[dsp - 1]?.getD 0#32).toNat ≠ ot.toNat :=
                hdv_ne (dsp - 1) (by omega)
              refine ⟨by dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hxo)]; exact hx_vis,
                fun hsx _ => ?_, fun _ => Or.inr ?_⟩
              · have hsx0 : onScc h vs x := by
                  obtain ⟨jx, hjx, hjxe⟩ := hsx; rw [htc'] at hjx; dsimp only [vs'] at hjxe
                  by_cases hjt : jx = h.tmp_cnt.toNat
                  · subst jx; rw [List.getElem?_set_self (by omega), Option.getD_some] at hjxe
                    exact absurd hjxe.symm hxo
                  · rw [List.getElem?_set_ne (Ne.symm hjt)] at hjxe; exact ⟨jx, by omega, hjxe⟩
                dsimp only [vs']
                rw [List.getElem?_set_ne hlit_ne.symm, List.getElem?_set_ne (Ne.symm hxo)]
                exact hx_trc hsx0
              · dsimp only [vs']
                rw [show dsp - 1 + 1 = dsp by omega,
                  List.getElem?_set_self (by rw [hdv_l]; exact hdsp_lt), Option.getD_some,
                  List.getElem?_set_ne (Ne.symm hxo),
                  List.getElem?_set_self (by rw [htmk_l]; exact hot_lt), Option.getD_some, hr32]
                omega
          · have hdp_i : (vs'.wsort[i]?.getD 0#32).toNat = (vs.wsort[i]?.getD 0#32).toNat := by
              dsimp only [vs']
              rw [List.getElem?_set_ne (Ne.symm hid), List.getElem?_set_ne (Ne.symm hip)]
            rw [hdp_i]; obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i (by omega)
            refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
            obtain ⟨hx_vis, hx_trc, hx_ord⟩ := hsok x hx hax
            have hxo : x ≠ ot.toNat := fun he => by subst he; omega
            have hli : (vs.work_stk2[i]?.getD 0#32).toNat ≠ ot.toNat := hdv_ne i (by omega)
            have hli1 : (vs.work_stk2[i + 1]?.getD 0#32).toNat ≠ ot.toNat :=
              hdv_ne (i + 1) (by omega)
            refine ⟨by dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hxo)]; exact hx_vis,
              fun hsx hne => ?_, fun _ => ?_⟩
            · have hsx0 : onScc h vs x := by
                obtain ⟨jx, hjx, hjxe⟩ := hsx; rw [htc'] at hjx; dsimp only [vs'] at hjxe
                by_cases hjt : jx = h.tmp_cnt.toNat
                · subst jx; rw [List.getElem?_set_self (by omega), Option.getD_some] at hjxe
                  exact absurd hjxe.symm hxo
                · rw [List.getElem?_set_ne (Ne.symm hjt)] at hjxe; exact ⟨jx, by omega, hjxe⟩
              dsimp only [vs']
              rw [List.getElem?_set_ne hli.symm, List.getElem?_set_ne (Ne.symm hxo)]
              exact hx_trc hsx0 (fun _ hbad => hne (by omega)
                (by dsimp only [vs']; rw [List.getElem?_set_ne (by omega : dsp ≠ i + 1)]
                    exact hbad))
            · dsimp only [vs']
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne hli1.symm,
                List.getElem?_set_ne (Ne.symm hxo)]
              exact hx_ord (by omega)
      pop_trc_lt := fun u hu hnd => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        have := hd.pop_trc_lt u hu0 hnd0; dsimp only [vs']; grind
      pop_edges_vis := fun u v hu hnd huv => by
        obtain ⟨hu0, _, hnd0⟩ := hpop_old u hu hnd
        by_cases hvo : v = ot.toNat; · subst hvo; dsimp only [vs']; grind
        · have := hd.pop_edges_vis u v hu0 hnd0 huv; dsimp only [vs']; grind
      pop_trc_fwd := fun u v hu hnd huv ⟨jv, hjv, hjveq⟩ htlt => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        have hv_vis := hd.pop_edges_vis u v hu0 hnd0 huv
        have hnev : v ≠ ot.toNat := fun he => by subst he; omega
        rw [htc'] at hjv; dsimp only [vs'] at hjveq htlt ⊢
        have hjvt : jv ≠ h.tmp_cnt.toNat := fun he => by subst jv; grind
        rw [List.getElem?_set_ne (Ne.symm hjvt)] at hjveq
        have := hd.pop_trc_fwd u v hu0 hnd0 huv ⟨jv, by omega, hjveq⟩ (by grind); grind
      pop_dv_order := fun u i hu hnd hi huv => by
        obtain ⟨hu0, hneu, hnd0⟩ := hpop_old u hu hnd
        by_cases hid : i = dsp
        · subst i; dsimp only [vs'] at huv
          rw [List.getElem?_set_self (by omega), Option.getD_some] at huv
          have := hd.pop_edges_vis u ot.toNat hu0 hnd0 huv; omega
        · have hnid := hdv_ne i (by omega); dsimp only [vs'] at huv ⊢
          rw [List.getElem?_set_ne (Ne.symm hid)] at huv
          have := hd.pop_dv_order u i hu0 hnd0 (by omega) huv; grind
      scc_parent_ge := fun j hj d hdt hlt => by
        rw [htc'] at hj; dsimp only [vs'] at hlt ⊢; by_cases hdd : d = dsp
        · subst d; by_cases hjt : j = h.tmp_cnt.toNat; · subst j; grind
          · have hnj := hscc_ne j (by omega); have := hd.tmk_le _ (hd.scc_lt j (by omega)); grind
        · have hnd := hdv_ne d (by omega); by_cases hjt : j = h.tmp_cnt.toNat
          · subst j; obtain ⟨i, hi_lt, hi_eq⟩ := hd.dv_on_scc (dsp - 1) (by omega)
            have hni := hscc_ne i hi_lt; refine ⟨i, hi_lt, ?_, ?_⟩
            · have hle : (vs.tarjan_mark[(vs.work_stk2[d]?.getD 0#32).toNat]?.getD 0#32).toNat ≤
                  (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat := by
                rw [hi_eq]; by_cases hd1 : d = dsp - 1; · subst d; exact Nat.le_refl _
                · exact Nat.le_of_lt (hd.dv_tmk_mono d (dsp - 1) (by omega) (by omega))
              grind
            · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
                Option.getD_some, hi_eq]; exact hedge
          · have hnj := hscc_ne j (by omega)
            obtain ⟨i, hij, hge, he⟩ := hd.scc_parent_ge j (by omega) d (by omega) (by grind)
            have hni := hscc_ne i (by omega); refine ⟨i, hij, by grind, ?_⟩
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hjt)]; exact he
      mroot_reach := fun _ l hl hge => by
        by_cases hlo : l = ot.toNat
        · subst hlo; obtain ⟨j, hj, hjeq⟩ := hd.dv_on_scc (dsp - 1) (by omega)
          have hlit_ge := (hd.scc_tmk_ge j hj).2; rw [hjeq] at hlit_ge
          exact binReach_trans (hd.mroot_reach hdsp _ (hd.dv_lt (by omega)) hlit_ge)
            (BinReach.step (activeEdge_binEdge hwat hedge) (BinReach.refl _))
        · dsimp only [vs'] at hge; rw [List.getElem?_set_ne (Ne.symm hlo)] at hge
          exact hd.mroot_reach hdsp l hl hge }
  refine ⟨by omega, hinv', ?_⟩; unfold TarjanDfsInv.measure
  have hsum1 : dvWorkSum vs0 vs' (dsp + 1) =
      dvWorkSum vs0 vs' dsp + (watchSize vs0.watch_vec (ot.toNat ^^^ 1) + 1) := by
    rw [dvWorkSum_split (vs0 := vs0) (vs := vs') (Nat.succ_pos dsp), Nat.succ_sub_one]
    dsimp only [vs']; rw [List.getElem?_set_self (by omega),
      List.getElem?_set_self (by rw [hdp_set_l]; omega), Option.getD_some, Option.getD_some,
      show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero]
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun i hi => by
      dsimp only [vs']; exact ⟨List.getElem?_set_ne (by omega),
        by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
  have hsum2 : dvWorkSum vs0 vs' dsp ≤ dvWorkSum vs0 vs dsp := by
    rw [dvWorkSum_split (vs := vs') hdsp, dvWorkSum_split (vs := vs) hdsp, hcongr]; dsimp only [vs']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), Option.getD_some]; omega
  have hsz_le : watchSize vs0.watch_vec (ot.toNat ^^^ 1) ≤ h0.wcap.toNat := by
    have := hwat.layout.bounds (ot.toNat ^^^ 1) (litNeg_lt_two_mul hact_ot.1)
    have := hb0.wlen_le; omega
  have hmul : (2 * h0.cur_vars.toNat - reached) * (h0.wcap.toNat + 2) =
      (2 * h0.cur_vars.toNat - (reached + 1)) * (h0.wcap.toNat + 2) + (h0.wcap.toNat + 2) := by
    rw [show 2 * h0.cur_vars.toNat - reached = (2 * h0.cur_vars.toNat - (reached + 1)) + 1 by omega,
      Nat.add_mul, Nat.one_mul]
  dsimp only [reached']; rw [hsum1, hmul]; omega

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
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_reach (by decide)
  have hlit_lt : lit < 2 * h0.cur_vars.toNat := hd.dv_lt (by omega)
  obtain ⟨jlit, hjlit, hjliteq⟩ := hd.dv_on_scc (dsp - 1) (by omega)
  have hlit_rng := hd.trc_range jlit hjlit
  dsimp only at hlit_rng; rw [hjliteq, ← hr_eq] at hlit_rng
  have hr_ge : mroot ≤ rlit.toNat := hlit_rng.1
  have hr_lt : rlit.toNat < (vs.tarjan_mark[lit]?.getD 0#32).toNat := by dsimp only [lit]; omega
  have hdsp_gt1 : 1 < dsp := Classical.byContradiction fun hle => by
    have h1 : dsp = 1 := by omega
    have h0r := hd.dv0_root hdsp; have hl : lit = root := by dsimp only [lit]; rw [h1]; exact h0r.1
    rw [hl, h0r.2.2.1] at hr_lt; omega
  refine ⟨hdsp_gt1, fun upd_par => ?_⟩
  intro par hupT hupF vs'
  have hpar_lt : par < 2 * h0.cur_vars.toNat := hd.dv_lt (by omega)
  obtain ⟨jpar, hjpar, hjpareq⟩ := hd.dv_on_scc (dsp - 2) (by omega)
  have hpar_rng := hd.trc_range jpar hjpar; rw [hjpareq] at hpar_rng
  have hedge_pl : activeEdge h0 vs0 par lit := by
    have he := hd.dv_edges (dsp - 2) (by omega); rwa [show dsp - 2 + 1 = dsp - 1 by omega] at he
  obtain ⟨w_lit, hw_lt, hw_scc, hw_tmk, hw_br⟩ := hd.trc_witness jlit hjlit
  rw [hjliteq] at hw_tmk hw_br; rw [← hr_eq] at hw_tmk
  have hw_br_par : BinReach (cnfOfClauses F_cur) par w_lit :=
    binReach_trans (BinReach.step (activeEdge_binEdge hwat hedge_pl) (BinReach.refl _)) hw_br
  have hlit_ne_dv : ∀ i < dsp - 1, (vs.work_stk2[i]?.getD 0#32).toNat ≠ lit :=
    fun i hi heq => by
      have := hd.dv_tmk_mono i (dsp - 1) hi (by omega); dsimp only [lit] at heq; rw [heq] at this
      omega
  have hpar_ne_lit : par ≠ lit := hlit_ne_dv (dsp - 2) (by omega)
  have htrc_le_old : ∀ x, (vs'.tarjan_reach[x]?.getD 0#32).toNat ≤
      (vs.tarjan_reach[x]?.getD 0#32).toNat := fun x => by
    dsimp only [vs']; cases upd_par
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
    · simp only [↓reduceIte]
      by_cases hxp : x = par
      · subst hxp; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact Nat.le_of_lt (hupT rfl)
      · rw [List.getElem?_set_ne (Ne.symm hxp)]; exact Nat.le_refl _
  have htrc_par_le_r : (vs'.tarjan_reach[par]?.getD 0#32).toNat ≤ rlit.toNat := by
    dsimp only [vs']; cases upd_par
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hupF rfl
    · simp only [↓reduceIte]; rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact Nat.le_refl _
  have htrc_eq_of_ne_par : ∀ x, x ≠ par → vs'.tarjan_reach[x]? = vs.tarjan_reach[x]? :=
    fun x hne => by
      dsimp only [vs']; cases upd_par
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; exact List.getElem?_set_ne (Ne.symm hne)
  have hlit_dpos := hd.dpos_slice (dsp - 1) (by omega)
  have h0w : watchSize vs0.watch_vec (lit ^^^ 1) - (vs.wsort[dsp - 1]?.getD 0#32).toNat = 0 := by
    dsimp only [lit]; omega
  obtain ⟨_, _, sc_lit, hseq_lit, hsok_lit⟩ := hlit_dpos
  rw [h0w] at hseq_lit
  rw [show sliceBinsFrom vs0.watch_stk _ 0 = [] from rfl, List.append_nil] at hseq_lit
  have hlit_vis : ∀ v, activeEdge h0 vs0 lit v → 1 ≤ (vs.tarjan_mark[v]?.getD 0#32).toNat :=
    fun v hv => (hsok_lit v (hseq_lit ▸ hv.2.2) hv.2.1).1
  have hlit_fwd : ∀ v, activeEdge h0 vs0 lit v → onScc h vs v →
      rlit.toNat ≤ (vs.tarjan_reach[v]?.getD 0#32).toNat := fun v hv hvo => by
    have := (hsok_lit v (hseq_lit ▸ hv.2.2) hv.2.1).2.1 hvo (fun h => by omega)
    rwa [← hr_eq] at this
  have hr_ne_ff : rlit ≠ 0xFFFFFFFF#32 := fun heq => by
    have := hd.tmk_le lit hlit_lt; have := hd.reached_le
    rw [heq] at hr_lt; revert hr_lt; simp; omega
  have hbase_same : vs'.tarjan_mark = vs.tarjan_mark ∧ vs'.work_stk1 = vs.work_stk1 ∧
      vs'.work_stk2 = vs.work_stk2 ∧ vs'.wsort = vs.wsort ∧ vs'.repr = vs.repr ∧
      vs'.shrink_stk = vs.shrink_stk ∧ vs'.flags = vs.flags ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk := by
    dsimp only [vs']; cases upd_par <;> simp
  have hndv_old : ∀ u, u ≠ lit → ¬ onDv vs' (dsp - 1) u → ¬ onDv vs dsp u :=
    fun u hne hnd ⟨i, hi, heq⟩ => by
      by_cases hid : i = dsp - 1
      · subst i; exact hne heq.symm
      · exact hnd ⟨i, by omega, by rw [hbase_same.2.2.1]; exact heq⟩
  have htrc_len' : vs'.tarjan_reach.length = vs.tarjan_reach.length := by
    dsimp only [vs']; cases upd_par <;> simp
  have hon_eq : ∀ u, onScc h vs' u ↔ onScc h vs u := fun u => by
    simp only [onScc, hbase_same.2.1]
  refine ⟨{ hd with
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq hd.hdr_eq hd.len_ok (by rw [hbase_same.2.2.2.2.1])
        (by rw [hbase_same.1]) htrc_len' (by rw [hbase_same.2.1]) (by rw [hbase_same.2.2.1])
        (by rw [hbase_same.2.2.2.1]) (by rw [hbase_same.2.2.2.2.2.1])
        hbase_same.2.2.2.2.2.2.1 hbase_same.2.2.2.2.2.2.2.1 hbase_same.2.2.2.2.2.2.2.2
      flags_eq := hbase_same.2.2.2.2.2.2.1.trans hd.flags_eq
      wvec_eq := hbase_same.2.2.2.2.2.2.2.1.trans hd.wvec_eq
      wstk_eq := hbase_same.2.2.2.2.2.2.2.2.trans hd.wstk_eq
      partial_repr := by rw [hbase_same.2.2.2.2.1]; exact hd.partial_repr
      units_ok := by rw [hbase_same.2.2.2.2.2.1]; exact hd.units_ok
      tmk_le := by simp only [hbase_same.1]; exact hd.tmk_le
      tmk_inj := by simp only [hbase_same.1]; exact hd.tmk_inj
      tmk_surj := by simp only [hbase_same.1]; exact hd.tmk_surj
      tmk_active := by simp only [hbase_same.1]; exact hd.tmk_active
      scc_lt := by simp only [hbase_same.2.1]; exact hd.scc_lt
      scc_tmk_ge := by simp only [hbase_same.1, hbase_same.2.1]; exact hd.scc_tmk_ge
      scc_tmk_mono := by simp only [hbase_same.1, hbase_same.2.1]; exact hd.scc_tmk_mono
      scc_iff_trc := fun l hl => by
        rw [hon_eq, hbase_same.1]
        by_cases hlp : l = par
        · subst hlp; have honp : onScc h vs par := ⟨jpar, hjpar, hjpareq⟩
          constructor
          · intro _; refine ⟨((hd.scc_iff_trc par hl).mp honp).1, fun heq => ?_⟩
            dsimp only [vs'] at heq; cases upd_par
            · simp only [Bool.false_eq_true, ↓reduceIte] at heq
              exact ((hd.scc_iff_trc par hl).mp honp).2 heq
            · simp only [↓reduceIte] at heq
              rw [List.getElem?_set_self (by omega), Option.getD_some] at heq
              exact hr_ne_ff heq
          · intro _; exact honp
        · rw [htrc_eq_of_ne_par l hlp]; exact hd.scc_iff_trc l hl
      trc_range := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.1]
        by_cases hxp : (vs.work_stk1[i]?.getD 0#32).toNat = par
        · rw [hxp]; dsimp only [vs']; cases upd_par
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hxp]; exact hd.trc_range i hi
          · simp only [↓reduceIte]; rw [List.getElem?_set_self (by omega), Option.getD_some]
            have hup := hupT rfl; dsimp only [par] at hup
            have hpr := hpar_rng.2; dsimp only [par]; exact ⟨hr_ge, by omega⟩
        · rw [htrc_eq_of_ne_par _ hxp]; exact hd.trc_range i hi
      trc_witness := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.1]
        by_cases hxp : (vs.work_stk1[i]?.getD 0#32).toNat = par
        · rw [hxp]; dsimp only [vs']; cases upd_par
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hxp]
            obtain ⟨w, h1, h2, h3, h4⟩ := hd.trc_witness i hi
            exact ⟨w, h1, (hon_eq w).mpr h2, h3, h4⟩
          · simp only [↓reduceIte]; rw [List.getElem?_set_self (by omega), Option.getD_some]
            exact ⟨w_lit, hw_lt, (hon_eq w_lit).mpr hw_scc, hw_tmk, hw_br_par⟩
        · rw [htrc_eq_of_ne_par _ hxp]; obtain ⟨w, h1, h2, h3, h4⟩ := hd.trc_witness i hi
          exact ⟨w, h1, (hon_eq w).mpr h2, h3, h4⟩
      dsp_le := by have := hd.dsp_le; omega
      dv_on_scc := fun i hi => by rw [hon_eq, hbase_same.2.2.1]; exact hd.dv_on_scc i (by omega)
      dv_tmk_mono := fun i j hij hj => by
        simp only [hbase_same.1, hbase_same.2.2.1]; exact hd.dv_tmk_mono i j hij (by omega)
      dv0_root := fun _ => by
        simp only [hbase_same.1, hbase_same.2.1, hbase_same.2.2.1]; exact hd.dv0_root hdsp
      dv_edges := fun i hi => by simp only [hbase_same.2.2.1]; exact hd.dv_edges i (by omega)
      dpos_slice := fun i hi => by
        simp only [hbase_same.1, hbase_same.2.2.1, hbase_same.2.2.2.1, hon_eq]
        obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i (by omega)
        refine ⟨hle, hslc, sc, hseq, fun ot hot haot => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hsok ot hot haot
        refine ⟨h1, fun hsot hne => ?_, fun hbad => h3 (by omega)⟩
        by_cases hid2 : i = dsp - 2
        · subst hid2; change (vs'.tarjan_reach[par]?.getD 0#32).toNat ≤ _
          by_cases hotp : ot = par
          · subst hotp; exact Nat.le_refl _
          · rw [htrc_eq_of_ne_par ot hotp]
            by_cases hotl : ot = lit
            · subst hotl; rw [← hr_eq]; exact htrc_par_le_r
            · have := h2 hsot (fun _ he => by
                dsimp only [lit] at hotl
                exact hotl (by rw [show dsp - 2 + 1 = dsp - 1 by omega] at he; exact he))
              exact Nat.le_trans (htrc_le_old par) this
        · have hdv_ne_p : (vs.work_stk2[i]?.getD 0#32).toNat ≠ par := fun he => by
            have := hd.dv_tmk_mono i (dsp - 2) (by omega) (by omega)
            dsimp only [par] at he; rw [he] at this; omega
          have hot_ne_p : ot ≠ par := by
            by_cases hid3 : i = dsp - 3
            · subst hid3
              exact fun he => hne (by omega) (by rw [he, show dsp - 3 + 1 = dsp - 2 by omega])
            · have hlt := hd.dv_tmk_mono (i + 1) (dsp - 2) (by omega) (by omega)
              rcases h3 (by omega) with rfl | hlt_ot
              · intro he; dsimp only [par] at he; rw [he] at hlt; omega
              · intro he; dsimp only [par] at he; rw [he] at hlt_ot; omega
          rw [htrc_eq_of_ne_par _ hdv_ne_p, htrc_eq_of_ne_par _ hot_ne_p]
          exact h2 hsot (fun _ => hne (by omega))
      pop_trc_lt := fun u hu hnd => by
        rw [hon_eq] at hu; rw [hbase_same.1]
        have hu_ne_par : u ≠ par := fun he =>
          hnd ⟨dsp - 2, by omega, by rw [hbase_same.2.2.1]; exact he.symm⟩
        rw [htrc_eq_of_ne_par u hu_ne_par]
        by_cases hul : u = lit
        · subst hul; rwa [← hr_eq]
        · exact hd.pop_trc_lt u hu (hndv_old u hul hnd)
      pop_edges_vis := fun u v hu hnd huv => by
        rw [hon_eq] at hu; rw [hbase_same.1]
        by_cases hul : u = lit
        · subst hul; exact hlit_vis v huv
        · exact hd.pop_edges_vis u v hu (hndv_old u hul hnd) huv
      pop_trc_fwd := fun u v hu hnd huv hv htlt => by
        rw [hon_eq] at hu hv; rw [hbase_same.1] at htlt
        have hu_ne_par : u ≠ par := fun he =>
          hnd ⟨dsp - 2, by omega, by rw [hbase_same.2.2.1]; exact he.symm⟩
        rw [htrc_eq_of_ne_par u hu_ne_par]
        by_cases hul : u = lit
        · subst hul
          have hnvp : v ≠ par := fun he => by
            have := hd.dv_tmk_mono (dsp - 2) (dsp - 1) (by omega) (by omega)
            rw [he] at htlt; dsimp only [par] at htlt; try dsimp only [lit] at htlt; omega
          rw [htrc_eq_of_ne_par v hnvp, ← hr_eq]; exact hlit_fwd v huv hv
        · have hnd0 := hndv_old u hul hnd
          have hnvp : v ≠ par := fun he => by
            have huv' := huv; rw [he] at huv'; dsimp only [par] at huv'
            have := hd.pop_dv_order u (dsp - 2) hu hnd0 (by omega) huv'
            rw [he] at htlt; dsimp only [par] at htlt; omega
          rw [htrc_eq_of_ne_par v hnvp]; exact hd.pop_trc_fwd u v hu hnd0 huv hv htlt
      pop_dv_order := fun u i hu hnd hi huv => by
        rw [hon_eq] at hu; simp only [hbase_same.1, hbase_same.2.2.1] at huv ⊢
        by_cases hul : u = lit
        · subst hul; exact hd.dv_tmk_mono i (dsp - 1) hi (by omega)
        · exact hd.pop_dv_order u i hu (hndv_old u hul hnd) (by omega) huv
      scc_parent_ge := fun j hj d hdt hlt => by
        simp only [hbase_same.1, hbase_same.2.1, hbase_same.2.2.1] at hlt ⊢
        exact hd.scc_parent_ge j hj d (by omega) hlt
      mroot_reach := fun _ => by simp only [hbase_same.1]; exact hd.mroot_reach hdsp }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun _ _ => ⟨by rw [hbase_same.2.2.1], by rw [hbase_same.2.2.2.1]⟩
  unfold TarjanDfsInv.measure; rw [dvWorkSum_split (vs := vs) hdsp, hcongr]; omega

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
  have hkeep : ∀ j < k0, vs'.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]? =
      vs.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]? := fun j hj =>
    hpop_keep _ (hd.scc_lt j (by omega)) fun j2 h1 h2 heq => by
      have := hd.scc_tmk_mono j j2 (by omega) h2; rw [heq] at this; omega
  have hdv_k0 : ∀ i < dsp - 1, ∃ j < k0, (vs.work_stk1[j]?.getD 0#32).toNat =
      (vs.work_stk2[i]?.getD 0#32).toNat := fun i hi => by
    obtain ⟨j, hj, hje⟩ := hd.dv_on_scc i (by omega)
    have hlt := hd.dv_tmk_mono i (dsp - 1) hi (by omega); rw [← hje, ← hk0_eq] at hlt
    exact ⟨j, Classical.byContradiction fun hge => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hge) with rfl | hgt
      · omega
      · have := hd.scc_tmk_mono k0 j hgt hj; omega, hje⟩
  have hdsp_le' : dsp - 1 ≤ k0 := Classical.byContradiction fun hgt => by
    let idx : Nat → Nat := fun i => if hi : i < dsp - 1 then (hdv_k0 i hi).choose else 0
    have hinj : ∀ a b, a < dsp - 1 → b < dsp - 1 → idx a = idx b → a = b := fun a b ha hb heq => by
      have ha_s := (hdv_k0 a ha).choose_spec.2; have hb_s := (hdv_k0 b hb).choose_spec.2
      simp only [idx, ha, hb, ↓reduceDIte] at heq; rw [heq] at ha_s
      have hdv_ab : (vs.work_stk2[a]?.getD 0#32).toNat = (vs.work_stk2[b]?.getD 0#32).toNat := by
        rw [← ha_s, hb_s]
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
        · have h1 := hd.dv_tmk_mono a b hlt (by omega); rw [hdv_ab] at h1; omega
        · have h1 := hd.dv_tmk_mono b a hgt' (by omega); rw [hdv_ab] at h1; omega
    have hlt_k0 := tarjan_inj_lt_of_missing (k := dsp - 1) (n := k0 + 1) (v := k0) idx hinj
      (fun i hi => by simp only [idx, hi, ↓reduceDIte]; have := (hdv_k0 i hi).choose_spec.1; omega)
      (by omega) (fun i hi heq => by
        simp only [idx, hi, ↓reduceDIte] at heq; have := (hdv_k0 i hi).choose_spec.1; omega)
    omega
  have hon_sub : ∀ u, onScc h' vs' u → onScc h vs u :=
    fun _ ⟨j, hj, hje⟩ => ⟨j, by rw [htop'] at hj; omega, by rw [hscc_eq] at hje; exact hje⟩
  have hndv_sub : ∀ u, onScc h' vs' u → ¬ onDv vs' (dsp - 1) u → ¬ onDv vs dsp u :=
    fun u ⟨j, hj, hje⟩ hnd ⟨i, hi, hie⟩ => by
      rw [htop'] at hj; rw [hscc_eq] at hje; by_cases hid : i = dsp - 1
      · subst i; have := hd.scc_tmk_mono j k0 hj hk0_lt; rw [hje, hk0_eq, ← hie] at this; omega
      · exact hnd ⟨i, by omega, by rw [hdv_eq]; exact hie⟩
  refine ⟨{
      hdr_eq := heq', len_ok := hlen'
      flags_eq := hfl_eq.trans hd.flags_eq, wvec_eq := hwv_eq.trans hd.wvec_eq
      wstk_eq := hws_eq.trans hd.wstk_eq, inc0 := hinc0', rsz_le := hrsz'
      partial_repr := hpr', units_ok := hus', reached_le := hd.reached_le
      tmk_le := by simp only [htmk_eq]; exact hd.tmk_le
      tmk_inj := by simp only [htmk_eq]; exact hd.tmk_inj
      tmk_surj := by simp only [htmk_eq]; exact hd.tmk_surj
      tmk_active := by simp only [htmk_eq]; exact hd.tmk_active
      top_le := by rw [htop']; have := hd.top_le; omega
      scc_lt := fun i hi => by rw [htop'] at hi; simp only [hscc_eq]; exact hd.scc_lt i (by omega)
      scc_tmk_ge := fun i hi => by
        rw [htop'] at hi; simp only [htmk_eq, hscc_eq]; exact hd.scc_tmk_ge i (by omega)
      scc_tmk_mono := fun i j hij hj => by
        rw [htop'] at hj; simp only [htmk_eq, hscc_eq]; exact hd.scc_tmk_mono i j hij (by omega)
      scc_iff_trc := fun l hl => by
        simp only [htmk_eq]; constructor
        · rintro ⟨j, hj, hje⟩; rw [htop'] at hj; simp only [hscc_eq] at hje
          have hk := hkeep j hj; rw [hje] at hk; rw [hk]
          exact (hd.scc_iff_trc l hl).mp ⟨j, by omega, hje⟩
        · rintro ⟨hpos, hne⟩
          by_cases hin : ∃ j, k0 ≤ j ∧ j < h.tmp_cnt.toNat ∧
              (vs.work_stk1[j]?.getD 0#32).toNat = l
          · obtain ⟨j, h1, h2, hje⟩ := hin; exact absurd (hje ▸ hpop_set j h1 h2) hne
          · rw [hpop_keep l hl fun j h1 h2 heq => hin ⟨j, h1, h2, heq⟩] at hne
            obtain ⟨j, hj, hje⟩ := (hd.scc_iff_trc l hl).mpr ⟨hpos, hne⟩
            have hjlt : j < k0 := Classical.byContradiction fun hge => hin ⟨j, by omega, hj, hje⟩
            exact ⟨j, by rw [htop']; exact hjlt, by simp only [hscc_eq]; exact hje⟩
      trc_range := fun i hi => by
        rw [htop'] at hi; simp only [htmk_eq, hscc_eq]; rw [hkeep i hi]
        exact hd.trc_range i (by omega)
      trc_witness := fun i hi => by
        rw [htop'] at hi; simp only [hscc_eq]; rw [hkeep i hi]
        obtain ⟨_, hw_lt, ⟨jw, hjw, rfl⟩, htw, hbr⟩ := hd.trc_witness i (by omega)
        have hjw_lt : jw < k0 := Classical.byContradiction fun hge => by
          have := (hd.trc_range i (by omega)).2; have := hd.scc_tmk_mono i k0 hi hk0_lt
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hge) with rfl | hgt
          · omega
          · have := hd.scc_tmk_mono k0 jw hgt hjw; omega
        exact ⟨_, hw_lt, ⟨jw, by rw [htop']; exact hjw_lt, by simp only [hscc_eq]⟩,
          by simp only [htmk_eq]; exact htw, hbr⟩
      dsp_le := by rw [htop']; exact hdsp_le'
      dv_on_scc := fun i hi => let ⟨j, hj, hje⟩ := hdv_k0 i hi
        ⟨j, by rw [htop']; exact hj, by simp only [hscc_eq, hdv_eq]; exact hje⟩
      dv_tmk_mono := fun i j hij hj => by
        simp only [htmk_eq, hdv_eq]; exact hd.dv_tmk_mono i j hij (by omega)
      dv0_root := fun _ => by simp only [htmk_eq, hscc_eq, hdv_eq]; exact hd.dv0_root hdsp
      dv_edges := fun i hi => by simp only [hdv_eq]; exact hd.dv_edges i (by omega)
      dpos_slice := fun i hi => by
        simp only [htmk_eq, hdv_eq, hdp_eq]
        obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i (by omega)
        refine ⟨hle, hslc, sc, hseq, fun ot hot haot => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hsok ot hot haot
        refine ⟨h1, fun hsot hne => ?_, fun hi' => h3 (by omega)⟩
        obtain ⟨j_i, hj_i, hjeq_i⟩ := hdv_k0 i hi
        obtain ⟨j_ot, hj_ot, hjeq_ot⟩ := hsot; rw [htop'] at hj_ot; simp only [hscc_eq] at hjeq_ot
        rw [← hjeq_i, hkeep j_i hj_i, ← hjeq_ot, hkeep j_ot hj_ot, hjeq_i, hjeq_ot]
        exact h2 (hon_sub ot ⟨j_ot, by rw [htop']; exact hj_ot,
          by simp only [hscc_eq]; exact hjeq_ot⟩) (fun _ heq => by
            by_cases hi1 : i + 1 < dsp - 1
            · exact hne hi1 heq
            · have hlt_m := hd.scc_tmk_mono j_ot k0 hj_ot hk0_lt
              rw [show i + 1 = dsp - 1 by omega] at heq
              rw [hjeq_ot, hk0_eq, ← heq] at hlt_m; omega)
      pop_trc_lt := fun u hu hnd => by
        obtain ⟨j, hj, hje⟩ := hu; rw [htop'] at hj; simp only [hscc_eq] at hje
        simp only [htmk_eq]; rw [← hje, hkeep j hj, hje]
        exact hd.pop_trc_lt u ⟨j, by omega, hje⟩ (hndv_sub u ⟨j, by rw [htop']; exact hj,
          by simp only [hscc_eq]; exact hje⟩ hnd)
      pop_edges_vis := fun u v hu hnd huv => by
        simp only [htmk_eq]; exact hd.pop_edges_vis u v (hon_sub u hu) (hndv_sub u hu hnd) huv
      pop_trc_fwd := fun u v hu hnd huv hv htlt => by
        obtain ⟨ju, hju, hjue⟩ := hu; rw [htop'] at hju; simp only [hscc_eq] at hjue
        obtain ⟨jv, hjv, hjve⟩ := hv; rw [htop'] at hjv; simp only [hscc_eq] at hjve
        simp only [htmk_eq] at htlt; rw [← hjue, hkeep ju hju, ← hjve, hkeep jv hjv, hjue, hjve]
        exact hd.pop_trc_fwd u v ⟨ju, by omega, hjue⟩
          (hndv_sub u ⟨ju, by rw [htop']; exact hju, by simp only [hscc_eq]; exact hjue⟩ hnd)
          huv ⟨jv, by omega, hjve⟩ htlt
      pop_dv_order := fun u i hu hnd hi huv => by
        simp only [htmk_eq, hdv_eq] at huv ⊢
        exact hd.pop_dv_order u i (hon_sub u hu) (hndv_sub u hu hnd) (by omega) huv
      scc_parent_ge := fun j hj d hdt hlt => by
        rw [htop'] at hj; simp only [htmk_eq, hscc_eq, hdv_eq] at hlt ⊢
        exact hd.scc_parent_ge j (by omega) d (by omega) hlt
      mroot_reach := fun _ => by simp only [htmk_eq]; exact hd.mroot_reach hdsp }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun _ _ => by simp [hdv_eq, hdp_eq]
  unfold TarjanDfsInv.measure; rw [dvWorkSum_split (vs := vs) hdsp, hcongr]; omega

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
  have hcv_le := hb0.cur_vars_le
  have hrp_l : vs.repr.length = 2 * h0.max_vars.toNat := hlen .repr (by decide)
  have htmk_l : vs.tarjan_mark.length = 2 * h0.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := hlen .tarjan_reach (by decide)
  intro vs1
  refine ⟨tarjan_arrLensOk_upd (tarjanHdrEq_refl h0) (tarjanHdrEq_refl h0) hlen
      (by simp [vs1]) (by simp [vs1]) (by simp [vs1]) rfl rfl rfl rfl rfl rfl rfl,
    fun l hl => ?_⟩
  by_cases hli : l = i
  · subst hli; dsimp only [vs1]
    rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
      List.getElem?_set_self (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · dsimp only [vs1]
    rw [List.getElem?_set_ne (Ne.symm hli), List.getElem?_set_ne (Ne.symm hli),
      List.getElem?_set_ne (Ne.symm hli)]
    exact hinit l (by omega)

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
  have htc1 : h1.tmp_cnt.toNat = 0 := rfl
  have hrsz1 : h1.res_sz.toNat = 0 := rfl
  refine ⟨⟨heq1, hlen1, hfl, hwv, hws, by rw [hrsz1]; exact Nat.zero_le _, hpr1,
      fun _ h => by rw [hrsz1] at h; omega, hinc_u⟩, fun h0i =>
    ⟨htc1, {
      hdr_eq := heq1, len_ok := hlen1, flags_eq := hfl, wvec_eq := hwv, wstk_eq := hws
      inc0 := h0i, rsz_le := by rw [hrsz1]; exact Nat.zero_le _
      partial_repr := hpr1, units_ok := fun _ h => by rw [hrsz1] at h; omega
      reached_le := Nat.zero_le _, top_le := by rw [htc1]; omega
      tmk_le := fun l hl => by rw [(hinit l hl).2.1]; omega
      tmk_inj := fun a _ ha _ hp => by rw [(hinit a ha).2.1] at hp; omega
      tmk_surj := fun _ _ h2 => by omega
      tmk_active := fun l hl hp => by rw [(hinit l hl).2.1] at hp; omega
      scc_lt := fun _ h => by rw [htc1] at h; omega
      scc_tmk_ge := fun _ h => by rw [htc1] at h; omega
      scc_tmk_mono := fun _ _ _ h => by rw [htc1] at h; omega
      scc_iff_trc := fun l hl => ⟨fun ⟨_, h, _⟩ => by rw [htc1] at h; omega,
        fun ⟨hp, _⟩ => by rw [(hinit l hl).2.1] at hp; omega⟩
      trc_range := fun _ h => by rw [htc1] at h; omega
      trc_witness := fun _ h => by rw [htc1] at h; omega
      dsp_le := by omega, dv_on_scc := by omega, dv_tmk_mono := by omega, dv0_root := by omega
      dv_edges := by omega, dpos_slice := by omega, scc_parent_ge := by omega
      mroot_reach := by omega
      pop_trc_lt := fun _ ⟨_, h, _⟩ => by rw [htc1] at h; omega
      pop_edges_vis := fun _ _ ⟨_, h, _⟩ => by rw [htc1] at h; omega
      pop_trc_fwd := fun _ _ ⟨_, h, _⟩ => by rw [htc1] at h; omega
      pop_dv_order := fun _ _ ⟨_, h, _⟩ => by rw [htc1] at h; omega }⟩⟩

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
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars heq
  have hrp : vs.repr.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hlen .repr (by decide)
  intro vs1
  have hpr1 : PartialReprInv F_cur h0.cur_vars.toNat vs1.repr := fun l hl hne => by
    dsimp only [vs1] at hne ⊢; by_cases hli : l = idx
    · subst hli; rw [List.getElem?_set_self (by omega), Option.getD_some,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hl, LitEquiv.refl _ _⟩
    · rw [List.getElem?_set_ne (Ne.symm hli)] at hne ⊢; exact hpr l hl hne
  have hfill_i : vs1.repr[idx]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    dsimp only [vs1]; rw [List.getElem?_set_self (by omega), Option.getD_some]; intro heq'
    have := congrArg BitVec.toNat heq'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    revert this; simp; omega
  exact ⟨tarjan_arrLensOk_upd heq heq hlen (by simp [vs1]) rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hpr1, hfill_i, fun l hl => by
      dsimp only [vs1]; rw [List.getElem?_set_ne (by omega)]; exact hfill l hl⟩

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
  have hcv_le := hb0.cur_vars_le
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars heq
  have htmk : vs.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hlen .tarjan_mark (by decide)
  have htrc : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hlen .tarjan_reach (by decide)
  intro vs1
  refine ⟨tarjan_arrLensOk_upd heq heq hlen rfl (by simp [vs1]) (by simp [vs1]) rfl rfl rfl rfl
      rfl rfl rfl, fun l hl => ?_⟩
  by_cases hli : l = idx
  · subst hli; dsimp only [vs1]
    exact ⟨hfill_i, by rw [List.getElem?_set_self (by omega), Option.getD_some],
      by rw [List.getElem?_set_self (by omega), Option.getD_some]⟩
  · dsimp only [vs1]
    rw [List.getElem?_set_ne (Ne.symm hli), List.getElem?_set_ne (Ne.symm hli)]
    exact hfill_prev l (by omega)

public theorem tarjan_fill_to_reprEquiv {F_cur : List (List Nat)} {h0 : FullHdr}
    {repr : List (BitVec 32)} (hb0 : DenseHdrBounds h0)
    (hrp : repr.length = 2 * h0.max_vars.toNat)
    (hpr : PartialReprInv F_cur h0.cur_vars.toNat repr)
    (hne : ∀ l < 2 * h0.cur_vars.toNat, repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    ReprEquiv F_cur h0.cur_vars.toNat repr := fun l hl => by
  have hcv_le := hb0.cur_vars_le
  have hget : repr[l]?.getD 0#32 = repr[l]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
  obtain ⟨hr_lt, h1, h2⟩ := hpr l hl (hne l hl)
  rw [hget]; exact ⟨hr_lt, h2, h1⟩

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
  have hslc := hd.dpos_slice (dsp - 1) (by omega); rw [← hlit_get] at hslc
  have hsc_nb : ∃ sc, sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1))
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1)) =
      sc ++ sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat)
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - pos32.toNat) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[(lit.toNat ^^^ 1) ^^^ 1]?.getD 0#32).toNat ≤
            (vs.tarjan_reach[x]?.getD 0#32).toNat) := by
    obtain ⟨sc, hseq, hsok⟩ := hslc.2.2
    refine ⟨sc, by rw [← hpos_get] at hseq; exact hseq, fun x hx hax => ?_⟩
    have hs := hsok x hx hax
    have hnn : (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat := by
      simpa [litNeg] using litNeg_litNeg lit.toNat
    exact ⟨hs.1, fun hso => by rw [hnn]; exact hs.2.1 hso (fun h => by omega)⟩
  have hslc_nb := dpos_step_nonbin hpos_lt hp2 (hpos_get ▸ hslc.2.1) hflag0 hsc_nb
  exact tarjan_advance_dpos (pos' := pos32 + 2#32) hb0 hd hdsp
    (by rw [← hpos_get, hp2]; omega) (by
      rw [← hlit_get]; refine ⟨hslc_nb.1, hslc_nb.2.1, ?_⟩
      obtain ⟨sc, hseq, hsok⟩ := hslc_nb.2.2
      exact ⟨sc, hseq, fun x hx hax =>
        ⟨(hsok x hx hax).1, fun hso => by
          have hnn : (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat := by
            simpa [litNeg] using litNeg_litNeg lit.toNat
          have := (hsok x hx hax).2 hso; rwa [hnn] at this⟩⟩)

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
  have hslc := hd.dpos_slice (dsp - 1) (by omega); rw [← hlit_get] at hslc
  have hsc_b1 : ∃ sc, sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1))
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1)) =
      sc ++ sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat)
        (watchSize vs0.watch_vec (lit.toNat ^^^ 1) - pos32.toNat) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[(lit.toNat ^^^ 1) ^^^ 1]?.getD 0#32).toNat ≤
            (vs.tarjan_reach[x]?.getD 0#32).toNat) := by
    obtain ⟨sc, hseq, hsok⟩ := hslc.2.2
    refine ⟨sc, by rw [← hpos_get] at hseq; exact hseq, fun x hx hax => ?_⟩
    have hs := hsok x hx hax
    have hnn : (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat := by
      simpa [litNeg] using litNeg_litNeg lit.toNat
    exact ⟨hs.1, fun hso => by rw [hnn]; exact hs.2.1 hso (fun h => by omega)⟩
  obtain ⟨w0, hw0_eq, hot_lt, hbins_ot, hslc_b1_raw⟩ :=
    dpos_step_bin hpos_lt hp1 (hpos_get ▸ hslc.2.1) hflag1 hsc_b1
  have hslc_b1 : (pos32 + 1#32).toNat ≤ watchSize vs0.watch_vec (lit.toNat ^^^ 1) ∧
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
                (vs.tarjan_reach[x]?.getD 0#32).toNat)) := by
    refine ⟨hslc_b1_raw.1, hslc_b1_raw.2.1, ?_⟩
    obtain ⟨sc, hseq, hsok⟩ := hslc_b1_raw.2.2
    exact ⟨sc, hseq, fun x hx hax =>
      (hsok x hx hax).elim Or.inl fun hs => Or.inr ⟨hs.1, fun hso => by
        have hnn : (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat := by
          simpa [litNeg] using litNeg_litNeg lit.toNat
        have := hs.2 hso; rwa [hnn] at this⟩⟩
  refine ⟨w0, hw0_eq, hot_lt, hbins_ot, fun hsk => ?_, hslc_b1⟩
  obtain ⟨hle, hslc', sc, hseq, hsok⟩ := hslc_b1
  exact tarjan_advance_dpos (pos' := pos32 + 1#32) hb0 hd hdsp
    (by rw [← hpos_get, hp1]; omega)
    (by rw [← hlit_get]; refine ⟨hle, hslc', sc, hseq, fun x hx hax => ?_⟩
        rcases hsok x hx hax with rfl | hpos
        · exact hsk.elim (fun hna => absurd hax hna) fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩
        · exact hpos)

public theorem tarjan_pop_scan_done {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat} {lit : BitVec 32}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) (hlit_get : lit = vs.work_stk2[dsp - 1]?.getD 0#32)
    (hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤ (vs.wsort[dsp - 1]?.getD 0#32).toNat) :
    ∀ v, activeEdge h0 vs0 lit.toNat v → onScc h vs v →
      (vs.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤ (vs.tarjan_reach[v]?.getD 0#32).toNat := by
  have hslc := hd.dpos_slice (dsp - 1) (by omega); rw [← hlit_get] at hslc
  intro v hv hov; obtain ⟨_, _, sc, hseq, hsok⟩ := hslc
  have h0w : watchSize vs0.watch_vec (lit.toNat ^^^ 1) - (vs.wsort[dsp - 1]?.getD 0#32).toNat = 0 :=
    by omega
  rw [h0w] at hseq
  rw [show sliceBinsFrom vs0.watch_stk _ 0 = [] from rfl, List.append_nil] at hseq
  exact (hsok v (hseq ▸ hv.2.2) hv.2.1).2.1 hov (fun h => by omega)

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
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hscan := tarjan_pop_scan_done hd hdsp hlit_get hpos_ge
  have hr_eq := congrArg BitVec.toNat hr_eq_bv
  obtain ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv⟩ :=
    hd.scc_pop_equiv hwat hdsp (by rw [← hlit_get, ← hrlit_eq, ← hr_eq])
      (by rw [← hlit_get]; intro v hv hov
          exact Nat.le_trans (Nat.le_of_eq (hr_eq ▸ hrlit_eq ▸ rfl)) (hscan v hv hov))
  refine ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv, fun _ => ?_⟩
  rw [hr1_nat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun j _ hj => hd.mroot_reach hdsp (vs.work_stk1[j]?.getD 0#32).toNat
      (hd.scc_lt j hj) (hd.scc_tmk_ge j hj).2,
    fun l hl hge => hd.mroot_reach hdsp l hl hge⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
